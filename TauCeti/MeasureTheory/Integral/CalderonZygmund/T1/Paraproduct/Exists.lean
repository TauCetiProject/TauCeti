/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.ReproducingFormula
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.Kernel
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.One
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Paraproduct.Symbol

/-!
# The paraproduct with the symbol `T1`

Let the bilinear form `B` have a standard kernel and let `T1 ∈ BMO` with constant `A`
(`TauCeti.HasPairingOneBMO`). The dyadic paraproduct `P` with the symbol `T1` is bounded on `L²` and
has a standard kernel, both with a multiple of `A` as constant, and satisfies `P1 = T1` and
`P*1 = 0`.

* `TauCeti.exists_paraproduct_pairingOne_eq`: the existence of a form `P` with these properties.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The paraproduct with the symbol `T1`.** Let `V` be a real inner product space of dimension
`n`. There is a constant `C`, depending only on `V`, with the following property. Let the bilinear
form `B` be continuous in the second variable and have the off-diagonal kernel `K`, a standard
kernel, and let `T1 ∈ BMO` with constant `A` (`TauCeti.HasPairingOneBMO`). Then there is a bilinear
form `P` with `|P f g| ≤ C * A * ‖f‖₂ * ‖g‖₂` and with an off-diagonal kernel `L` that is a standard
kernel with constant `C * A` and exponent `1`, such that `P1 = T1` and `P*1 = 0`: for `g` with
`∫ g = 0` and `tsupport g ⊆ ball x r`, and `η` with compact support and `η = 1` on `ball x (2 * r)`,
the pairings of `P1` and of `T1` with `g` are equal, and the pairing of `P*1` with `g` is zero. -/
theorem exists_paraproduct_pairingOne_eq :
    ∃ C : ℝ≥0, ∀ {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {C_K A : ℝ≥0} {δ : ℝ},
      (∀ f, Continuous (B f)) → HasOffDiagKernel B K volume →
      IsStandardKernel K (finrank ℝ V) C_K δ →
      HasPairingOneBMO B K volume A →
      ∃ (P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (L : V → V → ℂ),
        (∀ f g, ‖P f g‖ ≤ C * A * (eLpNorm f 2).toReal * (eLpNorm g 2).toReal) ∧
        HasOffDiagKernel P L volume ∧ IsStandardKernel L (finrank ℝ V) (C * A) 1 ∧
        ∀ {x r} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
          tsupport g ⊆ ball x r → ∫ u, g u = 0 →
            pairingOne P L volume x η g = pairingOne B K volume x η g ∧
              pairingOne P.flip (fun u v ↦ L v u) volume x η g = 0 := by
  obtain ⟨Φ, ψ, θ, hΦs, hψs, hθs, hΦ, hψ, hθ, hrep⟩ :=
    exists_convolution_dilate_two_mul_sub_eq.{_, 0} (E := V) one_pos
  obtain ⟨C₁, hC₁⟩ := exists_dyadic_symbol_of_hasPairingOneBMO hψs hψ
  obtain ⟨C₂, hC₂⟩ := exists_linearMap_hasSum_paraproduct_and_norm_le Φ hθ
  obtain ⟨C₃, hC₃⟩ := Φ.exists_isStandardKernel_tsum_integral_mul_dilate θ volume
  refine ⟨max C₂ C₃ * C₁, fun {B K C_K A δ} hc hB hK hT ↦ ?_⟩
  obtain ⟨b, hb, hbA, hbC, hbη⟩ := hC₁ hc hB hK hT
  have hbm (j : ℤ) : AEStronglyMeasurable (b j) := (hb j).aestronglyMeasurable
  have hbA' (j : ℤ) : ∀ᵐ x, ‖b j x‖ ≤ (C₁ * A : ℝ≥0) := .of_forall (hbA j)
  obtain ⟨P, hP, hPn⟩ := hC₂ hbm hbC
  have hL := hC₃ hbm hbA'
  have hPL := hasOffDiagKernel_of_hasSum_integral_mul_convolution (P := P) (Φ := Φ) (θ := θ) hbm
    hbA' fun f g ↦ by simpa only [SchwartzMap.convolution_apply] using hP f g
  have hle {C : ℝ≥0} (hC : C ≤ max C₂ C₃) : C * (C₁ * A) ≤ max C₂ C₃ * C₁ * A := by
    rw [mul_assoc]
    gcongr
  refine ⟨P, _, fun f g ↦ (hPn f g).trans ?_, hPL, hL.mono (hle (le_max_right _ _)),
    fun hη hη1 hg hg0 ↦ ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hle (le_max_left _ _)) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · exact hPL.pairingOne_eq_pairingOne_of_hasSum hL hc hB hK hT hΦs hψs hθs hΦ
      (fun hc f ↦ hrep hc f) hbA'
      (fun j x x₀ r η h₁ h₂ h₃ ↦ hbη h₁ h₂ h₃) hP hη hη1 hg hg0
  · exact hPL.pairingOne_flip_eq_zero_of_hasSum hL hΦs hθs hθ hbA' hP hη hη1 hg hg0

end TauCeti
