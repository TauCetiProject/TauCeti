/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Multiresolution.RefinableFunction
import TauCeti.Analysis.Fourier.LpSpace

/-!
# The refinement equation of a square-integrable function on the Fourier side

A function `f ∈ L²(ℝ)` satisfies the refinement equation `f = ∑ₙ cₙ f(2 · - n)`, with a finite sum,
if and only if its Fourier transform satisfies `𝓕 f(2ξ) = m(ξ) 𝓕 f(ξ)` almost everywhere, where
`m(ξ) = ½ ∑ₙ cₙ exp(-2πinξ)` is the symbol of the mask `c`
(`TauCeti.refinementSymbol`). This turns the construction of refinable functions, such as the
scaling functions of wavelet bases, into the solution of a multiplicative functional equation. For
the Fourier integral instead of the `L²` transform, one direction is
`TauCeti.IsRefinable.fourier_eq_smul_fourier_half`.

## Main statements

* `MeasureTheory.Lp.isRefinable_iff_fourier`: the equivalence of the two equations.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its
  Applications 32, North-Holland, 2003, §§2.6–2.7.
-/

public section

open Filter Real TauCeti
open scoped FourierTransform

namespace MeasureTheory.Lp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The function `f(2 · - n)` as a multiple of a normalized dilation of a translate of `f`. -/
private noncomputable def atom (f : Lp F 2 (volume : Measure ℝ)) (n : ℤ) :
    Lp F 2 (volume : Measure ℝ) :=
  ((√2)⁻¹ : ℂ) • volume.dilateLp ℝ 2 2⁻¹ (by positivity) (volume.translateLp 2 (-(n : ℝ)) f)

private theorem two_inv_rpow : (2⁻¹ : ℝ) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ENNReal).toReal)) =
    √2 := by
  rw [Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, sqrt_eq_rpow]
  simp

omit [CompleteSpace F] in
private theorem coeFn_atom (f : Lp F 2 (volume : Measure ℝ)) (n : ℤ) :
    atom f n =ᵐ[volume] fun x ↦ f (2 * x - n) := by
  filter_upwards [Lp.coeFn_smul ((√2)⁻¹ : ℂ) (volume.dilateLp ℝ 2 2⁻¹ (by positivity)
    (volume.translateLp 2 (-(n : ℝ)) f)), Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ)
    (inv_pos.2 two_pos) (Measure.coeFn_translateLp (-(n : ℝ)) f)] with x h₁ h₂
  rw [atom, h₁, Pi.smul_apply, h₂, two_inv_rpow, ← Complex.coe_smul √2, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul, Function.comp_apply]
  simp [sub_eq_add_neg]

private theorem coeFn_fourier_atom (f : Lp F 2 (volume : Measure ℝ)) (n : ℤ) :
    (fun ξ ↦ 𝓕 (atom f n) (2 * ξ)) =ᵐ[volume] fun ξ ↦ (1 / 2 * 𝐞 (-(n * ξ)) : ℂ) • 𝓕 f ξ := by
  have h2 : QuasiMeasurePreserving (fun ξ : ℝ ↦ 2 * ξ) :=
    Measure.quasiMeasurePreserving_smul volume two_ne_zero
  have h : 𝓕 (atom f n) = ((√2)⁻¹ : ℂ) • volume.dilateLp ℝ 2 (2⁻¹)⁻¹ (by positivity)
      (𝓕 (volume.translateLp 2 (-(n : ℝ)) f)) := by
    rw [atom, FourierTransform.fourier_smul, fourier_dilateLp]
  filter_upwards [h2.ae (Lp.coeFn_smul ((√2)⁻¹ : ℂ) (volume.dilateLp ℝ 2 (2⁻¹)⁻¹ (by positivity)
    (𝓕 (volume.translateLp 2 (-(n : ℝ)) f)))), h2.ae (Measure.coeFn_dilateLp (𝕜 := ℝ)
    (inv_pos.2 (inv_pos.2 two_pos)) (𝓕 (volume.translateLp 2 (-(n : ℝ)) f))),
    coeFn_fourier_translateLp (-(n : ℝ)) f] with ξ h₁ h₂ h₃
  have h₄ : ((2⁻¹ : ℝ)⁻¹)⁻¹ • (2 * ξ) = ξ := by simp
  rw [h, h₁, Pi.smul_apply, h₂, h₄, h₃, Real.inv_rpow (by positivity), two_inv_rpow,
    ← Complex.coe_smul (√2)⁻¹, smul_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul, mul_self_sqrt zero_le_two]
  simp [mul_comm]

/-- **The refinement equation on the Fourier side.** For a finite mask `c`, a function `f ∈ L²(ℝ)`
satisfies `f(x) = ∑ₙ cₙ f(2x - n)` almost everywhere if and only if
`𝓕 f(2ξ) = (½ ∑ₙ cₙ exp(-2πinξ)) 𝓕 f(ξ)` almost everywhere. -/
theorem isRefinable_iff_fourier (s : Finset ℤ) (c : ℤ → ℂ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    IsRefinable s c f ↔ ∀ᵐ ξ : ℝ, 𝓕 f (2 * ξ) = refinementSymbol s c ξ • 𝓕 f ξ := by
  have h2 : QuasiMeasurePreserving (fun ξ : ℝ ↦ 2 * ξ) :=
    Measure.quasiMeasurePreserving_smul volume two_ne_zero
  have h2' : QuasiMeasurePreserving (fun ξ : ℝ ↦ 2⁻¹ * ξ) :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero two_ne_zero)
  set R : Lp F 2 (volume : Measure ℝ) := ∑ n ∈ s, c n • atom f n
  have hR : R =ᵐ[volume] fun x ↦ ∑ n ∈ s, c n • f (2 * x - n) := by
    filter_upwards [Lp.coeFn_fun_finsetSum s fun n ↦ c n • atom f n,
      (ae_ball_iff s.countable_toSet).2 fun n _ ↦ Lp.coeFn_smul (c n) (atom f n),
      (ae_ball_iff s.countable_toSet).2 fun n _ ↦ coeFn_atom f n] with x h₁ h₂ h₃
    rw [h₁]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [h₂ n hn, Pi.smul_apply, h₃ n hn]
  have hFR : ∀ᵐ ξ : ℝ, 𝓕 R (2 * ξ) = refinementSymbol s c ξ • 𝓕 f ξ := by
    have h : 𝓕 R = ∑ n ∈ s, c n • 𝓕 (atom f n) := by
      simp only [R, FourierTransform.fourier_sum, FourierTransform.fourier_smul]
    filter_upwards [h2.ae (Lp.coeFn_fun_finsetSum s fun n ↦ c n • 𝓕 (atom f n)),
      (ae_ball_iff s.countable_toSet).2 fun n _ ↦ h2.ae (Lp.coeFn_smul (c n) (𝓕 (atom f n))),
      (ae_ball_iff s.countable_toSet).2 fun n _ ↦ coeFn_fourier_atom f n] with ξ h₁ h₂ h₃
    rw [h, h₁, refinementSymbol_def, Finset.sum_div, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [h₂ n hn, Pi.smul_apply, h₃ n hn, smul_smul]
    congr 1
    ring
  calc IsRefinable s c f
      ↔ f = R := ⟨fun h ↦ Lp.ext ((isRefinable_iff.1 h).trans hR.symm),
          fun h ↦ isRefinable_iff.2 ((Lp.ext_iff.1 h).trans hR)⟩
    _ ↔ ⇑(𝓕 f : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
        ⇑(𝓕 R : Lp F 2 (volume : Measure ℝ)) := ⟨fun h ↦ by rw [← h], ext_fourier⟩
    _ ↔ ∀ᵐ ξ : ℝ, 𝓕 f (2 * ξ) = 𝓕 R (2 * ξ) :=
      ⟨fun h ↦ h2.ae h, fun h ↦ (h2'.ae h).mono fun ξ hξ ↦ by simpa using hξ⟩
    _ ↔ _ := eventually_congr (hFR.mono fun ξ hξ ↦ by rw [hξ])

end MeasureTheory.Lp
