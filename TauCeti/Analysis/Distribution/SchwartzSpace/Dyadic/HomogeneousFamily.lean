/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited

/-!
# Schwartz pieces of a smooth homogeneous dyadic family

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic family (`TauCeti.IsHomogeneousDyadicFamily`) on a
finite-dimensional real space `E`: `ψⱼ` is supported where `‖ξ‖ ≈ 2^j` and `‖D^k ψⱼ‖ ≤ B_k 2^{-jk}`
uniformly in `j`. No piece need be a dilate of another.

* If `m` is smooth away from the origin, then `ψⱼ • m` is a Schwartz function
  (`TauCeti.IsHomogeneousDyadicFamily.piece`), since `ψⱼ` vanishes near the origin and has compact
  support. This localizes to `‖ξ‖ ≈ 2^j` a symbol which is singular at the origin, such as the
  symbol `exp(2πit‖ξ‖)` of the half-wave propagator.
* The kernels `𝓕⁻ ψⱼ` are bounded in `L¹` uniformly in `j`
  (`TauCeti.IsHomogeneousDyadicFamily.exists_integral_norm_fourierInv_le_of_innerProductSpace`).

Together these transfer a kernel bound from the dilates of one fixed cutoff to every homogeneous
dyadic family: if `θ` is equal to `1` on an annulus containing the supports of all the `ψⱼ (2^j ·)`,
then `ψⱼ • m = ψⱼ • (θ (2^{-j} ·) • m)`, and by Young's inequality
(`SchwartzMap.norm_fourierInv_bilin_fourier_apply_le`) the factor `ψⱼ` costs only the constant
`sup_j ‖𝓕⁻ ψⱼ‖₁`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.1.
-/

public section

open FourierTransform LineDeriv MeasureTheory Metric Module
open scoped ContDiff SchwartzMap

namespace TauCeti.IsHomogeneousDyadicFamily

section Piece

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {ψ : ℤ → E → 𝕜} {m : E → F}

/-- The product `ψⱼ • m` of a piece of a homogeneous dyadic family with a function of class `Cⁿ`
away from the origin is of class `Cⁿ` on the whole space, since `ψⱼ` vanishes near the origin. -/
theorem contDiff_smul (hψ : IsHomogeneousDyadicFamily ψ) {n : ℕ∞} (hm : ContDiffOn ℝ n m {0}ᶜ)
    (j : ℤ) : ContDiff ℝ n fun ξ ↦ ψ j ξ • m ξ :=
  (((hψ.contDiff j).of_le (mod_cast le_top)).contDiffOn.smul hm).contDiff_of_tsupport_subset
    isOpen_compl_singleton <| (tsupport_smul_subset_left _ _).trans <|
      Set.subset_compl_singleton_iff.2 (hψ.zero_notMem_tsupport j)

variable [FiniteDimensional ℝ E]

/-- The **piece** `ψⱼ • m`, at frequencies `‖ξ‖ ≈ 2^j`, of a function `m` smooth away from the
origin, as a Schwartz function. -/
noncomputable def piece (hψ : IsHomogeneousDyadicFamily ψ) (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (j : ℤ) :
    𝓢(E, F) :=
  ((hψ.hasCompactSupport j).smul_right (f' := m)).toSchwartzMap (hψ.contDiff_smul hm j)

/-- The values of the piece `ψⱼ • m`. -/
@[simp]
theorem piece_apply (hψ : IsHomogeneousDyadicFamily ψ) (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (j : ℤ)
    (ξ : E) : hψ.piece hm j ξ = ψ j ξ • m ξ :=
  (rfl)

end Piece

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The kernels of a homogeneous dyadic family are bounded in `L¹`:** `∫ ‖𝓕⁻ ψⱼ x‖ dx ≤ C` with
`C` independent of `j ∈ ℤ`, for a family with values in a complex inner product space. -/
theorem exists_integral_norm_fourierInv_le_of_innerProductSpace {ψ : ℤ → E → H}
    (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℤ, ∫ x, ‖𝓕⁻ (ψ j) x‖ ≤ C := by
  set N := finrank ℝ E + 1
  obtain ⟨a, b, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  obtain ⟨B₀, hB₀, hB₀ψ⟩ := hψ.exists_norm_le
  obtain ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le N
  obtain ⟨C, hC, hCσ⟩ := SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := H)
    (stdOrthonormalBasis ℝ E) (N := N) (by omega)
  -- The piece `ψⱼ` is band-limited at scale `t = 2^j r`, and `‖D^N ψⱼ‖ ≤ B r^N / t^N`.
  set r := max b 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C * max B₀ (B * r ^ N), by positivity, fun j ↦ ?_⟩
  set σ : 𝓢(E, H) := (hψ.hasCompactSupport j).toSchwartzMap (hψ.contDiff j)
  have hσ : ⇑σ = ψ j := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have h := hCσ σ (t := 2 ^ j * r) (A := max B₀ (B * r ^ N)) (by positivity) (fun ξ hξ ↦ ?_)
    (fun ξ ↦ ?_) fun i ξ ↦ ?_
  · simpa only [SchwartzMap.fourierInv_coe, hσ] using h
  · rw [hσ] at hξ
    exact mem_closedBall_zero_iff.2 ((hab j ξ hξ).1.trans (by gcongr; exact le_max_left _ _))
  · rw [hσ]
    exact (hB₀ψ j ξ).trans (le_max_left _ _)
  · rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, hσ]
    refine ((iteratedFDeriv ℝ N (ψ j) ξ).le_opNorm _).trans ?_
    simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one]
    refine (hB j ξ).trans ?_
    rw [mul_pow, ← mul_div_mul_right B _ (pow_pos hr N).ne']
    gcongr
    exact le_max_right _ _

end TauCeti.IsHomogeneousDyadicFamily
