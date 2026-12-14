/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import TauCeti.Analysis.Calculus.Lojasiewicz.Comparison
import TauCeti.Analysis.Calculus.Lojasiewicz.WeightMomentNormSq
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormSq

/-!
# Łojasiewicz's inequality in a chart reading a map as the weight model

Let `F` be a subspace of a finite-dimensional real normed space `𝔱`, let `βₖ ∈ F*`, `k ∈ ι`, be
weights, and let `g : ℂ^ι → 𝔱*`, with `ℂ^ι = ℝ^ι × ℝ^ι`, be `C¹` near `0` and read on `F` as the
weight model moment map near `0`: `g = g(0) + μ_β` on `F`. Suppose that the derivative of `g` at
`0` is onto the covectors vanishing on `F`, and vanishes on the vectors whose coordinates of
weight zero vanish. This is how a moment map of a torus reads in the weight chart of the stabilizer
of a point (`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`), and it is the
hypothesis under which `TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap` builds convexity
charts. This file proves that then, for every continuous linear map `T` from `𝔱*` to a real inner
product space, the norm square `‖T ∘ g‖²` satisfies Łojasiewicz's gradient inequality with exponent
`3 / 4` at `0` (`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv_of_comp_eq_weightMomentMap`).

Near `0`, `‖T ∘ g‖² = p ∘ Φ` for the polynomial `p(a, z) = ‖T g(0) + a + ∑ |zₖ|² wₖ‖²` on
`W × ℂ^s`, where `W` is a finite-dimensional subspace and `s` is the set of coordinates of nonzero
weight, and a `C¹` map `Φ` whose derivative at `0` has a continuous right inverse
(`TauCeti.exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap`). So the inequality for `p`
(`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv`) passes to `p ∘ Φ`
(`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv_of_eventuallyEq_comp`).

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (Łojasiewicz's inequality for the norm square of a moment map,
  through the local normal form).
-/

public section

open Filter Function Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]
  [FiniteDimensional ℝ 𝔱] {F : Submodule ℝ 𝔱} {β : ι → StrongDual ℝ F}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Łojasiewicz's inequality in a chart reading a map as the weight model.** Let `F` be a
subspace of a finite-dimensional real normed space `𝔱`, let `βₖ ∈ F*` be weights, and let
`g : ℂ^ι → 𝔱*` be `C¹` at `0`, with `g = g(0) + μ_β` on `F` near `0`. Suppose that the derivative
of `g` at `0` is onto the covectors vanishing on `F` and vanishes on the vectors whose coordinates
of weight zero vanish. Then for every continuous linear map `T` from `𝔱*` to a real inner product
space, `‖T ∘ g‖²` satisfies Łojasiewicz's gradient inequality with exponent `3 / 4` at `0`:

`c |‖T (g v)‖² - ‖T (g 0)‖²| ^ (3 / 4) ≤ ‖D(‖T ∘ g‖²)(v)‖` for `v` near `0`, for some `c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_fderiv_of_comp_eq_weightMomentMap
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → StrongDual ℝ 𝔱} (hg : ContDiffAt ℝ 1 g 0)
    (hgF : ∀ᶠ v in 𝓝 0, (g v - g 0).comp F.subtypeL = weightMomentMap β v)
    (hrange : ∀ a : StrongDual ℝ 𝔱, a.comp F.subtypeL = 0 → ∃ v, fderiv ℝ g 0 v = a)
    (hvan : ∀ v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) → fderiv ℝ g 0 v = 0)
    (T : StrongDual ℝ 𝔱 →L[ℝ] V) :
    ∃ c > 0, ∀ᶠ v in 𝓝 0, c * |‖T (g v)‖ ^ 2 - ‖T (g 0)‖ ^ 2| ^ (3 / 4 : ℝ) ≤
      ‖fderiv ℝ (fun v ↦ ‖T (g v)‖ ^ 2) v‖ := by
  -- Replace `V` by the finite-dimensional range `V₁` of `T`, which does not change norms.
  set V₁ := LinearMap.range (T : StrongDual ℝ 𝔱 →ₗ[ℝ] V)
  set T₁ := T.codRestrict V₁ (LinearMap.mem_range_self (T : StrongDual ℝ 𝔱 →ₗ[ℝ] V))
  have hT₁ (a : StrongDual ℝ 𝔱) : ‖T₁ a‖ = ‖T a‖ := by
    rw [← Submodule.norm_coe, ContinuousLinearMap.coe_codRestrict_apply]
  simp only [← hT₁]
  -- Near `0`, `‖T₁ ∘ g‖²` is the polynomial model composed with a submersion `Φ`, so Łojasiewicz's
  -- inequality for the polynomial (`TauCeti.exists_mul_abs_sub_rpow_le_norm_fderiv`) carries over.
  obtain ⟨W, _, s, w, Φ, R, -, hΦ, hR, hpΦ⟩ :=
    exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap one_ne_zero hg hgF hrange hvan T₁
  exact exists_mul_abs_sub_rpow_le_norm_fderiv_of_eventuallyEq_comp hpΦ hΦ hR
    (exists_mul_abs_sub_rpow_le_norm_fderiv (T₁ (g 0)) w (Φ 0))

end TauCeti
