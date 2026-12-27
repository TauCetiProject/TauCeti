/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# The length of covectors as a homogeneous symbol

Let `M` be a manifold modelled on `ℝⁿ` with a smooth Riemannian metric, given by a
`RiemannianBundle` structure on its tangent bundle. The metric induces a norm `|ξ|` on every
cotangent space `T*ₓM`, the operator norm of `ξ` for the metric norm on `TₓM`. This file shows
that `(x, ξ) ↦ |ξ| ^ 2` is a smooth positively homogeneous function of degree `2` on the cotangent
bundle (`TauCeti.norm_sq_mem_homogeneousCotangentSymbols`), and hence that so is
`(x, ξ) ↦ |ξ| ^ r` of degree `r` for every real `r ≠ 0`
(`TauCeti.norm_rpow_mem_homogeneousCotangentSymbols`). Both are positive at nonzero covectors
(`TauCeti.norm_sq_pos_of_ne_zero`, `TauCeti.ofReal_norm_rpow_pos_of_ne_zero`).

These are the weights with which principal symbols are normalized on a Riemannian manifold: the
normalization `w U` of the polar decomposition `σ = U |σ|` of an elliptic symbol of order `m ≠ 0`
uses `w = |ξ| ^ m`
(`TauCeti.IsSectionClassicalElliptic.exists_principalSymbol_eq_smul_polarFactor_and_index_eq`),
and the conic cutoffs `χ(q₁ / (q₁ + q₂))` lifting symbols from a factor of a product
`M₁ × M₂` (`TauCeti.conicCutoffFstCotangentSymbol`) use `q₁ = |ξ| ^ 2` and `q₂ = |η| ^ 2` for
Riemannian metrics on the factors. Both take the weight as two hypotheses, membership in
`TauCeti.homogeneousCotangentSymbols` and positivity at nonzero covectors, which this file
supplies in the form those theorems use. Order `m = 0` is not covered, since a member of
`TauCeti.homogeneousCotangentSymbols` vanishes at the zero covector.

In the chart `e` at a point `x₀`, the covector read at `(y, η)` is `ξ = ⟪η, ·⟫ ∘ de_x` with
`x = e⁻¹ y`. On the chart-local frame `Fⱼ` at `x₀`, which the chart reads as the basis vectors
`bⱼ` of `ℝⁿ` (`TauCeti.Manifold.mfderiv_extChartAt_localFrame_trivializationAt`), it takes the
values `ξ(Fⱼ) = ⟪η, bⱼ⟫`. So `|ξ| ^ 2 = ∑ᵢⱼ gⁱʲ(x) ⟪η, bᵢ⟫ ⟪η, bⱼ⟫`
for the inverse Gram matrix `gⁱʲ` of the frame
(`Riemannian.Tensor.norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec`), whose entries are smooth on
the chart domain (`Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry`): in the chart, `|ξ| ^ 2`
is a quadratic form in `η` with coefficients smooth in `y`.

## Main results

* `TauCeti.norm_sq_mem_homogeneousCotangentSymbols`: `|ξ| ^ 2` is a smooth positively homogeneous
  function of degree `2` on the cotangent bundle.
* `TauCeti.norm_rpow_mem_homogeneousCotangentSymbols`: `|ξ| ^ r` is one of degree `r` for
  `r ≠ 0`.
* `TauCeti.norm_sq_pos_of_ne_zero`, `TauCeti.ofReal_norm_rpow_pos_of_ne_zero`: both are positive
  at nonzero covectors.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (principal
  symbols as functions on the cotangent bundle).
* M. P. do Carmo, *Riemannian Geometry*, Chapter 2 (the metric in coordinates).
-/

public section

open Bundle Manifold Riemannian.Tensor Set
open scoped ComplexOrder ContDiff Manifold Matrix

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- The squared length of the covector `⟪η, ·⟫ ∘ de_x` read in the chart `e` at `x₀`, with
`x = e⁻¹ y`, is `∑ᵢ ∑ⱼ gⁱʲ(x) ⟪η, bᵢ⟫ ⟪η, bⱼ⟫`, the quadratic form of the inverse Gram matrix of
the chart-local frame at `x` on the components of `η`. -/
private theorem norm_sq_innerSL_comp_mvfderiv_chartAt (x₀ : M) {y : CoordinateSpace n}
    (hy : y ∈ (chartAt (CoordinateSpace n) x₀).target) (η : CoordinateSpace n) :
    ‖(innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (chartAt (CoordinateSpace n) x₀)
        ((chartAt (CoordinateSpace n) x₀).symm y))‖ ^ 2 =
      ∑ i, inner ℝ η (Module.finBasis ℝ (CoordinateSpace n) i) *
        ∑ j, chartInvGramMatrix (I := 𝓘(ℝ, CoordinateSpace n)) x₀
          ((chartAt (CoordinateSpace n) x₀).symm y) i j *
            inner ℝ η (Module.finBasis ℝ (CoordinateSpace n) j) := by
  have hx := (chartAt (CoordinateSpace n) x₀).map_target hy
  -- For the model `𝓘(ℝ, ℝⁿ)` the extended chart at `x₀` is the chart itself.
  have he : (chartAt (CoordinateSpace n) x₀ : M → CoordinateSpace n) =
      extChartAt 𝓘(ℝ, CoordinateSpace n) x₀ := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  -- The chart reads the chart-local frame at `x₀` as the basis of the model space.
  have hF (j : Fin (Module.finrank ℝ (CoordinateSpace n))) :
      mvfderiv 𝓘(ℝ, CoordinateSpace n) (extChartAt 𝓘(ℝ, CoordinateSpace n) x₀)
        ((chartAt (CoordinateSpace n) x₀).symm y)
        (chartLocalFrame x₀ j ((chartAt (CoordinateSpace n) x₀).symm y)) =
        Module.finBasis ℝ (CoordinateSpace n) j := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      chartLocalFrame_def]
    exact TauCeti.Manifold.mfderiv_extChartAt_localFrame_trivializationAt _ x₀
      (by rwa [extChartAt_source]) j
  simp only [he, norm_sq_eq_dotProduct_chartInvGramMatrix_mulVec x₀ hx, dotProduct, Matrix.mulVec,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, hF]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The squared length of covectors is positive at nonzero covectors**, in the form of the
positivity hypotheses of `TauCeti.conicCutoffFstCotangentSymbol_mem_homogeneousCotangentSymbols`
and its `Snd` twin. -/
theorem norm_sq_pos_of_ne_zero :
    ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → 0 < ‖ξ‖ ^ 2 :=
  fun _ ξ hξ ↦ pow_pos ((norm_pos_iff (a := ξ)).2 hξ) 2

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Real powers of the length of covectors are positive at nonzero covectors**, in the form of
the positivity hypothesis of
`TauCeti.IsSectionClassicalElliptic.exists_principalSymbol_eq_smul_polarFactor_and_index_eq`. -/
theorem ofReal_norm_rpow_pos_of_ne_zero (r : ℝ) :
    ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < ((‖ξ‖ ^ r : ℝ) : ℂ) :=
  fun _ ξ hξ ↦ Complex.zero_lt_real.2 (Real.rpow_pos_of_pos ((norm_pos_iff (a := ξ)).2 hξ) r)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
  (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- **The squared length of covectors is a homogeneous symbol.** For a smooth Riemannian metric on
`M`, the function `(x, ξ) ↦ |ξ| ^ 2` on the cotangent bundle, with `|ξ|` the norm the metric
induces on `T*ₓM`, is a smooth positively homogeneous function of degree `2`. -/
theorem norm_sq_mem_homogeneousCotangentSymbols :
    (fun (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) ∈
      homogeneousCotangentSymbols n M 2 := by
  let : IsManifold 𝓘(ℝ, CoordinateSpace n) (∞ + 1) M := by simpa using
    (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M)
  refine mem_homogeneousCotangentSymbols_of_forall_exists (fun x ↦ by simp)
    (fun x ξ t ht ↦ ?_) fun x₀ ↦ ⟨chartAt (CoordinateSpace n) x₀,
      IsManifold.chart_mem_maximalAtlas x₀, mem_chart_source _ x₀, ?_⟩
  · have h : ‖t • ξ‖ = ‖t‖ * ‖ξ‖ := CotangentBundle.norm_smul_snd t ⟨x, ξ⟩
    rw [h, Real.norm_of_nonneg ht.le, mul_pow, Real.rpow_two, Complex.ofReal_mul]
  set e := chartAt (CoordinateSpace n) x₀
  set b := Module.finBasis ℝ (CoordinateSpace n)
  -- The entries of the inverse Gram matrix, read through the chart, are smooth on its target.
  have hG (i j : Fin (Module.finrank ℝ (CoordinateSpace n))) : ContDiffOn ℝ ∞
      (fun y ↦ chartInvGramMatrix (I := 𝓘(ℝ, CoordinateSpace n)) x₀ (e.symm y) i j) e.target := by
    have h := contMDiffOn_chartInvGramMatrix_entry (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) x₀ i j
    rw [TangentBundle.trivializationAt_baseSet] at h
    exact contMDiffOn_iff_contDiffOn.1 (h.comp (contMDiffOn_chart_symm (I := 𝓘(ℝ, _)))
      fun y hy ↦ e.map_target hy)
  -- So is the quadratic form of the inverse Gram matrix on the components of the frequency.
  have hQ : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      ∑ i, inner ℝ q.2 (b i) * ∑ j, chartInvGramMatrix (I := 𝓘(ℝ, CoordinateSpace n)) x₀
        (e.symm q.1) i j * inner ℝ q.2 (b j)) (e.target ×ˢ univ) :=
    ContDiffOn.sum fun i _ ↦ (contDiff_snd.inner ℝ contDiff_const).contDiffOn.mul
      (ContDiffOn.sum fun j _ ↦ ((hG i j).comp contDiffOn_fst fun q
        (hq : q ∈ e.target ×ˢ univ) ↦ hq.1).mul
        (contDiff_snd.inner ℝ contDiff_const).contDiffOn)
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn hQ).mono
    (prod_mono subset_rfl (subset_univ _))).congr fun q hq ↦ ?_
  rw [chartCotangentSymbol_apply, norm_sq_innerSL_comp_mvfderiv_chartAt x₀ hq.1,
    Function.comp_apply, Complex.ofRealCLM_apply]

/-- **Powers of the length of covectors are homogeneous symbols.** For a smooth Riemannian metric
on `M` and a real `r ≠ 0`, the function `(x, ξ) ↦ |ξ| ^ r` on the cotangent bundle is a smooth
positively homogeneous function of degree `r`. At the zero covector it vanishes, as `0 ^ r = 0`
for `r ≠ 0`. -/
theorem norm_rpow_mem_homogeneousCotangentSymbols {r : ℝ} (hr : r ≠ 0) :
    (fun (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) ↦ ((‖ξ‖ ^ r : ℝ) : ℂ)) ∈
      homogeneousCotangentSymbols n M r := by
  have h := cpow_mem_homogeneousCotangentSymbols norm_sq_mem_homogeneousCotangentSymbols
    (fun (x : M) ξ hξ ↦ Complex.ofReal_mem_slitPlane.2 (norm_sq_pos_of_ne_zero (n := n) x ξ hξ))
    (div_ne_zero hr two_ne_zero)
  rw [mul_div_cancel₀ r two_ne_zero] at h
  convert h using 3 with x ξ
  rw [← Complex.ofReal_cpow (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
  push_cast
  rw [mul_div_cancel₀ r two_ne_zero]

end TauCeti
