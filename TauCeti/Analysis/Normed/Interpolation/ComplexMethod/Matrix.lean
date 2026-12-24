/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Scalar matrices on finite `ℓ^q` sums of the complex interpolation space

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `0 < θ < 1`, `1 ≤ q₀, q₁ ≤ ∞`
and `1 / q = (1 - θ) / q₀ + θ / q₁`, and write `[X₀, X₁]_θ` for Calderón's complex interpolation
space `TauCeti.CompatibleCouple.ComplexMethodSpace θ`. Let `ι` and `κ` be finite index types and
`k : κ → ι → ℂ` a scalar matrix, acting on finite families by `x ↦ (∑ i, k j i • x i)ⱼ`. If this
matrix maps `ℓ^{q₀}(ι; X₀)` to `ℓ^{q₀}(κ; X₀)` with constant `M₀` and `ℓ^{q₁}(ι; X₁)` to
`ℓ^{q₁}(κ; X₁)` with constant `M₁`, then it maps `ℓ^q(ι; [X₀, X₁]_θ)` to `ℓ^q(κ; [X₀, X₁]_θ)` with
constant `M₀ ^ (1 - θ) M₁ ^ θ`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_toLp_sum_smul_le`). The same holds for the
`Lᵖ` seminorms of a common constant multiple of the counting measures, in particular for uniform
probability on a finite set (`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le`).

The matrix is a map of the couples `(ℓ^{q₀}(ι; X₀), ℓ^{q₁}(ι; X₁))` and
`(ℓ^{q₀}(κ; X₀), ℓ^{q₁}(κ; X₁))`, so exact interpolation
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_map_le`) bounds the induced map of complex
interpolation spaces. The isometric identification
`[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpEquiv`) turns that map into the matrix acting
on `ℓ^q([X₀, X₁]_θ)`. In the `Lᵖ` form both counting measures are rescaled by one common factor,
which cancels between the two sides of each endpoint bound; atom-dependent weights, which the
second mean version `TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le` allows, are not
treated here.

Operators built from conditional expectations on a finite uniform probability space act by one
scalar matrix on functions with values in every Banach space, so their endpoint bounds pass to
the complex interpolation space.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 (Theorem 4.1.2) and §5.1 (Theorem 5.1.2).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {θ : ℝ}

/-- The scalar matrix `k` acting on finite families, `x ↦ (∑ i, k j i • x i)ⱼ`, as a continuous
linear map between finite `ℓ^r` sums. -/
private def matrixCLM (r : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : κ → ι → ℂ) : PiLp r (fun _ : ι => E) →L[ℂ] PiLp r (fun _ : κ => E) :=
  (PiLp.continuousLinearEquiv r ℂ fun _ : κ => E).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j => ∑ i, k j i • ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv r ℂ fun _ : ι => E).toContinuousLinearMap)

omit [Fintype κ] in
private theorem matrixCLM_apply (r : ℝ≥0∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : κ → ι → ℂ) (x : PiLp r fun _ : ι => E) :
    matrixCLM r E k x = WithLp.toLp r fun j => ∑ i, k j i • x i := by
  simp [matrixCLM]

omit [T1Space V] in
/-- The matrix acting on `ℓ^{q₀}(X₀)` and on `ℓ^{q₁}(X₁)` agrees on the intersection. -/
private theorem matrixCLM_compatible (k : κ → ι → ℂ) (x : (C.piLp ι q₀ q₁).inter) :
    (C.piLp κ q₀ q₁).fstToSum (matrixCLM q₀ X₀ k ((C.piLp ι q₀ q₁).interFst x)) =
      (C.piLp κ q₀ q₁).sndToSum (matrixCLM q₁ X₁ k ((C.piLp ι q₀ q₁).interSnd x)) := by
  rw [fstToSum_eq_sndToSum_iff]
  funext j
  have hx (i : ι) := congrFun ((C.piLp ι q₀ q₁).embed₀_interFst x) i
  simp only [piLp_embed₀_apply, piLp_embed₁_apply, interFst_apply, interSnd_apply] at hx
  simp [matrixCLM_apply, hx]

omit [T1Space V] in
/-- The map of sum spaces induced by the matrix is the matrix acting on `ι → V`. -/
private theorem sumSpaceEmbed_sumLift_matrixCLM (k : κ → ι → ℂ)
    (h : ∀ x : (C.piLp ι q₀ q₁).inter,
      ((C.piLp κ q₀ q₁).fstToSum.comp (matrixCLM q₀ X₀ k)) ((C.piLp ι q₀ q₁).interFst x) =
        ((C.piLp κ q₀ q₁).sndToSum.comp (matrixCLM q₁ X₁ k)) ((C.piLp ι q₀ q₁).interSnd x))
    (w : (C.piLp ι q₀ q₁).SumSpace) (j : κ) :
    (C.piLp κ q₀ q₁).sumSpaceEmbed ((C.piLp ι q₀ q₁).sumLift
        ((C.piLp κ q₀ q₁).fstToSum.comp (matrixCLM q₀ X₀ k))
        ((C.piLp κ q₀ q₁).sndToSum.comp (matrixCLM q₁ X₁ k)) h w) j =
      ∑ i, k j i • (C.piLp ι q₀ q₁).sumSpaceEmbed w i := by
  obtain ⟨x₀, x₁, rfl⟩ := (C.piLp ι q₀ q₁).exists_fstToSum_add_sndToSum_eq w
  rw [map_add, sumLift_fstToSum, sumLift_sndToSum]
  simp [matrixCLM_apply, Finset.sum_add_distrib]

namespace ComplexMethodSpace

/-- **Scalar matrices on finite `ℓ^q` sums of `[X₀, X₁]_θ`.** Let `0 < θ < 1` and
`1 / q = (1 - θ) / q₀ + θ / q₁`. If the scalar matrix `k`, acting by `x ↦ (∑ i, k j i • x i)ⱼ`,
maps `ℓ^{q₀}(ι; X₀)` to `ℓ^{q₀}(κ; X₀)` with constant `M₀` and `ℓ^{q₁}(ι; X₁)` to
`ℓ^{q₁}(κ; X₁)` with constant `M₁`, then it maps `ℓ^q(ι; [X₀, X₁]_θ)` to `ℓ^q(κ; [X₀, X₁]_θ)` with
constant `M₀ ^ (1 - θ) M₁ ^ θ`. -/
theorem norm_toLp_sum_smul_le (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (k : κ → ι → ℂ)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀,
      ‖WithLp.toLp q₀ fun j => ∑ i, k j i • x i‖ ≤ M₀ * ‖WithLp.toLp q₀ x‖)
    (h₁ : ∀ x : ι → X₁,
      ‖WithLp.toLp q₁ fun j => ∑ i, k j i • x i‖ ≤ M₁ * ‖WithLp.toLp q₁ x‖)
    (y : ι → C.ComplexMethodSpace θ) :
    ‖WithLp.toLp q fun j => ∑ i, k j i • y i‖ ≤
      (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * ‖WithLp.toLp q y‖ := by
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  let T := map θ (matrixCLM q₀ X₀ k) (matrixCLM q₁ X₁ k) (matrixCLM_compatible (C := C) k)
  -- Under `[ℓ^{q₀}(X₀), ℓ^{q₁}(X₁)]_θ = ℓ^q([X₀, X₁]_θ)`, the induced map is the matrix.
  have hT : piLpEquiv (C := C) hθ hq (WithLp.toLp q fun j => ∑ i, k j i • y i) =
      T (piLpEquiv hθ hq (WithLp.toLp q y)) := by
    ext
    refine sumSpace_ext _ (funext fun j => ?_)
    rw [toSum_map, sumSpaceEmbed_sumLift_matrixCLM k (matrixCLM_compatible k)]
    simp
  calc ‖WithLp.toLp q fun j => ∑ i, k j i • y i‖
      = ‖T (piLpEquiv hθ hq (WithLp.toLp q y))‖ := by
        rw [← hT, LinearIsometryEquiv.norm_map]
    _ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * ‖piLpEquiv (C := C) hθ hq (WithLp.toLp q y)‖ :=
        norm_map_le _ _ _ (Ioo_subset_Icc_self hθ) M₀.coe_nonneg M₁.coe_nonneg
          (fun x => by simpa [matrixCLM_apply] using h₀ x.ofLp)
          (fun x => by simpa [matrixCLM_apply] using h₁ x.ofLp) _
    _ = (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * ‖WithLp.toLp q y‖ := by
        rw [LinearIsometryEquiv.norm_map]

/-- **Scalar matrices on finite `Lᵖ` spaces of `[X₀, X₁]_θ`.** Let `0 < θ < 1` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, and equip the finite index types `ι` and `κ` with the same
multiple `c • count`, `c ≠ ∞`, of their counting measures; for `c = (card ι)⁻¹` on a square
matrix this is uniform probability. If the scalar matrix `k` maps `L^{q₀}(ι; X₀)` to
`L^{q₀}(κ; X₀)` with constant `C₀` and `L^{q₁}(ι; X₁)` to `L^{q₁}(κ; X₁)` with constant `C₁`, then
it maps `L^q(ι; [X₀, X₁]_θ)` to `L^q(κ; [X₀, X₁]_θ)` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem eLpNorm_sum_smul_le {κ : Type*} [Finite κ] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hθ : θ ∈ Ioo 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (k : κ → ι → ℂ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j => ∑ i, k j i • x i) q₀ (c • Measure.count) ≤
      C₀ * eLpNorm x q₀ (c • Measure.count))
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j => ∑ i, k j i • x i) q₁ (c • Measure.count) ≤
      C₁ * eLpNorm x q₁ (c • Measure.count))
    (y : ι → C.ComplexMethodSpace θ) :
    eLpNorm (fun j => ∑ i, k j i • y i) q (c • Measure.count) ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm y q (c • Measure.count) := by
  let := Fintype.ofFinite κ
  rcases eq_or_ne c 0 with rfl | hc₀
  · rw [zero_smul, eLpNorm_measure_zero]
    exact zero_le
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  have h := norm_toLp_sum_smul_le hθ hq k
    (fun x => (eLpNorm_smul_count_le_mul_iff (ι := ι) (κ := κ) (E := X₀) (p := q₀) (M := C₀)
      (f := fun j => ∑ i, k j i • x i) (x := x) hc₀ hc).1 (h₀ x))
    (fun x => (eLpNorm_smul_count_le_mul_iff (ι := ι) (κ := κ) (E := X₁) (p := q₁) (M := C₁)
      (f := fun j => ∑ i, k j i • x i) (x := x) hc₀ hc).1 (h₁ x)) y
  have hθ₀ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2.le
  have h' := (eLpNorm_smul_count_le_mul_iff (ι := ι) (κ := κ) (E := C.ComplexMethodSpace θ)
    (p := q) (M := C₀ ^ (1 - θ) * C₁ ^ θ) (f := fun j => ∑ i, k j i • y i) (x := y) hc₀ hc).2
    (by simpa using h)
  rwa [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hθ₀,
    ENNReal.coe_rpow_of_nonneg _ hθ.1.le] at h'

end ComplexMethodSpace

end TauCeti.CompatibleCouple
