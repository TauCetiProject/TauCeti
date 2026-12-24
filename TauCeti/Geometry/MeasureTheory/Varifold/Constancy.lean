/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Embedding
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Distribution.Constancy.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.EmbeddedSubmanifold
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Immersion
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Measure.Glue

/-!
# The constancy theorem for stationary varifolds in a Euclidean space

Let `W` be an open subset of a Euclidean space `E`, let `V` be a stationary `k`-varifold on `W` and
let `S ⊆ W` be a connected set that is, near each of its points, a `C²` embedded `k`-submanifold.
If `spt ‖V‖ ∩ W ⊆ S`, then either `V = 0`, or `S` is closed in `W`, `μHE[k]⌞S` is finite on the
compact subsets of `W`, and `V = c v(S, 1)` for a constant `c > 0`
(`Euclidean.IsStationary.eq_zero_or_eq_rectifiableVarifold`). In particular `S` can be the image of
a `C²` embedding of a connected `k`-manifold
(`Euclidean.IsStationary.eq_zero_or_eq_rectifiableVarifold_range`).

The formula `V = v(S, c)` with a constant `c ∈ [0, ∞)` needs only that `‖V‖` is carried by `S`, that
is, `‖V‖(E \ S) = 0` (`Euclidean.IsStationary.exists_eq_rectifiableVarifold`). Under this weaker
hypothesis `S` need not be closed in `W`: for `k ≥ 2` a `k`-plane with a point removed carries the
varifold of the plane.

The proof has two steps.

* **The planes are tangent.** If `f` is a `C²` function that vanishes `‖V‖`-almost everywhere on an
  open set `O`, the test fields `χ f ∇f` have tangential divergence `χ |P ∇f|²` where `f = 0`, so
  the planes of `V` over `O` lie in the kernel of `Df`
  (`Euclidean.IsStationary.ae_fderiv_comp_eq_zero`). With the defining functions of `S` this shows
  that `V`-almost every plane is the tangent space of `S`
  (`Euclidean.IsStationary.ae_coe_range_eq_tangentConeAt`).
* **The multiplicity is constant.** In a local parametrization `ψ` of `S` with density
  `w = normDet (dψ)`, the field with coordinates `(φ / w) v` has tangential divergence `w⁻¹ ∂_v φ`.
  So the image in the coordinates of `w⁻¹ ‖V‖` integrates every `∂_v φ` to zero, and by
  `MeasureTheory.Measure.exists_restrict_eq_smul_of_integral_fderiv_eq_zero` it is a multiple
  of Lebesgue measure. By the area formula `‖V‖` is then a multiple of `μHE[k]⌞S` near each point of
  `S`, and the multiple does not depend on the point as `S` is connected. The absolute
  continuity of `‖V‖` with respect to `μHE[k]⌞S` is a consequence, and no density of `‖V‖` is used.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §41.
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}
  {O S : Set E}

/-! ### The planes of a stationary varifold -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- At a zero of `f` the field `χ f ∇f` has tangential divergence `χ |P ∇f|²`. -/
private theorem tangentialDivergence_smul_smul_gradient (P : grassmannian ℝ E k) {f χ : E → ℝ}
    {x : E} (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ (∇ f) x)
    (hχ : DifferentiableAt ℝ χ x) (h0 : f x = 0) :
    tangentialDivergence (fun y ↦ χ y • f y • ∇ f y) x P =
      χ x * ‖(P : E →L[ℝ] E) (∇ f x)‖ ^ 2 := by
  have hP := grassmannian.isStarProjection P.property
  have hsymm (u v : E) : ⟪(P : E →L[ℝ] E) u, v⟫_ℝ = ⟪u, (P : E →L[ℝ] E) v⟫_ℝ :=
    hP.isSelfAdjoint.isSymmetric u v
  have hidem (v : E) : (P : E →L[ℝ] E) ((P : E →L[ℝ] E) v) = (P : E →L[ℝ] E) v :=
    congr($(hP.isIdempotentElem.eq) v)
  simp_rw [smul_comm (χ _)]
  rw [tangentialDivergence_smul hf (hχ.fun_smul hf'), h0, zero_mul, zero_add, map_smul, map_smul,
    smul_eq_mul, ← inner_gradient_left, ← real_inner_self_eq_norm_sq, hsymm, hidem]

/-- The scalar case of `Euclidean.IsStationary.ae_fderiv_comp_eq_zero`. -/
private theorem IsStationary.ae_fderiv_comp_eq_zero_real [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hO : IsOpen O) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f O)
    (h0 : ∀ᵐ x ∂weight V, x ∈ O → f x = 0) :
    ∀ᵐ q ∂V, (q.1 : E) ∈ O → fderiv ℝ f q.1 ∘L (q.2 : E →L[ℝ] E) = 0 := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun q₀ hq₀ ↦ ?_
  have hq₀O : (q₀.1 : E) ∈ O := (Classical.not_imp.1 hq₀).1
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχO⟩ :=
    (isCompact_singleton (x := (q₀.1 : E))).exists_contDiff_cutoff_eventuallyEq_one
      (hO.inter W.isOpen) (singleton_subset_iff.2 ⟨hq₀O, q₀.1.property⟩)
  have hχ0 (x : E) : 0 ≤ χ x := (hχr (mem_range_self x)).1
  have hG : ContDiffOn ℝ 1 (∇ f) O :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hO (by norm_num))
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hχO' : tsupport χ ⊆ O := hχO.trans inter_subset_left
  have hfG : ContDiffOn ℝ 1 (fun x ↦ f x • ∇ f x) O := (hf.of_le (by norm_num)).smul hG
  -- The test field `X = χ f ∇f`.
  let X : 𝓓^{1}(W, E) := ⟨fun x ↦ χ x • f x • ∇ f x,
    hfG.contDiff_smul_of_tsupport_subset hO hχ'.contDiffOn hχO', hχc.smul_right,
    (tsupport_smul_subset_left _ _).trans (hχO.trans inter_subset_right)⟩
  have hdiv : ∀ᵐ q ∂V, tangentialDivergence X q.1 q.2 =
      χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2 := by
    filter_upwards [ae_of_ae_weight h0] with q hq
    by_cases hqO : (q.1 : E) ∈ O
    · exact tangentialDivergence_smul_smul_gradient q.2
        ((hf.contDiffAt (hO.mem_nhds hqO)).differentiableAt two_ne_zero)
        ((hG.contDiffAt (hO.mem_nhds hqO)).differentiableAt one_ne_zero)
        (hχ'.differentiable one_ne_zero _) (hq hqO)
    · have hqX : (q.1 : E) ∉ tsupport X := fun h ↦
        hqO (hχO' (tsupport_smul_subset_left χ (fun x ↦ f x • ∇ f x) h))
      rw [tangentialDivergence_eq_zero_of_notMem_tsupport hqX,
        image_eq_zero_of_notMem_tsupport fun h ↦ hqO (hχO' h), zero_mul]
  have hint : ∫ q, χ q.1 * ‖(q.2 : E →L[ℝ] E) (∇ f q.1)‖ ^ 2 ∂V = 0 := by
    rw [← integral_congr_ae hdiv, ← firstVariation_apply, isStationary_iff.1 hV]
  have hzero := (integral_eq_zero_iff_of_nonneg (fun q ↦ mul_nonneg (hχ0 _) (sq_nonneg _))
    ((integrable_tangentialDivergence X).congr hdiv)).1 hint
  -- Near `q₀` the cut-off is `1`, so `P ∇f = 0` there.
  have hnhds : ∀ᶠ q : W × grassmannian ℝ E k in 𝓝 q₀, χ q.1 = 1 := by
    have hc : ContinuousAt (fun q : W × grassmannian ℝ E k ↦ (q.1 : E)) q₀ := by fun_prop
    exact hc.eventually (hχ1 _ rfl)
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hnhds),
    measure_mono_null ?_ (ae_iff.1 hzero)⟩
  rintro q ⟨hq, hqχ⟩ hq0
  refine hq fun _ ↦ ?_
  have hP : (q.2 : E →L[ℝ] E) (∇ f q.1) = 0 := by
    simpa [show χ q.1 = 1 from hqχ] using hq0
  ext v
  have hsymm : ⟪(q.2 : E →L[ℝ] E) (∇ f q.1), v⟫_ℝ = ⟪∇ f q.1, (q.2 : E →L[ℝ] E) v⟫_ℝ :=
    (grassmannian.isStarProjection q.2.property).isSelfAdjoint.isSymmetric _ _
  rw [ContinuousLinearMap.comp_apply, ← inner_gradient_left, ← hsymm, hP, inner_zero_left,
    zero_apply]

/-- **The planes of a stationary varifold are tangent to the level sets that carry it.** Let `V` be
stationary in `W` and let `f` be a `C²` map on an open set `O` that vanishes at `‖V‖`-almost every
point of `O`. Then for `V`-almost every `(x, P)` with `x ∈ O` the plane `P` lies in the kernel of
`Df(x)` (Simon, *Lectures on Geometric Measure Theory*, §41). -/
theorem IsStationary.ae_fderiv_comp_eq_zero [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hO : IsOpen O) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : ContDiffOn ℝ 2 f O) (h0 : ∀ᵐ x ∂weight V, x ∈ O → f x = 0) :
    ∀ᵐ q ∂V, (q.1 : E) ∈ O → fderiv ℝ f q.1 ∘L (q.2 : E →L[ℝ] E) = 0 := by
  let b := Module.finBasis ℝ F
  let c (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have h := ae_all_iff.2 fun i ↦ hV.ae_fderiv_comp_eq_zero_real hO (f := fun x ↦ c i (f x))
    ((c i).contDiff.comp_contDiffOn hf) (h0.mono fun x hx hxO ↦ by rw [hx hxO, map_zero])
  filter_upwards [h] with q hq hqO
  have hdf := ((hf.contDiffAt (hO.mem_nhds hqO)).differentiableAt two_ne_zero).hasFDerivAt
  ext v
  refine b.ext_elem fun i ↦ ?_
  have hc : fderiv ℝ (fun x ↦ c i (f x)) q.1 = c i ∘L fderiv ℝ f q.1 :=
    ((c i).hasFDerivAt.comp (q.1 : E) hdf).fderiv
  have := congr($(hq i hqO) v)
  rw [hc] at this
  simpa [c] using this

section Parametrization

variable {ψ : EuclideanSpace ℝ (Fin k) → E} {ρ : E → EuclideanSpace ℝ (Fin k)}
  {T : Set (EuclideanSpace ℝ (Fin k))}

/-- If the weight of a stationary varifold is carried on `O` by a `C²` submanifold parametrized by
`ψ` with retraction `ρ`, then over `O` almost every plane is the range of the derivative of `ψ`. -/
theorem IsStationary.ae_range_eq_range_fderiv [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) :
    ∀ᵐ q ∂V, (q.1 : E) ∈ O → (q.2 : E →L[ℝ] E).range = (fderiv ℝ ψ (ρ q.1)).range := by
  have hf : ContDiffOn ℝ 2 (fun y ↦ y - ψ (ρ y)) O :=
    contDiffOn_id.sub (h.contDiffOn.comp h.contDiffOn_retraction h.mapsTo_retraction)
  filter_upwards [ae_of_ae_weight hS, hV.ae_fderiv_comp_eq_zero h.isOpen_target hf
    (hS.mono fun x hx hxO ↦ sub_eq_zero.2 (h.apply_retraction ⟨hx hxO, hxO⟩).symm)]
    with q hqS hq hqO
  have hq' := hq hqO
  have hker := h.ker_one_sub_fderiv_comp_fderiv two_ne_zero (h.mapsTo_retraction hqO)
  rw [h.apply_retraction ⟨hqS hqO, hqO⟩] at hker
  rw [(h.hasFDerivAt_sub_comp_retraction two_ne_zero hqO).fderiv] at hq'
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact hker.le congr($hq' v)
  · rw [grassmannian.finrank_range q.2.property, LinearMap.finrank_range_of_inj
      (h.injective_fderiv two_ne_zero (h.mapsTo_retraction hqO)), finrank_euclideanSpace_fin]

/-! ### Local constancy of the multiplicity -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The test field of the constancy theorem: for a smooth `φ` with compact support in the parameter
domain, there is a `C¹` field with compact support in `O ∩ W` which over `S ∩ O` is the tangent
field with coordinates `(φ / w) v`, `w = normDet (dψ)`. -/
private theorem exists_testFunction_eq (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hOW : O ⊆ W)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφT : tsupport φ ⊆ T) (v : EuclideanSpace ℝ (Fin k)) :
    ∃ X : 𝓓^{1}(W, E), tsupport X ⊆ O ∧ ∀ t ∈ T,
      X (ψ t) = fderiv ℝ ψ t ((φ t / (fderiv ℝ ψ t).toLinearMap.normDet) • v) := by
  -- Extend by the retraction and cut off with `χ = 1` on the compact set `ψ (spt φ)`.
  obtain ⟨χ, hχ, -, hχ1, hχc, hχO⟩ :=
    (hφc.isCompact.image_of_continuousOn (h.contDiffOn.continuousOn.mono hφT)
      ).exists_contDiff_cutoff_eventuallyEq_one h.isOpen_target
      (image_subset_iff.2 fun t ht ↦ (h.apply_mem (hφT ht)).2)
  have hψ' : ContDiffOn ℝ 1 (fderiv ℝ ψ) T :=
    h.contDiffOn.fderiv_of_isOpen h.isOpen_source (by norm_num)
  have hw : ContDiffOn ℝ 1 (fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet) T := fun t ht ↦
    ((ContinuousLinearMap.contDiffAt_normDet (h.injective_fderiv two_ne_zero ht)
      ).comp_contDiffWithinAt t (hψ' t ht))
  have hY : ContDiffOn ℝ 1
      (fun t ↦ fderiv ℝ ψ t ((φ t / (fderiv ℝ ψ t).toLinearMap.normDet) • v)) T :=
    hψ'.clm_apply (((hφ.of_le (by simp)).contDiffOn.div hw fun t ht ↦
      (h.normDet_pos two_ne_zero ht).ne').smul contDiffOn_const)
  refine ⟨⟨fun y ↦ χ y • fderiv ℝ ψ (ρ y)
      ((φ (ρ y) / (fderiv ℝ ψ (ρ y)).toLinearMap.normDet) • v),
    (hY.comp (h.contDiffOn_retraction.of_le (by norm_num)) h.mapsTo_retraction
      ).contDiff_smul_of_tsupport_subset h.isOpen_target (hχ.of_le (by simp)).contDiffOn hχO,
    hχc.smul_right, (tsupport_smul_subset_left _ _).trans (hχO.trans hOW)⟩,
    (tsupport_smul_subset_left _ _).trans hχO, fun t ht ↦ ?_⟩
  simp only [TestFunction.coe_mk, h.leftInvOn ht]
  by_cases htφ : t ∈ tsupport φ
  · rw [(hχ1 _ (mem_image_of_mem ψ htφ)).self_of_nhds, one_smul]
  · simp [image_eq_zero_of_notMem_tsupport htφ]

/-- In the coordinates of a local parametrization, `w⁻¹ ‖V‖` integrates every directional derivative
of a test function to zero. -/
private theorem IsStationary.integral_inv_normDet_mul_fderiv_eq_zero [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hOW : O ⊆ W)
    (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) {φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφT : tsupport φ ⊆ T)
    (v : EuclideanSpace ℝ (Fin k)) :
    ∫ y in O, (fderiv ℝ ψ (ρ y)).toLinearMap.normDet⁻¹ * fderiv ℝ φ (ρ y) v ∂weight V = 0 := by
  obtain ⟨X, hXO, hX⟩ := exists_testFunction_eq h hOW hφ hφc hφT v
  have hOm := h.isOpen_target.measurableSet
  set g : E → ℝ := fun y ↦ (fderiv ℝ ψ (ρ y)).toLinearMap.normDet⁻¹ * fderiv ℝ φ (ρ y) v
  have hg : ContinuousOn g O :=
    (((h.continuousOn_normDet two_ne_zero).inv₀ fun t ht ↦ (h.normDet_pos two_ne_zero ht).ne').mul
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn).comp
      h.contDiffOn_retraction.continuousOn h.mapsTo_retraction
  have hdiv : ∀ᵐ q ∂V, O.indicator g q.1 = tangentialDivergence X q.1 q.2 := by
    filter_upwards [ae_of_ae_weight hS, hV.ae_range_eq_range_fderiv h hS] with q hqS hq
    by_cases hqO : (q.1 : E) ∈ O
    · have ht := h.mapsTo_retraction hqO
      have hi := h.injective_fderiv two_ne_zero ht
      have hP : (q.2 : E →L[ℝ] E) = (fderiv ℝ ψ (ρ q.1)).range.starProjection := by
        obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range q.2.property
        rw [hP]
        simp only [hq hqO]
      have hd := normDet_mul_tangentialDivergence_eq_fderiv (h.contDiffAt ht) hi
        (X.contDiff.differentiable one_ne_zero _) (hφ.differentiable (by simp) _)
        (mem_of_superset (h.isOpen_source.mem_nhds ht) hX)
      rw [h.apply_retraction ⟨hqS hqO, hqO⟩, ← hP] at hd
      simp only [indicator_of_mem hqO, g]
      rw [← hd, inv_mul_cancel_left₀ (h.normDet_pos two_ne_zero ht).ne']
    · rw [indicator_of_notMem hqO,
        tangentialDivergence_eq_zero_of_notMem_tsupport fun hx ↦ hqO (hXO hx)]
  rw [← integral_indicator hOm, integral_weight ((aestronglyMeasurable_indicator_iff hOm).2
    (hg.aestronglyMeasurable hOm)), integral_congr_ae hdiv, ← firstVariation_apply,
    isStationary_iff.1 hV]

/-- A weight carried by `S` over `O` is carried on `O` by `S ∩ O`. -/
private theorem ae_restrict_mem_inter (hO : IsOpen O) (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) :
    ∀ᵐ x ∂(weight V).restrict O, x ∈ S ∩ O :=
  (ae_restrict_iff' hO.measurableSet).2 (hS.mono fun _ hx hxO ↦ ⟨hx hxO, hxO⟩)

/-- The retraction of a local parametrization is measurable for the weight on `O`. -/
private theorem aemeasurable_retraction (h : IsLocalParametrization ℝ 2 ψ ρ T O S) :
    AEMeasurable ρ ((weight V).restrict O) :=
  h.contDiffOn_retraction.continuousOn.aemeasurable h.isOpen_target.measurableSet

/-- The image of the weight in the coordinates is carried by the parameter domain. -/
private theorem ae_map_retraction_mem (h : IsLocalParametrization ℝ 2 ψ ρ T O S) :
    ∀ᵐ t ∂((weight V).restrict O).map ρ, t ∈ T :=
  (ae_map_iff (aemeasurable_retraction h) h.isOpen_source.measurableSet).2
    ((ae_restrict_mem h.isOpen_target.measurableSet).mono fun _ hx ↦ h.mapsTo_retraction hx)

/-- The image of `w⁻¹ ‖V‖` in the coordinates of a local parametrization, `w = normDet (dψ)`, is
finite on the compact subsets of the parameter domain. -/
private theorem withDensity_inv_normDet_map_retraction_lt_top [IsFiniteMeasureOnCompacts V]
    (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hOW : O ⊆ W) (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K) (hKT : K ⊆ T) :
    (((weight V).restrict O).map ρ).withDensity
      (fun t ↦ (ENNReal.ofReal (fderiv ℝ ψ t).toLinearMap.normDet)⁻¹) K < ⊤ := by
  set m := (weight V).restrict O
  set w := fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet
  have hmS : ∀ᵐ x ∂m, x ∈ S ∩ O := ae_restrict_mem_inter h.isOpen_target hS
  have hρm : AEMeasurable ρ m := aemeasurable_retraction h
  have hψK : IsCompact (ψ '' K) :=
    hK.image_of_continuousOn (h.contDiffOn.continuousOn.mono hKT)
  have hnK : m.map ρ K < ⊤ := calc
    m.map ρ K = m (ρ ⁻¹' K) := Measure.map_apply_of_aemeasurable hρm hK.measurableSet
    _ ≤ m (ψ '' K) := measure_mono_ae <| hmS.mono fun y hy hyK ↦
      ⟨ρ y, hyK, h.apply_retraction hy⟩
    _ ≤ weight V (ψ '' K) := Measure.restrict_apply_le _ _
    _ < ⊤ := weight_lt_top_of_isCompact hψK <| image_subset_iff.2 fun t ht ↦
      hOW (h.apply_mem (hKT ht)).2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (((h.continuousOn_normDet two_ne_zero).inv₀ fun t ht ↦
      (h.normDet_pos two_ne_zero ht).ne').mono hKT)
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono measurable_const fun t ht ↦ ?_).trans_lt
    ((setLIntegral_const K (ENNReal.ofReal C)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnK))
  rw [← ENNReal.ofReal_inv_of_pos (h.normDet_pos two_ne_zero (hKT ht))]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC t ht))

/-- If the image of `w⁻¹ ‖V‖` in the coordinates of a local parametrization is `c` times Lebesgue
measure, then `‖V‖` is `c μHE[k]⌞S` on the domain of the parametrization, by the area formula. -/
private theorem restrict_weight_eq_smul_of_withDensity (h : IsLocalParametrization ℝ 2 ψ ρ T O S)
    (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) {c : ℝ≥0}
    (hc : ((((weight V).restrict O).map ρ).withDensity
      fun t ↦ (ENNReal.ofReal (fderiv ℝ ψ t).toLinearMap.normDet)⁻¹).restrict T =
        c • volume.restrict T) :
    (weight V).restrict O = c • μHE[k].restrict (S ∩ O) := by
  have hTm := h.isOpen_source.measurableSet
  set m := (weight V).restrict O
  set w := fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet
  have hwm : Measurable fun t ↦ ENNReal.ofReal (w t) := (measurable_normDet_fderiv ψ).ennreal_ofReal
  have hmS : ∀ᵐ x ∂m, x ∈ S ∩ O := ae_restrict_mem_inter h.isOpen_target hS
  have hρm : AEMeasurable ρ m := aemeasurable_retraction h
  -- `n` is the weight in the coordinates `t`, and `ν = w⁻¹ n`.
  set n := m.map ρ
  have hnT : ∀ᵐ t ∂n, t ∈ T := ae_map_retraction_mem h
  set ν := n.withDensity fun t ↦ (ENNReal.ofReal (w t))⁻¹
  have hn : n = c • (volume.restrict T).withDensity fun t ↦ ENNReal.ofReal (w t) := by
    have hinv : ν.withDensity (fun t ↦ ENNReal.ofReal (w t)) = n := by
      simpa only [Pi.inv_def, inv_inv] using withDensity_inv_same (μ := n) hwm.inv
        (ae_of_all _ fun t ↦ by simp)
        (hnT.mono fun t ht ↦ by simpa using h.normDet_pos two_ne_zero ht)
    calc n = n.restrict T := (restrict_eq_self_of_ae_mem hnT).symm
      _ = (c • volume.restrict T).withDensity fun t ↦ ENNReal.ofReal (w t) := by
          conv_lhs => rw [← hinv]
          rw [restrict_withDensity hTm, hc]
      _ = _ := by
          rw [ENNReal.smul_def, withDensity_smul_measure, ← ENNReal.smul_def]
  have hψm : AEMeasurable ψ n := by
    rw [← restrict_eq_self_of_ae_mem hnT]
    exact h.contDiffOn.continuousOn.aemeasurable hTm
  have hψm' : AEMeasurable ψ ((volume.restrict T).withDensity fun t ↦ ENNReal.ofReal (w t)) :=
    (h.contDiffOn.continuousOn.aemeasurable hTm).mono_ac (withDensity_absolutelyContinuous _ _)
  have harea := map_withDensity_normDet_fderiv_eq_euclideanHausdorffMeasure hTm
    (fun t ht ↦ h.injective_fderiv two_ne_zero ht) h.injOn
  rw [finrank_euclideanSpace_fin, h.image_eq] at harea
  calc m = m.map (ψ ∘ ρ) := by
        conv_lhs => rw [← Measure.map_id (μ := m)]
        exact Measure.map_congr (hmS.mono fun x hx ↦ (h.apply_retraction hx).symm)
    _ = n.map ψ := (AEMeasurable.map_map_of_aemeasurable hψm hρm).symm
    _ = c • μHE[k].restrict (S ∩ O) := by
        rw [hn, Measure.map_smul _ hψm', harea]

/-- **Local constancy of the multiplicity.** If the weight of a stationary varifold is carried on an
open set `O ⊆ W` by a `C²` submanifold `S` with a parametrization of `S ∩ O` by a preconnected open
set, then on `O` it is a constant multiple of `μHE[k]⌞S`. -/
theorem IsStationary.exists_restrict_weight_eq_smul [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (h : IsLocalParametrization ℝ 2 ψ ρ T O S) (hT : IsPreconnected T)
    (hOW : O ⊆ W) (hS : ∀ᵐ x ∂weight V, x ∈ O → x ∈ S) :
    ∃ c : ℝ≥0, (weight V).restrict O = c • μHE[k].restrict (S ∩ O) := by
  have hOm := h.isOpen_target.measurableSet
  set m := (weight V).restrict O
  set w := fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet
  have hwm : Measurable fun t ↦ ENNReal.ofReal (w t) := (measurable_normDet_fderiv ψ).ennreal_ofReal
  have hρm : AEMeasurable ρ m := aemeasurable_retraction h
  -- `n` is the weight in the coordinates `t`, and `ν = w⁻¹ n`.
  set n := m.map ρ
  have hnT : ∀ᵐ t ∂n, t ∈ T := ae_map_retraction_mem h
  set ν := n.withDensity fun t ↦ (ENNReal.ofReal (w t))⁻¹
  have hzero (φ : EuclideanSpace ℝ (Fin k) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφT : tsupport φ ⊆ T) (v) : ∫ t, fderiv ℝ φ t v ∂ν = 0 := by
    have hφm : Measurable fun t ↦ fderiv ℝ φ t v :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
    calc ∫ t, fderiv ℝ φ t v ∂ν
        = ∫ t, ((ENNReal.ofReal (w t))⁻¹).toReal • fderiv ℝ φ t v ∂n :=
          integral_withDensity_eq_integral_toReal_smul₀ hwm.inv.aemeasurable
            (hnT.mono fun t ht ↦ by simpa using h.normDet_pos two_ne_zero ht) _
      _ = ∫ y in O, ((ENNReal.ofReal (w (ρ y)))⁻¹).toReal • fderiv ℝ φ (ρ y) v ∂weight V :=
          integral_map hρm (hwm.inv.ennreal_toReal.smul hφm).aestronglyMeasurable
      _ = ∫ y in O, (w (ρ y))⁻¹ * fderiv ℝ φ (ρ y) v ∂weight V :=
          setIntegral_congr_fun hOm fun y hy ↦ by
            have hw : 0 < w (ρ y) := h.normDet_pos two_ne_zero (h.mapsTo_retraction hy)
            simp only [ENNReal.toReal_inv, smul_eq_mul, ENNReal.toReal_ofReal hw.le]
      _ = 0 := hV.integral_inv_normDet_mul_fderiv_eq_zero h hOW hS hφ hφc hφT v
  obtain ⟨c, hc⟩ := exists_restrict_eq_smul_of_integral_fderiv_eq_zero volume h.isOpen_source hT
    (fun K hK hKT ↦ withDensity_inv_normDet_map_retraction_lt_top h hOW hS hK hKT) hzero
  exact ⟨c, restrict_weight_eq_smul_of_withDensity h hS hc⟩

end Parametrization

/-! ### The constancy theorem -/

/-- **The planes of a stationary varifold carried by a `C²` submanifold are its tangent spaces.** -/
theorem IsStationary.ae_coe_range_eq_tangentConeAt [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x)
    (hVS : ∀ᵐ x ∂weight V, x ∈ S) :
    ∀ᵐ q ∂V, ((q.2 : E →L[ℝ] E).range : Set E) = tangentConeAt ℝ S (q.1 : E) := by
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hcover, -, hψ⟩ := exists_countable_cover_isLocalParametrization hS
  filter_upwards [ae_of_ae_weight hVS, (ae_ball_iff hI).2 fun x hx ↦
    hV.ae_range_eq_range_fderiv (hψ x hx) (hVS.mono fun y hy _ ↦ hy)] with q hqS hq
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcover hqS)
  have hψq := (hψ x hx).apply_retraction ⟨hqS, hqx⟩
  rw [hq x hx hqx, (hψ x hx).coe_range_fderiv two_ne_zero ((hψ x hx).mapsTo_retraction hqx), hψq]

/-- **The weight of a stationary varifold carried by a connected `C²` submanifold.** Let `V` be a
stationary `k`-varifold on `W` whose weight is carried by a preconnected set `S ⊆ W` that is near
each of its points a `C²` embedded `k`-submanifold. Then `‖V‖ = c μHE[k]⌞S` for a constant
`c ∈ [0, ∞)`. -/
theorem IsStationary.exists_weight_eq_smul [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hSc : IsPreconnected S) (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x)
    (hSW : S ⊆ W) (hVS : ∀ᵐ x ∂weight V, x ∈ S) :
    ∃ c : ℝ≥0, weight V = c • μHE[k].restrict S := by
  have hSm := measurableSet_of_forall_isEmbeddedSubmanifoldAt hS
  have hloc (x : S) : ∃ O : Set E, IsOpen O ∧ (x : E) ∈ O ∧
      ∃ c : ℝ≥0, (weight V).restrict O = (c • μHE[k].restrict S).restrict O := by
    obtain ⟨ψ, ρ, O, ε, hxO, hOW, h⟩ :=
      (hS x x.property).exists_isLocalParametrization x.property
        (W.isOpen.mem_nhds (hSW x.property))
    obtain ⟨c, hc⟩ := hV.exists_restrict_weight_eq_smul h (convex_ball _ _).isPreconnected hOW
      (hVS.mono fun y hy _ ↦ hy)
    refine ⟨O, h.isOpen_target, hxO, c, ?_⟩
    rw [hc, Measure.restrict_smul, Measure.restrict_restrict h.isOpen_target.measurableSet,
      inter_comm]
  choose O hO hxO c hc using hloc
  -- The constants of two points agree when one point lies in the neighbourhood of the other.
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [((hO x).preimage continuous_subtypeVal).mem_nhds (hxO x)] with y hy
    obtain ⟨N, hN, hNfin⟩ := (hS y y.property
      ).exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top two_ne_zero
    set A := interior N ∩ (O x ∩ O y)
    have hAo : IsOpen A := isOpen_interior.inter ((hO x).inter (hO y))
    have hpos := (hS y y.property).euclideanHausdorffMeasure_inter_pos two_ne_zero y.property
      (hAo.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hN, hy, hxO y⟩)
    have hlt : μHE[k] (S ∩ A) < ⊤ :=
      (measure_mono (inter_subset_inter_right S (inter_subset_left.trans interior_subset))).trans_lt
        hNfin
    have hval (z : S) (hz : A ⊆ O z) : weight V A = c z * μHE[k] (S ∩ A) := by
      have := congr($(hc z) A)
      rwa [Measure.restrict_apply hAo.measurableSet, inter_eq_left.2 hz,
        Measure.restrict_apply hAo.measurableSet, inter_eq_left.2 hz, _root_.smul_apply,
        Measure.restrict_apply hAo.measurableSet, inter_comm A S] at this
    have := (hval y (inter_subset_right.trans inter_subset_right)).symm.trans
      (hval x (inter_subset_right.trans inter_subset_left))
    exact_mod_cast (ENNReal.mul_left_inj hpos.ne' hlt.ne).1 this
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ x, c x = c₀ := by
    have := isPreconnected_iff_preconnectedSpace.1 hSc
    exact hlc.exists_eq_const |>.imp fun _ h ↦ congr_fun h
  refine ⟨c₀, ?_⟩
  have hr : (weight V).restrict S = (c₀ • μHE[k].restrict S).restrict S :=
    restrict_eq_restrict_of_forall_nhds fun x hx ↦
      ⟨O ⟨x, hx⟩, (hO _).mem_nhds (hxO ⟨x, hx⟩), hc₀ ⟨x, hx⟩ ▸ hc ⟨x, hx⟩⟩
  rwa [restrict_eq_self_of_ae_mem hVS, Measure.restrict_smul, Measure.restrict_restrict hSm,
    inter_self] at hr

/-- **The constancy theorem, for varifolds carried by a submanifold.** A stationary `k`-varifold `V`
on `W` whose weight is carried by a preconnected set `S ⊆ W` that is near each of its points a `C²`
embedded `k`-submanifold is `v(S, c)` for a constant multiplicity `c ∈ [0, ∞)`. -/
theorem IsStationary.exists_eq_rectifiableVarifold [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hSc : IsPreconnected S)
    (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x) (hSW : S ⊆ W)
    (hVS : ∀ᵐ x ∂weight V, x ∈ S) :
    ∃ c : ℝ≥0, V = rectifiableVarifold k W S fun _ ↦ c := by
  obtain ⟨c, hc⟩ := hV.exists_weight_eq_smul hSc hS hSW hVS
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hcover, -, hψ⟩ := exists_countable_cover_isLocalParametrization hS
  have := hI.to_subtype
  have hU := IsLocalParametrization.iUnion_image_eq (fun x : I ↦ hψ x x.property)
    (by simpa using hcover)
  refine ⟨c, ?_⟩
  rw [← hU]
  refine eq_rectifiableVarifold_of_immersions (f' := fun x : I ↦ fderiv ℝ (ψ x))
    (fun x ↦ measurableSet_ball)
    (fun x t ht ↦ (((hψ x x.property).contDiffAt ht).differentiableAt
      two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun x t ht ↦ (hψ x x.property).injective_fderiv two_ne_zero ht) ?_ ?_
  · rw [hU, withDensity_const, hc, ENNReal.smul_def]
  · filter_upwards [ae_of_ae_weight hVS, ae_all_iff.2 fun x : I ↦
      hV.ae_range_eq_range_fderiv (hψ x x.property) (hVS.mono fun y hy _ ↦ hy)] with q hqS hq
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hcover hqS)
    exact ⟨⟨x, hx⟩, ρ x q.1, (hψ x hx).mapsTo_retraction hqx,
      (hψ x hx).apply_retraction ⟨hqS, hqx⟩, hq ⟨x, hx⟩ hqx⟩

/-- **The constancy theorem** (Simon, *Lectures on Geometric Measure Theory*, §41). Let `V` be a
stationary `k`-varifold on an open set `W` of a Euclidean space and let `S ⊆ W` be a preconnected
set that is near each of its points a `C²` embedded `k`-submanifold. If the support of `‖V‖` in `W`
lies in `S`, then either `V = 0`, or `S` is closed in `W`, `μHE[k]⌞S` is finite on the compact
subsets of `W`, and `V = v(S, c)` for a constant multiplicity `c > 0`. -/
theorem IsStationary.eq_zero_or_eq_rectifiableVarifold [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hSc : IsPreconnected S)
    (hS : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) 2 k S x) (hSW : S ⊆ W)
    (hVS : (weight V).support ∩ W ⊆ S) :
    V = 0 ∨ closure S ∩ W ⊆ S ∧ (∀ K, IsCompact K → K ⊆ W → μHE[k] (S ∩ K) < ⊤) ∧
      ∃ c : ℝ≥0, 0 < c ∧ V = rectifiableVarifold k W S fun _ ↦ c := by
  have hVS' : ∀ᵐ x ∂weight V, x ∈ S := by
    filter_upwards [Measure.support_mem_ae, measure_eq_zero_iff_ae_notMem.1 weight_compl_opens]
      with x hx hxW using hVS ⟨hx, not_not.1 hxW⟩
  have hSm := measurableSet_of_forall_isEmbeddedSubmanifoldAt hS
  obtain ⟨c, hc⟩ := hV.exists_eq_rectifiableVarifold hSc hS hSW hVS'
  have hw : weight V = c • μHE[k].restrict S := by
    rw [hc, weight_rectifiableVarifold
      (countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt two_ne_zero hS) hSm.nullMeasurableSet,
      withDensity_const, inter_eq_left.2 hSW, ENNReal.smul_def]
  rcases eq_or_ne c 0 with rfl | hc0
  · refine .inl (Measure.measure_univ_eq_zero.1 ?_)
    rw [← weight_univ, hw]
    simp
  refine .inr ⟨?_, fun K hK hKW ↦ ?_, c, pos_iff_ne_zero.2 hc0, hc⟩
  · refine (inter_subset_inter_left _ (closure_minimal (fun x hx ↦ ?_)
      Measure.isClosed_support)).trans hVS
    refine (Measure.mem_support_iff_forall x).2 fun N hN ↦ ?_
    have h := (hS x hx).euclideanHausdorffMeasure_inter_pos two_ne_zero hx hN
    rw [hw, _root_.smul_apply, Measure.restrict_apply' hSm, inter_comm,
      ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_pos (by simpa using hc0) h.ne'
  · have h := weight_lt_top_of_isCompact (V := V) hK hKW
    rw [hw, _root_.smul_apply, Measure.restrict_apply hK.measurableSet, inter_comm,
      ENNReal.smul_def, smul_eq_mul] at h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (by simpa using hc0)

/-- **The constancy theorem for an embedding.** Let `ι : N → E` be a `C²` embedding of a
preconnected boundaryless `k`-manifold with values in `W`. A stationary `k`-varifold `V` on `W` with
`spt ‖V‖ ∩ W ⊆ ι(N)` is zero, or `ι(N)` is closed in `W` with `μHE[k]⌞ι(N)` finite on the compact
subsets of `W`, and `V = v(ι(N), c)` for a constant multiplicity `c > 0`. -/
theorem IsStationary.eq_zero_or_eq_rectifiableVarifold_range [IsFiniteMeasureOnCompacts V]
    {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {J : ModelWithCorners ℝ F H} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
    [PreconnectedSpace N] (hV : IsStationary V) {ι : N → E}
    (hι : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) 2 ι) (hk : Module.rank ℝ F = k)
    (hιW : range ι ⊆ W) (hVι : (weight V).support ∩ W ⊆ range ι) :
    V = 0 ∨ closure (range ι) ∩ W ⊆ range ι ∧
      (∀ K, IsCompact K → K ⊆ W → μHE[k] (range ι ∩ K) < ⊤) ∧
        ∃ c : ℝ≥0, 0 < c ∧ V = rectifiableVarifold k W (range ι) fun _ ↦ c :=
  hV.eq_zero_or_eq_rectifiableVarifold (isPreconnected_range hι.isEmbedding.continuous)
    (fun _ hx ↦ (mem_regularLocus.1 ((hι.regularLocus_range hk).symm.subset hx)).2) hιW hVι

end Euclidean
