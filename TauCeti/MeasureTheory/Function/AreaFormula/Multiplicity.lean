/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
import TauCeti.Topology.Algebra.InfiniteSum.Extend
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# The area formula with multiplicity

The weighted area formula integrates the geometric Jacobian on the parameter space and
sums the weights over each fiber in the target. Fiber sums take values in `ℝ≥0∞`:
in particular an infinite fiber has infinite multiplicity, not multiplicity zero.
The target measure is normalized Euclidean Hausdorff measure.

We sum the injective area formula over measurable bi-Lipschitz pieces of the regular
locus. The remaining points have null image, by Rademacher's theorem and the null-image
result for zero Jacobians.

For a self-map `f : E → E` of a finite-dimensional inner product space, the area formula on a
measurable set `s` of points with invertible derivative says that `f` pushes `|det Df(x)| dx` on
`s` forward to the fibre-counting density `y ↦ #(s ∩ f⁻¹(y))`
(`TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`), giving a Bochner area formula
and an integrability transfer when almost every fibre meets `s` in a finite set. Splitting the
measurable sets where the Jacobian is positive and negative gives the signed area formula
(`TauCeti.integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul`): for a differentiable
map with almost every fibre finite, a strongly measurable `g`, and `det Df • g ∘ f` integrable,

`∫ det Df(x) • g (f x) dx = ∫ (N⁺(y) - N⁻(y)) • g(y) dy`,

where `N^±(y)` is the number of preimages of `y` at which `det Df` is positive, respectively
negative.

## Main results

* `LocallyLipschitzOn.tsum_fiber_congr_ae_set`, `LocallyLipschitzOn.tsum_fiber_congr_ae_fun`:
  almost-everywhere congruence of weighted fiber sums for locally Lipschitz maps.
* `TauCeti.lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv`: the weighted
  area formula with multiplicity on a measurable set of points with injective derivative.
* `TauCeti.measurable_encard_inter_preimage_singleton`: fibre counts over a set of regular points
  are measurable.
* `TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`: on a set of regular points,
  `f` pushes `|det Df| dx` forward to the fibre-counting density.
* `TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul`,
  `TauCeti.integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul`: the corresponding area
  formula and integrability transfer for Bochner integrals.
* `TauCeti.integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul`: the signed area
  formula.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.3 (the area formula).
-/

public section

open Set Function MeasureTheory Measure Module
open scoped NNReal ENNReal symmDiff

namespace TauCeti

/-- Weighted fiber sums for a map with injective derivative are measurable. Such a map
need not itself be injective or globally Lipschitz. -/
theorem measurable_tsum_fiber_of_injective_fderiv
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    {f : U → V} {s : Set U} {g : U → ℝ≥0∞}
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hg : Measurable g) :
    Measurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), g x) := by
  classical
  obtain ⟨p, L, K, hpm, hpd, hcover, hp⟩ :=
    exists_partition_lipschitz_antilipschitz_of_hasFDerivWithinAt hs
      (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt) hinj
  have he (n : ℕ) : MeasurableEmbedding ((p n).domRestrict f) :=
    ContinuousOn.measurableEmbedding (hpm n)
      (continuousOn_iff_continuous_domRestrict.2 (hp n).1.continuous)
      (fun x hx y hy hxy ↦ congrArg Subtype.val
        ((hp n).2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
  have hsum (n : ℕ) (y : V) : (∑' x : ↥(p n ∩ f ⁻¹' {y}), g x) =
      extend ((p n).domRestrict f) (fun x ↦ g x) 0 y := by
    let e : ↥(p n ∩ f ⁻¹' {y}) ≃ ((p n).domRestrict f ⁻¹' {y}) :=
      { toFun := fun x ↦ ⟨⟨x, x.property.1⟩, x.property.2⟩
        invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.tsum_eq (fun x ↦ g x.val.val)).trans
      ((he n).injective.tsum_fiber_eq_extend (fun x ↦ g x) y)
  have hfiber (y : V) : (∑' x : ↥(s ∩ f ⁻¹' {y}), g x) =
      ∑' n, extend ((p n).domRestrict f) (fun x ↦ g x) 0 y := by
    rw [← hcover, iUnion_inter, _root_.tsum_iUnion]
    · exact tsum_congr fun n ↦ hsum n y
    · intro i _ j _ hij
      exact (hpd hij).mono inter_subset_left inter_subset_left
  simp_rw [hfiber]
  exact Measurable.tsum fun n ↦
    (he n).measurable_extend (hg.comp measurable_subtypeVal) measurable_const

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U} {g : U → ℝ≥0∞}

/-- The weighted area formula on a measurable set of points with injective derivative,
without any injectivity assumption on the parametrization itself. -/
theorem lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hg : Measurable g) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet * g x =
      ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), g x ∂μHE[finrank ℝ U] := by
  classical
  obtain ⟨p, L, K, hpm, hpd, hcover, hp⟩ :=
    exists_partition_lipschitz_antilipschitz_of_hasFDerivWithinAt hs
      (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt) hinj
  have hps (n : ℕ) : p n ⊆ s := by rw [← hcover]; exact subset_iUnion p n
  have hpi (n : ℕ) : InjOn f (p n) := fun x hx y hy hxy ↦
    congrArg Subtype.val ((hp n).2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hmeas (n : ℕ) : Measurable (fun y ↦ ∑' x : ↥(p n ∩ f ⁻¹' {y}), g x) :=
    measurable_tsum_fiber_of_injective_fderiv (hpm n)
      (fun x hx ↦ hd x (hps n hx)) (fun x hx ↦ hinj x (hps n hx)) hg
  have hpiece (n : ℕ) :
      (∫⁻ x in p n, ENNReal.ofReal (fderiv ℝ f x).normDet * g x) =
        ∫⁻ y, ∑' x : ↥(p n ∩ f ⁻¹' {y}), g x ∂μHE[finrank ℝ U] := by
    have hvalue (x : U) (hx : x ∈ p n) :
        (∑' z : ↥(p n ∩ f ⁻¹' {f x}), g z) = g x := by
      exact tsum_eq_single (⟨x, hx, rfl⟩ : ↥(p n ∩ f ⁻¹' {f x})) fun z hz ↦ by
        exfalso
        exact hz (Subtype.ext (hpi n z.property.1 hx z.property.2))
    have hsupp : (fun y ↦ ∑' x : ↥(p n ∩ f ⁻¹' {y}), g x).support ⊆ f '' p n := by
      intro y hy
      by_contra h
      have : IsEmpty ↥(p n ∩ f ⁻¹' {y}) :=
        ⟨fun x ↦ h ⟨x, x.property.1, x.property.2⟩⟩
      exact hy tsum_empty
    rw [← setLIntegral_eq_of_support_subset hsupp,
      lintegral_image_eq_lintegral_normDet_fderiv_mul (hpm n)
        (fun x hx ↦ hd x (hps n hx)) (fun x hx ↦ hinj x (hps n hx)) (hpi n)]
    exact setLIntegral_congr_fun (hpm n) fun x hx ↦ by rw [hvalue x hx]
  rw [← hcover, lintegral_iUnion hpm hpd]
  simp_rw [hpiece]
  rw [← lintegral_tsum (fun n ↦ (hmeas n).aemeasurable)]
  apply lintegral_congr
  intro y
  rw [iUnion_inter, _root_.tsum_iUnion]
  intro i _ j _ hij
  exact (hpd hij).mono inter_subset_left inter_subset_left

omit [MeasurableSpace U] [BorelSpace U] in
/-- Restricting the parameters of a Lipschitz map to its differentiability points with
nonzero Jacobian preserves weighted fiber sums almost everywhere for normalized Hausdorff
measure. Neither the parameter set nor the weight needs to be measurable. -/
theorem tsum_fiber_inter_setOf_regular_ae_eq (s : Set U) (g : U → ℝ≥0∞)
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    (fun y ↦ ∑' x : ↥((s ∩ {x | DifferentiableAt ℝ f x ∧
      (fderiv ℝ f x).normDet ≠ 0}) ∩ f ⁻¹' {y}), g x) =ᵐ[μHE[finrank ℝ U]]
      fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), g x := by
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    hf.euclideanHausdorffMeasure_image_compl_setOf_regular] with y hy
  apply tsum_congr_set_coe g
  ext x
  have hx : f x = y → DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0 :=
    fun h ↦ not_not.1 fun hx ↦ hy ⟨x, hx, h⟩
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  aesop

end TauCeti

namespace LipschitzWith

open TauCeti

/-- Changing the parameter set on a Lebesgue-null set changes its weighted fiber sums
only on a Hausdorff-null set. No measurability of the weight or the sets is needed. -/
theorem tsum_fiber_congr_ae
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [EMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {f : U → V} {K : ℝ≥0} (hf : LipschitzWith K f) {s t : Set U}
    (hst : s =ᵐ[volume] t) (g : U → ℝ≥0∞) :
    (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), g x) =ᵐ[μHE[finrank ℝ U]]
      fun y ↦ ∑' x : ↥(t ∩ f ⁻¹' {y}), g x := by
  have hnull : μHE[finrank ℝ U] (f '' (s ∆ t)) = 0 := by
    have hzero := measure_symmDiff_eq_zero_iff.mpr hst
    have hle := hf.lipschitzOnWith.euclideanHausdorffMeasure_image_le (s := s ∆ t)
      (finrank ℝ U)
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hzero, mul_zero,
      nonpos_iff_eq_zero] using hle
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  apply tsum_congr_set_coe g
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  have hx : f x = y → (x ∈ s ↔ x ∈ t) := by
    intro hxy
    have hnot : x ∉ s ∆ t := fun hx ↦ hy ⟨x, hx, hxy⟩
    simpa only [mem_symmDiff, not_or, not_and, not_not, iff_def] using hnot
  aesop

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U} {g : U → ℝ≥0∞} {K : ℝ≥0}

/-- Weighted fiber sums of a Lipschitz map on a Lebesgue-measurable set are almost
everywhere measurable for normalized Hausdorff measure, including infinite fibers. -/
theorem aemeasurable_tsum_fiber (hf : LipschitzWith K f) (hs : NullMeasurableSet s volume)
    (hg : Measurable g) :
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), g x) μHE[finrank ℝ U] := by
  let t := toMeasurable volume s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  suffices h : AEMeasurable (fun y ↦ ∑' x : ↥(t ∩ f ⁻¹' {y}), g x)
      μHE[finrank ℝ U] from
    h.congr (hf.tsum_fiber_congr_ae hs.toMeasurable_ae_eq g)
  let G := {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  have hG : MeasurableSet G := measurableSet_setOf_differentiableAt_normDet_ne_zero f
  have hinj (x : U) (hx : x ∈ G) : Injective (fderiv ℝ f x) :=
    ((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hx.2
  exact (measurable_tsum_fiber_of_injective_fderiv (ht.inter hG)
    (fun x hx ↦ hx.2.1) (fun x hx ↦ hinj x hx.2) hg).aemeasurable.congr
      (tsum_fiber_inter_setOf_regular_ae_eq t g hf)

/-- **The weighted area formula with multiplicity.** Integrating the geometric Jacobian
of a Lipschitz map against a nonnegative measurable weight equals the normalized Hausdorff
integral of the sum of the weights over each fiber. The parameter set may be Lebesgue
measurable rather than Borel, and infinite fibers use extended sums. -/
theorem lintegral_normDet_fderiv_mul_eq_lintegral_tsum (hf : LipschitzWith K f)
    (hs : NullMeasurableSet s volume) (hg : Measurable g) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet * g x =
      ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), g x ∂μHE[finrank ℝ U] := by
  let t := toMeasurable volume s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  suffices h : (∫⁻ x in t, ENNReal.ofReal (fderiv ℝ f x).normDet * g x) =
      ∫⁻ y, ∑' x : ↥(t ∩ f ⁻¹' {y}), g x ∂μHE[finrank ℝ U] from
    (setLIntegral_congr hs.toMeasurable_ae_eq.symm).trans
      (h.trans (lintegral_congr_ae (hf.tsum_fiber_congr_ae hs.toMeasurable_ae_eq g)))
  let G := {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  have hG : MeasurableSet G := measurableSet_setOf_differentiableAt_normDet_ne_zero f
  have hzero : ∫⁻ x in t \ G, ENNReal.ofReal (fderiv ℝ f x).normDet * g x = 0 := by
    refine (setLIntegral_congr_fun_ae (ht.diff hG) ?_).trans lintegral_zero
    filter_upwards [hf.ae_differentiableAt] with x hx hxs
    rw [not_not.1 fun h ↦ hxs.2 ⟨hx, h⟩, ENNReal.ofReal_zero, zero_mul]
  rw [← lintegral_inter_add_sdiff _ t hG, hzero, add_zero,
    lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv (ht.inter hG)
      (fun x hx ↦ hx.2.1) (fun x hx ↦ ?_) hg]
  · exact lintegral_congr_ae (tsum_fiber_inter_setOf_regular_ae_eq t g hf)
  · exact ((fderiv ℝ f x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hx.2.2

/-- The unweighted area formula: multiplicity is the extended cardinality of the fiber,
so infinite fibers are counted as infinity. -/
theorem lintegral_normDet_fderiv_eq_lintegral_encard (hf : LipschitzWith K f)
    (hs : NullMeasurableSet s volume) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ U] := by
  simpa only [mul_one, ENNReal.tsum_set_one] using
    hf.lintegral_normDet_fderiv_mul_eq_lintegral_tsum hs (g := fun _ ↦ 1) measurable_const

end LipschitzWith

namespace MeasureTheory

/-- The fiber cardinality vanishes off the image of the source set. -/
theorem support_fiberCardinality {X Y : Type*} (f : X → Y) (s : Set X) :
    Function.support (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) ⊆ f '' s := by
  intro y hy
  by_contra hn
  have he : s ∩ f ⁻¹' {y} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxy⟩
    exact hn ⟨x, hx, hxy⟩
  exact hy (by simp [he])

/-- A bi-Lipschitz coordinate change transfers almost-everywhere measurability of fiber counts
and compares their Hausdorff integrals by the common Lipschitz constant to the given degree. -/
theorem fiberCardinality_comparison_of_comp_eqOn {X Y Z : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Y} {g : X → Z} {j : Y → Z} {i : Z → Y} {s : Set X} {U : Set Y}
    {r : ℝ≥0} (hU : MeasurableSet U)
    (hj : LipschitzOnWith r j U) (hi : LipschitzOnWith r i (j '' U))
    (hij : LeftInvOn i j U) (hfs : MapsTo f s U) (hg : EqOn g (j ∘ f) s) (d : ℕ)
    (hameas : AEMeasurable (fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) μHE[d]) :
    AEMeasurable (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[d] ∧
    (∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[d]) ≤
      (r : ℝ≥0∞) ^ d * (∫⁻ z, ((s ∩ g ⁻¹' {z}).encard : ℝ≥0∞) ∂μHE[d]) ∧
    (∫⁻ z, ((s ∩ g ⁻¹' {z}).encard : ℝ≥0∞) ∂μHE[d]) ≤
      (r : ℝ≥0∞) ^ d * (∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[d]) := by
  let μ : Measure Y := μHE[d].restrict U
  let ν : Measure Z := μHE[d].restrict (j '' U)
  let k : ℝ≥0∞ := (r : ℝ≥0∞) ^ d
  have hμ : μ.map j ≤ k • ν :=
    hi.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn hij hU hj.continuousOn d
  have hν : ν ≤ k • μ.map j := hj.restrict_euclideanHausdorffMeasure_image_le_smul_map hU d
  have ha : AEMeasurable (fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) (μ.map j) :=
    hameas.mono_ac ((Measure.absolutelyContinuous_of_le hμ).trans
      (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous))
  have hcomp (y : Y) (hy : y ∈ U) :
      ((s ∩ g ⁻¹' {j y}).encard : ℝ≥0∞) = ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
    have hset : s ∩ g ⁻¹' {j y} = s ∩ f ⁻¹' {y} := by
      ext x
      refine and_congr_right fun hx ↦ ?_
      simp only [mem_preimage, mem_singleton_iff, hg hx, Function.comp_apply]
      exact hij.injOn.eq_iff (hfs hx) hy
    rw [hset]
  have hae : (fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) ∘ j =ᵐ[μ]
      fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) :=
    (ae_restrict_mem hU).mono hcomp
  have hmapmeas : AEMeasurable j μ := hj.continuousOn.aemeasurable hU
  have hameasμ := (ha.comp_aemeasurable hmapmeas).congr hae
  have hsupport : Function.support (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) ⊆ U :=
    (support_fiberCardinality f s).trans hfs.image_subset
  have hgSupport : Function.support (fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) ⊆ j '' U :=
    (support_fiberCardinality g s).trans (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨f x, hfs hx, (hg hx).symm⟩)
  have hameas' : AEMeasurable (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[d] := by
    have hp := (aemeasurable_indicator_iff hU).mpr hameasμ
    rwa [indicator_eq_self.2 hsupport] at hp
  have hIntegral : (∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μ) =
      ∫⁻ z, ((s ∩ g ⁻¹' {z}).encard : ℝ≥0∞) ∂μ.map j := by
    rw [lintegral_map' ha hmapmeas]
    exact lintegral_congr_ae hae.symm
  refine ⟨hameas', ?_, ?_⟩ <;>
    rw [← setLIntegral_eq_of_support_subset hsupport,
      ← setLIntegral_eq_of_support_subset hgSupport]
  · rw [hIntegral]
    simpa only [lintegral_smul_measure, smul_eq_mul] using
      (lintegral_mono' (f := fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) hμ le_rfl)
  · rw [hIntegral]
    simpa only [lintegral_smul_measure, smul_eq_mul] using
      (lintegral_mono' (f := fun y ↦ ((s ∩ g ⁻¹' {y}).encard : ℝ≥0∞)) hν le_rfl)

/-- The fiber cardinality over a disjoint union is the sum of the fiber cardinalities. -/
theorem fiberCardinality_iUnion {X Y ι : Type*} (f : X → Y) (D : ι → Set X)
    (hD : Pairwise (Disjoint on D)) (y : Y) :
    (((⋃ i, D i) ∩ f ⁻¹' {y}).encard : ℝ≥0∞) =
      ∑' i, ((D i ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  simp only [← ENNReal.tsum_set_one, iUnion_inter]
  exact _root_.tsum_iUnion (f := fun _ : X ↦ (1 : ℝ≥0∞))
    (fun _ _ _ _ h ↦ (hD h).mono inter_subset_left inter_subset_left)

/-- Two-sided local comparisons between fiber integrals and a density integral extend across a
measurable set by a countable disjoint decomposition of the open patches. -/
theorem fiberCardinality_compare_glue {F M : Type*} [TopologicalSpace F]
    [HereditarilyLindelofSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [MeasurableSpace M] {μ : Measure F} {ν : Measure M} {s : Set F} {f : F → M}
    {J : F → ℝ≥0∞} {k : ℝ≥0∞} (hs : MeasurableSet s)
    (hpatch : ∀ x ∈ s, ∃ P : Set F, IsOpen P ∧ x ∈ P ∧
      ∀ t ⊆ P, MeasurableSet t →
        AEMeasurable (fun y ↦ ((t ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) ν ∧
        (∫⁻ y, ((t ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν) ≤ k * (∫⁻ z in t, J z ∂μ) ∧
        (∫⁻ z in t, J z ∂μ) ≤ k * (∫⁻ y, ((t ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν)) :
    (∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν) ≤ k * (∫⁻ z in s, J z ∂μ) ∧
    (∫⁻ z in s, J z ∂μ) ≤ k * (∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂ν) := by
  classical
  choose P hPopen hxP hP using hpatch
  obtain ⟨S, hSc, hCover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover'
    P (fun x hx ↦ (hPopen x hx).mem_nhds (hxP x hx))
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hse : s = ∅ := by simpa using hCover
    simp only [hse, empty_inter, encard_empty, ENat.toENNReal_zero,
      lintegral_zero, Measure.restrict_empty, lintegral_zero_measure, mul_zero, le_refl, and_self]
  obtain ⟨p, rfl⟩ := hSc.exists_eq_range hS
  let C : ℕ → Set F := fun n ↦ s ∩ P (p n) (p n).property
  let D := disjointed C
  have hDcover : ⋃ n, D n = s := by
    rw [iUnion_disjointed, ← inter_iUnion]
    refine inter_eq_self_of_subset_left ?_
    simpa only [mem_range, iUnion_exists, iUnion_iUnion_eq'] using hCover
  have hDmeas (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun m ↦ hs.inter (hPopen (p m) (p m).property).measurableSet) n
  have hDpair : Pairwise (Disjoint on D) := disjoint_disjointed C
  have hEach (n : ℕ) :=
    hP (p n) (p n).property (D n) ((disjointed_subset C n).trans inter_subset_right) (hDmeas n)
  have hNsum (y : M) : ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) =
      ∑' n, ((D n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
    exact (congrArg (fun t ↦ ((t ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) hDcover.symm).trans
      (fiberCardinality_iUnion f D hDpair y)
  simp_rw [hNsum]
  rw [lintegral_tsum (fun n ↦ (hEach n).1), ← hDcover, lintegral_iUnion hDmeas hDpair]
  simp_rw [← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun n ↦ (hEach n).2.1,
    tsum_le_tsum fun n ↦ (hEach n).2.2⟩

end MeasureTheory

namespace LocallyLipschitzOn
variable {X Y M : Type*} [EMetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]
  [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [AddCommMonoid M]
  [TopologicalSpace M]

/-- Changing the domain subset of a locally Lipschitz map on a `μHE[d]`-null set changes its
weighted fiber sums only on a `μHE[d]`-null set. -/
theorem tsum_fiber_congr_ae_set {E s t : Set X} {f : X → Y} (hf : LocallyLipschitzOn E f)
    (hs : s ⊆ E) (ht : t ⊆ E) {d : ℕ} (hst : s =ᵐ[μHE[d]] t) (w : X → M) :
    (fun y => ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) =ᵐ[μHE[d]] fun y => ∑' x : ↥(t ∩ f ⁻¹' {y}), w x := by
  have hnull : μHE[d] (f '' (s ∆ t)) = 0 := hf.euclideanHausdorffMeasure_image_eq_zero_of_subset
    (symmDiff_subset_union.trans (union_subset hs ht)) d (measure_symmDiff_eq_zero_iff.mpr hst)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  refine tsum_congr_set_coe w (Set.ext fun x => ?_)
  exact ⟨fun ⟨hxs, hfx⟩ => ⟨by_contra fun hxt => hy ⟨x, Or.inl ⟨hxs, hxt⟩, hfx⟩, hfx⟩,
    fun ⟨hxt, hfx⟩ => ⟨by_contra fun hxs => hy ⟨x, Or.inr ⟨hxt, hxs⟩, hfx⟩, hfx⟩⟩

/-- Changing the weight of a locally Lipschitz map on a `μHE[d].restrict E`-null set changes its
weighted fiber sums only on a `μHE[d]`-null set. -/
theorem tsum_fiber_congr_ae_fun {E : Set X} {f : X → Y} (hf : LocallyLipschitzOn E f) {d : ℕ}
    {w₁ w₂ : X → M} (hw : w₁ =ᵐ[μHE[d].restrict E] w₂) :
    (fun y => ∑' x : ↥(E ∩ f ⁻¹' {y}), w₁ x) =ᵐ[μHE[d]] fun y => ∑' x : ↥(E ∩ f ⁻¹' {y}), w₂ x := by
  have hN0 : μHE[d] ({x | w₁ x ≠ w₂ x} ∩ E) = 0 := nonpos_iff_eq_zero.mp
    ((le_restrict_apply E {x | w₁ x ≠ w₂ x}).trans_eq (ae_iff.mp hw))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (hf.euclideanHausdorffMeasure_image_eq_zero_of_subset inter_subset_right d hN0)] with y hy
  exact tsum_congr fun x => not_not.mp fun hne => hy ⟨x.val, ⟨hne, x.property.1⟩, x.property.2⟩
end LocallyLipschitzOn

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E}
  {s : Set E}

/-- The number of points of a fibre of `f` lying in a measurable set `s` of points where `f` is
differentiable with invertible derivative is a measurable function of the base point, with values
in `ℕ∞`. -/
theorem measurable_encard_inter_preimage_singleton (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    Measurable fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  simpa only [ENNReal.tsum_set_one] using measurable_tsum_fiber_of_injective_fderiv hs hd
    (fun x hx ↦ ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx)).injective)
    (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const

/-- **The pushforward of the Jacobian measure counts preimages.** On a measurable set `s` of
points where `f` is differentiable with invertible derivative, `f` pushes the measure
`|det Df(x)| dx` on `s` forward to the measure with density `y ↦ #(s ∩ f⁻¹(y))`, an extended
natural number. This is the non-injective form of
`MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`. -/
theorem map_withDensity_abs_det_fderiv_eq_withDensity_encard (hs : MeasurableSet s)
    (hf : Measurable f) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|).map f =
      volume.withDensity fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  ext B hB
  have h := lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv hs hd
    (fun x hx ↦ ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx)).injective)
    ((measurable_one.indicator hB).comp hf)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h
  rw [map_apply hf hB, withDensity_apply _ (hf hB), withDensity_apply _ hB,
    ← lintegral_indicator (hf hB), ← lintegral_indicator hB]
  calc
    _ = ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet * (B.indicator 1 ∘ f) x := by
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : f x ∈ B <;>
        simp [hx, LinearMap.normDet_eq_abs_det, indicator_of_mem, indicator_of_notMem]
    _ = _ := h
    _ = _ := by
      refine lintegral_congr fun y ↦ ?_
      have e : ∀ x : ↥(s ∩ f ⁻¹' {y}), (B.indicator (1 : E → ℝ≥0∞) ∘ f) x = B.indicator 1 y :=
        fun x ↦ by rw [comp_apply, x.property.2]
      simp_rw [e, ENNReal.tsum_set_const]
      by_cases hy : y ∈ B <;> simp [hy]

/-- **The area formula with multiplicity on a set of regular points.** If `f` is differentiable
with invertible derivative on a measurable set `s`, and almost every fibre of `f` meets `s` in a
finite set, then `∫_s |det Df(x)| • g (f x) dx = ∫ #(s ∩ f⁻¹(y)) • g(y) dy`. -/
theorem setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul (hs : MeasurableSet s)
    (hf : Measurable f) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) (hfin : ∀ᵐ y, (s ∩ f ⁻¹' {y}).Finite)
    {g : E → F} (hg : StronglyMeasurable g) :
    ∫ x in s, |(fderiv ℝ f x).det| • g (f x) = ∫ y, ((s ∩ f ⁻¹' {y}).ncard : ℝ) • g y := by
  have hJ : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_det_fderiv ℝ f))
  calc
    _ = ∫ x, g (f x) ∂(volume.restrict s).withDensity
          fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| := by
      rw [integral_withDensity_eq_integral_toReal_smul hJ
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = ∫ y, g y ∂volume.withDensity fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
      rw [← map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hf hd hdet,
        integral_map hf.aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_encard_inter_preimage_singleton hs hd hdet)
        (hfin.mono fun y hy ↦ by simpa using hy.encard_lt_top)]
      refine integral_congr_ae (hfin.mono fun y hy ↦ ?_)
      simp [← hy.cast_ncard_eq]

/-- Under the hypotheses of `TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul`,
if `|det Df(x)| • g (f x)` is integrable on `s`, then `y ↦ #(s ∩ f⁻¹(y)) • g(y)` is integrable. -/
theorem integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul (hs : MeasurableSet s)
    (hf : Measurable f) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) (hfin : ∀ᵐ y, (s ∩ f ⁻¹' {y}).Finite)
    {g : E → F} (hg : StronglyMeasurable g)
    (hint : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) s) :
    Integrable fun y ↦ ((s ∩ f ⁻¹' {y}).ncard : ℝ) • g y := by
  have hJ : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_det_fderiv ℝ f))
  have hlt : ∀ᵐ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) < ∞ :=
    hfin.mono fun y hy ↦ by simpa using hy.encard_lt_top
  have h : Integrable g (volume.withDensity fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) := by
    rw [← map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hf hd hdet,
      integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hJ
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _), comp_apply]
    exact hint
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_encard_inter_preimage_singleton hs hd hdet) hlt] at h
  refine h.congr (hfin.mono fun y hy ↦ ?_)
  simp [← hy.cast_ncard_eq]

/-- **The signed area formula.** Let `f : E → E` be differentiable with almost every fibre finite,
and let `det Df(x) • g (f x)` be integrable. Then its integral is the integral of `g` weighted by
the number of preimages at which `det Df` is positive minus the number at which it is negative.
Points with `det Df(x) = 0` contribute to neither side. -/
theorem integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul (hf : Differentiable ℝ f)
    (hfin : ∀ᵐ y, (f ⁻¹' {y}).Finite) {g : E → F} (hg : StronglyMeasurable g)
    (hint : Integrable fun x ↦ (fderiv ℝ f x).det • g (f x)) :
    ∫ x, (fderiv ℝ f x).det • g (f x) =
      ∫ y, ((({x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℝ) -
        ({x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard) • g y := by
  have hJ := measurable_det_fderiv ℝ f
  have hP : MeasurableSet {x | 0 < (fderiv ℝ f x).det} := measurableSet_lt measurable_const hJ
  have hN : MeasurableSet {x | (fderiv ℝ f x).det < 0} := measurableSet_lt hJ measurable_const
  have hfm : Measurable f := hf.continuous.measurable
  have hfinP : ∀ᵐ y, ({x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).Finite :=
    hfin.mono fun y hy ↦ hy.subset inter_subset_right
  have hfinN : ∀ᵐ y, ({x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).Finite :=
    hfin.mono fun y hy ↦ hy.subset inter_subset_right
  -- On the positive and negative parts, the integrand is `±|det Df| • g ∘ f`.
  have hintP : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x))
      {x | 0 < (fderiv ℝ f x).det} :=
    hint.integrableOn.congr_fun (fun x hx ↦ by simp [abs_of_pos hx.out]) hP
  have hintN : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x))
      {x | (fderiv ℝ f x).det < 0} :=
    hint.integrableOn.neg.congr_fun (fun x hx ↦ by simp [abs_of_neg hx.out]) hN
  calc
    _ = ∫ x in {x | 0 < (fderiv ℝ f x).det} ∪ {x | (fderiv ℝ f x).det < 0},
          (fderiv ℝ f x).det • g (f x) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hx
      simp [le_antisymm hx.1 hx.2]
    _ = (∫ x in {x | 0 < (fderiv ℝ f x).det}, |(fderiv ℝ f x).det| • g (f x)) -
          ∫ x in {x | (fderiv ℝ f x).det < 0}, |(fderiv ℝ f x).det| • g (f x) := by
      rw [setIntegral_union (disjoint_left.2 fun x hxP hxN ↦ lt_asymm hxP.out hxN.out) hN
        hint.integrableOn hint.integrableOn, sub_eq_add_neg, ← integral_neg]
      congr 1
      · exact setIntegral_congr_fun hP fun x hx ↦ by simp [abs_of_pos hx.out]
      · exact setIntegral_congr_fun hN fun x hx ↦ by simp [abs_of_neg hx.out]
    _ = (∫ y, (({x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℝ) • g y) -
          ∫ y, (({x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard : ℝ) • g y := by
      rw [setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hP hfm (fun x _ ↦ hf x)
          (fun x hx ↦ ne_of_gt hx.out) hfinP hg,
        setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hN hfm (fun x _ ↦ hf x)
          (fun x hx ↦ ne_of_lt hx.out) hfinN hg]
    _ = _ := by
      simp_rw [sub_smul]
      exact (integral_sub
        (integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hP hfm (fun x _ ↦ hf x)
          (fun x hx ↦ ne_of_gt hx.out) hfinP hg hintP)
        (integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hN hfm (fun x _ ↦ hf x)
          (fun x hx ↦ ne_of_lt hx.out) hfinN hg hintN)).symm

end TauCeti
