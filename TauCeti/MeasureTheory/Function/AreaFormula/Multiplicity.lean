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
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Data.ENat.ENNReal
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Integral.Hausdorff.FiberCardinality
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Topology.EMetricSpace.Lipschitz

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
(`TauCeti.integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul`): for a measurable
map with almost every fibre finite, a strongly measurable `g`, and `det Df • g ∘ f` integrable,

`∫ det Df(x) • g (f x) dx = ∫ (N⁺(y) - N⁻(y)) • g(y) dy`,

where `N^±(y)` is the number of preimages of `y` at which `det Df` is positive, respectively
negative. On a measurable set `s`, the weight `N⁺ - N⁻` counts only preimages in `s`; it is
`TauCeti.signedFiberCount f s`.

## Main results

* `LocallyLipschitzOn.tsum_fiber_congr_ae_set`, `LocallyLipschitzOn.tsum_fiber_congr_ae_fun`:
  almost-everywhere congruence of weighted fiber sums for locally Lipschitz maps.
* `LocallyLipschitzOn.tsum_fiber_interior_ae_eq`: a set that agrees almost everywhere with its
  interior has the same weighted fiber sums as its interior, almost everywhere.
* `TauCeti.lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv`: the weighted
  area formula with multiplicity on a measurable set of points with injective derivative.
* `LipschitzOnWith.lintegral_tsum_fiber_comparison_of_biLipschitz`: weighted area comparison for
  a Lipschitz map into an extended metric space read through a bi-Lipschitz coordinate.
* `LipschitzWith.ae_finite_inter_preimage_singleton`: a finite-volume parameter set has finite
  fibers almost everywhere.
* `TauCeti.setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`: the signed area
  formula on a measurable set, weighted by `TauCeti.signedFiberCount`.
* `LipschitzWith.integrable_signedFiberCount`: for a Lipschitz self-map, the signed fibre count of
  a finite-volume set is integrable.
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
    rw [← hcover, tsum_fiber_iUnion f g p hpd y]
    exact tsum_congr fun n ↦ hsum n y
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
    rw [← setLIntegral_eq_of_support_subset (support_tsum_fiber_subset_image f (p n) g),
      lintegral_image_eq_lintegral_normDet_fderiv_mul (hpm n)
        (fun x hx ↦ hd x (hps n hx)) (fun x hx ↦ hinj x (hps n hx)) (hpi n)]
    exact setLIntegral_congr_fun (hpm n) fun x hx ↦ by rw [hvalue x hx]
  rw [← hcover, lintegral_iUnion hpm hpd]
  simp_rw [hpiece]
  rw [← lintegral_tsum (fun n ↦ (hmeas n).aemeasurable)]
  exact lintegral_congr fun y ↦ (tsum_fiber_iUnion f g p hpd y).symm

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

omit [FiniteDimensional ℝ V] [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V]
  [BorelSpace V] in
/-- The geometric Jacobian of a `K`-Lipschitz map is bounded by `K ^ dim U`. -/
theorem normDet_fderiv_le (hf : LipschitzWith K f) (x : U) :
    (fderiv ℝ f x).normDet ≤ (K : ℝ) ^ finrank ℝ U :=
  (fderiv ℝ f x).normDet_le_norm_pow.trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) _)

/-- A finite-volume parameter set has finite fibers almost everywhere for a Lipschitz map,
with respect to Hausdorff measure of the source dimension on the target. -/
theorem ae_finite_inter_preimage_singleton (hf : LipschitzWith K f)
    (hs : NullMeasurableSet s volume) (hfinite : volume s < ⊤) :
    ∀ᵐ y ∂μHE[finrank ℝ U], (s ∩ f ⁻¹' {y}).Finite := by
  have hmeas : AEMeasurable (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞))
      μHE[finrank ℝ U] := by
    simpa only [ENNReal.tsum_set_one] using hf.aemeasurable_tsum_fiber hs
      (g := fun _ ↦ 1) measurable_const
  have hbound : (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet) ≤
      (K : ℝ≥0∞) ^ finrank ℝ U * volume s := by
    calc
      _ ≤ ∫⁻ _ in s, (K : ℝ≥0∞) ^ finrank ℝ U := by
        refine lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (hf.normDet_fderiv_le x)).trans ?_
        simp [ENNReal.ofReal_pow]
      _ = _ := by simp
  rw [hf.lintegral_normDet_fderiv_eq_lintegral_encard hs] at hbound
  have hfin := ae_lt_top' hmeas (hbound.trans_lt (ENNReal.mul_lt_top (by finiteness) hfinite)).ne
  exact hfin.mono fun y hy ↦ encard_lt_top_iff.mp (by exact_mod_cast hy)

end LipschitzWith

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

section Interior

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- If a set agrees almost everywhere with its interior, then for a map that is locally Lipschitz
on the set, the weighted fiber sums over the interior and over the set agree almost everywhere for
normalized Hausdorff measure in the source dimension. Convex sets satisfy the hypothesis, by
`Convex.addHaar_frontier` and `interior_ae_eq_of_null_frontier`. -/
theorem tsum_fiber_interior_ae_eq {f : F → Y} {s : Set F} (hf : LocallyLipschitzOn s f)
    (hs : s =ᵐ[volume] interior s) (w : F → M) :
    (fun y ↦ ∑' x : ↥(interior s ∩ f ⁻¹' {y}), w x) =ᵐ[μHE[finrank ℝ F]]
      fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x :=
  hf.tsum_fiber_congr_ae_set interior_subset subset_rfl
    (by simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using hs.symm) w

end Interior

end LocallyLipschitzOn

namespace LipschitzOnWith

variable {F X V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Weighted area comparison through a bi-Lipschitz coordinate.** Let `f` be Lipschitz on an
open set `O` with values in a set `U` of an extended metric space, and let a coordinate `j` be
`r`-Lipschitz on `U` with an `r`-Lipschitz left inverse on its image in a finite-dimensional
inner product space. If a Jacobian `J` and the Euclidean Jacobian of `j ∘ f` agree almost
everywhere on `s ⊆ O` up to the factor `r ^ d`, where `d` is the source dimension, then the
Hausdorff integral of the weighted fiber sums of `f` and the weighted integral of `J` on `s` agree
up to the factor `r ^ (d + d)`, and the weighted fiber sums are almost everywhere measurable. The
weight only needs to be almost everywhere measurable on `s`. -/
theorem lintegral_tsum_fiber_comparison_of_biLipschitz {f : F → X} {O s : Set F} {K : ℝ≥0}
    (hf : LipschitzOnWith K f O) (hO : IsOpen O) (hs : NullMeasurableSet s volume) (hsO : s ⊆ O)
    {U : Set X} {j : X → V} {i : V → X} {r : ℝ≥0}
    (hU : NullMeasurableSet U μHE[finrank ℝ F]) (hfU : MapsTo f O U)
    (hj : LipschitzOnWith r j U) (hi : LipschitzOnWith r i (j '' U)) (hij : LeftInvOn i j U)
    {w J : F → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict s))
    (hJ : ∀ᵐ x ∂volume.restrict s,
      J x ≤ (r : ℝ≥0∞) ^ finrank ℝ F * ENNReal.ofReal (fderiv ℝ (j ∘ f) x).toLinearMap.normDet ∧
      ENNReal.ofReal (fderiv ℝ (j ∘ f) x).toLinearMap.normDet ≤ (r : ℝ≥0∞) ^ finrank ℝ F * J x) :
    let d := finrank ℝ F
    AEMeasurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) μHE[d] ∧
    (∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[d]) ≤ (r : ℝ≥0∞) ^ (d + d) * ∫⁻ x in s, J x * w x ∧
    (∫⁻ x in s, J x * w x) ≤ (r : ℝ≥0∞) ^ (d + d) * ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), w x ∂μHE[d] := by
  intro d
  let k : ℝ≥0∞ := (r : ℝ≥0∞) ^ d
  -- Replace the weight by a measurable modification; both sides only change on null sets.
  let w' := hw.mk w
  have hfib : (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) =ᵐ[μHE[d]]
      fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w' x :=
    (hf.mono hsO).locallyLipschitzOn.tsum_fiber_congr_ae_fun (by
      rw [show μHE[d] = volume from InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact hw.ae_eq_mk)
  have hint : (∫⁻ x in s, J x * w x) = ∫⁻ x in s, J x * w' x :=
    lintegral_congr_ae (hw.ae_eq_mk.mono fun x hx ↦ congrArg (J x * ·) hx)
  rw [aemeasurable_congr hfib, lintegral_congr_ae hfib, hint]
  obtain ⟨g, hg, hfg⟩ := (hj.comp hf hfU).extend_finite_dimension
  let Jg := fun x ↦ ENNReal.ofReal (fderiv ℝ g x).toLinearMap.normDet
  have hArea : (∫⁻ x in s, Jg x * w' x) = ∫⁻ y, ∑' x : ↥(s ∩ g ⁻¹' {y}), w' x ∂μHE[d] :=
    hg.lintegral_normDet_fderiv_mul_eq_lintegral_tsum hs hw.measurable_mk
  obtain ⟨hameas, hN₁, hN₂⟩ := MeasureTheory.tsum_fiber_comparison_of_comp_eqOn hU hj hi hij
    (hfU.mono hsO subset_rfl) (hfg.symm.mono hsO) (hg.aemeasurable_tsum_fiber hs hw.measurable_mk)
  have hJg : ∀ᵐ x ∂volume.restrict s, J x ≤ k * Jg x ∧ Jg x ≤ k * J x := by
    filter_upwards [hJ, ae_restrict_mem₀ hs] with x hx hxs
    rwa [(hfg.eventuallyEq_of_mem (hO.mem_nhds (hsO hxs))).fderiv_eq] at hx
  have hmono {J₁ J₂ : F → ℝ≥0∞} (h : ∀ᵐ x ∂volume.restrict s, J₁ x ≤ k * J₂ x) :
      (∫⁻ x in s, J₁ x * w' x) ≤ k * ∫⁻ x in s, J₂ x * w' x := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
    rw [← mul_assoc]
    exact mul_le_mul_left hx _
  have hJ₁ := hmono (hJg.mono fun _ hx ↦ hx.1)
  have hJ₂ := hmono (hJg.mono fun _ hx ↦ hx.2)
  rw [← hArea] at hN₁ hN₂
  refine ⟨hameas, ?_, ?_⟩ <;> rw [pow_add, mul_assoc]
  · exact hN₁.trans (mul_le_mul' le_rfl hJ₂)
  · exact hJ₁.trans (mul_le_mul' le_rfl hN₂)

end LipschitzOnWith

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

/-- Finite cardinalities of fibers restricted to a measurable regular set are measurable. -/
theorem measurable_ncard_inter_preimage_singleton (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    Measurable (fun y ↦ (s ∩ f ⁻¹' {y}).ncard) := by
  simpa only [ENat.toReal_toENNReal, Nat.floor_natCast, ← Set.ncard_def] using
    (measurable_encard_inter_preimage_singleton hs hd hdet).ennreal_toReal.nat_floor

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


/-- The **signed fibre count** of `f` over `y` in `s`: the number of preimages of `y` in `s` at
which `det Df` is positive minus the number at which it is negative. The derivative is the
totalized `fderiv`, so points where `f` is not differentiable are counted by neither term, and an
infinite set of preimages counts as zero. -/
@[expose] noncomputable def signedFiberCount (f : E → E) (s : Set E) (y : E) : ℤ :=
  ((s ∩ {x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℤ) -
    (s ∩ {x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolds `TauCeti.signedFiberCount` into its positive and negative preimage counts. -/
theorem signedFiberCount_def (f : E → E) (s : Set E) (y : E) :
    signedFiberCount f s y = ((s ∩ {x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℤ) -
      (s ∩ {x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard :=
  rfl

/-- The signed fibre count over a measurable set is a measurable function of the base point. -/
theorem measurable_signedFiberCount (hs : MeasurableSet s) : Measurable (signedFiberCount f s) := by
  have hJ := measurable_det_fderiv ℝ f
  have hcount {t : Set E} (ht : MeasurableSet t) (hdet : ∀ x ∈ t, (fderiv ℝ f x).det ≠ 0) :
      Measurable fun y ↦ ((t ∩ f ⁻¹' {y}).ncard : ℤ) :=
    measurable_from_top.comp (measurable_ncard_inter_preimage_singleton ht
      (fun x hx ↦ differentiableAt_of_det_fderiv_ne_zero (hdet x hx)) hdet)
  exact (hcount (hs.inter (measurableSet_lt measurable_const hJ)) fun _ hx ↦ hx.2.out.ne').sub
    (hcount (hs.inter (measurableSet_lt hJ measurable_const)) fun _ hx ↦ hx.2.out.ne)

/-- On a measurable part `t` of `s` where `det Df` does not vanish, the hypotheses of the signed
area formula on `s` make `y ↦ #(t ∩ f⁻¹(y)) • g(y)` integrable. -/
private theorem integrable_ncard_smul_of_subset {t : Set E} (hfm : Measurable f)
    (ht : MeasurableSet t) (hts : t ⊆ s) (hdet : ∀ x ∈ t, (fderiv ℝ f x).det ≠ 0)
    (hfin : ∀ᵐ y, (s ∩ f ⁻¹' {y}).Finite) {g : E → F} (hg : StronglyMeasurable g)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s) :
    Integrable fun y ↦ ((t ∩ f ⁻¹' {y}).ncard : ℝ) • g y :=
  integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul ht hfm
    (fun x hx ↦ differentiableAt_of_det_fderiv_ne_zero (hdet x hx)) hdet
    (hfin.mono fun _ hy ↦ hy.subset (inter_subset_inter_left _ hts)) hg
    (Integrable.mono (hint.mono_set hts)
      ((continuous_abs.measurable.comp (measurable_det_fderiv ℝ f)).stronglyMeasurable.smul
        (hg.comp_measurable hfm)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [norm_smul]))

/-- Under the hypotheses of the signed area formula on a measurable set `s`, the signed fibre
count times `g` is integrable. -/
theorem integrable_signedFiberCount_smul (hfm : Measurable f) (hs : MeasurableSet s)
    (hfin : ∀ᵐ y, (s ∩ f ⁻¹' {y}).Finite) {g : E → F} (hg : StronglyMeasurable g)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s) :
    Integrable fun y ↦ (signedFiberCount f s y : ℝ) • g y := by
  have hJ := measurable_det_fderiv ℝ f
  simp_rw [signedFiberCount_def, Int.cast_sub, Int.cast_natCast, sub_smul]
  exact (integrable_ncard_smul_of_subset hfm (hs.inter (measurableSet_lt measurable_const hJ))
      inter_subset_left (fun _ hx ↦ hx.2.out.ne') hfin hg hint).sub
    (integrable_ncard_smul_of_subset hfm (hs.inter (measurableSet_lt hJ measurable_const))
      inter_subset_left (fun _ hx ↦ hx.2.out.ne) hfin hg hint)

/-- **The signed area formula on a measurable set.** Let `f : E → E` be measurable, let almost
every fibre meet the measurable set `s` in a finite set, and let `det Df(x) • g (f x)` be integrable
on `s`. Then its integral over `s` is the integral of `g` weighted by the signed fibre count of `s`.
No differentiability is assumed: the totalized derivative vanishes where `f` is not
differentiable. -/
theorem setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul
    (hfm : Measurable f) (hs : MeasurableSet s) (hfin : ∀ᵐ y, (s ∩ f ⁻¹' {y}).Finite)
    {g : E → F} (hg : StronglyMeasurable g)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s) :
    ∫ x in s, (fderiv ℝ f x).det • g (f x) = ∫ y, (signedFiberCount f s y : ℝ) • g y := by
  set P := s ∩ {x | 0 < (fderiv ℝ f x).det}
  set N := s ∩ {x | (fderiv ℝ f x).det < 0}
  have hJ := measurable_det_fderiv ℝ f
  have hP : MeasurableSet P := hs.inter (measurableSet_lt measurable_const hJ)
  have hN : MeasurableSet N := hs.inter (measurableSet_lt hJ measurable_const)
  have hPs : P ⊆ s := inter_subset_left
  have hNs : N ⊆ s := inter_subset_left
  have hPdet (x : E) (hx : x ∈ P) : (fderiv ℝ f x).det ≠ 0 := hx.2.out.ne'
  have hNdet (x : E) (hx : x ∈ N) : (fderiv ℝ f x).det ≠ 0 := hx.2.out.ne
  have hPN : Disjoint P N := disjoint_left.2 fun x (hxP : x ∈ P) (hxN : x ∈ N) ↦
    lt_asymm hxP.2.out hxN.2.out
  -- The unsigned area formula on a measurable part of `s` where `det Df` does not vanish.
  have harea {t : Set E} (ht : MeasurableSet t) (hts : t ⊆ s)
      (hdet : ∀ x ∈ t, (fderiv ℝ f x).det ≠ 0) :=
    setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul ht hfm
      (fun x hx ↦ differentiableAt_of_det_fderiv_ne_zero (hdet x hx)) hdet
      (hfin.mono fun _ hy ↦ hy.subset (inter_subset_inter_left _ hts)) hg
  -- Off `P ∪ N` the determinant vanishes.
  have hd0 : ∀ x ∈ s \ (P ∪ N), (fderiv ℝ f x).det • g (f x) = 0 := fun x hx ↦ by
    obtain hlt | h0 | hgt := lt_trichotomy (fderiv ℝ f x).det 0
    · exact absurd (Or.inr ⟨hx.1, hlt⟩) hx.2
    · rw [h0, zero_smul]
    · exact absurd (Or.inl ⟨hx.1, hgt⟩) hx.2
  have eqP : (∫ x in P, (fderiv ℝ f x).det • g (f x)) =
      ∫ x in P, |(fderiv ℝ f x).det| • g (f x) :=
    setIntegral_congr_fun hP fun x hx ↦ by rw [abs_of_pos hx.2.out]
  have eqN : (∫ x in N, (fderiv ℝ f x).det • g (f x)) =
      ∫ x in N, -(|(fderiv ℝ f x).det| • g (f x)) :=
    setIntegral_congr_fun hN fun x hx ↦ by rw [abs_of_neg hx.2.out, neg_smul, neg_neg]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs.nullMeasurableSet
      (union_subset hPs hNs) (ae_of_all _ hd0),
    setIntegral_union hPN hN
      (hint.mono_set hPs) (hint.mono_set hNs),
    eqP, eqN, integral_neg, harea hP hPs hPdet, harea hN hNs hNdet, ← sub_eq_add_neg,
    ← integral_sub (integrable_ncard_smul_of_subset hfm hP hPs hPdet hfin hg hint)
      (integrable_ncard_smul_of_subset hfm hN hNs hNdet hfin hg hint)]
  simp_rw [signedFiberCount_def, Int.cast_sub, Int.cast_natCast, sub_smul]
  rfl

/-- **The signed area formula.** Let `f : E → E` be measurable with almost every fibre finite,
and let `det Df(x) • g (f x)` be integrable. Then its integral is the integral of `g` weighted by
the number of preimages at which `det Df` is positive minus the number at which it is negative.
Points with `det Df(x) = 0`, including the points where `f` is not differentiable, contribute to
neither side. -/
theorem integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul (hfm : Measurable f)
    (hfin : ∀ᵐ y, (f ⁻¹' {y}).Finite) {g : E → F} (hg : StronglyMeasurable g)
    (hint : Integrable fun x ↦ (fderiv ℝ f x).det • g (f x)) :
    ∫ x, (fderiv ℝ f x).det • g (f x) =
      ∫ y, ((({x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℝ) -
        ({x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard) • g y := by
  simpa [signedFiberCount_def] using
    setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul hfm MeasurableSet.univ
      (by simpa using hfin) hg hint.integrableOn

end TauCeti

namespace LipschitzWith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E}
  {s : Set E} {K : ℝ≥0}

/-- For a `K`-Lipschitz self-map and a bounded strongly measurable `g`, `det Df • g ∘ f` is
integrable on every set of finite volume. -/
theorem integrableOn_det_fderiv_smul_comp_of_bound (hf : LipschitzWith K f) (hs : volume s ≠ ⊤)
    {g : E → F} (hg : StronglyMeasurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s := by
  refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ finrank ℝ E * B) hs
    ((TauCeti.measurable_det_fderiv ℝ f).stronglyMeasurable.smul
      (hg.comp_measurable hf.continuous.measurable)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hdet : |(fderiv ℝ f x).det| ≤ (K : ℝ) ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det]
    exact hf.normDet_fderiv_le x
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hdet (hB _) (norm_nonneg _) (by positivity)

/-- For a Lipschitz self-map, the signed fibre count over a measurable set of finite volume is
integrable. -/
theorem integrable_signedFiberCount (hf : LipschitzWith K f) (hs : MeasurableSet s)
    (hvol : volume s < ⊤) : Integrable fun y ↦ (TauCeti.signedFiberCount f s y : ℝ) := by
  have hfin := hf.ae_finite_inter_preimage_singleton hs.nullMeasurableSet hvol
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hfin
  simpa using TauCeti.integrable_signedFiberCount_smul hf.continuous.measurable hs hfin
    stronglyMeasurable_const (hf.integrableOn_det_fderiv_smul_comp_of_bound hvol.ne
      stronglyMeasurable_const (g := fun _ ↦ (1 : ℝ)) (B := 1) fun _ ↦ by simp)

end LipschitzWith
