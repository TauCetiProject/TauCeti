/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegerSeries
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Data.ENat.ENNReal
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.MeasureTheory.Integral.Hausdorff.FiberCardinality
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.MeasureTheory.Function.LusinN.Hausdorff

/-!
# The area formula with multiplicity

The weighted area formula integrates the geometric Jacobian on the parameter space and
sums the weights over each fiber in the target. In this formula the sums take values in `ℝ≥0∞`:
in particular an infinite fiber has infinite multiplicity, not multiplicity zero.
The target measure is normalized Euclidean Hausdorff measure.

We sum the injective area formula over measurable bi-Lipschitz pieces of the regular
locus. The remaining points have null image, by Rademacher's theorem and the null-image
result for zero Jacobians.

For a self-map `f : E → E` of a finite-dimensional inner product space, the area formula on a
null-measurable set `s` of points with invertible derivative says that `f` pushes `|det Df(x)| dx`
on `s` forward to the fibre-counting density `y ↦ #(s ∩ f⁻¹(y))`
(`TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`), giving a Bochner area formula
when almost every fibre over a point where `g` does not vanish meets `s` in a finite set, and an
integrability transfer. Splitting the measurable sets where the Jacobian is positive and negative
gives the signed area formula
(`TauCeti.integral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`): for any map `f`, an
almost everywhere strongly measurable `g`, and `det Df • g ∘ f` integrable,

`∫ det Df(x) • g (f x) dx = ∫ (N⁺(y) - N⁻(y)) • g(y) dy`,

where `N^±(y)` is the number of preimages of `y` at which `det Df` is positive, respectively
negative. Neither measurability of `f` nor finiteness of fibres is needed: on a set of points
where `det Df` does not vanish, `f` is continuous and so agrees with a measurable map, and
integrability makes almost every fibre over a point where `g` does not vanish finite. A
null-measurable set may be replaced by a measurable subset with the same volume: `f` maps the
difference, a null set of points where it is differentiable, to a null set. On a
null-measurable set `s`, the weight `N⁺ - N⁻` counts only preimages in `s`; it is
`TauCeti.signedFiberCount f s`.

## Main results

* `LipschitzWith.tsum_fiber_congr_ae`: changing a parameter set on a Lebesgue-null set
  preserves weighted fiber sums almost everywhere for normalized Hausdorff measure in the
  source dimension.
* `LocallyLipschitzOn.tsum_fiber_interior_ae_eq`: a set that agrees almost everywhere with its
  interior has the same weighted fiber sums as its interior, almost everywhere.
* `LocallyLipschitzOn.image_ae_eq_image_of_subset`: shrinking the carrier of a locally Lipschitz
  map by a null set changes its image only by a null set for normalized Hausdorff measure in the
  source dimension.
* `TauCeti.lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv`: the weighted
  area formula with multiplicity on a measurable set of points with injective derivative.
* `LipschitzOnWith.lintegral_tsum_fiber_comparison_of_biLipschitz`: weighted area comparison for
  a Lipschitz map into an extended metric space read through a bi-Lipschitz coordinate.
* `TauCeti.setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`: the signed area
  formula on a null-measurable set, weighted by `TauCeti.signedFiberCount`.
* `TauCeti.lintegral_eNorm_signedFiberCount_le_setLIntegral_eNorm_det_fderiv`: the `L¹` mass of
  the signed fibre count is at most the integral of `|det Df|`.
* `TauCeti.exists_integrable_intCast_setIntegral_mul_det_fderiv_smul_comp_eq_integral_smul`: the
  signed area formula with an integer multiplicity that is almost everywhere measurable on the
  source set and whose product with the Jacobian determinant is integrable there. It produces
  an integrable integer density on the target, for tests with values in a real normed space.
* `LipschitzOnWith.integrable_signedFiberCount`: for a self-map Lipschitz on a null-measurable
  finite-volume set, the signed fibre count of the set is integrable.
* `TauCeti.signedFiberCount_union`, `TauCeti.signedFiberCount_apply_of_injOn`: additivity of the
  signed fibre count over disjoint sets, at points with finitely many preimages in the union at
  which `det Df` does not vanish, and its value on an injective sheet.
* `TauCeti.measurable_encard_inter_preimage_singleton`,
  `TauCeti.aemeasurable_encard_inter_preimage_singleton`: fibre counts over a measurable,
  respectively null-measurable, set of regular points are measurable, respectively almost
  everywhere measurable.
* `TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`: on a set of regular points,
  `f` pushes `|det Df| dx` forward to the fibre-counting density.
* `TauCeti.setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul`: the area formula for
  lower integrals on a null-measurable set of points of differentiability, critical points
  included.
* `TauCeti.quasiMeasurePreserving_volume_restrict_of_det_fderiv_ne_zero`: on a set of regular
  points, `f` is quasi-measure-preserving, so almost-everywhere statements pull back along `f`.
* `TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul`,
  `TauCeti.integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul`: the corresponding area
  formula and integrability transfer for Bochner integrals.
* `TauCeti.ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul`: integrability
  of `|det Df| • g ∘ f` on a regular set makes almost every fibre over the support of `g` finite.
* `TauCeti.integral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`: the signed area
  formula.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.3 (the area formula).
-/

public section

open Set Function MeasureTheory Measure Module
open scoped NNReal ENNReal

namespace TauCeti

/-- Weighted fiber sums for a map with injective derivative are measurable. Such a map
need not itself be injective or globally Lipschitz. -/
theorem measurable_tsum_fiber_of_injective_fderiv
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    {f : U → V} {s : Set U} {g : U → ℝ≥0∞}
    (hs : MeasurableSet s)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hg : Measurable g) :
    Measurable (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), g x) := by
  classical
  obtain ⟨p, L, K, hpm, hpd, hcover, hp⟩ :=
    exists_partition_lipschitz_antilipschitz_of_hasFDerivWithinAt hs
      (fun x hx ↦
        (differentiableAt_of_fderiv_injective (hinj x hx)).hasFDerivAt.hasFDerivWithinAt) hinj
  have he (n : ℕ) : MeasurableEmbedding ((p n).domRestrict f) :=
    ContinuousOn.measurableEmbedding (hpm n)
      (continuousOn_iff_continuous_domRestrict.2 (hp n).1.continuous)
      (fun x hx y hy hxy ↦ congrArg Subtype.val
        ((hp n).2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy))
  rw [← hcover]
  simp_rw [tsum_fiber_iUnion f g p hpd]
  exact Measurable.tsum fun n ↦ (he n).measurable_tsum_fiber_of_domRestrict hg

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U} {g : U → ℝ≥0∞}

/-- The weighted area formula on a measurable set of points with injective derivative,
without any injectivity assumption on the parametrization itself. -/
theorem lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv
    (hs : MeasurableSet s)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hg : Measurable g) :
    ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet * g x =
      ∫⁻ y, ∑' x : ↥(s ∩ f ⁻¹' {y}), g x ∂μHE[finrank ℝ U] := by
  classical
  obtain ⟨p, L, K, hpm, hpd, hcover, hp⟩ :=
    exists_partition_lipschitz_antilipschitz_of_hasFDerivWithinAt hs
      (fun x hx ↦
        (differentiableAt_of_fderiv_injective (hinj x hx)).hasFDerivAt.hasFDerivWithinAt) hinj
  have hps (n : ℕ) : p n ⊆ s := by rw [← hcover]; exact subset_iUnion p n
  have hpi (n : ℕ) : InjOn f (p n) := fun x hx y hy hxy ↦
    congrArg Subtype.val ((hp n).2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hmeas (n : ℕ) : Measurable (fun y ↦ ∑' x : ↥(p n ∩ f ⁻¹' {y}), g x) :=
    measurable_tsum_fiber_of_injective_fderiv (hpm n)
      (fun x hx ↦ hinj x (hps n hx)) hg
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
        (fun x hx ↦ hinj x (hps n hx)) (hpi n)]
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
only on a Hausdorff-null set. Weights may take values in any additive commutative monoid
equipped with a topology. No measurability of the weight or the sets is needed. -/
theorem tsum_fiber_congr_ae {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [EMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {f : U → V} {K : ℝ≥0} (hf : LipschitzWith K f) {s t : Set U}
    (hst : s =ᵐ[volume] t) (g : U → M) :
    (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), g x) =ᵐ[μHE[finrank ℝ U]]
      fun y ↦ ∑' x : ↥(t ∩ f ⁻¹' {y}), g x :=
  ((hf.lipschitzOnWith (s := univ)).locallyLipschitzOn.hasLusinN_euclideanHausdorffMeasure
    (finrank ℝ U)).tsum_fiber_congr_ae_set (subset_univ s) (subset_univ t)
      (by rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]) g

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
    (fun x hx ↦ hinj x hx.2) hg).aemeasurable.congr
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
      (fun x hx ↦ ?_) hg]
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

namespace LocallyLipschitzOn

variable {Y M : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [AddCommMonoid M] [TopologicalSpace M]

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
  (hf.hasLusinN_euclideanHausdorffMeasure (finrank ℝ F)).tsum_fiber_congr_ae_set
    interior_subset subset_rfl
    (by simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using hs.symm) w

/-- Shrinking the carrier of a locally Lipschitz map by a null set changes its image only by a set
null for normalized Hausdorff measure in the dimension of the source. -/
theorem image_ae_eq_image_of_subset {f : F → Y} {s t : Set F} (hf : LocallyLipschitzOn s f)
    (hts : t ⊆ s) (hst : t =ᵐ[volume] s) : f '' t =ᵐ[μHE[finrank ℝ F]] f '' s := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hst
  exact (hf.hasLusinN_euclideanHausdorffMeasure _).image_ae_eq_image_of_subset hts hst

end Interior

end LocallyLipschitzOn

namespace LipschitzOnWith

variable {F X V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- The geometric Jacobian at `x` of a map that is `K`-Lipschitz on a neighbourhood of `x` is
bounded by `K ^ dim F`. -/
theorem normDet_fderiv_le {f : F → V} {U : Set F} {K : ℝ≥0} (hf : LipschitzOnWith K f U)
    {x : F} (hU : U ∈ nhds x) : (fderiv ℝ f x).normDet ≤ (K : ℝ) ^ finrank ℝ F :=
  (fderiv ℝ f x).normDet_le_norm_pow.trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitzOn ℝ hU hf) _)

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
  have hfN := (hf.mono hsO).locallyLipschitzOn.hasLusinN_euclideanHausdorffMeasure d
  have hfib : (fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w x) =ᵐ[μHE[d]]
      fun y ↦ ∑' x : ↥(s ∩ f ⁻¹' {y}), w' x :=
    hfN.tsum_fiber_congr_ae_fun (by
      simpa only [d, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using hw.ae_eq_mk)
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

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → E} {s : Set E}

/-- The number of points of a fibre of `f` lying in a measurable set `s` of points where `det Df`
does not vanish is a measurable function of the base point, with values in `ℕ∞`. -/
theorem measurable_encard_inter_preimage_singleton (hs : MeasurableSet s)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    Measurable fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  simpa only [ENNReal.tsum_set_one] using measurable_tsum_fiber_of_injective_fderiv hs
    (fun x hx ↦ ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx)).injective)
    (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const

/-- Finite cardinalities of fibers restricted to a measurable set of points where `det Df` does not
vanish are measurable. -/
theorem measurable_ncard_inter_preimage_singleton (hs : MeasurableSet s)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    Measurable (fun y ↦ (s ∩ f ⁻¹' {y}).ncard) := by
  simpa only [ENat.toReal_toENNReal, Nat.floor_natCast, ← Set.ncard_def] using
    (measurable_encard_inter_preimage_singleton hs hdet).ennreal_toReal.nat_floor

/-- The **signed fibre count** of `f` over `y` in `s`: the number of preimages of `y` in `s` at
which `det Df` is positive minus the number at which it is negative. The derivative is the
totalized `fderiv`, so for `E` finite-dimensional the points where `f` is not differentiable are
counted by neither term. (On an infinite-dimensional space the zero map has determinant `1` by
convention.) If the set of preimages in one of the two terms is infinite, that term is zero. -/
noncomputable def signedFiberCount (f : E → E) (s : Set E) (y : E) : ℤ :=
  ((s ∩ {x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℤ) -
    (s ∩ {x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolds `TauCeti.signedFiberCount` into its positive and negative preimage counts. -/
theorem signedFiberCount_def (f : E → E) (s : Set E) (y : E) :
    signedFiberCount f s y = ((s ∩ {x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℤ) -
      (s ∩ {x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard :=
  (rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The absolute signed fibre count is bounded by the cardinality of a finite fibre. -/
theorem abs_signedFiberCount_le_ncard {y : E} (hF : (s ∩ f ⁻¹' {y}).Finite) :
    |(signedFiberCount f s y : ℝ)| ≤ (s ∩ f ⁻¹' {y}).ncard := by
  have hsub (P : ℝ → Prop) :
      s ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y} ⊆ s ∩ f ⁻¹' {y} :=
    fun x hx ↦ ⟨hx.1.1, hx.2⟩
  have hdisj : Disjoint (s ∩ {x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y})
      (s ∩ {x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}) :=
    disjoint_left.2 fun _ hx hx' ↦ lt_asymm hx.1.2.out hx'.1.2.out
  have hc := (ncard_union_eq hdisj (hF.subset (hsub (0 < ·)))
    (hF.subset (hsub (· < 0)))).symm.trans_le
      (ncard_le_ncard (union_subset (hsub (0 < ·)) (hsub (· < 0))) hF)
  rw [signedFiberCount_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (abs_sub _ _).trans (by simpa using (Nat.cast_le (α := ℝ)).2 hc)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Over the whole space, the signed fibre count is the number of preimages at which `det Df` is
positive minus the number at which it is negative. -/
theorem signedFiberCount_univ (f : E → E) (y : E) :
    signedFiberCount f univ y = (({x | 0 < (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℤ) -
      ({x | (fderiv ℝ f x).det < 0} ∩ f ⁻¹' {y}).ncard := by
  simp [signedFiberCount_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The signed fibre count of the empty set vanishes. -/
theorem signedFiberCount_empty (f : E → E) (y : E) : signedFiberCount f ∅ y = 0 := by
  simp [signedFiberCount_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The signed fibre count of `s` vanishes over points outside `f '' s`. -/
@[simp]
theorem signedFiberCount_eq_zero_of_notMem_image {y : E} (hy : y ∉ f '' s) :
    signedFiberCount f s y = 0 := by
  have h (t : Set E) : s ∩ t ∩ f ⁻¹' {y} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ hy ⟨x, hx.1.1, hx.2⟩
  simp [signedFiberCount_def, h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two maps that agree on `s` have the same signed fibre count of `s` over every point `y` that is
not the image of a point of `s \ interior s` where the determinant of either derivative is nonzero:
the preimages of `y` in the interior of `s` see the same derivative for both maps, and the
remaining preimages are counted by neither map. -/
theorem signedFiberCount_eq_of_eqOn {g : E → E} (h : EqOn f g s) {y : E}
    (hyf : y ∉ f '' ((s \ interior s) ∩ {x | (fderiv ℝ f x).det ≠ 0}))
    (hyg : y ∉ g '' ((s \ interior s) ∩ {x | (fderiv ℝ g x).det ≠ 0})) :
    signedFiberCount f s y = signedFiberCount g s y := by
  have hset (P : ℝ → Prop) : s ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y} =
      s ∩ {x | P (fderiv ℝ g x).det} ∩ g ⁻¹' {y} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    by_cases hxs : x ∈ s
    · rw [← h hxs]
      by_cases hxy : f x = y
      · by_cases hxi : x ∈ interior s
        · rw [(h.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 hxi)).fderiv_eq]
        -- At a boundary preimage both determinants vanish.
        have hf0 : (fderiv ℝ f x).det = 0 := by_contra fun hx ↦ hyf ⟨x, ⟨⟨hxs, hxi⟩, hx⟩, hxy⟩
        have hg0 : (fderiv ℝ g x).det = 0 :=
          by_contra fun hx ↦ hyg ⟨x, ⟨⟨hxs, hxi⟩, hx⟩, (h hxs).symm.trans hxy⟩
        rw [hf0, hg0]
      · simp [hxy]
    · simp [hxs]
  rw [signedFiberCount_def, signedFiberCount_def, hset (0 < ·), hset (· < 0)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two sets whose fibres over `y` have the same points where `det Df` does not vanish have the same
signed fibre count over `y`. -/
theorem signedFiberCount_eq_of_regular_fiber_eq {t : Set E} {y : E}
    (h : t ∩ {x | (fderiv ℝ f x).det ≠ 0} ∩ f ⁻¹' {y} =
      s ∩ {x | (fderiv ℝ f x).det ≠ 0} ∩ f ⁻¹' {y}) :
    signedFiberCount f t y = signedFiberCount f s y := by
  have hset (P : ℝ → Prop) (hP : ∀ a, P a → a ≠ 0) :
      t ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y} = s ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y} := by
    ext x
    have hx := Set.ext_iff.1 h x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff] at hx ⊢
    exact ⟨fun ⟨⟨hxt, hPx⟩, hxy⟩ ↦ ⟨⟨(hx.1 ⟨⟨hxt, hP _ hPx⟩, hxy⟩).1.1, hPx⟩, hxy⟩,
      fun ⟨⟨hxs, hPx⟩, hxy⟩ ↦ ⟨⟨(hx.2 ⟨⟨hxs, hP _ hPx⟩, hxy⟩).1.1, hPx⟩, hxy⟩⟩
  rw [signedFiberCount_def, signedFiberCount_def, hset (0 < ·) fun _ h ↦ h.ne',
    hset (· < 0) fun _ h ↦ h.ne]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The signed fibre count is additive over disjoint sets, at a point whose fibre in the union
contains finitely many points where `det Df` does not vanish. -/
theorem signedFiberCount_union {t : Set E} (hst : Disjoint s t) {y : E}
    (hfin : ((s ∪ t) ∩ {x | (fderiv ℝ f x).det ≠ 0} ∩ f ⁻¹' {y}).Finite) :
    signedFiberCount f (s ∪ t) y = signedFiberCount f s y + signedFiberCount f t y := by
  have hcard (P : ℝ → Prop) (hP : ∀ a, P a → a ≠ 0) :
      (((s ∪ t) ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard : ℤ) =
        (s ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard +
          (t ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).ncard := by
    have hsub (u : Set E) (hu : u ⊆ s ∪ t) :
        (u ∩ {x | P (fderiv ℝ f x).det} ∩ f ⁻¹' {y}).Finite :=
      hfin.subset fun x hx ↦ ⟨⟨hu hx.1.1, hP _ hx.1.2⟩, hx.2⟩
    rw [union_inter_distrib_right, union_inter_distrib_right,
      ncard_union_eq (hst.mono (inter_subset_left.trans inter_subset_left)
        (inter_subset_left.trans inter_subset_left)) (hsub s subset_union_left)
        (hsub t subset_union_right), Nat.cast_add]
  rw [signedFiberCount_def, signedFiberCount_def, signedFiberCount_def,
    hcard (0 < ·) fun _ h ↦ h.ne', hcard (· < 0) fun _ h ↦ h.ne]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a set where `f` is injective, the signed fibre count at the image of a point `x` of the set
is the sign of `det Df(x)`. -/
@[simp]
theorem signedFiberCount_apply_of_injOn (hinj : InjOn f s) {x : E} (hx : x ∈ s) :
    signedFiberCount f s (f x) = SignType.sign (fderiv ℝ f x).det := by
  have hcard (P : ℝ → Prop) [Decidable (P (fderiv ℝ f x).det)] :
      ((s ∩ {z | P (fderiv ℝ f z).det} ∩ f ⁻¹' {f x}).ncard : ℤ) =
        if P (fderiv ℝ f x).det then 1 else 0 := by
    have hsub : s ∩ {z | P (fderiv ℝ f z).det} ∩ f ⁻¹' {f x} ⊆ {x} :=
      fun z hz ↦ hinj hz.1.1 hx hz.2
    split_ifs with hP
    · rw [Subset.antisymm hsub (singleton_subset_iff.2 ⟨⟨hx, hP⟩, rfl⟩), ncard_singleton,
        Nat.cast_one]
    · rw [eq_empty_of_forall_notMem fun z hz ↦ hP (mem_singleton_iff.1 (hsub hz) ▸ hz.1.2),
        ncard_empty, Nat.cast_zero]
  rw [signedFiberCount_def, hcard (0 < ·), hcard (· < 0)]
  rcases lt_trichotomy (fderiv ℝ f x).det 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- The signed fibre count over a measurable set is a measurable function of the base point. -/
theorem measurable_signedFiberCount (hs : MeasurableSet s) : Measurable (signedFiberCount f s) := by
  have hJ := measurable_det_fderiv ℝ f
  have hcount {t : Set E} (ht : MeasurableSet t) (hdet : ∀ x ∈ t, (fderiv ℝ f x).det ≠ 0) :
      Measurable fun y ↦ ((t ∩ f ⁻¹' {y}).ncard : ℤ) :=
    Measurable.of_discrete.comp (measurable_ncard_inter_preimage_singleton ht hdet)
  rw [funext (signedFiberCount_def f s)]
  exact (hcount (hs.inter (measurableSet_lt measurable_const hJ)) fun _ hx ↦ hx.2.out.ne').sub
    (hcount (hs.inter (measurableSet_lt hJ measurable_const)) fun _ hx ↦ hx.2.out.ne)

end NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E}
  {s : Set E}

omit [FiniteDimensional ℝ E] in
/-- A map that is differentiable at every point of a measurable set `s` agrees on `s` with a
measurable map. -/
private theorem exists_measurable_eqOn_of_differentiableAt (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) : ∃ f' : E → E, Measurable f' ∧ EqOn f f' s := by
  classical
  exact ⟨s.piecewise f 0, ContinuousOn.measurable_piecewise
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) continuousOn_const hs,
    fun x hx ↦ (piecewise_eq_of_mem _ _ _ hx).symm⟩

/-- A map that is differentiable at every point of a null-measurable set `s` is almost everywhere
measurable for every measure absolutely continuous with respect to the restriction of `volume` to
`s`. -/
private theorem aemeasurable_of_differentiableAt (hs : NullMeasurableSet s volume)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) {μ : Measure E} (hμ : μ ≪ volume.restrict s) :
    AEMeasurable f μ :=
  (ContinuousOn.aemeasurable₀ (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) hs).mono_ac hμ

/-- A null-measurable set `s` contains a measurable set `t` almost everywhere equal to it whose
fibres of `f` agree with those of `s` at the points where `det Df` does not vanish, over almost
every point: `f` is differentiable at these points, so it maps the null ones in `s \ t` to a null
set. -/
private theorem exists_measurableSet_subset_fiber_ae_eq (hs : NullMeasurableSet s volume) :
    ∃ t ⊆ s, MeasurableSet t ∧ t =ᵐ[volume] s ∧ ∀ᵐ y,
      t ∩ {x | (fderiv ℝ f x).det ≠ 0} ∩ f ⁻¹' {y} =
        s ∩ {x | (fderiv ℝ f x).det ≠ 0} ∩ f ⁻¹' {y} := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  refine ⟨t, hts, ht, hst, ?_⟩
  have hnull : volume (f '' ((s \ t) ∩ {x | (fderiv ℝ f x).det ≠ 0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x hx ↦ (differentiableAt_of_det_fderiv_ne_zero hx.2).differentiableWithinAt)
      (measure_mono_null inter_subset_left (ae_eq_set.1 hst).2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
  refine Subset.antisymm (inter_subset_inter_left _ (inter_subset_inter_left _ hts)) ?_
  refine fun x hx ↦ ⟨⟨by_contra fun hxt ↦ hy ⟨x, ⟨⟨hx.1.1, hxt⟩, hx.1.2⟩, hx.2⟩, hx.1.2⟩, hx.2⟩

/-- On a null-measurable set `s` of points where `det Df` does not vanish, there is a measurable
`t ⊆ s` with the same restricted volume and, over almost every point, the same fibres. -/
private theorem exists_measurableSet_subset_fiber_ae_eq_of_det_ne_zero
    (hs : NullMeasurableSet s volume) (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    ∃ t ⊆ s, MeasurableSet t ∧ volume.restrict t = volume.restrict s ∧
      ∀ᵐ y, t ∩ f ⁻¹' {y} = s ∩ f ⁻¹' {y} := by
  obtain ⟨t, hts, ht, hst, hfib⟩ := exists_measurableSet_subset_fiber_ae_eq (f := f) hs
  rw [inter_eq_left.2 (show s ⊆ {x | (fderiv ℝ f x).det ≠ 0} from hdet),
    inter_eq_left.2 (show t ⊆ {x | (fderiv ℝ f x).det ≠ 0} from fun x hx ↦ hdet x (hts hx))] at hfib
  exact ⟨t, hts, ht, restrict_congr_set hst, hfib⟩

/-- The number of points of a fibre of `f` lying in a null-measurable set `s` of points where
`det Df` does not vanish is an almost everywhere measurable function of the base point, with values
in `ℕ∞`. It is the density of `TauCeti.map_withDensity_abs_det_fderiv_eq_withDensity_encard`. -/
theorem aemeasurable_encard_inter_preimage_singleton (hs : NullMeasurableSet s volume)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    AEMeasurable fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  obtain ⟨t, hts, ht, -, hfib⟩ := exists_measurableSet_subset_fiber_ae_eq_of_det_ne_zero hs hdet
  exact (measurable_encard_inter_preimage_singleton ht fun x hx ↦ hdet x (hts hx)
    ).aemeasurable.congr (hfib.mono fun y hy ↦ by simp only [hy])

/-- **The pushforward of the Jacobian measure counts preimages.** On a null-measurable set `s` of
points where `det Df` does not vanish, `f` pushes the measure `|det Df(x)| dx` on `s` forward to
the measure with density `y ↦ #(s ∩ f⁻¹(y))`, an extended natural number. This is the
non-injective form of `MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar`. -/
theorem map_withDensity_abs_det_fderiv_eq_withDensity_encard (hs : NullMeasurableSet s volume)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    ((volume.restrict s).withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|).map f =
      volume.withDensity fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  -- Replace `s` by a measurable subset with the same restricted volume and almost the same fibres.
  obtain ⟨t, hts, ht, hrt, hfib⟩ := exists_measurableSet_subset_fiber_ae_eq_of_det_ne_zero hs hdet
  have hρ : (fun y ↦ ((t ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) =ᵐ[volume]
      fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := hfib.mono fun y hy ↦ by simp only [hy]
  rw [← hrt, ← withDensity_congr_ae hρ]
  replace hdet (x : E) (hx : x ∈ t) := hdet x (hts hx)
  have hd (x : E) (hx : x ∈ t) := differentiableAt_of_det_fderiv_ne_zero (hdet x hx)
  -- `f` agrees on `t` with the measurable map `f'`, so it may be replaced by `f'` in the
  -- pushforward of a measure concentrated on `t`.
  obtain ⟨f', hf, hff'⟩ := exists_measurable_eqOn_of_differentiableAt ht hd
  rw [Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_forall_mem ht hff'))]
  ext B hB
  have h := lintegral_normDet_fderiv_mul_eq_lintegral_tsum_of_injective_fderiv ht
    (fun x hx ↦ ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hdet x hx)).injective)
    ((measurable_one.indicator hB).comp hf)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h
  rw [map_apply hf hB, withDensity_apply _ (hf hB), withDensity_apply _ hB,
    ← lintegral_indicator (hf hB), ← lintegral_indicator hB]
  calc
    _ = ∫⁻ x in t, ENNReal.ofReal (fderiv ℝ f x).normDet * (B.indicator 1 ∘ f') x := by
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : f' x ∈ B <;>
        simp [hx, LinearMap.normDet_eq_abs_det, indicator_of_mem, indicator_of_notMem]
    _ = _ := h
    _ = _ := by
      refine lintegral_congr fun y ↦ ?_
      have e : ∀ x : ↥(t ∩ f ⁻¹' {y}), (B.indicator (1 : E → ℝ≥0∞) ∘ f') x = B.indicator 1 y :=
        fun x ↦ by rw [comp_apply, ← hff' x.property.1, x.property.2]
      simp_rw [e, ENNReal.tsum_set_const]
      by_cases hy : y ∈ B <;> simp [hy]

/-- On a null-measurable set `s` of points where `det Df` does not vanish, `f` is
quasi-measure-preserving from the restriction of `volume` to `s` to `volume`: it is almost
everywhere measurable there, and the preimage under `f` of a `volume`-null set is null for the
restriction of `volume` to `s`. So almost-everywhere statements on the target pull back along `f`
(`MeasureTheory.Measure.QuasiMeasurePreserving.ae`). The map `f` need be neither measurable nor
injective. -/
theorem quasiMeasurePreserving_volume_restrict_of_det_fderiv_ne_zero
    (hs : NullMeasurableSet s volume) (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    QuasiMeasurePreserving f (volume.restrict s) volume := by
  have hd (x : E) (hx : x ∈ s) := differentiableAt_of_det_fderiv_ne_zero (hdet x hx)
  have hJ : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_det_fderiv ℝ f))
  refine ⟨aemeasurable_of_differentiableAt hs hd .rfl, ((withDensity_absolutelyContinuous'
    hJ.aemeasurable ((ae_restrict_mem₀ hs).mono fun x hx ↦ by simpa using hdet x hx)
      ).map_of_aemeasurable
        (aemeasurable_of_differentiableAt hs hd (withDensity_absolutelyContinuous _ _))).trans ?_⟩
  rw [map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hdet]
  exact withDensity_absolutelyContinuous _ _

/-- **The area formula with multiplicity for lower integrals.** If `f` is differentiable at every
point of a null-measurable set `s`, then
`∫⁻_s |det Df(x)| g(f x) dx = ∫⁻ #(s ∩ f⁻¹(y)) g(y) dy` for every almost everywhere measurable
`g ≥ 0`. The derivative may be singular: the critical points of `f` in `s` contribute nothing to the
left side, and by Sard's theorem their images are null. -/
theorem setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul
    (hs : NullMeasurableSet s volume) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) {g : E → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) =
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) * g y := by
  have hJ : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_det_fderiv ℝ f))
  set R := {x | (fderiv ℝ f x).det ≠ 0}
  have hR : MeasurableSet R :=
    (measurableSet_eq_fun (measurable_det_fderiv ℝ f) measurable_const).compl
  have hsR : NullMeasurableSet (s ∩ R) volume := hs.inter hR.nullMeasurableSet
  have hdet (x : E) (hx : x ∈ s ∩ R) : (fderiv ℝ f x).det ≠ 0 := hx.2
  -- The image of the critical points is null, so almost every fibre consists of regular points.
  have hcrit : volume (f '' (s \ R)) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx ↦ (hd x hx.1).hasFDerivAt.hasFDerivWithinAt) fun x hx ↦ not_not.1 hx.2
  have hfib : ∀ᵐ y, (s ∩ R) ∩ f ⁻¹' {y} = s ∩ f ⁻¹' {y} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcrit] with y hy
    refine Subset.antisymm (inter_subset_inter_left _ inter_subset_left) fun x hx ↦
      ⟨⟨hx.1, by_contra fun hxR ↦ hy ⟨x, ⟨hx.1, hxR⟩, hx.2⟩⟩, hx.2⟩
  have hmap := map_withDensity_abs_det_fderiv_eq_withDensity_encard hsR hdet
  have hfm : AEMeasurable f ((volume.restrict (s ∩ R)).withDensity
      fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|) :=
    (quasiMeasurePreserving_volume_restrict_of_det_fderiv_ne_zero hsR hdet).aemeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hgm := hg.mono_ac (withDensity_absolutelyContinuous volume
    fun y ↦ (((s ∩ R) ∩ f ⁻¹' {y}).encard : ℝ≥0∞))
  calc
    _ = ∫⁻ x in s ∩ R, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) := by
      rw [← lintegral_inter_add_sdiff _ s hR, setLIntegral_eq_zero₀
        (hs.diff hR.nullMeasurableSet) fun x hx ↦ ?_, add_zero]
      have h0 : (fderiv ℝ f x).det = 0 := not_not.1 hx.2
      simp [h0]
    _ = ∫⁻ x, g (f x) ∂(volume.restrict (s ∩ R)).withDensity
          fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
      (lintegral_withDensity_eq_lintegral_mul_non_measurable _ hJ
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _).symm
    _ = ∫⁻ y, (((s ∩ R) ∩ f ⁻¹' {y}).encard : ℝ≥0∞) * g y := by
      rw [← hmap] at hgm
      rw [← lintegral_map' hgm hfm, hmap, lintegral_withDensity_eq_lintegral_mul₀
        (aemeasurable_encard_inter_preimage_singleton hsR hdet) hg]
      simp only [Pi.mul_apply]
    _ = _ := lintegral_congr_ae (hfib.mono fun y hy ↦ by simp only [hy])

/-- On a null-measurable set `s` of points where `det Df` does not vanish, if `|det Df| • g ∘ f`
is integrable on `s`, then the integral of the fibre count of `s` times `‖g‖ₑ` is finite. -/
private theorem lintegral_encard_mul_enorm_lt_top (hs : NullMeasurableSet s volume)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) s) :
    ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) * ‖g y‖ₑ < ∞ := by
  have hd (x : E) (hx : x ∈ s) := differentiableAt_of_det_fderiv_ne_zero (hdet x hx)
  have hJ : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_det_fderiv ℝ f))
  -- `g` is integrable against the fibre-counting density, the pushforward of `|det Df| dx`.
  have hg' := hg.mono_ac (withDensity_absolutelyContinuous volume
    fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞))
  have hgi : Integrable g (volume.withDensity fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) := by
    rw [← map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hdet] at hg' ⊢
    rw [integrable_map_measure hg'
        (aemeasurable_of_differentiableAt hs hd (withDensity_absolutelyContinuous _ _)),
      integrable_withDensity_iff_integrable_smul' hJ
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (abs_nonneg _), comp_apply]
    exact hint
  have hfi := hgi.hasFiniteIntegral
  rwa [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
    (aemeasurable_encard_inter_preimage_singleton hs hdet) hg.eNorm] at hfi

/-- **The area formula with multiplicity on a set of regular points.** If `det Df` does not vanish
on a null-measurable set `s`, and almost every fibre of `f` over a point where `g` does not
vanish meets `s` in a finite set, then
`∫_s |det Df(x)| • g (f x) dx = ∫ #(s ∩ f⁻¹(y)) • g(y) dy`. The finiteness hypothesis holds when
`|det Df| • g ∘ f` is integrable on `s`
(`TauCeti.ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul`). -/
theorem setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul
    (hs : NullMeasurableSet s volume)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hfin : ∀ᵐ y, g y ≠ 0 → (s ∩ f ⁻¹' {y}).Finite) :
    ∫ x in s, |(fderiv ℝ f x).det| • g (f x) = ∫ y, ((s ∩ f ⁻¹' {y}).ncard : ℝ) • g y := by
  have hd (x : E) (hx : x ∈ s) := differentiableAt_of_det_fderiv_ne_zero (hdet x hx)
  have hJ : Measurable fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_det_fderiv ℝ f))
  set ρ : E → ℝ≥0∞ := fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) with hρdef
  have hρ : AEMeasurable ρ := aemeasurable_encard_inter_preimage_singleton hs hdet
  have hg' := hg.mono_ac (withDensity_absolutelyContinuous volume ρ)
  rw [← map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hdet] at hg'
  -- The fibres over the set `A` where the count is finite are finite, and `g` vanishes almost
  -- everywhere off `A`.
  set A := {y | ρ y < ∞}
  have hA : NullMeasurableSet A volume := nullMeasurableSet_lt hρ aemeasurable_const
  have hfinA {y : E} (hy : y ∈ A) : (s ∩ f ⁻¹' {y}).Finite :=
    encard_lt_top_iff.1 (ENat.toENNReal_lt_top.1 hy.out)
  have hgA : ∀ᵐ y, y ∉ A → g y = 0 := hfin.mono fun y hy hyA ↦ by_contra fun hgy ↦
    hyA (show ρ y < ∞ by simpa [hρdef] using (hy hgy).encard_lt_top)
  calc
    -- Push `|det Df| dx` on `s` forward to the fibre-counting density.
    _ = ∫ x, g (f x) ∂(volume.restrict s).withDensity
          fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| := by
      rw [integral_withDensity_eq_integral_toReal_smul hJ
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
    _ = ∫ y, g y ∂volume.withDensity ρ := by
      rw [← map_withDensity_abs_det_fderiv_eq_withDensity_encard hs hdet,
        integral_map (aemeasurable_of_differentiableAt hs hd (withDensity_absolutelyContinuous _ _))
          hg']
    -- Restrict to `A`, where the density is the finite fibre count.
    _ = ∫ y in A, (ρ y).toReal • g y := by
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
          ((withDensity_absolutelyContinuous _ _).ae_le hgA),
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀' _ hρ.restrict
          (ae_restrict_mem₀ hA) _]
    _ = ∫ y in A, ((s ∩ f ⁻¹' {y}).ncard : ℝ) • g y :=
      setIntegral_congr_fun₀ hA fun y hy ↦ by simp [hρdef, ← (hfinA hy).cast_ncard_eq]
    _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero (hgA.mono fun y hy hyA ↦ by
      rw [hy hyA, smul_zero])

/-- On a null-measurable set `s` of points where `det Df` does not vanish, if
`|det Df(x)| • g (f x)` is integrable on `s`, then `y ↦ #(s ∩ f⁻¹(y)) • g(y)` is integrable. -/
theorem integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul (hs : NullMeasurableSet s volume)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) s) :
    Integrable fun y ↦ ((s ∩ f ⁻¹' {y}).ncard : ℝ) • g y := by
  -- The finite count is at most the extended count, so `#(s ∩ f⁻¹(y)) • g` is dominated by the
  -- integrable `#(s ∩ f⁻¹(y)) * ‖g‖`, counted in `ℕ∞`.
  have hn : AEMeasurable fun y ↦ ((s ∩ f ⁻¹' {y}).ncard : ℝ) := by
    simpa only [ENat.toReal_toENNReal, ← Set.ncard_def] using
      (aemeasurable_encard_inter_preimage_singleton hs hdet).ennreal_toReal
  refine ⟨hn.aestronglyMeasurable.smul hg, lt_of_le_of_lt (lintegral_mono fun y ↦ ?_)
      (lintegral_encard_mul_enorm_lt_top hs hdet hg hint)⟩
  rw [eNorm_smul, Real.eNorm_natCast]
  gcongr
  exact ENat.toENNReal_le.2 (ENat.natCast_toNat_le_self _)

/-- On a null-measurable set `s` of points where `det Df` does not vanish, if `|det Df| • g ∘ f`
is integrable on `s`, then almost every fibre over a point where `g` does not vanish meets `s` in a
finite set. -/
theorem ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul
    (hs : NullMeasurableSet s volume) (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0)
    {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) s) :
    ∀ᵐ y, g y ≠ 0 → (s ∩ f ⁻¹' {y}).Finite := by
  -- The integrand `#(s ∩ f⁻¹(y)) * ‖g y‖ₑ` has finite integral, so it is finite almost everywhere.
  filter_upwards [ae_lt_top' ((aemeasurable_encard_inter_preimage_singleton hs hdet).mul
    hg.eNorm) (lintegral_encard_mul_enorm_lt_top hs hdet hg hint).ne] with y hy hgy
  exact encard_lt_top_iff.mp
    (ENat.toENNReal_lt_top.1 (ENNReal.lt_top_of_mul_ne_top_left hy.ne (eNorm_ne_zero.2 hgy)))

/-- If the points of `s` outside its interior form a null set, then two maps agreeing on `s` have
almost everywhere the same signed fibre count of `s`: the counts can differ only over the images of
the points of `s \ interior s` where a determinant is nonzero, and these images are null because
the maps are differentiable there. -/
theorem signedFiberCount_ae_eq_of_eqOn {g : E → E} (hfr : volume (s \ interior s) = 0)
    (h : EqOn f g s) : signedFiberCount f s =ᵐ[volume] signedFiberCount g s := by
  have hnull (φ : E → E) :
      volume (φ '' ((s \ interior s) ∩ {x | (fderiv ℝ φ x).det ≠ 0})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun x hx ↦ (differentiableAt_of_det_fderiv_ne_zero hx.2).differentiableWithinAt)
      (measure_mono_null inter_subset_left hfr)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull f),
    measure_eq_zero_iff_ae_notMem.1 (hnull g)] with y hyf hyg
  exact signedFiberCount_eq_of_eqOn h hyf hyg

/-- The signed fibre count over a null-measurable set is an almost everywhere measurable function of
the base point. -/
theorem aemeasurable_signedFiberCount (hs : NullMeasurableSet s volume) :
    AEMeasurable (signedFiberCount f s) := by
  obtain ⟨t, -, ht, -, hfib⟩ := exists_measurableSet_subset_fiber_ae_eq (f := f) hs
  exact (measurable_signedFiberCount ht).aemeasurable.congr
    (hfib.mono fun _ hy ↦ signedFiberCount_eq_of_regular_fiber_eq hy)

/-- The signed area formula on a null-measurable set `s`, together with the integrability of the
signed fibre count times `g`. -/
private theorem setIntegral_eq_integral_signedFiberCount_smul_and_integrable
    (hs : NullMeasurableSet s volume) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s) :
    ∫ x in s, (fderiv ℝ f x).det • g (f x) = ∫ y, (signedFiberCount f s y : ℝ) • g y ∧
      Integrable fun y ↦ (signedFiberCount f s y : ℝ) • g y := by
  set P := s ∩ {x | 0 < (fderiv ℝ f x).det} with hPdef
  set N := s ∩ {x | (fderiv ℝ f x).det < 0} with hNdef
  have hJ := measurable_det_fderiv ℝ f
  have hP := hs.inter (measurableSet_lt (measurable_const (a := 0)) hJ).nullMeasurableSet
  have hN := hs.inter (measurableSet_lt hJ (measurable_const (a := 0))).nullMeasurableSet
  have hPN : Disjoint P N := disjoint_left.2 fun x hxP hxN ↦ lt_asymm hxP.2.out hxN.2.out
  -- On `P` and `N` the integrand is `±|det Df| • g ∘ f`.
  have hPa : EqOn (fun x ↦ (fderiv ℝ f x).det • g (f x))
      (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) P := fun x hx ↦ by
    dsimp only
    rw [abs_of_pos hx.2.out]
  have hNa : EqOn (fun x ↦ (fderiv ℝ f x).det • g (f x))
      (fun x ↦ -(|(fderiv ℝ f x).det| • g (f x))) N := fun x hx ↦ by
    dsimp only
    rw [abs_of_neg hx.2.out, neg_smul, neg_neg]
  have hPi' := (hint.mono_set inter_subset_left).congr_fun_ae ((ae_restrict_mem₀ hP).mono hPa)
  have hNi' : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • g (f x)) N := by
    simpa using ((hint.mono_set inter_subset_left).congr_fun_ae
      ((ae_restrict_mem₀ hN).mono hNa)).neg
  have hPdet (x : E) (hx : x ∈ P) := hx.2.out.ne'
  have hNdet (x : E) (hx : x ∈ N) := hx.2.out.ne
  have hPi := integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hP hPdet hg hPi'
  have hNi := integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul hN hNdet hg hNi'
  -- The signed weight is the difference of the unsigned weights of `P` and `N`.
  have hw : (fun y ↦ (signedFiberCount f s y : ℝ) • g y) =
      fun y ↦ ((P ∩ f ⁻¹' {y}).ncard : ℝ) • g y - ((N ∩ f ⁻¹' {y}).ncard : ℝ) • g y := by
    simp_rw [signedFiberCount_def, ← hPdef, ← hNdef, Int.cast_sub, Int.cast_natCast, sub_smul]
  rw [hw]
  refine ⟨?_, hPi.sub hNi⟩
  calc
    -- Off `P ∪ N` the determinant vanishes.
    _ = ∫ x in P ∪ N, (fderiv ℝ f x).det • g (f x) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs
        (union_subset inter_subset_left inter_subset_left) (ae_of_all _ fun x hx ↦ ?_)
      obtain hlt | h0 | hgt := lt_trichotomy (fderiv ℝ f x).det 0
      · exact absurd (Or.inr ⟨hx.1, hlt⟩) hx.2
      · rw [h0, zero_smul]
      · exact absurd (Or.inl ⟨hx.1, hgt⟩) hx.2
    _ = (∫ x in P, |(fderiv ℝ f x).det| • g (f x)) -
          ∫ x in N, |(fderiv ℝ f x).det| • g (f x) := by
      rw [setIntegral_union₀ hPN.aedisjoint hN (hint.mono_set inter_subset_left)
        (hint.mono_set inter_subset_left), setIntegral_congr_fun₀ hP hPa,
        setIntegral_congr_fun₀ hN hNa, integral_neg, sub_eq_add_neg]
    -- The unsigned area formula on each part.
    _ = _ := by
      rw [setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hP hPdet hg
          (ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul hP hPdet hg hPi'),
        setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hN hNdet hg
          (ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul hN hNdet hg hNi'),
        integral_sub hPi hNi]

/-- Under the hypotheses of the signed area formula on a null-measurable set `s`, the signed fibre
count times `g` is integrable. -/
theorem integrable_signedFiberCount_smul (hs : NullMeasurableSet s volume) {g : E → F}
    (hg : AEStronglyMeasurable g volume)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s) :
    Integrable fun y ↦ (signedFiberCount f s y : ℝ) • g y :=
  (setIntegral_eq_integral_signedFiberCount_smul_and_integrable hs hg hint).2

/-- **The signed area formula on a null-measurable set.** Let `f : E → E` be any map, let
`g : E → F` be almost everywhere strongly measurable for `volume`, and let `det Df(x) • g (f x)` be
integrable on the null-measurable set `s`. Then its integral over `s` is the integral of `g`
weighted by the signed fibre count of `s`. Neither measurability nor
differentiability of `f`, nor finiteness of fibres, is assumed: the totalized derivative vanishes
where `f` is not differentiable. -/
theorem setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul
    (hs : NullMeasurableSet s volume) {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s) :
    ∫ x in s, (fderiv ℝ f x).det • g (f x) = ∫ y, (signedFiberCount f s y : ℝ) • g y :=
  (setIntegral_eq_integral_signedFiberCount_smul_and_integrable hs hg hint).1

/-- **The signed area formula.** Let `f : E → E` be any map, let `g : E → F` be almost everywhere
strongly measurable for `volume`, and let `det Df(x) • g (f x)` be integrable. Then its integral
is the integral of `g` weighted by the signed fibre count of the whole space
(`TauCeti.signedFiberCount_univ`): the number of preimages at which `det Df` is positive minus the
number at which it is negative. Points with `det Df(x) = 0`, including the points
where `f` is not differentiable, contribute to neither side. -/
theorem integral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul
    {g : E → F} (hg : AEStronglyMeasurable g volume)
    (hint : Integrable fun x ↦ (fderiv ℝ f x).det • g (f x)) :
    ∫ x, (fderiv ℝ f x).det • g (f x) = ∫ y, (signedFiberCount f univ y : ℝ) • g y := by
  rw [← setIntegral_univ]
  exact setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul nullMeasurableSet_univ hg
    hint.integrableOn

/-- The total mass of the signed fibre count is at most the integral of the absolute
Jacobian determinant. Cancellation between oppositely oriented sheets can decrease the mass. -/
theorem lintegral_eNorm_signedFiberCount_le_setLIntegral_eNorm_det_fderiv {S : Set E}
    (hS : NullMeasurableSet S volume) :
    ∫⁻ y, ‖(signedFiberCount f S y : ℝ)‖ₑ ≤ ∫⁻ x in S, ‖(fderiv ℝ f x).det‖ₑ := by
  by_cases hfinite : (∫⁻ x in S, ‖(fderiv ℝ f x).det‖ₑ) = ∞
  · simp [hfinite]
  have hd : IntegrableOn (fun x ↦ (fderiv ℝ f x).det) S :=
    ⟨(measurable_det_fderiv ℝ f).aestronglyMeasurable, lt_top_iff_ne_top.2 hfinite⟩
  let A := S ∩ {x | (fderiv ℝ f x).det ≠ 0}
  have hA : NullMeasurableSet A volume := hS.inter
    (measurableSet_eq_fun (measurable_det_fderiv ℝ f) measurable_const).compl.nullMeasurableSet
  have hAS : A ⊆ S := inter_subset_left
  have ha (x : E) (hx : x ∈ A) : (fderiv ℝ f x).det ≠ 0 := hx.2
  have hi : IntegrableOn (fun x ↦ |(fderiv ℝ f x).det| • (1 : ℝ)) A := by
    simpa [Real.norm_eq_abs] using IntegrableOn.mono_set hd.norm hAS
  have hfin := ae_finite_inter_preimage_singleton_of_integrableOn_abs_det_fderiv_smul
    hA ha (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const hi
  have hn := integrable_ncard_smul_of_integrableOn_abs_det_fderiv_smul
    hA ha aestronglyMeasurable_const hi
  have he := setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul
    hA ha aestronglyMeasurable_const hfin
  simp only [smul_eq_mul, mul_one] at hn he
  have hsigned : Integrable (fun y ↦ (signedFiberCount f S y : ℝ)) := by
    simpa only [smul_eq_mul, mul_one] using integrable_signedFiberCount_smul
      hS (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (by simpa)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hsigned,
    ← ofReal_integral_norm_eq_lintegral_eNorm hd]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ y, ((A ∩ f ⁻¹' {y}).ncard : ℝ) := by
      refine integral_mono_ae hsigned.norm hn (hfin.mono fun y hy ↦ ?_)
      have hreg : signedFiberCount f A y = signedFiberCount f S y :=
        signedFiberCount_eq_of_regular_fiber_eq (by simp [A, inter_assoc])
      dsimp only
      rw [Real.norm_eq_abs, ← hreg]
      exact abs_signedFiberCount_le_ncard (hy one_ne_zero)
    _ = ∫ x in A, ‖(fderiv ℝ f x).det‖ := by simpa [Real.norm_eq_abs] using he.symm
    _ ≤ _ := setIntegral_mono_set hd.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      (ae_of_all _ fun _ hx ↦ hx.1)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem nullMeasurableSet_int_levels {μ : Measure E} {S : Set E}
    (hS : NullMeasurableSet S μ) {m : E → ℤ} (hm : AEMeasurable m (μ.restrict S)) :
    (∀ i : ℤ, NullMeasurableSet (S ∩ m ⁻¹' {i}) μ) ∧
      Pairwise (AEDisjoint μ on fun i : ℤ ↦ S ∩ m ⁻¹' {i}) ∧
      (⋃ i : ℤ, S ∩ m ⁻¹' {i}) = S := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ((pairwise_disjoint_fiber m hij).mono
    inter_subset_right inter_subset_right).aedisjoint, ?_⟩
  · rw [inter_comm]
    exact (nullMeasurableSet_restrict hS).1
      (hm.nullMeasurableSet_preimage (measurableSet_singleton i))
  · rw [← inter_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, inter_univ]

/-- Multiplying an integrable weighted Jacobian by a bounded function of `f` keeps it integrable.
No measurability of `f` is needed: `f` is quasi-measure-preserving on the regular points of `S`,
and the product vanishes at the others. -/
private theorem integrableOn_mul_det_fderiv_smul_comp {S : Set E}
    (hS : NullMeasurableSet S volume)
    {a : E → ℝ} (ha : IntegrableOn (fun x ↦ a x * (fderiv ℝ f x).det) S)
    {g : E → F} (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ᵐ y, ‖g y‖ ≤ C) :
    IntegrableOn (fun x ↦ (a x * (fderiv ℝ f x).det) • g (f x)) S := by
  have hq := quasiMeasurePreserving_volume_restrict_of_det_fderiv_ne_zero (f := f)
    (s := S ∩ {x | (fderiv ℝ f x).det ≠ 0}) (hS.inter (measurableSet_eq_fun
      (measurable_det_fderiv ℝ f) measurable_const).compl.nullMeasurableSet) fun _ hx ↦ hx.2
  have hreg : IntegrableOn (fun x ↦ (a x * (fderiv ℝ f x).det) • g (f x))
      (S ∩ {x | (fderiv ℝ f x).det ≠ 0}) :=
    (ha.mono_set inter_subset_left).smul_bdd C (hg.comp_quasiMeasurePreserving hq) (hq.ae hC)
  refine hreg.of_ae_sdiff_eq_zero hS (.of_forall fun x hx ↦ ?_)
  have hx0 : (fderiv ℝ f x).det = 0 := not_not.1 fun h ↦ hx.2 ⟨hx.1, h⟩
  rw [hx0, mul_zero, zero_smul]

private theorem tsum_lintegral_eNorm_mul_signedFiberCount_level_ne_top
    {f : E → E} {S : Set E} (hS : NullMeasurableSet S volume) {m : E → ℤ}
    (hm : AEMeasurable m (volume.restrict S))
    (hmd : IntegrableOn (fun x ↦ (m x : ℝ) * (fderiv ℝ f x).det) S) :
    (∑' i : ℤ, ∫⁻ y, ‖((i * signedFiberCount f (S ∩ m ⁻¹' {i}) y : ℤ) : ℝ)‖ₑ) ≠ ∞ := by
  obtain ⟨hB, hBd, hBu⟩ := nullMeasurableSet_int_levels hS hm
  apply ne_top_of_le_ne_top hmd.hasFiniteIntegral.ne
  refine (tsum_le_tsum fun i ↦ ?_).trans_eq
    ((lintegral_iUnion₀ hB hBd fun x ↦ ‖(m x : ℝ) * (fderiv ℝ f x).det‖ₑ).symm.trans (by rw [hBu]))
  calc
    _ = ‖(i : ℝ)‖ₑ * ∫⁻ y, ‖(signedFiberCount f (S ∩ m ⁻¹' {i}) y : ℝ)‖ₑ := by
      simp only [Int.cast_mul, eNorm_mul]
      exact lintegral_const_mul' _ _ eNorm_ne_top
    _ ≤ ‖(i : ℝ)‖ₑ * ∫⁻ x in S ∩ m ⁻¹' {i}, ‖(fderiv ℝ f x).det‖ₑ :=
      mul_le_mul_of_nonneg_left
        (lintegral_eNorm_signedFiberCount_le_setLIntegral_eNorm_det_fderiv (hB i)) zero_le
    _ = _ := by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr_ae ((ae_restrict_mem₀ (hB i)).mono fun x hx ↦ ?_)
      dsimp only
      rw [mem_singleton_iff.1 (mem_preimage.1 hx.2), eNorm_mul]

private theorem setIntegral_mul_det_fderiv_smul_comp_level
    {f : E → E} {S : Set E} (hS : NullMeasurableSet S volume) {m : E → ℤ}
    (hm : AEMeasurable m (volume.restrict S))
    (hmd : IntegrableOn (fun x ↦ (m x : ℝ) * (fderiv ℝ f x).det) S)
    {g : E → F} (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ᵐ y, ‖g y‖ ≤ C) (i : ℤ) :
    (∫ x in S ∩ m ⁻¹' {i}, ((m x : ℝ) * (fderiv ℝ f x).det) • g (f x)) =
      ∫ y, ((i * signedFiberCount f (S ∩ m ⁻¹' {i}) y : ℤ) : ℝ) • g y := by
  by_cases hi : i = 0
  · subst i
    simp only [Int.cast_zero, zero_mul, zero_smul, integral_zero]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [mem_singleton_iff.1 (mem_preimage.1 hx.2)]
  let B := S ∩ m ⁻¹' {i}
  have hB : NullMeasurableSet B volume := (nullMeasurableSet_int_levels hS hm).1 i
  have hmem : ∀ᵐ x ∂volume.restrict B, m x = i :=
    (ae_restrict_mem₀ hB).mono fun _ hx ↦ mem_singleton_iff.1 (mem_preimage.1 hx.2)
  have hdi : IntegrableOn (fun x ↦ (1 : ℝ) * (fderiv ℝ f x).det) B := by
    simp only [one_mul]
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hi)) _).1
    exact (hmd.mono_set inter_subset_left).congr_fun_ae
      (hmem.mono fun x hx ↦ by simp only [hx])
  have he := setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul hB hg
    (by simpa only [one_mul] using integrableOn_mul_det_fderiv_smul_comp hB hdi hg hC)
  calc
    _ = ∫ x in B, (i : ℝ) • ((fderiv ℝ f x).det • g (f x)) :=
      integral_congr_ae (hmem.mono fun x hx ↦ by simp only [hx, mul_smul])
    _ = (i : ℝ) • ∫ x in B, (fderiv ℝ f x).det • g (f x) := integral_smul _ _
    _ = (i : ℝ) • ∫ y, (signedFiberCount f B y : ℝ) • g y := congrArg _ he
    _ = _ := by simp only [← integral_smul, Int.cast_mul, mul_smul, B]

/-- The signed area formula with an integer multiplicity `m` on a null-measurable set `S`.
If `m` is almost everywhere measurable on `S` and its product with the Jacobian determinant is
integrable there, then a measurable integrable integer density on the target represents the
weighted integral, simultaneously for all almost everywhere bounded, almost everywhere strongly
measurable tests with values in a real normed space. As in
`TauCeti.setIntegral_det_fderiv_smul_comp_eq_integral_signedFiberCount_smul`, nothing is assumed
about the map `f`. -/
theorem exists_integrable_intCast_setIntegral_mul_det_fderiv_smul_comp_eq_integral_smul
    {f : E → E} {S : Set E} (hS : NullMeasurableSet S volume) {m : E → ℤ}
    (hm : AEMeasurable m (volume.restrict S))
    (hmd : IntegrableOn (fun x ↦ (m x : ℝ) * (fderiv ℝ f x).det) S) :
    ∃ v : E → ℤ, Measurable v ∧ Integrable (fun y ↦ (v y : ℝ)) volume ∧
      ∀ (g : E → F) (C : ℝ), AEStronglyMeasurable g volume → (∀ᵐ y, ‖g y‖ ≤ C) →
        (∫ x in S, ((m x : ℝ) * (fderiv ℝ f x).det) • g (f x)) =
          ∫ y, (v y : ℝ) • g y := by
  obtain ⟨hB, hBd, hBu⟩ := nullMeasurableSet_int_levels hS hm
  have hw (i : ℤ) : AEMeasurable (fun y ↦ i * signedFiberCount f (S ∩ m ⁻¹' {i}) y) :=
    (aemeasurable_signedFiberCount (hB i)).const_mul i
  -- The levelwise area bound makes the integer series absolutely integrable.
  have hmass := tsum_lintegral_eNorm_mul_signedFiberCount_level_ne_top hS hm hmd
  obtain ⟨v, hvm, hv, hva⟩ :=
    exists_integrable_intCast_hasSum_of_tsum_lintegral_ne_top hw hmass
  refine ⟨v, hvm, hv, fun g C hg hC ↦ ?_⟩
  have hleft := hasSum_integral_iUnion_ae hB hBd
    (hBu.symm ▸ integrableOn_mul_det_fderiv_smul_comp hS hmd hg hC)
  rw [hBu] at hleft
  have hright := hasSum_integral_smul_of_tsum_lintegral_ne_top
    (fun i ↦ (Measurable.of_discrete.comp_aemeasurable (hw i)).aestronglyMeasurable)
    hmass hva hg (fun _ ↦ hC.mono fun _ hy _ ↦ hy)
  -- Apply the signed area formula on each integer level and identify the two sums.
  exact hleft.unique
    (hright.congr_fun (setIntegral_mul_det_fderiv_smul_comp_level hS hm hmd hg hC))

end TauCeti

namespace LipschitzOnWith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E}
  {s : Set E} {K : ℝ≥0}

/-- For a self-map `K`-Lipschitz on an open set `U` containing the set `s` of finite volume, and a
weight `g` bounded along the image of `s`, with `g ∘ f` almost everywhere strongly measurable on
`s`, `det Df • g ∘ f` is integrable on `s`. -/
theorem integrableOn_det_fderiv_smul_comp_of_bound {U : Set E} (hf : LipschitzOnWith K f U)
    (hU : IsOpen U) (hsU : s ⊆ U) (hs : volume s ≠ ⊤) {g : E → F}
    (hg : AEStronglyMeasurable (fun x ↦ g (f x)) (volume.restrict s)) {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict s, ‖g (f x)‖ ≤ B) :
    IntegrableOn (fun x ↦ (fderiv ℝ f x).det • g (f x)) s := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs
  refine Integrable.of_bound ((TauCeti.measurable_det_fderiv ℝ f).aestronglyMeasurable.smul hg)
    ((K : ℝ) ^ finrank ℝ E * B) ?_
  filter_upwards [hB, ae_restrict_of_ae_restrict_of_subset hsU (ae_restrict_mem hU.measurableSet)]
    with x hx hxU
  have hdet : |(fderiv ℝ f x).det| ≤ (K : ℝ) ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det]
    exact hf.normDet_fderiv_le (hU.mem_nhds hxU)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hdet hx (norm_nonneg _) (by positivity)

/-- For a self-map Lipschitz on a null-measurable set `s` of finite volume, the signed fibre count
of `s` is integrable: it is dominated by the number of points of the fibre in `s`, whose integral is
the integral over `s` of the Jacobian of a Lipschitz extension. -/
theorem integrable_signedFiberCount (hf : LipschitzOnWith K f s) (hs : NullMeasurableSet s volume)
    (hvol : volume s < ⊤) : Integrable fun y ↦ (TauCeti.signedFiberCount f s y : ℝ) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  have hρ : AEMeasurable fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
    simp_rw [hfg.inter_preimage_eq]
    simpa only [ENNReal.tsum_set_one, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
      hg.aemeasurable_tsum_fiber hs (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hlt : ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ≠ ∞ := by
    simp_rw [hfg.inter_preimage_eq]
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      ← hg.lintegral_normDet_fderiv_eq_lintegral_encard hs]
    refine ne_top_of_le_ne_top ?_
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hg.lipschitzOnWith.normDet_fderiv_le
        Filter.univ_mem))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol.ne
  refine (integrable_toReal_of_lintegral_ne_top hρ hlt).mono'
    (Measurable.of_discrete.comp_aemeasurable (TauCeti.aemeasurable_signedFiberCount hs)
      ).aestronglyMeasurable ?_
  filter_upwards [ae_lt_top' hρ hlt] with y hy
  have hF : (s ∩ f ⁻¹' {y}).Finite := encard_lt_top_iff.1 (by exact_mod_cast hy)
  rw [← hF.cast_ncard_eq, Real.norm_eq_abs]
  simpa only [ENat.toENNReal_coe, ENNReal.toReal_natCast] using
    TauCeti.abs_signedFiberCount_le_ncard hF

end LipschitzOnWith
