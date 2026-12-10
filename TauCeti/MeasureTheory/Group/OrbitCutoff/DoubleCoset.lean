/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.MeasureTheory.Group.Integral
public import TauCeti.MeasureTheory.Group.OrbitCutoff.CosetMeasure
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Double coset volumes on a quotient

For a closed subgroup `H` with left and right invariant Haar measure `ν` and a compact open
subgroup `J`, the volume of `H g J` in `H \ G` is the Haar volume of `J` divided by the
`ν`-volume of the stabilizer of `g J` in `H`. This is a quotient volume, not the volume of
`H g J` in `G`. It gives a finite sum for the quotient integral of a bi-invariant function
supported on finitely many double cosets.

## References

The inverse stabilizer orders in Benedict H. Gross,
[*Algebraic modular forms* (1999)](https://doi.org/10.1007/BF02780173), are the finite-stabilizer
antecedent of these weights.
The discrete integration step is motivated by `New.Grading.exists_integral_eq_sum_over_cut`
in `grh/src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1). Here the double coset
volume comes directly from the unfolding of `Measure.cosetMeasure` on a single left coset.
-/

public section

open DoubleCoset MulAction Set Topology
open scoped ENNReal Pointwise

variable {G : Type*} [Group G]

namespace MeasureTheory.Measure

private theorem measure_stabilizer_quotient_ne_zero [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Subgroup G} [MeasurableSpace G] (ν : Measure H) [ν.IsOpenPosMeasure]
    (J : OpenSubgroup G) (g : G) : ν (stabilizer H (g : G ⧸ J.toSubgroup)) ≠ 0 := by
  have : DiscreteTopology (G ⧸ J.toSubgroup) := QuotientGroup.discreteTopology J.isOpen
  exact ((stabilizer_isOpen H (g : G ⧸ J.toSubgroup)).measure_pos ν
    ⟨1, (stabilizer H _).one_mem⟩).ne'

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a closed subgroup `H` with Haar measure `ν` also right invariant, and a compact open
subgroup `J`, the volume of `H g J` for the quotient measure is the Haar volume of `J` divided by
the `ν`-volume of the stabilizer of the coset `g J` in `H`. -/
theorem cosetMeasure_doubleCoset (μ : Measure G) [μ.IsHaarMeasure]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (g : G) :
    μ.cosetMeasure ν H.subtype (doubleCoset g H J.toSubgroup) =
      μ J / ν (stabilizer H (g : G ⧸ J.toSubgroup)) := by
  let V : Set H := stabilizer H (g : G ⧸ J.toSubgroup)
  let U : Set G := g • (J.toSubgroup : Set G)
  let D := doubleCoset g H J.toSubgroup
  have hU : IsOpen U := J.isOpen.smul g
  have hD : IsOpen D := by
    simp only [D, doubleCoset]
    exact J.isOpen.mul_left
  have hUfiber : {x : G | (x : G ⧸ J.toSubgroup) = g} = U :=
    QuotientGroup.eq_class_eq_leftCoset J.toSubgroup g
  have hV : V = (fun h : H ↦ (h : G) * g) ⁻¹' U := by
    rw [← hUfiber]
    ext h
    simp only [V, SetLike.mem_coe, mem_stabilizer_iff, Subgroup.smul_def,
      MulAction.Quotient.smul_coe, smul_eq_mul, mem_preimage, mem_ofPred_eq]
  have hVpos : ν V ≠ 0 := measure_stabilizer_quotient_ne_zero ν J g
  have hVfin : ν V ≠ ∞ := by
    rw [hV]
    exact ((hH.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
      ((Homeomorph.mulRight g).isCompact_preimage.2 (hJ.smul g))).measure_lt_top (μ := ν)).ne
  have : LocallyCompactSpace G := hJ.locallyCompactSpace_of_mem_nhds_of_group J.mem_nhds_one
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  -- Unfold the single left coset `g J`. Its transporter has constant Haar volume on `H g J`.
  have hmp := measurePreserving_cosetMeasure μ ν (i := H.subtype) hH.isClosedEmbedding_subtypeVal
  have hμU := hmp.measure_preimage hU.measurableSet.nullMeasurableSet
  rw [prod_apply (hU.measurableSet.preimage hmp.measurable)] at hμU
  simp only [← preimage_comp, Function.comp_def, Subgroup.subtype_apply] at hμU
  have hμJ : μ U = μ J := measure_smul μ g (J : Set G)
  apply (ENNReal.eq_div_iff hVpos hVfin).2
  rw [← hμJ, ← hμU, ← lintegral_indicator_const hD.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · obtain ⟨a, ha, k, hk, rfl⟩ := mem_doubleCoset.mp hx
    rw [indicator_of_mem hx, ← measure_preimage_mul_right ν (⟨a, ha⟩ : H) V, hV]
    exact congrArg ν (transporter_preimage_mul_right g g ⟨a, ha⟩ ⟨k, hk⟩).symm
  · rw [indicator_of_notMem hx, transporter_eq_empty hx, measure_empty]

/-- The full quotient integral over `H \ G` of a left `H`- and right `J`-invariant function
vanishing outside the double cosets indexed by `T` is a sum over the chosen representatives.
For compact open `J` and right invariant Haar measure on the closed subgroup `H`, each value is
weighted by the Haar volume of `J` divided by the Haar volume of the representative's stabilizer
in `H`. -/
theorem integral_cosetMeasure_eq_sum_doubleCosets {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))
    (T : Finset (DoubleCoset.Quotient (H : Set G) J.toSubgroup))
    (r : DoubleCoset.Quotient (H : Set G) J.toSubgroup → G)
    (hr : ∀ t ∈ T, DoubleCoset.mk H J.toSubgroup (r t) = t) {f : G → E}
    (hleft : ∀ (h : H) x, f ((h : G) * x) = f x)
    (hright : ∀ x (j : J), f (x * (j : G)) = f x)
    (hsupp : ∀ x, f x ≠ 0 → DoubleCoset.mk H J.toSubgroup x ∈ T) :
    ∫ x, f x ∂μ.cosetMeasure ν H.subtype =
      ∑ t ∈ T, (μ.real J / ν.real (stabilizer H (r t : G ⧸ J.toSubgroup))) • f (r t) := by
  let σ := μ.cosetMeasure ν H.subtype
  have hMeas (t) : MeasurableSet (quotToDoubleCoset H J.toSubgroup t) := by
    rw [quotToDoubleCoset, doubleCoset]
    exact J.isOpen.mul_left.measurableSet
  have hvol (t) (ht : t ∈ T) :
      σ (quotToDoubleCoset H J.toSubgroup t) = μ J / ν (stabilizer H (r t : G ⧸ J.toSubgroup)) := by
    have hmem := (mem_quotToDoubleCoset_iff t (r t)).mpr (hr t ht)
    rw [quotToDoubleCoset] at hmem ⊢
    rw [← doubleCoset_eq_of_mem hmem]
    exact μ.cosetMeasure_doubleCoset hH ν J hJ (r t)
  have hfinite (t) (ht : t ∈ T) : σ (quotToDoubleCoset H J.toSubgroup t) < ∞ := by
    rw [hvol t ht]
    exact ENNReal.div_lt_top hJ.measure_lt_top.ne (measure_stabilizer_quotient_ne_zero ν J (r t))
  rw [σ.integral_eq_sum_doubleCosets H J.toSubgroup T r hr hleft hright hsupp
    (fun t _ _ ↦ (hMeas t).nullMeasurableSet) (fun t ht _ ↦ hfinite t ht)]
  exact Finset.sum_congr rfl fun t ht ↦ by
    simp only [measureReal_def, hvol t ht, ENNReal.toReal_div]

end MeasureTheory.Measure
