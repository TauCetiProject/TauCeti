/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
public import TauCeti.Topology.Algebra.Group.DoubleCoset

/-!
# Double coset volumes on a quotient

For a closed subgroup `H` with unimodular Haar measure `ν` and a compact open subgroup `J`,
the volume of `H g J` in `H \ G` is the Haar volume of `J` divided by the `ν`-volume of the
stabilizer of `g J` in `H`. This is a quotient volume, not the volume of `H g J` in `G`.
It gives a finite sum for the quotient integral of a bi-invariant function supported on
finitely many double cosets.

The discrete integration step is motivated by `New.Grading.exists_integral_eq_sum_over_cut`
in `grh/src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1). Here the double coset
volume comes directly from the unfolding of `Measure.cosetMeasure` on a single left coset.
-/

public section

open DoubleCoset MulAction Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The volume of `H g J` for the quotient measure of a closed subgroup `H` is the volume of
`J` divided by the Haar volume in `H` of the stabilizer of the coset `g J`. -/
theorem cosetMeasure_doubleCoset (μ : Measure G) [μ.IsHaarMeasure]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (g : G) :
    μ.cosetMeasure ν H.subtype (doubleCoset g H J.toSubgroup) =
      μ J / ν (stabilizer H (g : G ⧸ J.toSubgroup)) := by
  let V : Set H := stabilizer H (g : G ⧸ J.toSubgroup)
  let U : Set G := g • (J : Set G)
  let D := doubleCoset g H J.toSubgroup
  have hU : IsOpen U := J.isOpen.smul g
  have hD : IsOpen D := J.isOpen.mul_left
  have hV : V = (fun h : H ↦ (h : G) * g) ⁻¹' U := by
    ext h
    simp only [V, U, mem_preimage, mem_leftCoset_iff, SetLike.mem_coe, mem_stabilizer_iff,
      MulAction.Quotient.smul_coe, Subgroup.smul_def, smul_eq_mul]
    exact eq_comm.trans QuotientGroup.eq
  have hVpos : ν V ≠ 0 := ((J.isOpen_stabilizer_quotient_mk H g).measure_pos ν
    ⟨1, (stabilizer H _).one_mem⟩).ne'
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
  apply (ENNReal.eq_div_iff hVpos hVfin).2
  rw [← measure_smul μ g (J : Set G), ← hμU, ← lintegral_indicator_const hD.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · obtain ⟨a, ha, k, hk, rfl⟩ := mem_doubleCoset.mp hx
    rw [indicator_of_mem hx, ← measure_preimage_mul_right ν (⟨a, ha⟩ : H) V, hV]
    congr 1
    ext h
    simp only [mem_preimage, U, mem_leftCoset_iff, Subgroup.coe_mul, Subgroup.subtype_apply,
      SetLike.mem_coe]
    simpa only [OpenSubgroup.mem_toSubgroup, mul_assoc] using
      (J.toSubgroup.mul_mem_cancel_right hk (y := g⁻¹ * ((h : G) * a * g))).symm
  · rw [indicator_of_notMem hx, ← measure_empty (μ := ν)]
    congr 1
    symm
    apply eq_empty_iff_forall_notMem.mpr
    intro h hh
    have he : g⁻¹ * ((h : G) * x) ∈ J.toSubgroup := (mem_leftCoset_iff g).mp hh
    exact hx (mem_doubleCoset.mpr ⟨(h : G)⁻¹, H.inv_mem h.property, _, he, by simp [mul_assoc]⟩)

/-- Integrate over finitely many double cosets in `H \ G`. A function invariant by `H` on
the left and `J` on the right contributes its value at each representative weighted by the
quotient volume of the double coset. -/
theorem integral_cosetMeasure_eq_sum_doubleCosets {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))
    (T : Finset (DoubleCoset.Quotient (H : Set G) J.toSubgroup)) {f : G → E}
    (hleft : ∀ (h : H) x, f ((h : G) * x) = f x)
    (hright : ∀ x (j : J), f (x * (j : G)) = f x)
    (hsupp : ∀ x, f x ≠ 0 → DoubleCoset.mk H J.toSubgroup x ∈ T) :
    ∫ x, f x ∂μ.cosetMeasure ν H.subtype =
      ∑ t ∈ T, (μ.real J / ν.real (stabilizer H (t.out : G ⧸ J.toSubgroup))) • f t.out := by
  classical
  let D := quotToDoubleCoset H J.toSubgroup
  let σ := μ.cosetMeasure ν H.subtype
  have hD (t : DoubleCoset.Quotient (H : Set G) J.toSubgroup) : IsOpen (D t) :=
    J.isOpen.mul_left
  have hf (t : DoubleCoset.Quotient (H : Set G) J.toSubgroup) : EqOn f (fun _ ↦ f t.out) (D t) := by
    intro x hx
    obtain ⟨h, hh, j, hj, rfl⟩ := mem_doubleCoset.mp hx
    rw [hright _ ⟨j, hj⟩, hleft ⟨h, hh⟩ t.out]
  have hvol (t : DoubleCoset.Quotient (H : Set G) J.toSubgroup) :
      σ (D t) = μ J / ν (stabilizer H (t.out : G ⧸ J.toSubgroup)) :=
    μ.cosetMeasure_doubleCoset hH ν J hJ t.out
  have hfinite (t : DoubleCoset.Quotient (H : Set G) J.toSubgroup) : σ (D t) < ∞ := by
    rw [hvol t]
    have hstab := J.isOpen_stabilizer_quotient_mk H t.out
    exact ENNReal.div_lt_top hJ.measure_lt_top.ne
      (hstab.measure_pos ν ⟨1, (stabilizer H _).one_mem⟩).ne'
  calc
    _ = ∫ x in ⋃ t ∈ T, D t, f x ∂σ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      by_contra hne
      exact hx (mem_iUnion₂.mpr ⟨_, hsupp x hne, (mem_quotToDoubleCoset_iff _ _).mpr rfl⟩)
    _ = ∑ t ∈ T, ∫ x in D t, f x ∂σ :=
      integral_biUnion_finset T (fun t _ ↦ (hD t).measurableSet) (fun _ _ _ _ h ↦ disjoint_out h)
        fun t _ ↦ (integrableOn_const (hfinite t).ne).congr_fun (hf t).symm (hD t).measurableSet
    _ = _ := Finset.sum_congr rfl fun t _ ↦ by
      rw [setIntegral_congr_fun (hD t).measurableSet (hf t), setIntegral_const]
      simp only [measureReal_def, hvol t, ENNReal.toReal_div]

end MeasureTheory.Measure
