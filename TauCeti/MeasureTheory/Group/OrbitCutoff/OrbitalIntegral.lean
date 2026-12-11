/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Conjugacy.Orbit
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Scaling
public import TauCeti.MeasureTheory.Group.Conjugation
public import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Orbital integrals with centralizer Haar measure

Let `H` be a closed subgroup centralizing `γ` in a locally compact group `G`. For Haar
measures `μ` on `G` and `ν` on `H`, integration on the conjugacy class is defined by
pushing the quotient measure on `H ∖ G` forward along `H x ↦ x⁻¹ γ x`. In particular,
one may take `H` to be the points of the connected algebraic centralizer, even if the
full centralizer contains further components.

The quotient measure here is the projection of `ν.cutoffMeasure μ` to the right cosets.
The cutoff unfolding formula `MeasureTheory.measurePreserving_cutoffMeasure` fixes its
normalization. Closed subgroups admit such cutoffs in second countable locally compact
Hausdorff groups by `MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed`.

With bi-invariant ambient Haar and unimodular centralizer Haar, the resulting orbital
measure is invariant under conjugation. Scaling the centralizer Haar measure by a
positive finite scalar scales the orbital measure by its inverse. Integrating against this
measure gives the unweighted orbital integral. Its support in `G` is the closure of
the conjugacy class.

## References

* J. Arthur, *An introduction to the trace formula*, §18, pp. 102–104.
-/

public section

open QuotientGroup MeasureTheory
open scoped ENNReal

namespace Subgroup

variable {G : Type*} [Group G] {H : Subgroup G} {γ : G}

/-- The orbit map on right cosets is continuous for the quotient topology. -/
@[fun_prop]
theorem continuous_conjugacyOrbitMap [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G]
    (hH : H ≤ centralizer {γ}) : Continuous (H.conjugacyOrbitMap hH) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  simp only [Function.comp_def, Quotient.mk', conjugacyOrbitMap_mk]
  fun_prop

/-- The orbit map on right cosets is measurable for the quotient measurable space. -/
@[fun_prop]
theorem measurable_conjugacyOrbitMap [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (hH : H ≤ centralizer {γ}) : Measurable (H.conjugacyOrbitMap hH) := by
  apply _root_.measurable_from_quotient.mpr
  simp only [Function.comp_def, Quotient.mk'', conjugacyOrbitMap_mk]
  fun_prop

end Subgroup

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] {H : Subgroup G} {γ : G}

private theorem conj_smul_eq (hH : H ≤ Subgroup.centralizer {γ}) (h : H) (x : G) :
    (h • x)⁻¹ * γ * (h • x) = x⁻¹ * γ * x := by
  simpa only [Subgroup.conjugacyOrbitMap_mk] using
    congrArg (H.conjugacyOrbitMap hH) (Quotient.sound (MulAction.mem_orbit x h))

variable [MeasurableSpace G]

/-- The orbital measure for `γ` obtained from the quotient by `H`, with `μ` the ambient
measure and `ν` the subgroup measure. When `ν` admits an orbit cutoff, its normalization
is given by unfolding with respect to `ν`. In general the definition uses the chosen weight
`ν.orbitCutoff`. -/
noncomputable def orbitalMeasure (μ : Measure G) (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) : Measure G :=
  ((ν.cutoffMeasure μ).map (Quotient.mk (rightRel H))).map (H.conjugacyOrbitMap hH)

/-- The orbital measure is the image of the measure on right cosets. -/
theorem orbitalMeasure_def (μ : Measure G) (ν : Measure H) (hH : H ≤ Subgroup.centralizer {γ}) :
    μ.orbitalMeasure ν hH =
      ((ν.cutoffMeasure μ).map (Quotient.mk (rightRel H))).map (H.conjugacyOrbitMap hH) :=
  (rfl)

/-- Orbital measure is s-finite when the ambient measure is s-finite. -/
instance instSFiniteOrbitalMeasure (μ : Measure G) [SFinite μ] (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) : SFinite (μ.orbitalMeasure ν hH) := by
  rw [orbitalMeasure_def]
  infer_instance

/-- For a central element with the whole group as centralizer, matching the ambient measure
to the subgroup measure gives the unit point mass. In particular its orbital integral is
evaluation at the element. -/
@[simp]
theorem orbitalMeasure_top_eq_dirac (ν : Measure (⊤ : Subgroup G)) [HasOrbitCutoff ν G]
    (hγ : (⊤ : Subgroup G) ≤ Subgroup.centralizer {γ}) :
    (ν.map Subtype.val).orbitalMeasure ν hγ = dirac γ := by
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have hmass : (ν.cutoffMeasure (ν.map Subtype.val)) Set.univ = 1 := by
    rw [cutoffMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_map hβ.measurable measurable_subtypeVal]
    simpa only [Subgroup.smul_def, smul_eq_mul, mul_one] using hβ.lintegral_smul (1 : G)
  have hconst : (⊤ : Subgroup G).conjugacyOrbitMap hγ = fun _ ↦ γ := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [Subgroup.conjugacyOrbitMap_mk]
      exact (Subgroup.mem_centralizer_singleton_iff.mp (hγ (Subgroup.mem_top x))).inv_mul_cancel
  rw [orbitalMeasure_def, hconst, map_const, map_apply measurable_quotient_mk'' MeasurableSet.univ,
    Set.preimage_univ, hmass, one_smul]

section MeasurableGroup

variable [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) (ν : Measure H)
  (hH : H ≤ Subgroup.centralizer {γ})

/-- On representatives the orbital measure is the law of `x⁻¹ γ x` for the cutoff measure. -/
theorem orbitalMeasure_eq_map :
    μ.orbitalMeasure ν hH = (ν.cutoffMeasure μ).map fun x : G ↦ x⁻¹ * γ * x := by
  rw [orbitalMeasure_def,
    map_map (Subgroup.measurable_conjugacyOrbitMap hH) measurable_quotient_mk'']
  simp only [Function.comp_def, Subgroup.conjugacyOrbitMap_mk]

/-- Integration against the orbital measure is integration of the test function
on the conjugacy orbit over `H ∖ G`. -/
theorem integral_orbitalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E}
    (hf : AEStronglyMeasurable f (μ.orbitalMeasure ν hH)) :
    ∫ z, f z ∂μ.orbitalMeasure ν hH =
      ∫ q, f (H.conjugacyOrbitMap hH q) ∂(ν.cutoffMeasure μ).map (Quotient.mk (rightRel H)) := by
  rw [orbitalMeasure_def] at hf ⊢
  exact integral_map (Subgroup.measurable_conjugacyOrbitMap hH).aemeasurable hf

/-- Orbital measure is additive in the ambient measure. -/
theorem add_orbitalMeasure (μ' : Measure G) :
    (μ + μ').orbitalMeasure ν hH = μ.orbitalMeasure ν hH + μ'.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map, cutoffMeasure_add]
  exact Measure.map_add _ _ (by fun_prop)

/-- Scaling the ambient measure scales the orbital measure by the same factor. -/
theorem smul_orbitalMeasure (c : ℝ≥0∞) :
    (c • μ).orbitalMeasure ν hH = c • μ.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map, cutoffMeasure_smul]
  exact Measure.map_smul _ (by fun_prop)

variable [SFinite μ] [SFinite ν] [ν.IsInvInvariant] [HasOrbitCutoff ν G]

/-- Scaling the subgroup Haar by `c` scales orbital measure by `c⁻¹`. -/
theorem orbitalMeasure_smul [SMulInvariantMeasure H G μ] (c : ℝ≥0∞ˣ) :
    μ.orbitalMeasure ((c : ℝ≥0∞) • ν) hH = (↑c⁻¹ : ℝ≥0∞) • μ.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map]
  exact ν.map_cutoffMeasure_smul μ c (by fun_prop) (conj_smul_eq hH)

/-- Conjugation preserves orbital measure when the ambient measure is right invariant. -/
instance instSMulInvariantMeasureConjActOrbitalMeasure [SMulInvariantMeasure H G μ]
    [μ.IsMulRightInvariant] : SMulInvariantMeasure (ConjAct G) G (μ.orbitalMeasure ν hH) where
  measure_preimage_smul y s hs := by
    have hp : MeasurePreserving (fun z : G ↦ y • z) (μ.orbitalMeasure ν hH)
        (μ.orbitalMeasure ν hH) := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [orbitalMeasure_eq_map, map_map (measurable_const_smul _) (by fun_prop)]
      simpa [ConjAct.smul_def, Function.comp_def, mul_assoc] using
        (identDistrib_cutoffMeasure_mul_right (ν := ν) (μ := μ) (ConjAct.ofConjAct y)⁻¹
          (F := fun x : G ↦ x⁻¹ * γ * x) (by fun_prop) (conj_smul_eq hH)).map_eq
    exact hp.measure_preimage hs.nullMeasurableSet

/-- Conjugating the representative and transporting its subgroup Haar by the same conjugation
preserves the orbital measure. Left translation by the conjugating element identifies the two
spaces of right cosets. -/
theorem orbitalMeasure_conj [μ.IsMulLeftInvariant] (y : G) :
    μ.orbitalMeasure (ν.map ((MulAut.conj y).subgroupMap H))
      (γ := y * γ * y⁻¹) (by
        simpa using (Subgroup.map_mono (f := (MulAut.conj y).toMonoidHom) hH).trans
          (Subgroup.map_centralizer_le_centralizer_image {γ} (MulAut.conj y).toMonoidHom)) =
      μ.orbitalMeasure ν hH := by
  let e := (MulAut.conj y).subgroupMap H
  have he : Measurable e := (measurable_subtypeVal.const_mul y |>.mul_const y⁻¹).subtype_mk
  have htrans (h : H) (x : G) : e h • (y * x) = y * (h • x) := by
    simp [e, Subgroup.smul_def, MulAut.conj_apply, mul_assoc]
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have hcut : IsOrbitCutoff (ν.map e) (fun x : G ↦ ν.orbitCutoff (y⁻¹ * x)) := by
    refine ⟨hβ.measurable.comp (measurable_const_mul _), fun x ↦ ?_⟩
    rw [lintegral_map (f := fun h ↦ ν.orbitCutoff (y⁻¹ * h • x))
      (hβ.measurable.comp ((measurable_smul_const x).const_mul _)) he]
    simpa [e, Subgroup.smul_def, MulAut.conj_apply, mul_assoc] using hβ.lintegral_smul (y⁻¹ * x)
  have := hcut.hasOrbitCutoff
  have hdist := identDistrib_cutoffMeasure_comp (ν := ν) (μ := μ)
    (MeasurePreserving.mk he rfl) (measurePreserving_mul_left μ y) (fun h x ↦ (htrans h x).symm)
    (F := fun x : G ↦ x⁻¹ * (y * γ * y⁻¹) * x) (by fun_prop) (fun h x ↦ by
      obtain ⟨a, rfl⟩ := e.surjective h
      simpa [e, Subgroup.smul_def, MulAut.conj_apply, mul_assoc] using
        conj_smul_eq hH a (y⁻¹ * x))
  simpa [orbitalMeasure_eq_map, e, Function.comp_def, mul_assoc] using hdist.map_eq.symm

end MeasurableGroup

/-- For a closed unimodular centralizing subgroup with Haar measure and an ambient invariant
measure positive on every nonempty open set, the support of orbital measure is the closure
of the conjugacy class. -/
theorem support_orbitalMeasure [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SigmaCompactSpace G] [SecondCountableTopology G] [BorelSpace G] (μ : Measure G) [SFinite μ]
    [μ.IsOpenPosMeasure] [SMulInvariantMeasure H G μ] (ν : Measure H) [IsClosed (H : Set G)]
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (hH : H ≤ Subgroup.centralizer {γ}) :
    (μ.orbitalMeasure ν hH).support = closure (conjugatesOf γ) := by
  have : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_univ.of_isClosed_subset ‹IsClosed (H : Set G)› (Set.subset_univ _))
  have := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed (G := G) ν
  have := isInvInvariant_of_isMulRightInvariant ν
  let F (x : G) := x⁻¹ * γ * x
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hlaw := ν.map_eq_smul_map_cutoffMeasure μ hF.measurable (conj_smul_eq hH)
  have hrange : Set.range F = conjugatesOf γ := by
    rw [← H.range_conjugacyOrbitMap hH,
      ← (Quotient.mk_surjective (s := rightRel H)).range_comp (H.conjugacyOrbitMap hH)]
    simp only [Function.comp_def, Subgroup.conjugacyOrbitMap_mk, F]
  rw [orbitalMeasure_eq_map, ← hrange, ← μ.support_map_eq_closure_range μ.support_eq_univ hF,
    hlaw, support_smul_measure _ _ (NeZero.ne _)]

end MeasureTheory.Measure
