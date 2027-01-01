/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Coset.Conjugacy
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Scaling
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic
public import TauCeti.MeasureTheory.Group.Conjugation
public import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages

/-!
# Orbital integrals with centralizer Haar measure

Let `H` be a closed subgroup centralizing `γ` in a locally compact group `G`. For Haar
measures `μ` on `G` and `ν` on `H`, integration on the conjugacy class is defined by
pushing the quotient measure on `H ∖ G` forward along `H x ↦ x⁻¹ γ x`. In particular,
one may take `H` to be the points of the connected algebraic centralizer, even if the
full centralizer contains further components.

The quotient measure here is `ν.quotientMeasure μ` (`MeasureTheory.Measure.quotientMeasure`), the
projection of `ν.cutoffMeasure μ` to the right cosets.
Suppose inversion on `H` and the action of `H` on `G` are measurable, both measures are
s-finite, `ν` is inversion invariant and `μ` is `H`-invariant. Given an orbit cutoff for `ν`,
`MeasureTheory.measurePreserving_cutoffMeasure` fixes the normalization by unfolding
`ν.cutoffMeasure μ × ν` to `μ` along `(x, h) ↦ h • x`. For right Haar measure on a closed
subgroup of a second countable locally compact Hausdorff group, such a cutoff exists by
`MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed` in
`TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete`.

With bi-invariant ambient Haar and unimodular centralizer Haar, the resulting orbital
measure is invariant under conjugation. It does not change if only the representative `γ` is
conjugated, by an element that commutes with `H`
(`MeasureTheory.Measure.orbitalMeasure_conj_of_le_centralizer`), for instance if `H` is central.
Scaling the centralizer Haar measure by a
positive finite scalar scales the orbital measure by its inverse. For a discrete subgroup `Γ` of
`H`, the orbital measure of `Γ ∖ G` is `vol(Γ ∖ H)` times that of `H ∖ G`. Integrating against this
measure gives the unweighted orbital integral. Its support in `G` is the closure of
the conjugacy class.

## References

* J. Arthur, *An introduction to the trace formula*, §18, pp. 102–104.
-/

public section

open QuotientGroup MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

open _root_.Subgroup (conj_smul_eq_of_le_centralizer)

variable {G : Type*} [Group G] {H : Subgroup G} {γ : G} [MeasurableSpace G]

/-- The orbital measure for `γ` obtained from the quotient by `H`, with `μ` the ambient
measure and `ν` the subgroup measure: the image of `ν.quotientMeasure μ` under `H x ↦ x⁻¹ γ x`.
Its domain is stated with `rightRel H`, which is by definition `MulAction.orbitRel H G`.
Unfolding gives the normalization when `ν` admits an orbit cutoff, inversion on `H` and
the action of `H` on `G` are measurable, both measures are s-finite, `ν` is inversion
invariant and `μ` is `H`-invariant. -/
noncomputable def orbitalMeasure (μ : Measure G) (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) : Measure G :=
  Measure.map (α := MulAction.orbitRel.Quotient H G) (H.conjugacyOrbitMap hH) (ν.quotientMeasure μ)

/-- The orbital measure is the image of the quotient measure on right cosets. -/
theorem orbitalMeasure_def (μ : Measure G) (ν : Measure H) (hH : H ≤ Subgroup.centralizer {γ}) :
    μ.orbitalMeasure ν hH =
      Measure.map (α := MulAction.orbitRel.Quotient H G) (H.conjugacyOrbitMap hH)
        (ν.quotientMeasure μ) :=
  (rfl)

/-- Orbital measure is s-finite when the ambient measure is s-finite. -/
instance instSFiniteOrbitalMeasure (μ : Measure G) [SFinite μ] (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) : SFinite (μ.orbitalMeasure ν hH) := by
  rw [orbitalMeasure_def]
  infer_instance

/-- The zero ambient measure gives the zero orbital measure. -/
@[simp]
theorem orbitalMeasure_zero (ν : Measure H) (hH : H ≤ Subgroup.centralizer {γ}) :
    (0 : Measure G).orbitalMeasure ν hH = 0 := by
  simp [orbitalMeasure_def]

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
  have hmap : Measure.map (α := MulAction.orbitRel.Quotient (⊤ : Subgroup G) G)
      ((⊤ : Subgroup G).conjugacyOrbitMap hγ) (ν.quotientMeasure (ν.map Subtype.val)) =
        (ν.quotientMeasure (ν.map Subtype.val)).map fun _ ↦ γ :=
    congrArg (Measure.map · _) hconst
  rw [orbitalMeasure_def, hmap, map_const, quotientMeasure_apply _ _ MeasurableSet.univ,
    Set.preimage_univ, hmass, one_smul]

section MeasurableGroup

variable [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) (ν : Measure H)
  (hH : H ≤ Subgroup.centralizer {γ})

/-- On representatives the orbital measure is the law of `x⁻¹ γ x` for the cutoff measure. -/
theorem orbitalMeasure_eq_map :
    μ.orbitalMeasure ν hH = (ν.cutoffMeasure μ).map fun x : G ↦ x⁻¹ * γ * x := by
  -- `rightRel H`, used by `conjugacyOrbitMap`, is `MulAction.orbitRel H G` by definition.
  have h_mk : Measurable (Quotient.mk (MulAction.orbitRel H G)) := measurable_quotient_mk''
  rw [orbitalMeasure_def, quotientMeasure_def,
    map_map (Subgroup.measurable_conjugacyOrbitMap hH) h_mk]
  exact congrArg (Measure.map · _) (funext (H.conjugacyOrbitMap_mk hH))

/-- The orbital mass of a measurable set is the cutoff mass of its preimage under conjugation. -/
@[simp]
theorem orbitalMeasure_apply {s : Set G} (hs : MeasurableSet s) :
    μ.orbitalMeasure ν hH s = ν.cutoffMeasure μ ((fun x : G ↦ x⁻¹ * γ * x) ⁻¹' s) := by
  rw [orbitalMeasure_eq_map, map_apply (by fun_prop) hs]

/-- A nonnegative orbital integral can be computed on representatives with the cutoff measure. -/
theorem lintegral_orbitalMeasure {f : G → ℝ≥0∞} (hf : AEMeasurable f (μ.orbitalMeasure ν hH)) :
    ∫⁻ z, f z ∂μ.orbitalMeasure ν hH = ∫⁻ x, f (x⁻¹ * γ * x) ∂ν.cutoffMeasure μ := by
  rw [orbitalMeasure_eq_map] at hf ⊢
  exact lintegral_map' hf (by fun_prop)

/-- A Bochner orbital integral can be computed on representatives with the cutoff measure. -/
theorem integral_orbitalMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E}
    (hf : AEStronglyMeasurable f (μ.orbitalMeasure ν hH)) :
    ∫ z, f z ∂μ.orbitalMeasure ν hH = ∫ x, f (x⁻¹ * γ * x) ∂ν.cutoffMeasure μ := by
  rw [orbitalMeasure_eq_map] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- Orbital measure is additive in the ambient measure. -/
@[simp]
theorem orbitalMeasure_add (μ' : Measure G) :
    (μ + μ').orbitalMeasure ν hH = μ.orbitalMeasure ν hH + μ'.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map, cutoffMeasure_add]
  exact Measure.map_add _ _ (by fun_prop)

/-- Scaling the ambient measure scales the orbital measure by the same factor. -/
@[simp]
theorem orbitalMeasure_smul (c : ℝ≥0∞) :
    (c • μ).orbitalMeasure ν hH = c • μ.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map, cutoffMeasure_smul]
  exact Measure.map_smul _ (by fun_prop)

/-- A nonnegative orbital integral as an integral over the group, weighted by the chosen cutoff. -/
theorem lintegral_orbitalMeasure_eq_lintegral_mul [HasOrbitCutoff ν G] {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.orbitalMeasure ν hH = ∫⁻ x, ν.orbitCutoff x * f (x⁻¹ * γ * x) ∂μ := by
  rw [lintegral_orbitalMeasure _ _ _ hf.aemeasurable, cutoffMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ ν.isOrbitCutoff_orbitCutoff.measurable (by fun_prop)]
  simp only [Pi.mul_apply]

variable [SFinite μ] [SFinite ν] [ν.IsInvInvariant] [HasOrbitCutoff ν G]

/-- Scaling the subgroup Haar by `c` scales orbital measure by `c⁻¹`. -/
@[simp]
theorem orbitalMeasure_smul_subgroup [SMulInvariantMeasure H G μ] (c : ℝ≥0∞ˣ) :
    μ.orbitalMeasure ((c : ℝ≥0∞) • ν) hH = (↑c⁻¹ : ℝ≥0∞) • μ.orbitalMeasure ν hH := by
  simp only [orbitalMeasure_eq_map]
  exact ν.map_smul_cutoffMeasure μ c (by fun_prop) (conj_smul_eq_of_le_centralizer hH)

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
          (F := fun x : G ↦ x⁻¹ * γ * x) (by fun_prop) (conj_smul_eq_of_le_centralizer hH)).map_eq
    exact hp.measure_preimage hs.nullMeasurableSet

/-- Conjugating the representative and transporting its subgroup Haar by the same conjugation
preserves the orbital measure. Left translation by the conjugating element identifies the two
spaces of right cosets. -/
theorem orbitalMeasure_conj [μ.IsMulLeftInvariant] (y : G) :
    μ.orbitalMeasure (ν.map ((MulAut.conj y).subgroupMap H))
      (Subgroup.map_conj_le_centralizer hH y) =
      μ.orbitalMeasure ν hH := by
  let e := (MulAut.conj y).subgroupMap H
  have he : Measurable e := by
    have hcoe : Measurable fun h : H ↦ (e h : G) := by
      simp only [e, MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply]
      fun_prop
    exact hcoe.subtype_mk
  have htrans (h : H) (x : G) : y * (h • x) = e h • (y * x) := by
    simp [e, Subgroup.smul_def, MulAut.conj_apply, mul_assoc]
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have := (hβ.map he (MeasurableEquiv.mulLeft y) htrans).hasOrbitCutoff
  have hdist := identDistrib_cutoffMeasure_comp (ν := ν) (μ := μ)
    (MeasurePreserving.mk he rfl) (measurePreserving_mul_left μ y) htrans
    (F := fun x : G ↦ x⁻¹ * (y * γ * y⁻¹) * x) (by fun_prop)
    (conj_smul_eq_of_le_centralizer (Subgroup.map_conj_le_centralizer hH y))
  simpa [orbitalMeasure_eq_map, e, Function.comp_def, mul_assoc] using hdist.map_eq.symm

/-- Conjugating the representative by an element that commutes with the subgroup does not change the
orbital measure. In particular this holds for every conjugation if the subgroup is central. -/
theorem orbitalMeasure_conj_of_le_centralizer [μ.IsMulLeftInvariant] {y : G}
    (hy : H ≤ Subgroup.centralizer {y}) (hH' : H ≤ Subgroup.centralizer {y * γ * y⁻¹}) :
    μ.orbitalMeasure ν hH' = μ.orbitalMeasure ν hH := by
  have h := identDistrib_cutoffMeasure_comp (ν := ν) (μ := μ) (.id ν)
    (measurePreserving_mul_left μ y)
    (fun z x ↦ by
      have hz : y * z = z * y := Subgroup.mem_centralizer_iff.1 (hy z.property) y rfl
      simp only [Subgroup.smul_def, smul_eq_mul, id, ← mul_assoc, hz])
    (F := fun x : G ↦ x⁻¹ * (y * γ * y⁻¹) * x) (by fun_prop) (conj_smul_eq_of_le_centralizer hH')
  simpa [orbitalMeasure_eq_map, Function.comp_def, mul_assoc] using h.map_eq.symm

end MeasurableGroup

/-- If the inversion-invariant subgroup measure admits an orbit cutoff and the `H`-invariant
ambient measure is positive on nonempty open sets, the orbital measure has support equal to
the closure of the conjugacy class. -/
theorem support_orbitalMeasure [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [MeasurableMul₂ G] (μ : Measure G) [SFinite μ] [μ.IsOpenPosMeasure]
    [SMulInvariantMeasure H G μ] (ν : Measure H) [SFinite ν] [ν.IsInvInvariant]
    [HasOrbitCutoff ν G] (hH : H ≤ Subgroup.centralizer {γ}) :
    (μ.orbitalMeasure ν hH).support = closure (conjugatesOf γ) := by
  let F (x : G) := x⁻¹ * γ * x
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hlaw := ν.map_eq_smul_map_cutoffMeasure μ hF.measurable (conj_smul_eq_of_le_centralizer hH)
  have hmap : μ.map F ≠ 0 := (map_ne_zero_iff hF.measurable.aemeasurable).2 (NeZero.ne μ)
  have hν := left_ne_zero_of_smul (hlaw.symm.trans_ne hmap)
  have hrange : Set.range F = conjugatesOf γ := by
    rw [← H.range_conjugacyOrbitMap hH,
      ← (Quotient.mk_surjective (s := rightRel H)).range_comp (H.conjugacyOrbitMap hH)]
    simp only [Function.comp_def, Subgroup.conjugacyOrbitMap_mk, F]
  rw [orbitalMeasure_eq_map, ← hrange, ← μ.support_map_eq_closure_range μ.support_eq_univ hF,
    hlaw, support_smul_measure _ _ hν]

/-- **From a discrete subgroup of the centralizer to a larger one.** Let `H` be a closed unimodular
subgroup of the centralizer of `γ`, and let `Γ ≤ H` be discrete. The orbital measure of `Γ \ G` is
`vol(Γ \ H)` times that of `H \ G`. -/
theorem orbitalMeasure_count_eq_smul [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] {Γ : Subgroup G} [IsClosed (H : Set G)] [DiscreteTopology Γ]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (hH : H ≤ Subgroup.centralizer {γ}) (hΓ : Γ ≤ H) :
    μ.orbitalMeasure (count : Measure Γ) (hΓ.trans hH) =
      (Γ.subgroupOf H).cutoffMeasure ν Set.univ • μ.orbitalMeasure ν hH := by
  have : LocallyCompactSpace H := ‹IsClosed (H : Set G)›.locallyCompactSpace
  have : DiscreteTopology (Γ.subgroupOf H) := Subgroup.discreteTopology_subgroupOf Γ H
  have hmap : (Γ.subgroupOf H).map H.subtype = Γ := by simpa using hΓ
  ext s hs
  have hs' : MeasurableSet ((fun x : G ↦ x⁻¹ * γ * x) ⁻¹' s) :=
    (by fun_prop : Measurable fun x : G ↦ x⁻¹ * γ * x) hs
  let F : G → ℝ≥0∞ := ((fun x : G ↦ x⁻¹ * γ * x) ⁻¹' s).indicator 1
  have hF (h : H) (x : G) : F (H.subtype h * x) = F x := by
    have := Subgroup.conj_smul_eq_of_le_centralizer hH h x
    simp only [Subgroup.smul_def, smul_eq_mul] at this
    exact Set.indicator_eq_indicator
      (by simp only [Set.mem_preimage, Subgroup.subtype_apply, this]) rfl
  have key := (Γ.subgroupOf H).lintegral_cutoffMeasure_eq_lintegral_cosetMeasure μ ν
    (i := H.subtype) ‹IsClosed (H : Set G)›.isClosedEmbedding_subtypeVal
    (F := F) (measurable_one.indicator hs') fun l x ↦ hF l x
  simp only [hF, lintegral_const] at key
  rw [lintegral_mul_const _ (measurable_one.indicator hs'), hmap, lintegral_indicator_one hs',
    lintegral_indicator_one hs', cosetMeasure_def] at key
  rw [orbitalMeasure_apply _ _ _ hs, smul_apply, orbitalMeasure_apply _ _ _ hs, smul_eq_mul,
    mul_comm]
  -- The action of `H` on `G` through `H.subtype` is by definition the action by multiplication.
  exact key

end MeasureTheory.Measure
