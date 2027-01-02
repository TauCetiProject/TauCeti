/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Group.Coset.Conjugacy
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Scaling
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Basic
public import TauCeti.MeasureTheory.Group.Conjugation
public import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.Topology.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Compact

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
measure is invariant under conjugation. Scaling the centralizer Haar measure by a
positive finite scalar scales the orbital measure by its inverse
(`MeasureTheory.Measure.orbitalMeasure_smul_subgroup_of_isClosed`). For a discrete subgroup `Γ` of
`H`, the orbital measure of `Γ ∖ G` is `vol(Γ ∖ H)` times that of `H ∖ G`. Integrating against this
measure gives the unweighted orbital integral. Its support in `G` is the closure of
the conjugacy class. If `γ` is central, the orbital measure is the point mass at `γ` times the
volume of `H ∖ G` (`MeasureTheory.Measure.orbitalMeasure_of_mem_center`).

If `H` is central, it centralizes every `γ`, and one can vary `γ` with `H` and the two measures
fixed. The orbital integral of a function is then a class function of `γ`
(`MeasureTheory.Measure.orbitalMeasure_conj_of_mem_centralizer`), translating `γ` by a central
element translates the orbital measure (`MeasureTheory.Measure.orbitalMeasure_mul_of_mem_center`),
and, if `G ⧸ H` is compact, the orbital integral of a locally constant function is locally constant
in `γ` (`MeasureTheory.Measure.isLocallyConstant_integral_orbitalMeasure`). This is the case of the
units of a quaternion division algebra over a local field, with its centre.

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

/-- The orbital measure of a central element `γ` is the point mass at `γ` times the volume of
`H \ G`. -/
theorem orbitalMeasure_of_mem_center (μ : Measure G) (ν : Measure H)
    (hH : H ≤ Subgroup.centralizer {γ}) (hγ : γ ∈ Subgroup.center G) :
    μ.orbitalMeasure ν hH = ν.cutoffMeasure μ Set.univ • dirac γ := by
  have hconst : H.conjugacyOrbitMap hH = fun _ ↦ γ := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      rw [Subgroup.conjugacyOrbitMap_mk, mul_assoc, ← Subgroup.mem_center_iff.1 hγ x,
        inv_mul_cancel_left]
  -- `conjugacyOrbitMap` is defined on the quotient by `rightRel H`, and `quotientMeasure` lives on
  -- the one by `MulAction.orbitRel H G`. The two relations are equal by definition but not
  -- syntactically, so `hconst` is applied with `congrArg`, for the second quotient.
  have hmap : Measure.map (α := MulAction.orbitRel.Quotient H G) (H.conjugacyOrbitMap hH)
      (ν.quotientMeasure μ) = (ν.quotientMeasure μ).map fun _ ↦ γ :=
    congrArg (Measure.map · _) hconst
  rw [orbitalMeasure_def, hmap, map_const, quotientMeasure_apply _ _ MeasurableSet.univ,
    Set.preimage_univ]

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
  rw [orbitalMeasure_of_mem_center _ _ _ (Subgroup.mem_center_iff.2 fun x ↦
    Subgroup.mem_centralizer_singleton_iff.1 (hγ (Subgroup.mem_top x))), hmass, one_smul]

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

/-- A measurable property of all the conjugates of `γ` holds almost everywhere for the orbital
measure. -/
theorem ae_orbitalMeasure {p : G → Prop} (hp : MeasurableSet {z | p z})
    (h : ∀ x : G, p (x⁻¹ * γ * x)) : ∀ᵐ z ∂μ.orbitalMeasure ν hH, p z := by
  rw [orbitalMeasure_eq_map, ae_map_iff (by fun_prop) hp]
  exact .of_forall h

/-- **A function which is constant on the conjugacy class of `γ` factors out of the orbital
integral at `γ`.** -/
theorem integral_smul_const_orbitalMeasure_of_forall_conj_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] (ζ : G → 𝕜)
    {Φ : G → E}
    (hΦ : ∀ x : G, Φ (x⁻¹ * γ * x) = Φ γ) (hm : MeasurableSet {z | Φ z = Φ γ}) :
    ∫ z, ζ z • Φ z ∂μ.orbitalMeasure ν hH = (∫ z, ζ z ∂μ.orbitalMeasure ν hH) • Φ γ := by
  rw [← integral_smul_const]
  exact integral_congr_ae <| (ae_orbitalMeasure μ ν hH hm hΦ).mono fun z hz ↦ congrArg (ζ z • ·) hz

/-- For the trivial subgroup, the orbital measure of `γ` is the image of the measure on the whole
group under `x ↦ x⁻¹ γ x`. -/
@[simp]
theorem orbitalMeasure_count_bot (γ : G) :
    μ.orbitalMeasure (count : Measure (⊥ : Subgroup G))
      (bot_le : ⊥ ≤ Subgroup.centralizer {γ}) = μ.map fun x ↦ x⁻¹ * γ * x := by
  rw [orbitalMeasure_eq_map, cutoffMeasure_count_of_subsingleton]

/-- The orbital measure of `z * γ`, for a central element `z`, is the translate by `z` of the
orbital measure of `γ`. -/
theorem orbitalMeasure_mul_of_mem_center {z : G} (hz : z ∈ Subgroup.center G)
    (hzH : H ≤ Subgroup.centralizer {z * γ}) :
    μ.orbitalMeasure ν hzH = (μ.orbitalMeasure ν hH).map (z * ·) := by
  rw [orbitalMeasure_eq_map, orbitalMeasure_eq_map, map_map (by fun_prop) (by fun_prop)]
  congr 1 with x
  simp only [Function.comp_apply, ← mul_assoc, Subgroup.mem_center_iff.1 hz x⁻¹]

/-- **Orbital integrals over a cocompact central subgroup are locally constant.** If `H` is a
central subgroup with `G ⧸ H` compact, then the orbital integral at `γ` of a locally constant
function is a locally constant function of `γ`. -/
theorem isLocallyConstant_integral_orbitalMeasure [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [SecondCountableTopology G] [CompactSpace (G ⧸ H)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : IsLocallyConstant f)
    (hc : H ≤ Subgroup.center G) :
    IsLocallyConstant fun γ : G ↦
      ∫ z, f z ∂μ.orbitalMeasure ν (hc.trans (Subgroup.center_le_centralizer {γ})) := by
  -- `f (x⁻¹ * γ * x)` is a locally constant function `F` of `(x H, γ)`; below we use that
  -- `F (x H, γ) = f (x⁻¹ * γ * x)` holds by definition of the lift to the quotient
  let F (p : (G ⧸ H) × G) : E := Quotient.liftOn' p.1 (fun x ↦ f (x⁻¹ * p.2 * x)) fun x y hxy ↦ by
    obtain ⟨n, rfl⟩ : ∃ n : H, y = x * n := ⟨⟨_, QuotientGroup.leftRel_apply.1 hxy⟩, by simp⟩
    simpa [Subgroup.smul_def, mul_assoc] using congrArg f (conj_smul_eq_of_le_centralizer
      (hc.trans (Subgroup.center_le_centralizer {x⁻¹ * p.2 * x})) n 1).symm
  have hF : IsLocallyConstant F :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := H)).prodMap
      .id).isQuotientMap.isLocallyConstant_comp_iff.1
        (hf.comp_continuous (f := fun p : G × G ↦ p.1⁻¹ * p.2 * p.1) (by fun_prop))
  have h := IsLocallyConstant.of_uncurry (f := fun γ q ↦ F (q, γ))
    (hF.comp_continuous continuous_swap)
  convert h.comp fun φ : G ⧸ H → E ↦ ∫ x, φ (x : G ⧸ H) ∂ν.cutoffMeasure μ using 2 with γ
  exact integral_orbitalMeasure _ _ _ hf.continuous.aestronglyMeasurable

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

/-- **Conjugating the representative by an element which centralizes `H` preserves the orbital
measure**, for fixed `H` and fixed measures. For a central subgroup `H` this applies to every `y`.
For an arbitrary `y`, see `MeasureTheory.Measure.orbitalMeasure_conj`. -/
theorem orbitalMeasure_conj_of_mem_centralizer [μ.IsMulLeftInvariant] {y : G}
    (hy : y ∈ Subgroup.centralizer (H : Set G)) (hyH : H ≤ Subgroup.centralizer {y * γ * y⁻¹}) :
    μ.orbitalMeasure ν hyH = μ.orbitalMeasure ν hH := by
  have htrans (h : H) (x : G) : y⁻¹ * (h • x) = h • (y⁻¹ * x) := by
    simp only [Subgroup.smul_def, smul_eq_mul, ← mul_assoc,
      Subgroup.mem_centralizer_iff.1 (inv_mem hy) h h.property]
  have hdist := identDistrib_cutoffMeasure_comp (ν := ν) (μ := μ) (MeasurePreserving.id ν)
    (measurePreserving_mul_left μ y⁻¹) htrans (F := fun x : G ↦ x⁻¹ * γ * x) (by fun_prop)
    (conj_smul_eq_of_le_centralizer hH)
  simpa [orbitalMeasure_eq_map, Function.comp_def, mul_assoc] using hdist.map_eq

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

/-- Scaling a right invariant Haar measure on a closed subgroup `H` of a second countable locally
compact Hausdorff group by `c` scales the orbital measure by `c⁻¹`. -/
theorem orbitalMeasure_smul_subgroup_of_isClosed [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [BorelSpace G] (μ : Measure G)
    [SFinite μ] [SMulInvariantMeasure H G μ] [IsClosed (H : Set G)] (ν : Measure H)
    [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (hH : H ≤ Subgroup.centralizer {γ}) (c : ℝ≥0∞ˣ) :
    μ.orbitalMeasure ((c : ℝ≥0∞) • ν) hH = (↑c⁻¹ : ℝ≥0∞) • μ.orbitalMeasure ν hH := by
  have := ‹IsClosed (H : Set G)›.locallyCompactSpace
  have := ν.isInvInvariant_of_isMulRightInvariant
  have := Subgroup.hasOrbitCutoff_of_isClosed (G := G) ν
  exact orbitalMeasure_smul_subgroup μ ν hH c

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
