/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Open
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen

/-!
# Saturating opens of a descent datum

If the action map is open, for instance when the change of base `p` is universally open, the
saturation of an open `U` is the image under
the descent action of the inverse image of `U` along the second projection `S' ×_S X ⟶ X`. It is
the smallest stable open containing `U`, so `DescentDatum.saturation` is a `ClosureOperator` whose
closed opens are the stable ones. If `p` is moreover quasi-compact, saturating an affine
open produces a quasi-compact stable open, as used in [Stacks, Lemma 37.57.1](https://stacks.math.columbia.edu/tag/02W8).

If the source projection is universally closed, the fibre-containment open of the preimage
under the action is the largest stable open contained in a given open. This is the stable-open
construction used in SGA 1, Exposé VIII, Corollary 7.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Set

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

local notation "A" => pullback p (X.hom ≫ p)
local notation "a" => D.act
local notation "r" => pullback.snd p (X.hom ≫ p)

/-- Every point is joined to itself by an arrow of the descent relation. -/
theorem exists_orbit_arrow_refl (x : X.left) :
    ∃ z : (A : Scheme.{u}), r z = x ∧ a z = x := by
  have h₁ := congrArg (fun g : X.left ⟶ X.left ↦ g x) D.isEquivalenceRelation.reflexivity₁
  have h₂ := congrArg (fun g : X.left ⟶ X.left ↦ g x) D.isEquivalenceRelation.reflexivity₂
  simp only [Scheme.Hom.comp_apply, Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply]
    at h₁ h₂
  exact ⟨D.isEquivalenceRelation.refl x, h₂, h₁⟩

/-- Composable arrows of the descent relation join the source of the first to the target
of the second. -/
theorem exists_orbit_arrow_trans (z w : (A : Scheme.{u})) (h : r w = a z) :
    ∃ v : (A : Scheme.{u}), r v = r z ∧ a v = a w := by
  obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback w z h
  have h₁ := congrArg (fun g ↦ g t) D.isEquivalenceRelation.transitivity₁
  have h₂ := congrArg (fun g ↦ g t) D.isEquivalenceRelation.transitivity₂
  simp only [Scheme.Hom.comp_apply, ht₁, ht₂] at h₁ h₂
  exact ⟨D.isEquivalenceRelation.trans t, h₂, h₁⟩

/-- The action map of a descent datum is open if the change of base is universally open. -/
theorem isOpenMap_act [UniversallyOpen p] : IsOpenMap D.act := by
  rw [← D.isEquivalenceRelation.symmetry₂]
  exact (Scheme.Hom.isOpenMap r).comp D.isEquivalenceRelation.symm.isOpenEmbedding.isOpenMap

/-- The saturation of opens under a descent datum with open action map, as a closure operator
whose closed opens are the stable ones: the saturation of `U` is the image under the action of the
arrows whose source lies in `U`, and it is the smallest stable open containing `U`. -/
noncomputable def saturation (ha : IsOpenMap D.act) : ClosureOperator X.left.Opens :=
  .ofPred (fun U ↦ ha.functor.obj (r ⁻¹ᵁ U)) D.IsStable
    (fun U x hx ↦ by
      obtain ⟨z, hz, ha⟩ := D.exists_orbit_arrow_refl x
      rw [← SetLike.mem_coe, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage]
      exact ⟨z, by simpa [hz] using hx, ha⟩)
    (fun U ↦ by
      apply isStable_of_forall_mem
      intro z hz
      rw [← SetLike.mem_coe, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage] at hz ⊢
      obtain ⟨w, hw, hwz⟩ := hz
      obtain ⟨v, hv, hav⟩ := D.exists_orbit_arrow_trans w z hwz.symm
      exact ⟨v, by simpa [Set.mem_preimage, hv] using hw, hav⟩)
    (fun U V h hV ↦ by
      rw [← SetLike.coe_subset_coe, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage]
      exact Set.image_subset_iff.mpr fun z hz ↦ (isStable_iff.mp hV z).mpr (h hz))

variable {D}

/-- The opens closed under saturation are exactly the stable ones. -/
@[simp]
theorem isClosed_saturation_iff (ha : IsOpenMap D.act) {U : X.left.Opens} :
    (D.saturation ha).IsClosed U ↔ D.IsStable U := by
  simp [saturation]

/-- An open is its own saturation exactly when it is stable. -/
@[simp]
theorem saturation_eq_self_iff (ha : IsOpenMap D.act) {U : X.left.Opens} :
    D.saturation ha U = U ↔ D.IsStable U :=
  (D.saturation ha).isClosed_iff.symm.trans (isClosed_saturation_iff ha)

/-- The saturation of an open is stable under the descent datum. -/
@[simp]
theorem isStable_saturation (ha : IsOpenMap D.act) (U : X.left.Opens) :
    D.IsStable (D.saturation ha U) :=
  (isClosed_saturation_iff ha).mp ((D.saturation ha).isClosed_closure U)

/-- The underlying set of the saturation is the image under the action of the arrows whose
source lies in the open. -/
@[simp]
theorem coe_saturation (ha : IsOpenMap D.act) (U : X.left.Opens) :
    (D.saturation ha U : Set X.left) = a '' (r ⁻¹' (U : Set X.left)) := by
  rw [saturation, ClosureOperator.ofPred_apply, IsOpenMap.coe_functor_obj,
    Scheme.Hom.coe_preimage]

/-- A point lies in the saturation when it is the image of an action with source in the open. -/
@[simp]
theorem mem_saturation (ha : IsOpenMap D.act) (U : X.left.Opens) (x : X.left) :
    x ∈ D.saturation ha U ↔ ∃ z : (A : Scheme.{u}), r z ∈ U ∧ a z = x := by
  rw [← SetLike.mem_coe, coe_saturation, Set.mem_image]
  simp only [Set.mem_preimage, SetLike.mem_coe]

/-- The saturation of the empty open is empty. -/
@[simp]
theorem saturation_bot (ha : IsOpenMap D.act) : D.saturation ha ⊥ = ⊥ :=
  Opens.ext (by simp)

/-- Saturation commutes with binary unions of opens. -/
@[simp]
theorem saturation_sup (ha : IsOpenMap D.act) (U V : X.left.Opens) :
    D.saturation ha (U ⊔ V) = D.saturation ha U ⊔ D.saturation ha V :=
  Opens.ext (by simp [Set.preimage_union, Set.image_union])

/-- Saturation commutes with arbitrary unions of opens. -/
@[simp]
theorem saturation_iSup (ha : IsOpenMap D.act) {ι : Sort*} (U : ι → X.left.Opens) :
    D.saturation ha (⨆ i, U i) = ⨆ i, D.saturation ha (U i) :=
  Opens.ext (by simp [Set.preimage_iUnion, Set.image_iUnion])

/-- Saturation commutes with unions of sets of opens. -/
@[simp]
theorem saturation_sSup (ha : IsOpenMap D.act) (Us : Set X.left.Opens) :
    D.saturation ha (sSup Us) = sSup (D.saturation ha '' Us) := by
  rw [sSup_eq_iSup, sSup_image]
  simp only [saturation_iSup ha]

/-- Saturating a quasi-compact open preserves quasi-compactness when the projection to the source
of the action is quasi-compact, for instance when the change of base is quasi-compact. -/
theorem isCompact_saturation (ha : IsOpenMap D.act) [QuasiCompact r] (U : X.left.Opens)
    (hU : IsCompact (U : Set X.left)) : IsCompact (D.saturation ha U : Set X.left) := by
  rw [coe_saturation]
  exact (Scheme.Hom.isCompact_preimage r hU).image (Scheme.Hom.continuous a)

/-- Saturations of affine opens give a stable open cover. -/
theorem iSup_saturation_affineOpens_eq_top (ha : IsOpenMap D.act) :
    (⨆ U : X.left.affineOpens, D.saturation ha U.val) = ⊤ := by
  rw [← saturation_iSup ha, iSup_affineOpens_eq_top, ClosureOperator.closure_top]

variable (D)

/-- The open of points whose entire descent orbit lies in `U` is contained in `U`. -/
theorem fiberSubsetOpen_le [UniversallyClosed r] (U : X.left.Opens) :
    (r).fiberSubsetOpen (D.act ⁻¹ᵁ U) ≤ U := by
  intro x hx
  obtain ⟨z, hz, ha⟩ := D.exists_orbit_arrow_refl x
  exact ha ▸ ((r).mem_fiberSubsetOpen _ x).mp hx z hz

/-- The open of points whose entire descent orbit lies in `U` is stable. -/
@[simp]
theorem isStable_fiberSubsetOpen [UniversallyClosed r] (U : X.left.Opens) :
    D.IsStable ((r).fiberSubsetOpen (D.act ⁻¹ᵁ U)) := by
  refine isStable_of_forall_mem fun z hz ↦ ((r).mem_fiberSubsetOpen _ (D.act z)).mpr ?_
  intro w hw
  obtain ⟨v, hv, ha⟩ := D.exists_orbit_arrow_trans z w hw
  rw [Scheme.Hom.mem_preimage, ← ha]
  exact ((r).mem_fiberSubsetOpen _ (r z)).mp hz v hv

variable {D} in
/-- A stable open is contained in the fibre-containment open exactly when it lies in `U`. -/
theorem IsStable.le_fiberSubsetOpen_iff [UniversallyClosed r] {V U : X.left.Opens}
    (hV : D.IsStable V) : V ≤ (r).fiberSubsetOpen (D.act ⁻¹ᵁ U) ↔ V ≤ U := by
  refine ⟨fun h ↦ h.trans (D.fiberSubsetOpen_le U), fun h ↦ ?_⟩
  rw [Scheme.Hom.le_fiberSubsetOpen_iff]
  exact fun z hz ↦ h ((isStable_iff.mp hV z).mpr hz)

/-- An open equals its fibre-containment open under the action exactly when it is stable. -/
@[simp]
theorem fiberSubsetOpen_eq_self_iff [UniversallyClosed r] {U : X.left.Opens} :
    (r).fiberSubsetOpen (D.act ⁻¹ᵁ U) = U ↔ D.IsStable U := by
  refine ⟨fun h ↦ h ▸ D.isStable_fiberSubsetOpen U, fun h ↦ ?_⟩
  exact le_antisymm (D.fiberSubsetOpen_le U) (h.le_fiberSubsetOpen_iff.mpr le_rfl)

end TauCeti.DescentDatum
