/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Open

/-!
# Saturating opens of a descent datum

If the action map is open, for instance when the change of base `p` is universally open, the
saturation of an open `U` is the image under
the descent action of the inverse image of `U` along the second projection `S' ×_S X ⟶ X`. It is
the smallest stable open containing `U`, so `DescentDatum.saturation` is a `ClosureOperator` whose
closed opens are the stable ones. If `p` is moreover quasi-compact, saturating an affine
open produces a quasi-compact stable open, as used in [Stacks, Lemma 37.57.1](https://stacks.math.columbia.edu/tag/02W8).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Set

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

local notation "A" => pullback p (X.hom ≫ p)
local notation "a" => D.act
local notation "r" => pullback.snd p (X.hom ≫ p)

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
      have h₁ := congrArg (fun f : X.left ⟶ X.left ↦ f x) D.isEquivalenceRelation.reflexivity₁
      have h₂ := congrArg (fun f : X.left ⟶ X.left ↦ f x) D.isEquivalenceRelation.reflexivity₂
      simp only [Scheme.Hom.comp_apply, Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply]
        at h₁ h₂
      rw [← SetLike.mem_coe, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage]
      exact ⟨D.isEquivalenceRelation.refl x, by simpa [h₂] using hx, h₁⟩)
    (fun U ↦ by
      apply isStable_of_forall_mem
      intro z hz
      rw [← SetLike.mem_coe, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage] at hz ⊢
      rw [← Set.mem_preimage, ← Scheme.image_preimage_eq_of_isPullback
        (IsPullback.of_hasPullback r a).flip] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have h₁ := congrArg (fun f ↦ f w) D.isEquivalenceRelation.transitivity₁
      have h₂ := congrArg (fun f ↦ f w) D.isEquivalenceRelation.transitivity₂
      simp only [Scheme.Hom.comp_apply] at h₁ h₂
      exact ⟨D.isEquivalenceRelation.trans w, by simpa [Set.mem_preimage, h₂] using hw, h₁⟩)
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

end TauCeti.DescentDatum
