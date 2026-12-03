/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Open

/-!
# Saturating opens of a descent datum

If the change of base `p` is universally open, the saturation of an open `U` is the image under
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

/-- The image under the action of the arrows whose source lies in the open `U`; this is the
underlying map of `saturation`. -/
private noncomputable def saturationObj [UniversallyOpen p] (U : X.left.Opens) : X.left.Opens :=
  D.isOpenMap_act.functor.obj (r ⁻¹ᵁ U)

private theorem mem_saturationObj [UniversallyOpen p] (U : X.left.Opens) (x : X.left) :
    x ∈ D.saturationObj U ↔ ∃ z : (A : Scheme.{u}), r z ∈ U ∧ a z = x := by
  rw [← SetLike.mem_coe, saturationObj, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage,
    Set.mem_image]
  simp only [Set.mem_preimage, SetLike.mem_coe]

/-- The saturation of opens under a descent datum with universally open change of base, as a
closure operator whose closed opens are the stable ones: the saturation of `U` is the smallest
stable open containing `U`. -/
noncomputable def saturation [UniversallyOpen p] : ClosureOperator X.left.Opens :=
  .ofPred D.saturationObj D.IsStable
    (fun U x hx ↦ (D.mem_saturationObj U x).mpr ⟨D.isEquivalenceRelation.refl x, by
      rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.reflexivity₂]
      simpa using hx, by
      rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.reflexivity₁]
      simp⟩)
    (fun U ↦ by
      apply isStable_of_forall_mem
      intro z hz
      obtain ⟨v, hv, hvr⟩ := (D.mem_saturationObj U _).mp hz
      obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback z v hvr.symm
      refine (D.mem_saturationObj U _).mpr ⟨D.isEquivalenceRelation.trans w, ?_, ?_⟩
      · rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.transitivity₂, Scheme.Hom.comp_apply]
        exact (congrArg r hw₂).symm ▸ hv
      · rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.transitivity₁, Scheme.Hom.comp_apply]
        exact congrArg a hw₁)
    (fun U V h hV x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := (D.mem_saturationObj U x).mp hx
      exact (isStable_iff.mp hV z).mpr (h hz))

/-- The opens closed under saturation are exactly the stable ones. -/
@[simp]
theorem isClosed_saturation_iff [UniversallyOpen p] {U : X.left.Opens} :
    D.saturation.IsClosed U ↔ D.IsStable U :=
  Iff.rfl

/-- The saturation of an open is stable under the descent datum. -/
@[simp]
theorem isStable_saturation [UniversallyOpen p] (U : X.left.Opens) :
    D.IsStable (D.saturation U) :=
  D.isClosed_saturation_iff.mp (D.saturation.isClosed_closure U)

/-- The underlying set of the saturation is the image under the action of the arrows whose
source lies in the open. -/
@[simp]
theorem coe_saturation [UniversallyOpen p] (U : X.left.Opens) :
    (D.saturation U : Set X.left) = a '' (r ⁻¹' (U : Set X.left)) := by
  rw [saturation, ClosureOperator.ofPred_apply, saturationObj, IsOpenMap.coe_functor_obj,
    Scheme.Hom.coe_preimage]

/-- A point lies in the saturation when it is the image of an action with source in the open. -/
@[simp]
theorem mem_saturation [UniversallyOpen p] (U : X.left.Opens) (x : X.left) :
    x ∈ D.saturation U ↔ ∃ z : (A : Scheme.{u}), r z ∈ U ∧ a z = x :=
  D.mem_saturationObj U x

/-- The saturation of the empty open is empty. -/
@[simp]
theorem saturation_bot [UniversallyOpen p] : D.saturation ⊥ = ⊥ :=
  Opens.ext (by simp)

/-- Saturation commutes with binary unions of opens. -/
@[simp]
theorem saturation_sup [UniversallyOpen p] (U V : X.left.Opens) :
    D.saturation (U ⊔ V) = D.saturation U ⊔ D.saturation V :=
  Opens.ext (by simp [Set.preimage_union, Set.image_union])

/-- Saturation commutes with arbitrary unions of opens. -/
@[simp]
theorem saturation_iSup [UniversallyOpen p] {ι : Sort*} (U : ι → X.left.Opens) :
    D.saturation (⨆ i, U i) = ⨆ i, D.saturation (U i) :=
  Opens.ext (by simp [Set.preimage_iUnion, Set.image_iUnion])

/-- Saturation commutes with unions of sets of opens. -/
@[simp]
theorem saturation_sSup [UniversallyOpen p] (Us : Set X.left.Opens) :
    D.saturation (sSup Us) = sSup (D.saturation '' Us) := by
  rw [sSup_eq_iSup, sSup_image]
  simp only [saturation_iSup]

/-- Saturating a quasi-compact open preserves quasi-compactness when the base change
is universally open and quasi-compact. -/
theorem isCompact_saturation [UniversallyOpen p] [QuasiCompact p] (U : X.left.Opens)
    (hU : IsCompact (U : Set X.left)) : IsCompact (D.saturation U : Set X.left) := by
  rw [coe_saturation]
  exact (Scheme.Hom.isCompact_preimage r hU).image (Scheme.Hom.continuous a)

/-- Saturations of affine opens give a stable open cover. -/
theorem iSup_saturation_affineOpens_eq_top [UniversallyOpen p] :
    (⨆ U : X.left.affineOpens, D.saturation U.val) = ⊤ := by
  rw [← saturation_iSup, iSup_affineOpens_eq_top, ClosureOperator.closure_top]

end TauCeti.DescentDatum
