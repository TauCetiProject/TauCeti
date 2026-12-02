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
the smallest stable open containing `U`. If `p` is moreover quasi-compact, saturating an affine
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

/-- The saturation of an open under a descent datum with universally open change of base. -/
noncomputable def saturation [UniversallyOpen p] (U : X.left.Opens) : X.left.Opens :=
  D.isOpenMap_act.functor.obj (r ⁻¹ᵁ U)

/-- The underlying set of the saturation is the image under the action of the arrows whose
source lies in the open. -/
@[simp]
theorem coe_saturation [UniversallyOpen p] (U : X.left.Opens) :
    (D.saturation U : Set X.left) = a '' (r ⁻¹' (U : Set X.left)) := by
  rw [saturation, IsOpenMap.coe_functor_obj, Scheme.Hom.coe_preimage]

/-- A point lies in the saturation when it is the image of an action with source in the open. -/
@[simp]
theorem mem_saturation [UniversallyOpen p] (U : X.left.Opens) (x : X.left) :
    x ∈ D.saturation U ↔ ∃ z : (A : Scheme.{u}), r z ∈ U ∧ a z = x := by
  rw [← SetLike.mem_coe, coe_saturation, Set.mem_image]
  simp only [Set.mem_preimage, SetLike.mem_coe]

/-- Every open is contained in its saturation. -/
theorem le_saturation [UniversallyOpen p] (U : X.left.Opens) : U ≤ D.saturation U := by
  intro x hx
  refine (D.mem_saturation U x).mpr ⟨D.isEquivalenceRelation.refl x, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.reflexivity₂]
    simpa using hx
  · rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.reflexivity₁]
    simp

/-- The saturation of an open is stable under the descent datum. -/
@[simp]
theorem isStable_saturation [UniversallyOpen p] (U : X.left.Opens) :
    D.IsStable (D.saturation U) := by
  apply isStable_of_forall_mem
  intro z hz
  obtain ⟨v, hv, hvr⟩ := (D.mem_saturation U _).mp hz
  obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback z v hvr.symm
  refine (D.mem_saturation U _).mpr ⟨D.isEquivalenceRelation.trans w, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.transitivity₂, Scheme.Hom.comp_apply]
    exact (congrArg r hw₂).symm ▸ hv
  · rw [← Scheme.Hom.comp_apply, IsEquivalenceRelation.transitivity₁, Scheme.Hom.comp_apply]
    exact congrArg a hw₁

/-- A stable open contains a saturation exactly when it contains the original open. -/
@[simp]
theorem saturation_le_iff [UniversallyOpen p] {U V : X.left.Opens} (hV : D.IsStable V) :
    D.saturation U ≤ V ↔ U ≤ V := by
  refine ⟨(D.le_saturation U).trans, fun h x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (D.mem_saturation U x).mp hx
  exact (isStable_iff.mp hV z).mpr (h hz)

/-- Saturation is monotone in the open being saturated. -/
@[gcongr]
theorem saturation_mono [UniversallyOpen p] {U V : X.left.Opens} (h : U ≤ V) :
    D.saturation U ≤ D.saturation V :=
  (D.saturation_le_iff (D.isStable_saturation V)).mpr (h.trans (D.le_saturation V))

/-- Saturation is a monotone operation on opens. -/
theorem saturation_monotone [UniversallyOpen p] : Monotone D.saturation :=
  fun _ _ ↦ D.saturation_mono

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

/-- A stable open is its own saturation. -/
@[simp]
theorem saturation_eq_self [UniversallyOpen p] {U : X.left.Opens} (h : D.IsStable U) :
    D.saturation U = U :=
  le_antisymm ((D.saturation_le_iff h).mpr le_rfl) (D.le_saturation U)

/-- An open is its own saturation exactly when it is stable. -/
@[simp]
theorem saturation_eq_self_iff [UniversallyOpen p] {U : X.left.Opens} :
    D.saturation U = U ↔ D.IsStable U :=
  ⟨fun h ↦ h ▸ D.isStable_saturation U, D.saturation_eq_self⟩

/-- Saturation fixes the whole scheme. -/
theorem saturation_top [UniversallyOpen p] : D.saturation ⊤ = ⊤ :=
  D.saturation_eq_self D.isStable_top

/-- Saturating an open twice gives the same open as saturating it once. -/
theorem saturation_saturation [UniversallyOpen p] (U : X.left.Opens) :
    D.saturation (D.saturation U) = D.saturation U :=
  D.saturation_eq_self (D.isStable_saturation U)

/-- Saturating a quasi-compact open preserves quasi-compactness when the base change
is universally open and quasi-compact. -/
theorem isCompact_saturation [UniversallyOpen p] [QuasiCompact p] (U : X.left.Opens)
    (hU : IsCompact (U : Set X.left)) : IsCompact (D.saturation U : Set X.left) := by
  rw [coe_saturation]
  exact (Scheme.Hom.isCompact_preimage r hU).image (Scheme.Hom.continuous a)

/-- Saturations of affine opens give a stable open cover. -/
theorem iSup_saturation_affineOpens_eq_top [UniversallyOpen p] :
    (⨆ U : X.left.affineOpens, D.saturation U.val) = ⊤ := by
  rw [← saturation_iSup, iSup_affineOpens_eq_top, saturation_top]

end TauCeti.DescentDatum
