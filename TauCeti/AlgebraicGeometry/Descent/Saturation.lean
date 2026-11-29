/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Open
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Saturating opens of a descent datum

The smallest stable open containing an open subset is its image under the descent action.
If the change of base is universally open and quasi-compact, saturating an affine open
produces a quasi-compact stable open, as used in [Stacks, Lemma 37.57.1](https://stacks.math.columbia.edu/tag/02W8).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Set

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

local notation "A" => pullback p (X.hom ≫ p)
local notation "a" => D.act
local notation "r" => pullback.snd p (X.hom ≫ p)
local notation "l" => pullback.fst p (X.hom ≫ p)

private noncomputable def actionSwap : A ⟶ A :=
  pullback.lift (r ≫ X.hom) a (by rw [Category.assoc, D.act_comp_hom_comp])

private theorem actionSwap_comp_act : D.actionSwap ≫ a = r := D.lift_act_comp_act

private theorem actionSwap_comp_snd : D.actionSwap ≫ r = a := pullback.lift_snd _ _ _

private theorem actionSwap_comp_self : D.actionSwap ≫ D.actionSwap = 𝟙 _ :=
  pullback.hom_ext (by
    rw [Category.assoc, show D.actionSwap ≫ l = r ≫ X.hom from pullback.lift_fst _ _ _,
      ← Category.assoc, D.actionSwap_comp_snd, D.act_hom, Category.id_comp])
    (by rw [Category.assoc, D.actionSwap_comp_snd, D.actionSwap_comp_act, Category.id_comp])

private noncomputable def actionSwapIso : A ≅ A where
  hom := D.actionSwap
  inv := D.actionSwap
  hom_inv_id := D.actionSwap_comp_self
  inv_hom_id := D.actionSwap_comp_self

private theorem isOpenMap_act [UniversallyOpen p] : IsOpenMap a := by
  rw [← D.actionSwap_comp_snd]
  exact (Scheme.Hom.isOpenMap r).comp (Scheme.homeoOfIso D.actionSwapIso).isOpenMap

/-- The saturation of an open under a descent datum with universally open change of base. -/
noncomputable def saturation [UniversallyOpen p] (U : X.left.Opens) : X.left.Opens :=
  ⟨a '' (r ⁻¹' (U : Set X.left)), D.isOpenMap_act _ (U.isOpen.preimage (Scheme.Hom.continuous r))⟩

/-- A point lies in the saturation when it is the image of an action with source in the open. -/
@[simp]
theorem mem_saturation [UniversallyOpen p] (U : X.left.Opens) (x : X.left) :
    x ∈ D.saturation U ↔ ∃ z : (A : Scheme.{u}), r z ∈ U ∧ a z = x :=
  Iff.rfl

/-- Every point of an open is in its saturation, by the identity action. -/
theorem le_saturation [UniversallyOpen p] (U : X.left.Opens) : U ≤ D.saturation U := by
  intro x hx
  refine (D.mem_saturation U x).mpr ⟨pullback.lift X.hom (𝟙 _) (by simp) x, ?_, ?_⟩
  · rwa [← Scheme.Hom.comp_apply, pullback.lift_snd]
  · rw [← Scheme.Hom.comp_apply, D.lift_act]
    rfl

/-- Saturation is stable by the cocycle condition for the descent action. -/
theorem isStable_saturation [UniversallyOpen p] (U : X.left.Opens) :
    D.IsStable (D.saturation U) := by
  apply isStable_of_forall_mem
  intro z hz
  obtain ⟨v, hv, hvr⟩ := (D.mem_saturation U _).mp hz
  -- Lift the two composable points to a point of the scheme of composable action arrows.
  obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback z v hvr.symm
  let B := pullback r a
  let i : B ⟶ A := pullback.fst r a
  let j : B ⟶ A := pullback.snd r a
  have hij : i ≫ r = j ≫ a := pullback.condition
  let g : B ⟶ pullback p (l ≫ p) :=
    pullback.lift (i ≫ l) j (by
      rw [Category.assoc, pullback.condition (f := p) (g := X.hom ≫ p), ← Category.assoc,
        hij, Category.assoc, D.act_hom_assoc, pullback.condition])
  have hg₁ : g ≫ pullback.fst p (l ≫ p) = i ≫ l := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd p (l ≫ p) = j := pullback.lift_snd _ _ _
  let f : B ⟶ A :=
    pullback.lift (i ≫ l) (j ≫ r) (by
      rw [Category.assoc, pullback.condition (f := p) (g := X.hom ≫ p), ← Category.assoc,
        hij, Category.assoc, D.act_comp_hom_comp, Category.assoc])
  -- On that scheme the cocycle identifies the action after composition with the second action.
  have hfi : f ≫ a = i ≫ a := by
    have h := g ≫= D.act_assoc
    simp only [← Category.assoc] at h
    let l' := pullback.fst p (l ≫ p)
    let r' := pullback.snd p (l ≫ p)
    have hleft : g ≫ pullback.lift l' (r' ≫ a)
        (by rw [Category.assoc, D.act_hom_assoc]; exact pullback.condition) = i := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, l', hg₁]
      · simp only [Category.assoc, pullback.lift_snd, r', reassoc_of% hg₂]
        exact hij.symm
    have hright : g ≫ pullback.lift l' (r' ≫ r)
        (by
          rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]
          exact pullback.condition) = f := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, l', hg₁, f]
      · simp only [Category.assoc, pullback.lift_snd, r', reassoc_of% hg₂, f]
    rw [hleft, hright] at h
    exact h.symm
  refine (D.mem_saturation U _).mpr ⟨f w, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, show f ≫ r = j ≫ r from pullback.lift_snd _ _ _,
      Scheme.Hom.comp_apply, show j w = v from hw₂]
    exact hv
  · rw [← Scheme.Hom.comp_apply, hfi, Scheme.Hom.comp_apply, show i w = z from hw₁]

/-- A stable open contains a saturation exactly when it contains the original open. -/
theorem saturation_le_iff [UniversallyOpen p] {U V : X.left.Opens} (hV : D.IsStable V) :
    D.saturation U ≤ V ↔ U ≤ V := by
  refine ⟨(D.le_saturation U).trans, fun h x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (D.mem_saturation U x).mp hx
  exact (isStable_iff.mp hV z).mpr (h hz)

/-- Saturating a quasi-compact open preserves quasi-compactness when the base change
is quasi-compact. -/
theorem isCompact_saturation [UniversallyOpen p] [QuasiCompact p] (U : X.left.Opens)
    (hU : IsCompact (U : Set X.left)) : IsCompact (D.saturation U : Set X.left) := by
  exact (Scheme.Hom.isCompact_preimage r hU).image (Scheme.Hom.continuous a)


/-- Saturations of affine opens give a stable quasi-compact open cover. -/
theorem iSup_saturation_affineOpens [UniversallyOpen p] :
    (⨆ U : X.left.affineOpens, D.saturation U.val) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.left.Opens)) (x := x) (by simp)
  exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, D.le_saturation U hxU⟩

end TauCeti.DescentDatum
