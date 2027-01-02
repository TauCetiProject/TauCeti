/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
import TauCeti.CategoryTheory.Retract.Basic

/-!
# Retracts and biproducts

In a category with zero morphisms, a biproduct of retracts is a retract of the biproduct:

* `CategoryTheory.Retract.mapBiproduct`: `⨁ X` as a retract of `⨁ Y`, if each `X j` is a retract of
  `Y j`.

Binary biproducts also serve to compose retracts of arrows. Let `F : C ⥤ D` be a fully
faithful functor out of a preadditive category `C`.

* `CategoryTheory.Retract.biprodSwapIso`: given a common retract `Q : D` of `F.obj B` and
  `F.obj B'`, the involution of `B ⊞ B'` exchanging the two copies of `Q`
  (`CategoryTheory.Retract.i_map_inl_map_biprodSwapIso_hom`,
  `CategoryTheory.Retract.map_biprodSwapIso_hom_map_snd_r`).
* `CategoryTheory.Retract.exists_map_biprod_iso`: for retracts `M` of `P` and `N` of `N'`, and a
  functor `G` that preserves zero morphisms and binary biproducts, not necessarily full or faithful,
  with `G P ≅ N'`, an isomorphism `G M ≅ N` extends to an isomorphism `G (P ⊞ P) ≅ N' ⊞ N'`. Here
  only the target of `G` has to be preadditive.
* `CategoryTheory.RetractArrow.compBiprodPreimage`: if `i : P ⟶ Q` and `j : Q ⟶ R` are retracts
  of `F.map a` and `F.map b`, then `i ≫ j` is a retract of the image under `F` of
  `(a ⊞ 𝟙 B') ≫ θ ≫ (𝟙 B ⊞ b)`, where `θ` is `biprodSwapIso`.
-/

public section

namespace CategoryTheory

open Limits

namespace Retract

variable {C J : Type*} [Category* C] [HasZeroMorphisms C] {X Y : J → C} [HasBiproduct X]
  [HasBiproduct Y]

/-- If each `X j` is a retract of `Y j`, then `⨁ X` is a retract of `⨁ Y`. -/
noncomputable def mapBiproduct (r : ∀ j, Retract (X j) (Y j)) : Retract (⨁ X) (⨁ Y) where
  i := biproduct.map fun j ↦ (r j).i
  r := biproduct.map fun j ↦ (r j).r
  retract := by ext; simp

@[simp]
theorem mapBiproduct_i (r : ∀ j, Retract (X j) (Y j)) :
    (mapBiproduct r).i = biproduct.map fun j ↦ (r j).i := (rfl)

@[simp]
theorem mapBiproduct_r (r : ∀ j, Retract (X j) (Y j)) :
    (mapBiproduct r).r = biproduct.map fun j ↦ (r j).r := (rfl)

end Retract

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] {F : C ⥤ D}
  [F.Full] [F.Faithful]

namespace Retract

variable {Q : D} {B B' : C} [HasBinaryBiproduct B B']
  (r₁ : Retract Q (F.obj B)) (r₂ : Retract Q (F.obj B'))

private noncomputable def biprodSwap : B ⊞ B' ⟶ B ⊞ B' :=
  biprod.desc
    (biprod.lift (𝟙 B - F.preimage (r₁.r ≫ r₁.i)) (F.preimage (r₁.r ≫ r₂.i)))
    (biprod.lift (F.preimage (r₂.r ≫ r₁.i)) (𝟙 B' - F.preimage (r₂.r ≫ r₂.i)))

private theorem biprodSwap_comp_self :
    biprodSwap r₁ r₂ ≫ biprodSwap r₁ r₂ = 𝟙 (B ⊞ B') := by
  ext <;> simp [biprodSwap, Preadditive.comp_sub, Preadditive.sub_comp]

/-- The involution of `B ⊞ B'` exchanging the two copies of the common retract `Q` of `F.obj B`
and `F.obj B'`. Its off-diagonal entries lift the maps through `Q` by full faithfulness of `F`.
The diagonal entries are the complementary idempotents in `C`. -/
noncomputable def biprodSwapIso : B ⊞ B' ≅ B ⊞ B' where
  hom := biprodSwap r₁ r₂
  inv := biprodSwap r₁ r₂
  hom_inv_id := biprodSwap_comp_self r₁ r₂
  inv_hom_id := biprodSwap_comp_self r₁ r₂

/-- `biprodSwapIso` is an involution. -/
@[simp]
theorem biprodSwapIso_inv : (r₁.biprodSwapIso r₂).inv = (r₁.biprodSwapIso r₂).hom :=
  (rfl)

/-- `biprodSwapIso` is self-inverse. -/
@[reassoc (attr := simp)]
theorem biprodSwapIso_hom_comp_self :
    (r₁.biprodSwapIso r₂).hom ≫ (r₁.biprodSwapIso r₂).hom = 𝟙 (B ⊞ B') :=
  biprodSwap_comp_self r₁ r₂

/-- Action of `biprodSwapIso` on the first summand. -/
@[reassoc (attr := simp)]
theorem inl_biprodSwapIso_hom :
    biprod.inl ≫ (r₁.biprodSwapIso r₂).hom =
      biprod.lift (𝟙 B - F.preimage (r₁.r ≫ r₁.i)) (F.preimage (r₁.r ≫ r₂.i)) := by
  simp [biprodSwapIso, biprodSwap]

/-- Action of `biprodSwapIso` on the second summand. -/
@[reassoc (attr := simp)]
theorem inr_biprodSwapIso_hom :
    biprod.inr ≫ (r₁.biprodSwapIso r₂).hom =
      biprod.lift (F.preimage (r₂.r ≫ r₁.i)) (𝟙 B' - F.preimage (r₂.r ≫ r₂.i)) := by
  simp [biprodSwapIso, biprodSwap]

/-- First projection of `biprodSwapIso`. -/
@[reassoc (attr := simp)]
theorem biprodSwapIso_hom_fst :
    (r₁.biprodSwapIso r₂).hom ≫ biprod.fst =
      biprod.desc (𝟙 B - F.preimage (r₁.r ≫ r₁.i)) (F.preimage (r₂.r ≫ r₁.i)) := by
  ext <;> simp

/-- Second projection of `biprodSwapIso`. -/
@[reassoc (attr := simp)]
theorem biprodSwapIso_hom_snd :
    (r₁.biprodSwapIso r₂).hom ≫ biprod.snd =
      biprod.desc (F.preimage (r₁.r ≫ r₂.i)) (𝟙 B' - F.preimage (r₂.r ≫ r₂.i)) := by
  ext <;> simp

/-- `biprodSwapIso` carries the copy of `Q` in the first summand to the copy in the second. -/
@[reassoc]
theorem i_map_inl_map_biprodSwapIso_hom :
    r₁.i ≫ F.map biprod.inl ≫ F.map (r₁.biprodSwapIso r₂).hom = r₂.i ≫ F.map biprod.inr := by
  have h : F.preimage (r₁.r ≫ r₁.i) ≫ biprod.inl ≫ (r₁.biprodSwapIso r₂).hom =
      F.preimage (r₁.r ≫ r₂.i) ≫ biprod.inr := by
    ext <;> simp [Preadditive.comp_sub]
  simpa only [F.map_comp, F.map_preimage, Category.assoc, retract_assoc] using
    congrArg (r₁.i ≫ F.map ·) h

/-- After `biprodSwapIso`, the projection to the copy of `Q` in the second summand is the
projection to the copy in the first. -/
@[reassoc]
theorem map_biprodSwapIso_hom_map_snd_r :
    F.map (r₁.biprodSwapIso r₂).hom ≫ F.map biprod.snd ≫ r₂.r = F.map biprod.fst ≫ r₁.r := by
  have h : (r₁.biprodSwapIso r₂).hom ≫ biprod.snd ≫ F.preimage (r₂.r ≫ r₂.i) =
      biprod.fst ≫ F.preimage (r₁.r ≫ r₂.i) := by
    ext <;> simp [Preadditive.sub_comp]
  simpa only [F.map_comp, F.map_preimage, Category.assoc, retract, Category.comp_id] using
    congrArg (F.map · ≫ r₂.r) h

/-- **Extension of an isomorphism from retracts to doubled objects.** Let `M` be a retract of `P`
and `N` a retract of `N'`, and let `F` be a functor to a preadditive category that preserves zero
morphisms and binary biproducts, with `F P ≅ N'`. Then an isomorphism `F M ≅ N` extends to an
isomorphism `F (P ⊞ P) ≅ N' ⊞ N'` that is compatible with the inclusions and the projections of the
retracts in the first summands. -/
theorem exists_map_biprod_iso {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] {F : C ⥤ D}
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F] {M P : C} {N N' : D}
    (r : Retract M P) (s : Retract N N') (l : F.obj M ≅ N) (e : F.obj P ≅ N') :
    ∃ L : F.obj (P ⊞ P) ≅ N' ⊞ N',
      F.map (r.i ≫ biprod.inl) ≫ L.hom = l.hom ≫ s.i ≫ biprod.inl ∧
      F.map (biprod.fst ≫ r.r) ≫ l.hom = L.hom ≫ biprod.fst ≫ s.r := by
  let s' : Retract (F.obj M) N' := l.retract.trans s
  -- `θ` exchanges the copies of `F.obj M` in `F.obj P` and in `N'`.
  let θ : F.obj P ⊞ N' ≅ F.obj P ⊞ N' := biprodSwapIso (F := 𝟭 D) (r.map F) s'
  have hi : F.map r.i ≫ biprod.inl ≫ θ.hom = l.hom ≫ s.i ≫ biprod.inr := by
    simpa only [Functor.id_map, Functor.id_obj, Retract.map_i, Retract.trans_i, Iso.retract_i,
      Category.assoc, s'] using (r.map F).i_map_inl_map_biprodSwapIso_hom (F := 𝟭 D) s'
  have hr : θ.hom ≫ biprod.snd ≫ s.r = biprod.fst ≫ F.map r.r ≫ l.hom := by
    rw [← cancel_mono l.inv]
    simpa only [Functor.id_map, Functor.id_obj, Retract.map_r, Retract.trans_r, Iso.retract_r,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, s'] using
        (r.map F).map_biprodSwapIso_hom_map_snd_r (F := 𝟭 D) s'
  have hinl : F.map biprod.inl ≫ biprod.lift (F.map biprod.fst) (F.map biprod.snd) =
      (biprod.inl : F.obj P ⟶ F.obj P ⊞ F.obj P) := by
    rw [← F.mapBiprod_hom, ← Iso.eq_comp_inv, F.mapBiprod_inv, biprod.inl_desc]
  have hinr : biprod.inr ≫ biprod.lift biprod.snd biprod.fst =
      (biprod.inl : N' ⟶ N' ⊞ F.obj P) := by
    ext <;> simp
  refine ⟨F.mapBiprod P P ≪≫ biprod.mapIso (Iso.refl _) e ≪≫ θ ≪≫ biprod.braiding _ _ ≪≫
    biprod.mapIso (Iso.refl _) e, ?_, ?_⟩
  · simp [reassoc_of% hinl, reassoc_of% hi, reassoc_of% hinr]
  · simp [hr]

end Retract

namespace RetractArrow

variable {P Q R : D} {i : P ⟶ Q} {j : Q ⟶ R} {A B B' C' : C}
  [HasBinaryBiproduct A B'] [HasBinaryBiproduct B B'] [HasBinaryBiproduct B C']
  {a : A ⟶ B} {b : B' ⟶ C'} (ri : RetractArrow i (F.map a)) (rj : RetractArrow j (F.map b))

private theorem compBiprodPreimage_i_w :
    (ri.i.left ≫ F.map biprod.inl) ≫
      F.map (biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫ biprod.map (𝟙 B) b) =
      (i ≫ j) ≫ rj.i.right ≫ F.map biprod.inr := by
  let eP : A ⟶ A := F.preimage (ri.r.left ≫ ri.i.left)
  have ha : eP ≫ a ≫ F.preimage (ri.r.right ≫ ri.i.right) = eP ≫ a :=
    F.map_injective (by simp [eP, ri.i_w_assoc])
  have hC : eP ≫ biprod.inl ≫ biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫
      biprod.map (𝟙 B) b = eP ≫ a ≫ F.preimage (ri.r.right ≫ rj.i.left) ≫ b ≫ biprod.inr := by
    ext
    · simp [Preadditive.comp_sub, ha]
    · simp
  calc (ri.i.left ≫ F.map biprod.inl) ≫
        F.map (biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫ biprod.map (𝟙 B) b)
      = ri.i.left ≫ F.map (eP ≫ biprod.inl ≫ biprod.map a (𝟙 B') ≫
          (ri.right.biprodSwapIso rj.left).hom ≫ biprod.map (𝟙 B) b) := by
        simp only [F.map_comp, eP, F.map_preimage, Category.assoc]
        simp
    _ = ri.i.left ≫ F.map (eP ≫ a ≫ F.preimage (ri.r.right ≫ rj.i.left) ≫ b ≫ biprod.inr) := by
        rw [hC]
    _ = (i ≫ j) ≫ rj.i.right ≫ F.map biprod.inr := by
        simp only [F.map_comp, eP, F.map_preimage, Category.assoc]
        simp [ri.i_w_assoc, rj.i_w_assoc]

private theorem compBiprodPreimage_r_w :
    (F.map biprod.fst ≫ ri.r.left) ≫ i ≫ j =
      F.map (biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫ biprod.map (𝟙 B) b) ≫
        F.map biprod.snd ≫ rj.r.right := by
  let eR : C' ⟶ C' := F.preimage (rj.r.right ≫ rj.i.right)
  have hb : F.preimage (rj.r.left ≫ rj.i.left) ≫ b ≫ eR = b ≫ eR := F.map_injective (by
    simp only [F.map_comp, eR, F.map_preimage, Category.assoc]
    rw [← rj.r_w_assoc]
    simp)
  have hC : biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫ biprod.map (𝟙 B) b ≫
      biprod.snd ≫ eR = biprod.fst ≫ a ≫ F.preimage (ri.r.right ≫ rj.i.left) ≫ b ≫ eR := by
    ext
    · simp
    · simp [Preadditive.sub_comp, hb]
  calc (F.map biprod.fst ≫ ri.r.left) ≫ i ≫ j
      = F.map (biprod.fst ≫ a ≫ F.preimage (ri.r.right ≫ rj.i.left) ≫ b ≫ eR) ≫
          rj.r.right := by
        simp only [F.map_comp, eR, F.map_preimage, Category.assoc]
        simp only [RetractArrow.retract_right, Arrow.mk_right, Category.comp_id]
        rw [← rj.r_w]
        simp [ri.r_w_assoc]
    _ = F.map (biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫
          biprod.map (𝟙 B) b ≫ biprod.snd ≫ eR) ≫ rj.r.right := by
        rw [hC]
    _ = F.map (biprod.map a (𝟙 B') ≫ (ri.right.biprodSwapIso rj.left).hom ≫
          biprod.map (𝟙 B) b) ≫ F.map biprod.snd ≫ rj.r.right := by
        simp only [F.map_comp, eR, F.map_preimage, Category.assoc]
        simp

/-- Let `F : C ⥤ D` be a fully faithful functor out of a preadditive category. If `i : P ⟶ Q`
and `j : Q ⟶ R` are retracts of `F.map a` and `F.map b`, then `i ≫ j` is a retract of the image
under `F` of `(a ⊞ 𝟙 B') ≫ θ ≫ (𝟙 B ⊞ b)`, where `θ` is `Retract.biprodSwapIso`. -/
noncomputable def compBiprodPreimage :
    RetractArrow (i ≫ j) (F.map (biprod.map a (𝟙 B') ≫
      (ri.right.biprodSwapIso rj.left).hom ≫ biprod.map (𝟙 B) b)) where
  i := Arrow.homMk (ri.i.left ≫ F.map biprod.inl) (rj.i.right ≫ F.map biprod.inr)
    (compBiprodPreimage_i_w ri rj)
  r := Arrow.homMk (F.map biprod.fst ≫ ri.r.left) (F.map biprod.snd ≫ rj.r.right)
    (compBiprodPreimage_r_w ri rj)
  retract := by
    ext
    · simp [← F.map_comp_assoc]
    · simp [← F.map_comp_assoc]

@[simp]
theorem compBiprodPreimage_i_left :
    (ri.compBiprodPreimage rj).i.left = ri.i.left ≫ F.map biprod.inl := (rfl)

@[simp]
theorem compBiprodPreimage_i_right :
    (ri.compBiprodPreimage rj).i.right = rj.i.right ≫ F.map biprod.inr := (rfl)

@[simp]
theorem compBiprodPreimage_r_left :
    (ri.compBiprodPreimage rj).r.left = F.map biprod.fst ≫ ri.r.left := (rfl)

@[simp]
theorem compBiprodPreimage_r_right :
    (ri.compBiprodPreimage rj).r.right = F.map biprod.snd ≫ rj.r.right := (rfl)

end RetractArrow

end CategoryTheory
