/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.CategoryTheory.Shift.ShiftSequence

/-!
# Shifted morphisms and zero shifts under functors

For a functor `F : C ⥤ A` with a shift sequence, a morphism `f : X ⟶ Y⟦n⟧` induces morphisms
`F.shiftMap f a a' : (F.shift a).obj X ⟶ (F.shift a').obj Y` for `n + a = a'`. This file records:

* `CategoryTheory.Functor.shiftMap_eq_map_comp_shiftFunctorZero'`: when `n = 0`, `F.shiftMap f a a`
  is the image under `F.shift a` of `f` followed by `Y⟦n⟧ ≅ Y`.
* `CategoryTheory.Functor.shift_map_comp_shiftMap_of_map_eq`: a square `α ≫ g = f ≫ β⟦n⟧'` that
  commutes after applying `F.shift a` gives a commutative square with `F.shiftMap f` and
  `F.shiftMap g`.
* `CategoryTheory.Functor.map_comp_shift_eq_of_shiftFunctorZero'`,
  `CategoryTheory.Functor.map_comp_shift_comp_eq_smul_of_shiftFunctorZero'`: for any functor
  `F : C ⥤ D` and a morphism `U : A ⟶ B⟦s⟧` with `s = 0`, naturality of `shiftFunctorZero'`
  transports identifications with `a ≫ (shiftFunctorZero' C s hs).inv.app B` and scalar-multiple
  identities `F.map (U ≫ (shiftFunctorZero' C s hs).hom.app B ≫ d) = r • 𝟙 _` along
  precomposition and postcomposition.

For a functor with a shift sequence, the induced maps preserve shifted composition. They
preserve sums when the functor at the starting degree is additive. They are also compatible
with precomposition by functors commuting with shifts.
-/

public section

namespace CategoryTheory.Functor

/-- For a morphism `f : X ⟶ Y⟦n⟧` with `n = 0`, the morphism `F.shiftMap f a a` is the image under
`F.shift a` of `f` followed by the identification `Y⟦n⟧ ≅ Y`. -/
theorem shiftMap_eq_map_comp_shiftFunctorZero' {C A G : Type*}
    [Category* C] [Category* A] [AddMonoid G] [HasShift C G] (F : C ⥤ A) [F.ShiftSequence G]
    {X Y : C} {n : G} (f : X ⟶ Y⟦n⟧) (hn : n = 0) (a : G) :
    F.shiftMap f a a (by rw [hn, zero_add]) =
      (F.shift a).map (f ≫ (shiftFunctorZero' C n hn).hom.app Y) := by
  subst hn
  simp [Functor.shiftMap, shiftFunctorZero']

/-- A square `α ≫ g = f ≫ β⟦n⟧'` that commutes after applying `F.shift a` gives a commutative
square with `F.shiftMap f` and `F.shiftMap g`. -/
@[reassoc]
theorem shift_map_comp_shiftMap_of_map_eq {C A G : Type*}
    [Category* C] [Category* A] [AddMonoid G] [HasShift C G] (F : C ⥤ A) [F.ShiftSequence G]
    {X X' Y Y' : C} {n : G} {α : X ⟶ X'} {β : Y ⟶ Y'} {f : X ⟶ Y⟦n⟧} {g : X' ⟶ Y'⟦n⟧}
    (a a' : G) (ha' : n + a = a')
    (h : (F.shift a).map (α ≫ g) = (F.shift a).map (f ≫ β⟦n⟧')) :
    (F.shift a).map α ≫ F.shiftMap g a a' ha' =
      F.shiftMap f a a' ha' ≫ (F.shift a').map β := by
  rw [← F.shiftMap_comp', Functor.shiftMap, h, ← Functor.shiftMap, F.shiftMap_comp]

/-- If `F.map U = F.map (a ≫ (shiftFunctorZero' C s hs).inv.app B)` for `U : A ⟶ B⟦s⟧` with
`s = 0`, then precomposing `U` with `f : A' ⟶ A` and postcomposing with `g⟦s⟧'` for
`g : B ⟶ B'` agrees under `F` with `a' ≫ (shiftFunctorZero' C s hs).inv.app B'` whenever
`F.map (f ≫ a ≫ g) = F.map a'`. -/
theorem map_comp_shift_eq_of_shiftFunctorZero' {C D G : Type*}
    [Category* C] [Category* D] [AddMonoid G] [HasShift C G] (F : C ⥤ D)
    {A A' B B' : C} {f : A' ⟶ A} {g : B ⟶ B'} {s : G} {hs : s = 0}
    {U : A ⟶ B⟦s⟧} {a : A ⟶ B} {a' : A' ⟶ B'}
    (ha : F.map (f ≫ a ≫ g) = F.map a')
    (hU : F.map U = F.map (a ≫ (shiftFunctorZero' C s hs).inv.app B)) :
    F.map (f ≫ U ≫ g⟦s⟧') = F.map (a' ≫ (shiftFunctorZero' C s hs).inv.app B') := by
  calc F.map (f ≫ U ≫ g⟦s⟧')
      = F.map f ≫ F.map U ≫ F.map (g⟦s⟧') := by simp only [F.map_comp]
    _ = F.map f ≫ F.map a ≫ F.map ((shiftFunctorZero' C s hs).inv.app B ≫ g⟦s⟧') := by
        rw [hU, F.map_comp, F.map_comp, Category.assoc]
    _ = F.map (f ≫ a ≫ g) ≫ F.map ((shiftFunctorZero' C s hs).inv.app B') := by
        rw [← (shiftFunctorZero' C s hs).inv.naturality g, Functor.id_map]
        simp only [F.map_comp, Category.assoc]
    _ = F.map (a' ≫ (shiftFunctorZero' C s hs).inv.app B') := by
        rw [ha, F.map_comp]

/-- If `U : A ⟶ B⟦s⟧` with `s = 0` followed by `(shiftFunctorZero' C s hs).hom.app B ≫ d` is
`r • 𝟙 _` under `F`, then `(f ≫ U ≫ g⟦s⟧') ≫ (shiftFunctorZero' C s hs).hom.app B' ≫ d'` is
also `r • 𝟙 _` under `F`, provided `F.map f ≫ F.map f' = 𝟙 _` and
`F.map (d ≫ f') = F.map (g ≫ d')`. -/
theorem map_comp_shift_comp_eq_smul_of_shiftFunctorZero' {C D G R : Type*}
    [Category* C] [Category* D] [Preadditive D] [Semiring R] [CategoryTheory.Linear R D]
    [AddMonoid G] [HasShift C G] (F : C ⥤ D)
    {A A' B B' : C} {f : A' ⟶ A} {f' : A ⟶ A'} (hff' : F.map f ≫ F.map f' = 𝟙 _)
    {g : B ⟶ B'} {s : G} {hs : s = 0}
    {U : A ⟶ B⟦s⟧} {d : B ⟶ A} {d' : B' ⟶ A'}
    (hd : F.map (d ≫ f') = F.map (g ≫ d')) {r : R}
    (hr : F.map (U ≫ (shiftFunctorZero' C s hs).hom.app B ≫ d) = r • 𝟙 _) :
    F.map ((f ≫ U ≫ g⟦s⟧') ≫ (shiftFunctorZero' C s hs).hom.app B' ≫ d') = r • 𝟙 _ := by
  calc F.map ((f ≫ U ≫ g⟦s⟧') ≫ (shiftFunctorZero' C s hs).hom.app B' ≫ d')
      = F.map f ≫ F.map U ≫ F.map (g⟦s⟧' ≫ (shiftFunctorZero' C s hs).hom.app B') ≫
          F.map d' := by
        simp only [Category.assoc, F.map_comp]
    _ = F.map f ≫ F.map U ≫ F.map ((shiftFunctorZero' C s hs).hom.app B) ≫
          F.map (g ≫ d') := by
        rw [(shiftFunctorZero' C s hs).hom.naturality g, Functor.id_map, F.map_comp,
          F.map_comp, Category.assoc]
    _ = F.map f ≫ F.map (U ≫ (shiftFunctorZero' C s hs).hom.app B ≫ d) ≫ F.map f' := by
        rw [← hd]
        simp only [F.map_comp, Category.assoc]
    _ = r • 𝟙 _ := by
        rw [hr, Linear.smul_comp, Linear.comp_smul, Category.id_comp, hff']

section

variable {D E : Type*} [Category* D] [Category* E]
  {M : Type*} [AddMonoid M] [HasShift D M] (H : D ⥤ E) [H.ShiftSequence M]
  {X Y Z : D} {n m k : M}

/-- The map attached to a composite of shifted morphisms is the composite of the attached maps. -/
@[reassoc]
lemma shiftMap_shiftedHom_comp (f : ShiftedHom X Y n) (g : ShiftedHom Y Z m)
    (hk : m + n = k) (a b c : M) (hb : n + a = b) (hc : m + b = c) :
    H.shiftMap (f.comp g hk) a c (by rw [← hk, add_assoc, hb, hc]) =
      H.shiftMap f a b hb ≫ H.shiftMap g b c hc := by
  rw [shiftMap, shiftMap, Category.assoc, H.shiftIso_hom_app_comp_shiftMap g n k hk a b c hb hc]
  simp only [ShiftedHom.comp, map_comp, Category.assoc]

/-- If the functor at the source degree is additive, the map attached to a sum of shifted
morphisms is the sum of the attached maps. -/
@[simp]
lemma shiftMap_add [Preadditive D] [Preadditive E] (f g : ShiftedHom X Y n)
    (a b : M) (hb : n + a = b) [(H.shift a).Additive] :
    H.shiftMap (f + g) a b hb = H.shiftMap f a b hb + H.shiftMap g a b hb := by
  simp only [shiftMap, Functor.map_add, Preadditive.add_comp]

end

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {M : Type*} [AddMonoid M] [HasShift C M] [HasShift D M]
  (G : C ⥤ D) [G.CommShift M] (H : D ⥤ E) [H.ShiftSequence M]
  {X Y : C} {n : M}

/-- For the shift sequence pulled back along `G`, `shiftMap` applies `H.shiftMap` to the image
of the shifted morphism under `G`. -/
@[simp, reassoc]
lemma comp_shiftMap (f : ShiftedHom X Y n) (a b : M) (hb : n + a = b) :
    (G ⋙ H).shiftMap f a b hb = H.shiftMap (f.map G) a b hb := by
  -- The pulled-back sequence is `ShiftSequence.leftComp`. Its functor in degree `a` is
  -- `G ⋙ H.shift a`, and its shift isomorphism at `Y` is the image of `G.commShiftIso n`
  -- followed by the shift isomorphism of `H` at `G.obj Y`.
  have e : ((G ⋙ H).shiftIso n a b hb).hom.app Y =
      (H.shift a).map ((G.commShiftIso n).hom.app Y) ≫
        (H.shiftIso n a b hb).hom.app (G.obj Y) := by
    simp only [shiftIso, ShiftSequence.leftComp_shiftIso, Iso.trans_hom, NatTrans.comp_app,
      Iso.symm_hom, associator_inv_app, associator_hom_app, isoWhiskerRight_hom,
      isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Category.id_comp]
    -- `Functor.shiftIso` is `ShiftSequence.shiftIso` of the given sequence.
    rfl
  rw [shiftMap, shiftMap, ShiftedHom.map, Functor.map_comp, Category.assoc]
  -- `(G ⋙ H).shift a` is `G ⋙ H.shift a`, so both sides start with `(H.shift a).map (G.map f)`.
  exact congrArg (((G ⋙ H).shift a).map f ≫ ·) e

end

end CategoryTheory.Functor
