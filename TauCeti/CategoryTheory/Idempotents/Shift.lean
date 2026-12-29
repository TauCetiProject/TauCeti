/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Shift.Induced
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension

/-!
# The shift on the idempotent completion

A shift on a category `C` by an additive monoid `A` induces a shift on its idempotent completion
`Karoubi C`: the shift by `a` sends an object `(X, e)` to `(X⟦a⟧, e⟦a⟧')` and a morphism `f` to
`f⟦a⟧'`, that is, it is the extension `(functorExtension₂ C C).obj (shiftFunctor C a)` of the shift
functor of `C`. The structure isomorphisms of the shift are determined by those of `C`, since the
restriction of functors along `toKaroubi C` is fully faithful (`Karoubi C` is idempotent
complete); this is Mathlib's `HasShift.induced`. With this shift the embedding `toKaroubi C`
commutes with the shifts, and its comparison isomorphisms have identity underlying morphisms.

When `C` is preadditive and its shift functors are additive, so are the shift functors of
`Karoubi C`. This is the shift used to make the idempotent completion of a pretriangulated
category pretriangulated (`TauCeti/CategoryTheory/Triangulated/Karoubi/Basic.lean`).

A functor `F : C ⥤ D` commuting with the shifts extends to a functor `Karoubi C ⥤ Karoubi D`
commuting with the shifts: its commutation isomorphism with the shift by `a` is the image of that
of `F` under `functorExtension₂`, with underlying morphisms `F(e⟦a⟧) ≫ (F.commShiftIso a).hom`.
The extension restricts to `F` along the embeddings, and it is compatible with identities,
composites and natural transformations, all compatibly with the shifts. When `D` is idempotent
complete, the inverse of the equivalence `toKaroubiEquivalence D` commutes with the shifts, and
hence so does the extension `(functorExtension C D).obj F : Karoubi C ⥤ D`. These are the shift
compatibilities behind the extension of triangulated functors to idempotent completions.

## Main definitions

* The instance `HasShift (Karoubi C) A` induced by a shift on `C`.
* The instance `(toKaroubi C).CommShift A`.
* The instance `((functorExtension₂ C D).obj F).CommShift A` for a functor `F` commuting with the
  shifts, and, when `D` is idempotent complete and `A` is a group, the instances
  `(toKaroubiEquivalence D).inverse.CommShift A` and `((functorExtension C D).obj F).CommShift A`.
* For a fully faithful functor `F` commuting with the shifts whose essential image is dense up to
  retracts, `CommShift` instances for the functor and the inverse of the induced equivalence
  `hF.karoubiEquivalence h : Karoubi C ≌ Karoubi D`, and the instance
  `(hF.karoubiEquivalence h).CommShift A`.

## Main results

* `CategoryTheory.Idempotents.Karoubi.shiftFunctor_obj_X`, `shiftFunctor_obj_p` and
  `shiftFunctor_map_f`: the shift acts on underlying objects, idempotents and morphisms by the
  shift of `C`.
* `CategoryTheory.Idempotents.Karoubi.shiftFunctorZero_hom_app_f` and
  `shiftFunctorAdd_hom_app_f` (with their `inv` versions): the structure isomorphisms of the shift
  are cut down from those of `C` by the idempotents. So are the isomorphisms
  `X⟦a⟧⟦b⟧ ≅ X⟦b⟧⟦a⟧` (`shiftFunctorComm_hom_app_f` and `shiftFunctorComm_inv_app_f`).
* Additivity of the shift functors of `Karoubi C`, from the additivity of
  `(functorExtension₂ C C).obj F` for an additive functor `F`.
* `CategoryTheory.Idempotents.functorExtension₂_commShiftIso_hom_app_f` and its `inv` version:
  the commutation isomorphisms of the extension, on underlying morphisms.
* `CategoryTheory.Idempotents.functorExtension_commShiftIso_hom_app` and its `inv` version: the
  commutation isomorphisms of `(functorExtension C D).obj F`, as those of the composite of
  `(functorExtension₂ C D).obj F` with the inverse of `toKaroubiEquivalence D`.
* `NatTrans.CommShift` instances for the isomorphism by which `(functorExtension₂ C D).obj F`
  restricts to `F`, for the corresponding isomorphism `F.toKaroubiCompFunctorExtensionIso` of
  `(functorExtension C D).obj F`, for `functorExtension₂Id C` and `functorExtension₂Comp F G`, and
  for the extension `(functorExtension₂ C D).map τ` of a natural transformation commuting with the
  shifts. The instance `(toKaroubiEquivalence D).CommShift A` makes the unit and counit of this
  equivalence commute with the shifts.

## References

* P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra
  236 (2001), Section 1.
-/

public section

namespace CategoryTheory.Idempotents

open Category CategoryTheory.Functor

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

variable (C) (A : Type w) [AddMonoid A] [HasShift C A]

namespace Karoubi

/-- The shift on the idempotent completion induced by a shift on `C`: the shift by `a` is the
extension of the shift functor `shiftFunctor C a` to `Karoubi C`. -/
noncomputable instance instHasShift : HasShift (Karoubi C) A :=
  HasShift.induced (toKaroubi C) A (fun a ↦ (functorExtension₂ C C).obj (shiftFunctor C a))
    (fun a ↦ (functorExtension₂CompWhiskeringLeftToKaroubiIso C C).app (shiftFunctor C a))

/-- The embedding `toKaroubi C` commutes with the shifts. -/
noncomputable instance instCommShiftToKaroubi : (toKaroubi C).CommShift A :=
  Functor.CommShift.ofInduced (toKaroubi C) A _ _

variable {C A}

@[simp]
theorem shiftFunctor_obj_X (P : Karoubi C) (a : A) :
    ((shiftFunctor (Karoubi C) a).obj P).X = (shiftFunctor C a).obj P.X :=
  (rfl)

@[simp]
theorem shiftFunctor_obj_p (P : Karoubi C) (a : A) :
    ((shiftFunctor (Karoubi C) a).obj P).p = (shiftFunctor C a).map P.p :=
  (rfl)

@[simp]
theorem shiftFunctor_map_f {P Q : Karoubi C} (f : P ⟶ Q) (a : A) :
    ((shiftFunctor (Karoubi C) a).map f).f = (shiftFunctor C a).map f.f :=
  (rfl)

/-- The shift of the idempotent of an object of `Karoubi C` is an idempotent. -/
@[reassoc (attr := simp)]
theorem shift_p_comp_shift_p (P : Karoubi C) (a : A) :
    (shiftFunctor C a).map P.p ≫ (shiftFunctor C a).map P.p = (shiftFunctor C a).map P.p := by
  rw [← Functor.map_comp, P.idem]

/-- The shift functors of `Karoubi C` are additive when those of `C` are. -/
instance [Preadditive C] (a : A) [(shiftFunctor C a).Additive] :
    (shiftFunctor (Karoubi C) a).Additive :=
  inferInstanceAs (((functorExtension₂ C C).obj (shiftFunctor C a)).Additive)

@[simp]
theorem toKaroubi_commShiftIso_hom_app_f (X : C) (a : A) :
    (((toKaroubi C).commShiftIso a).hom.app X).f = 𝟙 _ :=
  (rfl)

@[simp]
theorem toKaroubi_commShiftIso_inv_app_f (X : C) (a : A) :
    (((toKaroubi C).commShiftIso a).inv.app X).f = 𝟙 _ :=
  (rfl)

/- The components of the structure isomorphisms of the shift at objects of `C`, viewed in
`Karoubi C` through the coercion (which is the form `natTrans_eq` produces), read off from
Mathlib's description of an induced shift, which is stated at `(toKaroubi C).obj X`. In each proof
the coercion of `X` is replaced by `(toKaroubi C).obj X`, which it is by definition, and the
comparison isomorphisms of the induced shift are left as `_`, to be found by unification.
Their components have identity underlying morphisms only up to unfolding, on objects that are
not syntactically those of the neighbouring morphisms, so `id_comp` and `comp_id` are applied
with `exact` (which unifies up to unfolding) rather than by `simp`. -/

private theorem shiftFunctorZero_hom_app_coe_f (X : C) :
    ((shiftFunctorZero (Karoubi C) A).hom.app (X : Karoubi C)).f =
      (shiftFunctorZero C A).hom.app X := by
  change ((shiftFunctorZero (Karoubi C) A).hom.app ((toKaroubi C).obj X)).f = _
  rw [shiftFunctorZero_hom_app_obj_of_induced (toKaroubi C) A _ _ X]
  exact id_comp _

private theorem shiftFunctorZero_inv_app_coe_f (X : C) :
    ((shiftFunctorZero (Karoubi C) A).inv.app (X : Karoubi C)).f =
      (shiftFunctorZero C A).inv.app X := by
  change ((shiftFunctorZero (Karoubi C) A).inv.app ((toKaroubi C).obj X)).f = _
  rw [shiftFunctorZero_inv_app_obj_of_induced (toKaroubi C) A _ _ X]
  exact comp_id _

private theorem shiftFunctorAdd_hom_app_coe_f (X : C) (a b : A) :
    ((shiftFunctorAdd (Karoubi C) a b).hom.app (X : Karoubi C)).f =
      (shiftFunctorAdd C a b).hom.app X := by
  change ((shiftFunctorAdd (Karoubi C) a b).hom.app ((toKaroubi C).obj X)).f = _
  rw [shiftFunctorAdd_hom_app_obj_of_induced (toKaroubi C) _ _ a b X]
  exact (id_comp _).trans (by simp)

private theorem shiftFunctorAdd_inv_app_coe_f (X : C) (a b : A) :
    ((shiftFunctorAdd (Karoubi C) a b).inv.app (X : Karoubi C)).f =
      (shiftFunctorAdd C a b).inv.app X := by
  change ((shiftFunctorAdd (Karoubi C) a b).inv.app ((toKaroubi C).obj X)).f = _
  rw [shiftFunctorAdd_inv_app_obj_of_induced (toKaroubi C) _ _ a b X]
  -- The first factor is the shift by `b` of an identity morphism.
  exact (congr_arg (· ≫ _) ((shiftFunctor C b).map_id _)).trans ((id_comp _).trans (by simp))

@[simp]
theorem shiftFunctorZero_hom_app_f (P : Karoubi C) :
    ((shiftFunctorZero (Karoubi C) A).hom.app P).f =
      (shiftFunctor C (0 : A)).map P.p ≫ (shiftFunctorZero C A).hom.app P.X := by
  rw [natTrans_eq, comp_f, comp_f, shiftFunctorZero_hom_app_coe_f]
  simp

@[simp]
theorem shiftFunctorZero_inv_app_f (P : Karoubi C) :
    ((shiftFunctorZero (Karoubi C) A).inv.app P).f =
      P.p ≫ (shiftFunctorZero C A).inv.app P.X := by
  rw [natTrans_eq, comp_f, comp_f, shiftFunctorZero_inv_app_coe_f]
  simp only [Functor.id_map, decompId_i_f, shiftFunctor_map_f, decompId_p_f]
  rw [← (shiftFunctorZero C A).inv.naturality, Functor.id_map, P.idem_assoc]

@[simp]
theorem shiftFunctorAdd_hom_app_f (P : Karoubi C) (a b : A) :
    ((shiftFunctorAdd (Karoubi C) a b).hom.app P).f =
      (shiftFunctor C (a + b)).map P.p ≫ (shiftFunctorAdd C a b).hom.app P.X := by
  rw [natTrans_eq, comp_f, comp_f, shiftFunctorAdd_hom_app_coe_f]
  simp [← Functor.map_comp, P.idem]

@[simp]
theorem shiftFunctorAdd_inv_app_f (P : Karoubi C) (a b : A) :
    ((shiftFunctorAdd (Karoubi C) a b).inv.app P).f =
      (shiftFunctor C b).map ((shiftFunctor C a).map P.p) ≫
        (shiftFunctorAdd C a b).inv.app P.X := by
  rw [natTrans_eq, comp_f, comp_f, shiftFunctorAdd_inv_app_coe_f]
  simp only [comp_obj, Functor.comp_map, shiftFunctor_map_f, decompId_i_f, decompId_p_f]
  rw [← (shiftFunctorAdd C a b).inv.naturality]
  simp only [Functor.comp_map, ← Functor.map_comp_assoc, ← Functor.map_comp, P.idem]

@[simp]
theorem shiftFunctorAdd'_hom_app_f (P : Karoubi C) (a b c : A) (h : a + b = c) :
    ((shiftFunctorAdd' (Karoubi C) a b c h).hom.app P).f =
      (shiftFunctor C c).map P.p ≫ (shiftFunctorAdd' C a b c h).hom.app P.X := by
  subst h
  simp [shiftFunctorAdd'_eq_shiftFunctorAdd]

@[simp]
theorem shiftFunctorAdd'_inv_app_f (P : Karoubi C) (a b c : A) (h : a + b = c) :
    ((shiftFunctorAdd' (Karoubi C) a b c h).inv.app P).f =
      (shiftFunctor C b).map ((shiftFunctor C a).map P.p) ≫
        (shiftFunctorAdd' C a b c h).inv.app P.X := by
  subst h
  simp [shiftFunctorAdd'_eq_shiftFunctorAdd]

section Comm

variable {A : Type w} [AddCommMonoid A] [HasShift C A]

@[simp]
theorem shiftFunctorComm_hom_app_f (P : Karoubi C) (a b : A) :
    ((shiftFunctorComm (Karoubi C) a b).hom.app P).f =
      (shiftFunctor C b).map ((shiftFunctor C a).map P.p) ≫
        (shiftFunctorComm C a b).hom.app P.X := by
  have h := (shiftFunctorAdd' C a b (a + b) rfl).inv.naturality P.p
  dsimp at h
  rw [shiftFunctorComm_eq _ a b _ rfl, shiftFunctorComm_eq _ a b _ rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, comp_f, shiftFunctorAdd'_inv_app_f,
    shiftFunctorAdd'_hom_app_f, assoc]
  rw [reassoc_of% h, shift_p_comp_shift_p_assoc, reassoc_of% h]

@[simp]
theorem shiftFunctorComm_inv_app_f (P : Karoubi C) (a b : A) :
    ((shiftFunctorComm (Karoubi C) a b).inv.app P).f =
      (shiftFunctor C a).map ((shiftFunctor C b).map P.p) ≫
        (shiftFunctorComm C a b).inv.app P.X := by
  rw [← shiftFunctorComm_symm _ b a, ← shiftFunctorComm_symm _ b a]
  exact shiftFunctorComm_hom_app_f P b a

end Comm

end Karoubi

section FunctorExtension

variable {C A} [HasShift D A] (F : C ⥤ D) [F.CommShift A]

/-- The extension to the idempotent completions of a functor commuting with the shifts commutes
with the induced shifts. Its commutation isomorphism with the shift by `a` is the image of
`F.commShiftIso a` under `functorExtension₂`: the shift functors of `Karoubi C` and `Karoubi D` are
the extensions of those of `C` and `D`, and the extension of a composite of functors is the
composite of their extensions, both by definition. -/
noncomputable instance instCommShiftFunctorExtension₂ :
    ((functorExtension₂ C D).obj F).CommShift A where
  commShiftIso a := (functorExtension₂ C D).mapIso (F.commShiftIso a)
  commShiftIso_zero := by
    ext1
    refine natTrans_ext fun X ↦ ?_
    ext
    simp [F.commShiftIso_zero]
  commShiftIso_add a b := by
    ext1
    refine natTrans_ext fun X ↦ ?_
    -- After `simp`, two terms mention the underlying object of the shift of `X` in
    -- `Karoubi C`, which is `X⟦a⟧` only by definition: it occurs in the types of the components,
    -- and in the unfolded form `simp` leaves, `Karoubi.shiftFunctor_obj_X` does not apply (even
    -- `dsimp only` makes no progress). `h₁` and `h₂` restate these terms at `X⟦a⟧`.
    have h₁ : F.map (X := ((shiftFunctor (Karoubi C) a).obj (X : Karoubi C)).X)
        (Y := ((shiftFunctor (Karoubi C) a).obj (X : Karoubi C)).X) (𝟙 (X⟦a⟧)) = 𝟙 _ :=
      F.map_id _
    have h₂ : (F.commShiftIso b).hom.app ((shiftFunctor (Karoubi C) a).obj (X : Karoubi C)).X =
        (F.commShiftIso b).hom.app (X⟦a⟧) := rfl
    ext
    simp [F.commShiftIso_add, h₁, h₂]

@[simp]
theorem functorExtension₂_commShiftIso_hom_app_f (a : A) (P : Karoubi C) :
    ((((functorExtension₂ C D).obj F).commShiftIso a).hom.app P).f =
      F.map ((shiftFunctor C a).map P.p) ≫ (F.commShiftIso a).hom.app P.X :=
  (rfl)

@[simp]
theorem functorExtension₂_commShiftIso_inv_app_f (a : A) (P : Karoubi C) :
    ((((functorExtension₂ C D).obj F).commShiftIso a).inv.app P).f =
      (shiftFunctor D a).map (F.map P.p) ≫ (F.commShiftIso a).inv.app P.X :=
  (rfl)

/-- The extension of `F` restricts to `F` compatibly with the shifts. -/
instance : NatTrans.CommShift (F₁ := toKaroubi C ⋙ (functorExtension₂ C D).obj F)
    (F₂ := F ⋙ toKaroubi D) ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F).hom
    A where
  shift_comm a := by
    ext X : 3
    simp only [comp_obj, functorExtension₂_obj_obj_X, toKaroubi_obj_X, whiskeringLeft_obj_obj,
      whiskeringRight_obj_obj, Iso.app_hom, NatTrans.comp_app, commShiftIso_comp_hom_app,
      whiskerRight_app, assoc, Karoubi.comp_f, functorExtension₂_obj_map_f,
      Karoubi.toKaroubi_commShiftIso_hom_app_f, map_id, functorExtension₂_commShiftIso_hom_app_f,
      toKaroubi_obj_p, id_comp, Karoubi.shiftFunctor_map_f,
      functorExtension₂CompWhiskeringLeftToKaroubiIso_hom_app_app_f, whiskerLeft_app,
      toKaroubi_map_f, comp_id]
    -- The remaining identity is that of an object of `Karoubi D` which is only definitionally
    -- `(F.obj X)⟦a⟧`, so `comp_id` is applied up to unfolding.
    exact comp_id ((F.commShiftIso a).hom.app X)

variable {F} in
/-- The extension of a natural transformation commuting with the shifts commutes with the
shifts. -/
instance {G : C ⥤ D} [G.CommShift A] (τ : F ⟶ G) [NatTrans.CommShift τ A] :
    NatTrans.CommShift ((functorExtension₂ C D).map τ) A where
  shift_comm a := by
    ext P : 3
    -- The component of `τ` at the underlying object of `P⟦a⟧`, which is `P.X⟦a⟧` by definition.
    have h : τ.app ((shiftFunctor (Karoubi C) a).obj P).X = τ.app (P.X⟦a⟧) := rfl
    simp [NatTrans.shift_app_comm_assoc, h]

variable (C) in
/-- The extension of the identity functor is the identity functor, compatibly with the shifts. -/
instance : NatTrans.CommShift (functorExtension₂Id C).hom A where
  shift_comm a := by
    ext P : 3
    simp [← Functor.map_comp]

/-- The extension of a composite of functors commuting with the shifts is the composite of their
extensions, compatibly with the shifts. -/
instance {E : Type*} [Category* E] [HasShift E A] (G : D ⥤ E) [G.CommShift A] :
    NatTrans.CommShift (functorExtension₂Comp F G).hom A where
  shift_comm a := by
    ext P : 3
    -- The idempotent of `P` is moved past the commutation isomorphisms of `F` and `G` by
    -- naturality, and then absorbed by idempotence.
    have h : G.map (F.map (P.p⟦a⟧')) ≫ G.map ((F.commShiftIso a).hom.app P.X) =
        G.map ((F.commShiftIso a).hom.app P.X) ≫ G.map ((F.map P.p)⟦a⟧') := by
      simp only [← G.map_comp, F.commShiftIso_hom_naturality]
    have hp : (G.map (F.map P.p))⟦a⟧' ≫ (G.map (F.map P.p))⟦a⟧' = (G.map (F.map P.p))⟦a⟧' := by
      simp only [← Functor.map_comp, P.idem]
    simp [Functor.commShiftIso_comp_hom_app, reassoc_of% h, hp]

section IsIdempotentComplete

variable {A' : Type*} [AddGroup A'] [HasShift D A'] [IsIdempotentComplete D]

/-- When `D` is idempotent complete, the equivalence `toKaroubiEquivalence D` commutes with the
shifts: its functor is `toKaroubi D`. -/
noncomputable instance instCommShiftToKaroubiEquivalenceFunctor :
    (toKaroubiEquivalence D).functor.CommShift A' :=
  inferInstanceAs ((toKaroubi D).CommShift A')

/-- When `D` is idempotent complete, the inverse of `toKaroubiEquivalence D` carries the
commutation isomorphisms with the shifts that are compatible with those of `toKaroubi D`. -/
noncomputable instance instCommShiftToKaroubiEquivalenceInverse :
    (toKaroubiEquivalence D).inverse.CommShift A' :=
  (toKaroubiEquivalence D).commShiftInverse A'

instance : (toKaroubiEquivalence D).CommShift A' :=
  (toKaroubiEquivalence D).commShift_of_functor A'

variable [HasShift C A'] (F : C ⥤ D) [F.CommShift A']

/-- The extension `Karoubi C ⥤ D` of a functor `F` commuting with the shifts to an
idempotent-complete category commutes with the shifts. -/
noncomputable instance instCommShiftFunctorExtension :
    ((functorExtension C D).obj F).CommShift A' :=
  inferInstanceAs
    (((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).CommShift A')

@[simp]
theorem functorExtension_commShiftIso_hom_app (a : A') (P : Karoubi C) :
    (((functorExtension C D).obj F).commShiftIso a).hom.app P =
      (toKaroubiEquivalence D).inverse.map
          ((((functorExtension₂ C D).obj F).commShiftIso a).hom.app P) ≫
        ((toKaroubiEquivalence D).inverse.commShiftIso a).hom.app
          (((functorExtension₂ C D).obj F).obj P) :=
  commShiftIso_comp_hom_app _ _ a P

@[simp]
theorem functorExtension_commShiftIso_inv_app (a : A') (P : Karoubi C) :
    (((functorExtension C D).obj F).commShiftIso a).inv.app P =
      ((toKaroubiEquivalence D).inverse.commShiftIso a).inv.app
          (((functorExtension₂ C D).obj F).obj P) ≫
        (toKaroubiEquivalence D).inverse.map
          ((((functorExtension₂ C D).obj F).commShiftIso a).inv.app P) :=
  commShiftIso_comp_inv_app _ _ a P

/-- The extension `Karoubi C ⥤ D` of `F` restricts to `F` compatibly with the shifts. -/
instance : NatTrans.CommShift F.toKaroubiCompFunctorExtensionIso.hom A' := by
  let i : toKaroubi C ⋙ (functorExtension₂ C D).obj F ≅ F ⋙ (toKaroubiEquivalence D).functor :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F
  -- The functor of `toKaroubiEquivalence D` is `toKaroubi D` by definition, also with the shifts.
  have : NatTrans.CommShift i.hom A' :=
    inferInstanceAs (NatTrans.CommShift (F₂ := F ⋙ toKaroubi D) i.hom A')
  have : NatTrans.CommShift (Iso.compInverseIso i).hom A' := by
    dsimp only [Iso.compInverseIso, Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom,
      Iso.symm_hom]
    infer_instance
  rw [toKaroubiCompFunctorExtensionIso_eq]
  -- By definition, `functorExtension` is `functorExtension₂` followed by the inverse of
  -- `toKaroubiEquivalence D`, and it commutes with the shifts as this composite does.
  exact inferInstanceAs (NatTrans.CommShift
    ((Functor.associator (toKaroubi C) ((functorExtension₂ C D).obj F)
      (toKaroubiEquivalence D).inverse).inv ≫ (Iso.compInverseIso i).hom) A')

end IsIdempotentComplete

end FunctorExtension

section KaroubiEquivalence

variable {A' : Type*} [AddGroup A'] [HasShift C A'] [HasShift D A'] {F : C ⥤ D}
  [F.CommShift A'] (hF : F.FullyFaithful) (h : F.essImage.retractClosure = ⊤)

/-- The equivalence `hF.karoubiEquivalence h : Karoubi C ≌ Karoubi D` induced by a fully faithful
functor `F` commuting with the shifts commutes with the shifts: its functor is the extension of
`F`. -/
noncomputable instance instCommShiftKaroubiEquivalenceFunctor :
    (hF.karoubiEquivalence h).functor.CommShift A' :=
  inferInstanceAs (((functorExtension₂ C D).obj F).CommShift A')

/-- The inverse of `hF.karoubiEquivalence h` carries the commutation isomorphisms with the shifts
that are compatible with those of the extension of `F`. -/
noncomputable instance instCommShiftKaroubiEquivalenceInverse :
    (hF.karoubiEquivalence h).inverse.CommShift A' :=
  (hF.karoubiEquivalence h).commShiftInverse A'

instance : (hF.karoubiEquivalence h).CommShift A' :=
  (hF.karoubiEquivalence h).commShift_of_functor A'

end KaroubiEquivalence

end CategoryTheory.Idempotents
