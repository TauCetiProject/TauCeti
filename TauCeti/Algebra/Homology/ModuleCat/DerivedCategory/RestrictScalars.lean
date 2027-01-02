/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Derived restriction of scalars

For modules over arbitrary rings, restriction along the identity induces the identity
on the derived category, compatibly with shifts. The comparison is the composite of
the map induced by identity restriction on modules and the derived identity comparison.

Restriction along a composite `g.comp f` induces restriction along `g` followed by restriction
along `f`, through `RingHom.restrictScalarsCompMapDerivedCategoryIso`. The comparisons for
identities and composites satisfy the unit and associativity laws of a pseudofunctor.

Let `S` be an algebra over a commutative ring `R`. If an `S`-module `M` has a compatible
`R`-action, derived restriction takes its stalk in degree `i` to the stalk of the
given `R`-module in degree `i`, naturally in `M`.

For a homomorphism `f : A →+* B` of commutative rings, derived restriction of scalars is
semilinear: it sends `f a • g` to `a` times its image of `g`
(`RingHom.restrictScalars_mapDerivedCategory_map_smul`).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe u u₁ u₂ u₃ u₄ v w w' w₁ w₂ w₃ w₄

namespace TauCeti

variable (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Restriction along the identity induces the identity on the derived category. -/
def restrictScalarsIdMapDerivedCategoryIso :
    (ModuleCat.restrictScalars.{v} (RingHom.id R)).mapDerivedCategory ≅ 𝟭 _ :=
  NatIso.mapDerivedCategoryToId (ModuleCat.restrictScalarsId R)

/-- The derived comparison is induced by identity restriction on modules. -/
lemma restrictScalarsIdMapDerivedCategoryIso_def :
    restrictScalarsIdMapDerivedCategoryIso.{u, v, w} R =
      NatIso.mapDerivedCategoryToId (ModuleCat.restrictScalarsId R) := (rfl)

/-- On a stalk the comparison is induced by the identity restriction of its module. -/
lemma restrictScalarsIdMapDerivedCategoryIso_hom_app_singleFunctor_obj
    (M : ModuleCat.{v} R) (i : ℤ) :
    (restrictScalarsIdMapDerivedCategoryIso R).hom.app ((singleFunctor _ i).obj M) =
      ((ModuleCat.restrictScalars (RingHom.id R)).mapDerivedCategorySingleFunctor i).hom.app M ≫
        (singleFunctor _ i).map ((ModuleCat.restrictScalarsId R).hom.app M) := by
  rw [restrictScalarsIdMapDerivedCategoryIso_def]
  exact NatIso.mapDerivedCategoryToId_hom_app_singleFunctor_obj _ M i

/-- The identity comparison for derived restriction respects shifts. -/
instance restrictScalarsIdMapDerivedCategoryIso_commShift :
    NatTrans.CommShift (restrictScalarsIdMapDerivedCategoryIso.{u, v, w} R).hom ℤ := by
  rw [restrictScalarsIdMapDerivedCategoryIso_def]
  infer_instance

end TauCeti

namespace RingHom

open Functor ModuleCat TauCeti

variable {R : Type u₁} {S : Type u₂} {T : Type u₃} {U : Type u₄}
  [Ring R] [Ring S] [Ring T] [Ring U]
  [HasDerivedCategory.{w₁} (ModuleCat.{v} R)] [HasDerivedCategory.{w₂} (ModuleCat.{v} S)]
  [HasDerivedCategory.{w₃} (ModuleCat.{v} T)] [HasDerivedCategory.{w₄} (ModuleCat.{v} U)]
  (f : R →+* S) (g : S →+* T) (h : T →+* U)

/-- On derived categories, restriction along `g.comp f` is restriction along `g` followed by
restriction along `f`. -/
def restrictScalarsCompMapDerivedCategoryIso :
    (restrictScalars.{v} (g.comp f)).mapDerivedCategory ≅
      (restrictScalars.{v} g).mapDerivedCategory ⋙ (restrictScalars.{v} f).mapDerivedCategory :=
  NatIso.mapDerivedCategory (restrictScalarsComp.{v} f g) ≪≫ (mapDerivedCategoryCompIso _ _).symm

/-- The derived comparison for a composite is induced by the comparison on modules. -/
lemma restrictScalarsCompMapDerivedCategoryIso_hom :
    (f.restrictScalarsCompMapDerivedCategoryIso g).hom =
      NatTrans.mapDerivedCategory (restrictScalarsComp.{v} f g).hom ≫
        (mapDerivedCategoryCompIso _ _).inv := by
  rw [restrictScalarsCompMapDerivedCategoryIso, Iso.trans_hom, Iso.symm_hom,
    NatIso.mapDerivedCategory_hom]

/-- The inverse derived comparison for a composite is induced by the inverse comparison on
modules. -/
lemma restrictScalarsCompMapDerivedCategoryIso_inv :
    (f.restrictScalarsCompMapDerivedCategoryIso g).inv = (mapDerivedCategoryCompIso _ _).hom ≫
      NatTrans.mapDerivedCategory (restrictScalarsComp.{v} f g).inv := by
  rw [restrictScalarsCompMapDerivedCategoryIso, Iso.trans_inv, Iso.symm_inv,
    NatIso.mapDerivedCategory_inv]

/-- The comparison of derived restrictions of scalars for a composite respects shifts. -/
instance restrictScalarsCompMapDerivedCategoryIso_commShift :
    NatTrans.CommShift (f.restrictScalarsCompMapDerivedCategoryIso g).hom ℤ := by
  rw [restrictScalarsCompMapDerivedCategoryIso_hom]
  infer_instance

/-- The comparisons for composites are associative: the two ways of recombining restriction along
`h`, then `g`, then `f` into restriction along `h.comp (g.comp f)` agree. -/
lemma restrictScalarsCompMapDerivedCategoryIso_associativity :
    whiskerRight (g.restrictScalarsCompMapDerivedCategoryIso h).inv
          (restrictScalars.{v} f).mapDerivedCategory ≫
        (f.restrictScalarsCompMapDerivedCategoryIso (h.comp g)).inv =
      (associator _ _ _).hom ≫
        whiskerLeft (restrictScalars.{v} h).mapDerivedCategory
          (f.restrictScalarsCompMapDerivedCategoryIso g).inv ≫
          ((g.comp f).restrictScalarsCompMapDerivedCategoryIso h).inv := by
  simp only [restrictScalarsCompMapDerivedCategoryIso_inv]
  exact mapDerivedCategoryCompIso_associativity _ _ _ (restrictScalarsComp.{v} g h).inv
    (restrictScalarsComp.{v} f (h.comp g)).inv (restrictScalarsComp.{v} f g).inv
    (restrictScalarsComp.{v} (g.comp f) h).inv (by ext; rfl)

/-- Splitting restriction along `h.comp (g.comp f)` completely and recombining it the other way is
the identity. This is the form of `RingHom.restrictScalarsCompMapDerivedCategoryIso_associativity`
used by `CategoryTheory.LocallyDiscrete.mkPseudofunctor`. -/
lemma restrictScalarsCompMapDerivedCategoryIso_associativity' :
    (f.restrictScalarsCompMapDerivedCategoryIso (h.comp g)).hom ≫
      whiskerRight (g.restrictScalarsCompMapDerivedCategoryIso h).hom
          (restrictScalars.{v} f).mapDerivedCategory ≫
        (associator _ _ _).hom ≫
          whiskerLeft (restrictScalars.{v} h).mapDerivedCategory
            (f.restrictScalarsCompMapDerivedCategoryIso g).inv ≫
            ((g.comp f).restrictScalarsCompMapDerivedCategoryIso h).inv = 𝟙 _ := by
  rw [← restrictScalarsCompMapDerivedCategoryIso_associativity, ← whiskerRight_comp_assoc,
    Iso.hom_inv_id, whiskerRight_id', Category.id_comp, Iso.hom_inv_id]

/-- The comparison for `(RingHom.id S).comp f` is the comparison for the identity of `S`. -/
lemma restrictScalarsCompMapDerivedCategoryIso_left_unitality :
    (f.restrictScalarsCompMapDerivedCategoryIso (RingHom.id S)).inv =
      whiskerRight (restrictScalarsIdMapDerivedCategoryIso S).hom
          (restrictScalars.{v} f).mapDerivedCategory ≫ (leftUnitor _).hom := by
  rw [restrictScalarsCompMapDerivedCategoryIso_inv, restrictScalarsIdMapDerivedCategoryIso_def,
    NatIso.mapDerivedCategoryToId_hom]
  exact mapDerivedCategoryCompIso_left_unitality (restrictScalarsId S).hom
    (restrictScalarsComp.{v} f (RingHom.id S)).inv (by ext; rfl)

/-- Splitting restriction along `(RingHom.id S).comp f` and removing the identity is the identity.
This is the form of `RingHom.restrictScalarsCompMapDerivedCategoryIso_left_unitality` used by
`CategoryTheory.LocallyDiscrete.mkPseudofunctor`. -/
lemma restrictScalarsCompMapDerivedCategoryIso_left_unitality' :
    (f.restrictScalarsCompMapDerivedCategoryIso (RingHom.id S)).hom ≫
      whiskerRight (restrictScalarsIdMapDerivedCategoryIso S).hom
          (restrictScalars.{v} f).mapDerivedCategory ≫ (leftUnitor _).hom = 𝟙 _ := by
  rw [← restrictScalarsCompMapDerivedCategoryIso_left_unitality, Iso.hom_inv_id]

/-- The comparison for `f.comp (RingHom.id R)` is the comparison for the identity of `R`. -/
lemma restrictScalarsCompMapDerivedCategoryIso_right_unitality :
    ((RingHom.id R).restrictScalarsCompMapDerivedCategoryIso f).inv =
      whiskerLeft (restrictScalars.{v} f).mapDerivedCategory
          (restrictScalarsIdMapDerivedCategoryIso R).hom ≫ (rightUnitor _).hom := by
  rw [restrictScalarsCompMapDerivedCategoryIso_inv, restrictScalarsIdMapDerivedCategoryIso_def,
    NatIso.mapDerivedCategoryToId_hom]
  exact mapDerivedCategoryCompIso_right_unitality (restrictScalarsId R).hom
    (restrictScalarsComp.{v} (RingHom.id R) f).inv (by ext; rfl)

/-- Splitting restriction along `f.comp (RingHom.id R)` and removing the identity is the identity.
This is the form of `RingHom.restrictScalarsCompMapDerivedCategoryIso_right_unitality` used by
`CategoryTheory.LocallyDiscrete.mkPseudofunctor`. -/
lemma restrictScalarsCompMapDerivedCategoryIso_right_unitality' :
    ((RingHom.id R).restrictScalarsCompMapDerivedCategoryIso f).hom ≫
      whiskerLeft (restrictScalars.{v} f).mapDerivedCategory
          (restrictScalarsIdMapDerivedCategoryIso R).hom ≫ (rightUnitor _).hom = 𝟙 _ := by
  rw [← restrictScalarsCompMapDerivedCategoryIso_right_unitality, Iso.hom_inv_id]

end RingHom

namespace ModuleCat

variable {S : Type*} [Ring S] (M : ModuleCat.{v} S) (R : Type*) [CommRing R]
  [Algebra R S] [Module R M] [IsScalarTower R S M] (i : ℤ)
  [HasDerivedCategory.{w} (ModuleCat.{v} R)] [HasDerivedCategory.{w'} (ModuleCat.{v} S)]

/-- Restriction along the algebra map takes the stalk of `M` to the stalk of `M`
with its compatible `R`-action. -/
def restrictScalarsAlgebraMapMapDerivedCategorySingleIso :
    (restrictScalars (algebraMap R S)).mapDerivedCategory.obj ((singleFunctor _ i).obj M) ≅
      (singleFunctor _ i).obj (of R M) :=
  ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).app M ≪≫
    (singleFunctor _ i).mapIso (restrictScalarsAlgebraMapIso (S := S) M)

/-- The restriction comparison acts by the underlying `R`-module identification. -/
@[simp]
lemma restrictScalarsAlgebraMapMapDerivedCategorySingleIso_hom :
    (M.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).hom =
      ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).hom.app M ≫
        (singleFunctor _ i).map (restrictScalarsAlgebraMapIso (S := S) M).hom := by
  simp [restrictScalarsAlgebraMapMapDerivedCategorySingleIso]

/-- The inverse comparison first returns to the module obtained by restriction of scalars. -/
@[simp]
lemma restrictScalarsAlgebraMapMapDerivedCategorySingleIso_inv :
    (M.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).inv =
      (singleFunctor _ i).map (restrictScalarsAlgebraMapIso (S := S) M).inv ≫
        ((restrictScalars (algebraMap R S)).mapDerivedCategorySingleFunctor i).inv.app M := by
  simp [restrictScalarsAlgebraMapMapDerivedCategorySingleIso]

variable {M} in
/-- Under the stalk comparisons, derived restriction of a stalk map is the stalk map
of the underlying `R`-linear map. -/
@[reassoc]
lemma restrictScalarsAlgebraMapMapDerivedCategorySingleIso_hom_naturality
    {N : ModuleCat.{v} S} [Module R N] [IsScalarTower R S N] (f : M ⟶ N) :
    (restrictScalars (algebraMap R S)).mapDerivedCategory.map ((singleFunctor _ i).map f) ≫
        (N.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).hom =
      (M.restrictScalarsAlgebraMapMapDerivedCategorySingleIso R i).hom ≫
        (singleFunctor _ i).map (ofHom (f.hom.restrictScalars R)) := by
  simp only [restrictScalarsAlgebraMapMapDerivedCategorySingleIso_hom, Category.assoc]
  rw [← Functor.comp_map, NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp,
    ← Functor.map_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg ((singleFunctor (ModuleCat R) i).map)
  ext x
  -- Both restrictions leave the underlying function of f unchanged.
  exact (restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) N (f.hom x)).trans
    (congrArg f.hom (restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := S) M x).symm)

end ModuleCat

namespace RingHom

variable {A : Type u₁} {B : Type u₂} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w₁} (ModuleCat.{v} A)] [HasDerivedCategory.{w₂} (ModuleCat.{v} B)]
  (f : A →+* B)

/-- Derived restriction of scalars along `f : A →+* B` is semilinear: it sends `f a • g` to
`a` times the image of `g`, for every morphism `g` of `D(B)`. -/
theorem restrictScalars_mapDerivedCategory_map_smul {X Y : DerivedCategory (ModuleCat.{v} B)}
    (g : X ⟶ Y) (a : A) :
    (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.map (f a • g) =
      a • (ModuleCat.restrictScalars.{v} f).mapDerivedCategory.map g := by
  let G := ModuleCat.restrictScalars.{v} f
  -- On complexes, restriction sends multiplication by `f a` to multiplication by `a`.
  have hG (K : CochainComplex (ModuleCat.{v} B) ℤ) :
      (G.mapHomologicalComplex (.up ℤ)).map (f a • 𝟙 K) = a • 𝟙 _ := by
    ext n x
    simp only [G, Functor.mapHomologicalComplex_map_f, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact (ModuleCat.restrictScalars.smul_def f a x).symm
  have hQ (K : CochainComplex (ModuleCat.{v} B) ℤ) :
      G.mapDerivedCategory.map (f a • 𝟙 (Q.obj K)) = a • 𝟙 _ := by
    rw [← cancel_mono (G.mapDerivedCategoryFactors.hom.app K), ← Q.map_id, ← Q.map_smul,
      G.mapDerivedCategoryFactors_hom_naturality, hG, Q.map_smul, Q.map_id]
    simp
  -- Every object of `D(B)` is isomorphic to a complex.
  let e := Q.objObjPreimageIso X
  have hX : f a • 𝟙 X = e.inv ≫ (f a • 𝟙 (Q.obj (Q.objPreimage X))) ≫ e.hom := by
    simp
  have hid : G.mapDerivedCategory.map (f a • 𝟙 X) = a • 𝟙 _ := by
    rw [hX, Functor.map_comp, Functor.map_comp, hQ, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
  -- A general morphism factors through multiplication on its source.
  have hg : f a • g = (f a • 𝟙 X) ≫ g := by rw [Linear.smul_comp, Category.id_comp]
  rw [hg, Functor.map_comp, hid, Linear.smul_comp, Category.id_comp]

end RingHom
