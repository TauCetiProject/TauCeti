/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.CategoryTheory.Equivalence.FullSubcategory

/-!
# Finite locally free sheaves of fixed rank

A finite locally free sheaf has a locally constant rank, which need not be constant on a
disconnected scheme. This file packages the sheaves whose rank is constantly `r` as the full
subcategory `FiniteLocallyFreeSheaf.FixedRank X r`. The package is stable under arbitrary
pullback, tensor products and direct sums, and the free sheaf on a universe lift of `Fin r` gives
its standard object.

In rank one, fixed-rank finite locally free sheaves are exactly invertible sheaves. The
equivalence `InvertibleSheaf.fixedRankOneEquiv` is the identity on underlying sheaves and
morphisms; it only changes which equivalent rank-one condition is bundled with the object.

## Main declarations

* `FiniteLocallyFreeSheaf.isConstantRank`: the property that the rank is constantly `r`;
* `FiniteLocallyFreeSheaf.exists_isConstantRank`: on a connected scheme the rank is constant;
* `FiniteLocallyFreeSheaf.FixedRank X r`: finite locally free sheaves of fixed rank `r`;
* `FiniteLocallyFreeSheaf.toFixedRank`: on a preconnected scheme, a finite locally free sheaf of
  rank `r` at one point, as a sheaf of fixed rank `r`;
* `FiniteLocallyFreeSheaf.FixedRank.pullback`: pullback of fixed-rank sheaves, with its identity
  and composition comparisons `FixedRank.pullbackId` and `FixedRank.pullbackComp`, the comparison
  `FixedRank.pullbackCompIsoOfCommSq` around a commutative square, and
  `FixedRank.pullbackFreeIso` identifying the pullback of a free sheaf. It is an equivalence along
  an isomorphism of schemes (`FixedRank.pullbackEquivOfIso`), and commutative squares in the
  groupoids of fixed-rank sheaves are those of the underlying sheaves
  (`FixedRank.comp_pullback_core_map_eq_iff`);
* `FiniteLocallyFreeSheaf.pullbackFixedRank`: the pullback of a finite locally free sheaf along a
  morphism into the locus where it has rank `r`, as a sheaf of fixed rank `r`, with the pullbacks
  `FiniteLocallyFreeSheaf.pullbackFixedRankMap` and `FiniteLocallyFreeSheaf.pullbackFixedRankIso`
  of morphisms and isomorphisms between sheaves of rank `r` there, which respect identities and
  composition;
* `FiniteLocallyFreeSheaf.FixedRank.twist`: the twist `E ⊗ L` of a fixed-rank sheaf by an
  invertible sheaf, with its isomorphisms `FixedRank.twistCongr`, `FixedRank.twistTrivialIso` and
  `FixedRank.twistTensorProductIso`;
* `FiniteLocallyFreeSheaf.FixedRank.tensor`: the tensor product of fixed-rank sheaves of ranks `r`
  and `s`, of rank `r * s`;
* `FiniteLocallyFreeSheaf.FixedRank.biprod`: the direct sum of fixed-rank sheaves of ranks `r` and
  `s`, of rank `r + s`, with `FixedRank.biprodObjIso` identifying its underlying sheaf with the
  direct sum of the underlying sheaves;
* `InvertibleSheaf.fixedRankOneEquiv`: the equivalence between invertible sheaves and finite
  locally free sheaves of fixed rank one;
* `AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank`: the property that a module is finite
  locally free of constant rank `n`. It is stable under pullback
  (`AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_pullback`), and in rank one it is
  invertibility (`AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_one`);
* `FiniteLocallyFreeSheaf.FixedRank.ofIsVectorBundleOfRank`: such a module as a sheaf of fixed
  rank `n`.
* `AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_zero_iff` characterizes rank zero.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

namespace FiniteLocallyFreeSheaf

/-- The property that a finite locally free sheaf has rank `r` at every point. -/
def isConstantRank (X : Scheme.{u}) (r : ℕ) : ObjectProperty (FiniteLocallyFreeSheaf X) :=
  fun E ↦ ∀ x, E.rank x = r

/-- A finite locally free sheaf has constant rank `r` exactly when its rank is `r` at every
point. -/
@[simp]
theorem isConstantRank_iff (E : FiniteLocallyFreeSheaf X) (r : ℕ) :
    isConstantRank X r E ↔ ∀ x, E.rank x = r :=
  Iff.rfl

/-- A finite locally free sheaf on a connected scheme has constant rank. -/
theorem exists_isConstantRank [PreconnectedSpace X] (E : FiniteLocallyFreeSheaf X) :
    ∃ r, isConstantRank X r E :=
  let ⟨r, hr⟩ := E.rank.exists_eq_const
  ⟨r, (isConstantRank_iff E r).2 fun x ↦ by
    rw [hr, LocallyConstant.coe_const, Function.const_apply]⟩

/-- Constant rank is preserved by isomorphisms of finite locally free sheaves. -/
instance (X : Scheme.{u}) (r : ℕ) : (isConstantRank X r).IsClosedUnderIsomorphisms where
  of_iso {E F} e hE := by
    intro x
    rw [← hE x]
    exact (congrArg (fun q : LocallyConstant X ℕ ↦ q x) (rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso e))).symm

/-- For a surjective morphism `f`, a finite locally free sheaf has constant rank `r` if and only if
its pullback along `f` does. -/
@[simp]
theorem isConstantRank_inverseImage_pullback {Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f] (r : ℕ) :
    (isConstantRank X r).inverseImage (pullback f) = isConstantRank Y r := by
  ext E
  simp [f.surjective.forall]

/-- The full category of finite locally free sheaves of rank `r` at every point of `X`. -/
abbrev FixedRank (X : Scheme.{u}) (r : ℕ) : Type _ :=
  (isConstantRank X r).FullSubcategory

/-- On a preconnected scheme the rank of a finite locally free sheaf is constant, so a sheaf `E` of
rank `r` at one point `x` has fixed rank `r`. -/
def toFixedRank [PreconnectedSpace X] (E : FiniteLocallyFreeSheaf X) {x : X} {r : ℕ}
    (hx : E.rank x = r) : FixedRank X r :=
  ⟨E, (isConstantRank_iff E r).mpr fun y ↦ (E.rank.apply_eq_of_preconnectedSpace y x).trans hx⟩

/-- The finite locally free sheaf underlying `E.toFixedRank hx` is `E`. -/
@[simp]
theorem toFixedRank_obj [PreconnectedSpace X] (E : FiniteLocallyFreeSheaf X) {x : X} {r : ℕ}
    (hx : E.rank x = r) : (E.toFixedRank hx).obj = E :=
  (rfl)

namespace FixedRank

variable (X : Scheme.{u}) (r : ℕ)

/-- Forget that a finite locally free sheaf has fixed rank. -/
abbrev toFiniteLocallyFree : FixedRank X r ⥤ FiniteLocallyFreeSheaf X :=
  ObjectProperty.ι _

variable {X} {r}

/-- The rank of a fixed-rank finite locally free sheaf is its bundled rank at every point. -/
@[simp]
theorem rank_apply (E : FixedRank X r) (x : X) : E.obj.rank x = r :=
  E.property x

variable (X) (r)

-- Exposed, like `FiniteLocallyFreeSheaf.free`, so that the underlying sheaf is definitionally
-- Mathlib's free sheaf.
/-- The free sheaf on a universe lift of `Fin r`, as a finite locally free sheaf of fixed rank
`r`. -/
@[expose]
def free : FixedRank X r :=
  ⟨FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r)),
    (isConstantRank_iff _ r).2 fun x ↦ by simp⟩

/-- Forgetting the fixed rank of the standard free sheaf gives the free finite locally free
sheaf on a universe lift of `Fin r`. -/
@[simp]
theorem free_obj :
    (free X r).obj = FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin r)) :=
  (rfl)

variable {X} {r}

-- Exposed so that the underlying sheaf of a pullback is definitionally the ordinary pullback:
-- morphisms between restrictions of the underlying sheaves to opens then need no transport.
/-- Pullback of finite locally free sheaves of fixed rank. -/
@[expose]
def pullback {Y : Scheme.{u}} (f : X ⟶ Y) : FixedRank Y r ⥤ FixedRank X r :=
  (isConstantRank X r).lift
    ((isConstantRank Y r).ι ⋙ FiniteLocallyFreeSheaf.pullback f)
    fun E ↦ (isConstantRank_iff _ r).2 fun x ↦ by simp

/-- The underlying finite locally free sheaf of a fixed-rank pullback is the ordinary pullback. -/
@[simp]
theorem pullback_obj_obj {Y : Scheme.{u}} (f : X ⟶ Y) (E : FixedRank Y r) :
    ((pullback f).obj E).obj = (FiniteLocallyFreeSheaf.pullback f).obj E.obj :=
  (rfl)

/-- Pullback acts on morphisms of fixed-rank sheaves by the ordinary pullback functor. -/
@[simp]
theorem pullback_map_hom {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FixedRank Y r}
    (g : E ⟶ F) :
    ((pullback f).map g).hom =
      eqToHom (pullback_obj_obj f E) ≫ (FiniteLocallyFreeSheaf.pullback f).map g.hom ≫
        eqToHom (pullback_obj_obj f F).symm :=
  (rfl)

variable (X r) in
/-- Pullback of fixed-rank sheaves along the identity is naturally isomorphic to the identity
functor. On underlying finite locally free sheaves it is `FiniteLocallyFreeSheaf.pullbackId`. -/
def pullbackId : pullback (r := r) (𝟙 X) ≅ 𝟭 (FixedRank X r) :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ ((FiniteLocallyFreeSheaf.pullbackId X).app E.obj))
    -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
    fun φ ↦ ObjectProperty.hom_ext _
      ((FiniteLocallyFreeSheaf.pullbackId X).hom.naturality φ.hom)

variable (X r) in
/-- On underlying finite locally free sheaves, the identity comparison of fixed-rank pullback is
`FiniteLocallyFreeSheaf.pullbackId`. -/
@[simp]
theorem pullbackId_hom_app_hom (E : FixedRank X r) :
    ((pullbackId X r).hom.app E).hom =
      eqToHom (pullback_obj_obj (𝟙 X) E) ≫ (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.obj :=
  (Category.id_comp _).symm

variable (X r) in
/-- On underlying finite locally free sheaves, the inverse identity comparison of fixed-rank
pullback is the inverse of `FiniteLocallyFreeSheaf.pullbackId`. -/
@[simp]
theorem pullbackId_inv_app_hom (E : FixedRank X r) :
    ((pullbackId X r).inv.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app E.obj ≫
        eqToHom (pullback_obj_obj (𝟙 X) E).symm :=
  (Category.comp_id _).symm

/-- Pullback of fixed-rank sheaves along a composite is naturally isomorphic to successive
pullback. On underlying finite locally free sheaves it is `FiniteLocallyFreeSheaf.pullbackComp`. -/
def pullbackComp {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (r := r) g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ ((FiniteLocallyFreeSheaf.pullbackComp f g).app E.obj))
    -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
    fun φ ↦ ObjectProperty.hom_ext _
      ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.naturality φ.hom)

/-- On underlying finite locally free sheaves, the composition comparison of fixed-rank pullback
is `FiniteLocallyFreeSheaf.pullbackComp`. -/
@[simp]
theorem pullbackComp_hom_app_hom {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FixedRank Z r) :
    ((pullbackComp f g).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp f g).hom.app E.obj ≫
        eqToHom (pullback_obj_obj (f ≫ g) E).symm :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- On underlying finite locally free sheaves, the inverse composition comparison of fixed-rank
pullback is the inverse of `FiniteLocallyFreeSheaf.pullbackComp`. -/
@[simp]
theorem pullbackComp_inv_app_hom {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FixedRank Z r) :
    ((pullbackComp f g).inv.app E).hom =
      eqToHom (pullback_obj_obj (f ≫ g) E) ≫
        (FiniteLocallyFreeSheaf.pullbackComp f g).inv.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- On underlying finite locally free sheaves, the composition comparison of fixed-rank pullback,
followed by the transport along `f ≫ g = h`, is
`FiniteLocallyFreeSheaf.pullbackCompIsoOfEq`. -/
theorem pullbackComp_hom_app_comp_eqToHom_hom {Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) (E : FixedRank Z r) :
    ((pullbackComp f g).hom.app E ≫ eqToHom (congrArg (fun q ↦ (pullback q).obj E) w)).hom =
      (pullbackCompIsoOfEq w).hom.app E.obj := by
  subst w
  rw [pullbackCompIsoOfEq_rfl, eqToHom_refl, Category.comp_id]
  -- The `eqToHom`s of `pullbackComp_hom_app_hom` are identities by definition.
  exact (pullbackComp_hom_app_hom f g E).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- On underlying finite locally free sheaves, the transport along `f ≫ g = h`, followed by the
inverse composition comparison of fixed-rank pullback, is the inverse of
`FiniteLocallyFreeSheaf.pullbackCompIsoOfEq`. -/
theorem eqToHom_comp_pullbackComp_inv_app_hom {Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) (E : FixedRank Z r) :
    (eqToHom (congrArg (fun q ↦ (pullback q).obj E) w.symm) ≫ (pullbackComp f g).inv.app E).hom =
      (pullbackCompIsoOfEq w).inv.app E.obj := by
  subst w
  rw [pullbackCompIsoOfEq_rfl, eqToHom_refl, Category.id_comp]
  -- The `eqToHom`s of `pullbackComp_inv_app_hom` are identities by definition.
  exact (pullbackComp_inv_app_hom f g E).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The comparison `t^* s^* ≅ l^* b^*` of pullbacks of fixed-rank sheaves around a commutative
square of schemes. On underlying finite locally free sheaves it is
`FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq`. -/
def pullbackCompIsoOfCommSq {Y Z W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {s : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l s b) : pullback (r := r) s ⋙ pullback t ≅ pullback b ⋙ pullback l :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).app E.obj))
    -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
    fun φ ↦ ObjectProperty.hom_ext _
      ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.naturality φ.hom)

/-- On underlying finite locally free sheaves, the comparison of fixed-rank pullbacks around a
commutative square is `FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq`. -/
@[simp]
theorem pullbackCompIsoOfCommSq_hom_app_hom {Y Z W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W}
    {s : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l s b) (E : FixedRank Z r) :
    ((pullbackCompIsoOfCommSq sq).hom.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.app E.obj :=
  (rfl)

/-- On underlying finite locally free sheaves, the inverse comparison of fixed-rank pullbacks around
a commutative square is the inverse of `FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq`. -/
@[simp]
theorem pullbackCompIsoOfCommSq_inv_app_hom {Y Z W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W}
    {s : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l s b) (E : FixedRank Z r) :
    ((pullbackCompIsoOfCommSq sq).inv.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).inv.app E.obj :=
  (rfl)

/-- Around the square formed by `f`, `f` and two identities, the comparison of fixed-rank pullbacks
is given by the identity comparisons. -/
@[reassoc]
theorem pullbackCompIsoOfCommSq_hom_app_comp_pullbackId_hom_app {Y : Scheme.{u}} {f : X ⟶ Y}
    (sq : CommSq f (𝟙 X) (𝟙 Y) f) (E : FixedRank Y r) :
    (pullbackCompIsoOfCommSq sq).hom.app E ≫ (pullbackId X r).hom.app ((pullback f).obj E) =
      (pullback f).map ((pullbackId Y r).hom.app E) := by
  have h := pullbackCompIsoOfCommSq_hom_app_of_eq_id rfl rfl sq E.obj
  rw [pullbackIsoIdOfEq_rfl, pullbackIsoIdOfEq_rfl] at h
  -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
  exact ObjectProperty.hom_ext _ h

/-- The comparison of fixed-rank pullbacks around a pasted square is given by the comparisons around
the two squares. -/
@[reassoc]
theorem pullback_map_pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_hom_app
    {Y Z W W' Z' : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {s : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'}
    {s' : Z ⟶ Z'} {b' : W' ⟶ Z'} (sq : CommSq t l s b) (sq' : CommSq b l' s' b')
    (sq'' : CommSq t (l ≫ l') (s ≫ s') b') (E : FixedRank Z' r) :
    (pullback t).map ((pullbackComp s s').hom.app E) ≫ (pullbackCompIsoOfCommSq sq'').hom.app E =
      (pullbackCompIsoOfCommSq sq).hom.app ((pullback s').obj E) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app E) ≫
          (pullbackComp l l').hom.app ((pullback b').obj E) := by
  have h := pullbackCompIsoOfCommSq_hom_app_of_comp_eq rfl rfl sq sq' sq'' E.obj
  rw [pullbackCompIsoOfEq_rfl, pullbackCompIsoOfEq_rfl] at h
  -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
  exact ObjectProperty.hom_ext _ h

variable (r) in
-- The body is exposed because the statements of the lemmas below about the unit and the counit
-- typecheck only by unfolding the two functors.
/-- Pullback along an isomorphism `e : X ≅ Y` of schemes is an equivalence between the sheaves of
fixed rank `r` on `Y` and on `X`, with inverse the pullback along `e.inv`. On underlying finite
locally free sheaves it is `FiniteLocallyFreeSheaf.pullbackEquivOfIso`. -/
@[expose]
def pullbackEquivOfIso {Y : Scheme.{u}} (e : X ≅ Y) : FixedRank Y r ≌ FixedRank X r :=
  (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).congrFullSubcategory
    (isConstantRank_inverseImage_pullback e.hom r)

/-- The functor of `pullbackEquivOfIso r e` is pullback along `e.hom`. -/
@[simp]
theorem pullbackEquivOfIso_functor {Y : Scheme.{u}} (e : X ≅ Y) :
    (pullbackEquivOfIso r e).functor = pullback e.hom := (rfl)

/-- The inverse of `pullbackEquivOfIso r e` is pullback along `e.inv`. -/
@[simp]
theorem pullbackEquivOfIso_inverse {Y : Scheme.{u}} (e : X ≅ Y) :
    (pullbackEquivOfIso r e).inverse = pullback e.inv := (rfl)

/-- On underlying finite locally free sheaves, the unit of `pullbackEquivOfIso r e` is that of
`FiniteLocallyFreeSheaf.pullbackEquivOfIso e`. -/
@[simp]
theorem pullbackEquivOfIso_unitIso_hom_app_hom {Y : Scheme.{u}} (e : X ≅ Y)
    (E : FixedRank Y r) :
    ((pullbackEquivOfIso r e).unitIso.hom.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).unitIso.hom.app E.obj :=
  Equivalence.congrFullSubcategory_unitIso_hom_app_hom _ _ E

/-- On underlying finite locally free sheaves, the inverse of the unit of `pullbackEquivOfIso r e`
is that of `FiniteLocallyFreeSheaf.pullbackEquivOfIso e`. -/
@[simp]
theorem pullbackEquivOfIso_unitIso_inv_app_hom {Y : Scheme.{u}} (e : X ≅ Y)
    (E : FixedRank Y r) :
    ((pullbackEquivOfIso r e).unitIso.inv.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).unitIso.inv.app E.obj :=
  Equivalence.congrFullSubcategory_unitIso_inv_app_hom _ _ E

/-- On underlying finite locally free sheaves, the counit of `pullbackEquivOfIso r e` is that of
`FiniteLocallyFreeSheaf.pullbackEquivOfIso e`. -/
@[simp]
theorem pullbackEquivOfIso_counitIso_hom_app_hom {Y : Scheme.{u}} (e : X ≅ Y)
    (E : FixedRank X r) :
    ((pullbackEquivOfIso r e).counitIso.hom.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).counitIso.hom.app E.obj :=
  Equivalence.congrFullSubcategory_counitIso_hom_app_hom _ _ E

/-- On underlying finite locally free sheaves, the inverse of the counit of `pullbackEquivOfIso r e`
is that of `FiniteLocallyFreeSheaf.pullbackEquivOfIso e`. -/
@[simp]
theorem pullbackEquivOfIso_counitIso_inv_app_hom {Y : Scheme.{u}} (e : X ≅ Y)
    (E : FixedRank X r) :
    ((pullbackEquivOfIso r e).counitIso.inv.app E).hom =
      (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).counitIso.inv.app E.obj :=
  Equivalence.congrFullSubcategory_counitIso_inv_app_hom _ _ E

/-- Pullback of fixed-rank sheaves along an isomorphism of schemes is an equivalence. -/
instance isEquivalence_pullback {Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (pullback (r := r) f).IsEquivalence :=
  (pullbackEquivOfIso r (asIso f)).isEquivalence_functor

/-- A square in the groupoids of sheaves of fixed rank `r`, two of whose sides are pulled back along
`f`, commutes if and only if the square of the underlying morphisms of finite locally free sheaves
does. -/
theorem comp_pullback_core_map_eq_iff {Y : Scheme.{u}} (f : X ⟶ Y)
    {E E' F F' : Core (FixedRank Y r)}
    (m : (pullback f).core.obj E ⟶ (pullback f).core.obj E')
    (m' : (pullback f).core.obj F ⟶ (pullback f).core.obj F') (a : E ⟶ F) (b : E' ⟶ F') :
    m ≫ (pullback f).core.map b = (pullback f).core.map a ≫ m' ↔
      m.iso.hom.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map b.iso.hom.hom =
        (FiniteLocallyFreeSheaf.pullback f).map a.iso.hom.hom ≫ m'.iso.hom.hom :=
  -- Composition in `Core` and in `FixedRank`, and `FixedRank.pullback` on morphisms, are those of
  -- the underlying morphisms of sheaves by definition.
  ⟨fun h ↦ congrArg (fun q ↦ q.iso.hom.hom) h, fun h ↦ Core.hom_ext (ObjectProperty.hom_ext _ h)⟩

/-- On the empty scheme every sheaf of modules is zero, so there is exactly one morphism between any
two finite locally free sheaves of fixed rank `r`. -/
instance uniqueHomOfIsEmpty [IsEmpty X] (E F : FixedRank X r) : Unique (E ⟶ F) :=
  -- `by` keeps this proof out of the exposed body, so that its import can stay private.
  have h : Limits.IsZero F.obj.obj := by exact Scheme.Modules.isZero_of_isEmpty _
  { default := ObjectProperty.homMk (ObjectProperty.homMk (h.from_ _))
    uniq _ := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (h.eq_of_tgt _ _)) }

variable (r) in
/-- The pullback of the standard free sheaf of rank `r` is the standard free sheaf of rank `r`. On
underlying finite locally free sheaves it is `FiniteLocallyFreeSheaf.pullbackFreeIso`. -/
def pullbackFreeIso {Y : Scheme.{u}} (f : X ⟶ Y) : (pullback f).obj (free Y r) ≅ free X r :=
  ObjectProperty.isoMk _ (FiniteLocallyFreeSheaf.pullbackFreeIso f (ULift.{u} (Fin r)))

variable (r) in
/-- On underlying modules, `pullbackFreeIso r f` is Mathlib's identification of the pullback of a
free sheaf. -/
@[simp]
theorem pullbackFreeIso_hom_hom_hom {Y : Scheme.{u}} (f : X ⟶ Y) :
    (pullbackFreeIso r f).hom.hom.hom =
      eqToHom (by rw [pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]; rfl) ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin r))).hom :=
  FiniteLocallyFreeSheaf.pullbackFreeIso_hom_hom f _

variable (r) in
/-- On underlying modules, the inverse of `pullbackFreeIso r f` is the inverse of Mathlib's
identification of the pullback of a free sheaf. -/
@[simp]
theorem pullbackFreeIso_inv_hom_hom {Y : Scheme.{u}} (f : X ⟶ Y) :
    (pullbackFreeIso r f).inv.hom.hom =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin r))).inv ≫
        eqToHom (by rw [pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]; rfl) :=
  FiniteLocallyFreeSheaf.pullbackFreeIso_inv_hom f _

-- The next two lemmas are not `simp` lemmas, because `simp` computes the underlying morphisms of
-- modules by the two lemmas above.
variable (r) in
/-- On underlying finite locally free sheaves, `pullbackFreeIso r f` is
`FiniteLocallyFreeSheaf.pullbackFreeIso`. -/
theorem pullbackFreeIso_hom_hom {Y : Scheme.{u}} (f : X ⟶ Y) :
    (pullbackFreeIso r f).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackFreeIso f (ULift.{u} (Fin r))).hom :=
  (rfl)

variable (r) in
/-- On underlying finite locally free sheaves, the inverse of `pullbackFreeIso r f` is the inverse
of `FiniteLocallyFreeSheaf.pullbackFreeIso`. -/
theorem pullbackFreeIso_inv_hom {Y : Scheme.{u}} (f : X ⟶ Y) :
    (pullbackFreeIso r f).inv.hom =
      (FiniteLocallyFreeSheaf.pullbackFreeIso f (ULift.{u} (Fin r))).inv :=
  (rfl)

variable (X r) in
/-- On the free sheaf, the identity comparison of fixed-rank pullback is `pullbackFreeIso`. -/
theorem pullbackId_hom_app_free :
    (pullbackId X r).hom.app (free X r) = (pullbackFreeIso r (𝟙 X)).hom := by
  have h := pullbackIsoIdOfEq_hom_app_free (X := X) rfl (ULift.{u} (Fin r))
  rw [pullbackIsoIdOfEq_rfl] at h
  -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
  exact ObjectProperty.hom_ext _ h

variable (r) in
/-- The identifications `pullbackFreeIso` of the pullbacks of a free sheaf with free sheaves are
compatible with composition of pullbacks. -/
@[reassoc]
theorem pullbackComp_hom_app_free_comp_pullbackFreeIso_hom {Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (pullbackComp f g).hom.app (free Z r) ≫ (pullbackFreeIso r (f ≫ g)).hom =
      (pullback f).map (pullbackFreeIso r g).hom ≫ (pullbackFreeIso r f).hom := by
  have h := pullbackCompIsoOfEq_hom_app_free_comp_pullbackFreeIso_hom (rfl : f ≫ g = _)
    (ULift.{u} (Fin r))
  rw [pullbackCompIsoOfEq_rfl] at h
  -- Morphisms of fixed-rank sheaves are those of the underlying finite locally free sheaves.
  exact ObjectProperty.hom_ext _ h

/-- If the pullback of `E` along `g` is trivial, then so is its pullback along any `f ≫ g`. -/
theorem nonempty_pullback_comp_iso_free {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FixedRank Z r) (h : Nonempty ((pullback g).obj E ≅ free Y r)) :
    Nonempty ((pullback (f ≫ g)).obj E ≅ free X r) :=
  h.map fun e ↦ ((pullbackComp f g).app E).symm ≪≫ (pullback f).mapIso e ≪≫ pullbackFreeIso r f

/-- The twist `E ⊗ L` of a finite locally free sheaf `E` of constant rank `r` by an invertible
sheaf `L`. It has constant rank `r · 1 = r`. -/
def twist (E : FixedRank X r) (L : InvertibleSheaf X) : FixedRank X r :=
  ⟨E.obj ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L, fun x ↦ by
    rw [rank_tensor_apply, rank_apply, InvertibleSheaf.rank_toFiniteLocallyFree_apply, mul_one]⟩

/-- The underlying sheaf of the twist `E ⊗ L` is the tensor product of the underlying sheaves. -/
@[simp]
theorem twist_obj_obj (E : FixedRank X r) (L : InvertibleSheaf X) :
    (E.twist L).obj.obj = E.obj.obj ⊗ L.obj :=
  (rfl)

/-- Twisting transports isomorphisms in both factors: `E ≅ F` and `L ≅ M` give
`E ⊗ L ≅ F ⊗ M`. -/
def twistCongr {E F : FixedRank X r} {L M : InvertibleSheaf X} (e : E ≅ F) (f : L ≅ M) :
    E.twist L ≅ F.twist M :=
  ObjectProperty.isoMk _
    (tensorIso ((toFiniteLocallyFree X r).mapIso e)
      ((InvertibleSheaf.toFiniteLocallyFree X).mapIso f))

/-- On underlying sheaves, `twistCongr e f` is the tensor product of the underlying
isomorphisms. -/
@[simp]
theorem twistCongr_hom_hom_hom {E F : FixedRank X r} {L M : InvertibleSheaf X} (e : E ≅ F)
    (f : L ≅ M) : (twistCongr e f).hom.hom.hom =
      eqToHom (twist_obj_obj E L) ≫ (e.hom.hom.hom ⊗ₘ f.hom.hom) ≫
        eqToHom (twist_obj_obj F M).symm :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- On underlying sheaves, the inverse of `twistCongr e f` is the tensor product of the
underlying inverse isomorphisms. -/
@[simp]
theorem twistCongr_inv_hom_hom {E F : FixedRank X r} {L M : InvertibleSheaf X} (e : E ≅ F)
    (f : L ≅ M) : (twistCongr e f).inv.hom.hom =
      eqToHom (twist_obj_obj F M) ≫ (e.inv.hom.hom ⊗ₘ f.inv.hom) ≫
        eqToHom (twist_obj_obj E L).symm :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- Twisting by the trivial line bundle is the identity: `E ⊗ 𝒪_X ≅ E`. -/
def twistTrivialIso (E : FixedRank X r) : E.twist (InvertibleSheaf.trivial X) ≅ E :=
  ObjectProperty.isoMk _
    (whiskerLeftIso E.obj
        (ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
          (InvertibleSheaf.trivialObjIsoUnit X) :
          (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X) ≅ 𝟙_ _) ≪≫
      ρ_ E.obj)

/-- On underlying sheaves, `twistTrivialIso E` identifies `𝒪_X` with the monoidal unit and then
applies the right unitor. -/
@[simp]
theorem twistTrivialIso_hom_hom_hom (E : FixedRank X r) :
    (twistTrivialIso E).hom.hom.hom =
      eqToHom (twist_obj_obj E _) ≫
        (E.obj.obj ◁ (InvertibleSheaf.trivialObjIsoUnit X).hom ≫ (ρ_ E.obj.obj).hom) :=
  (Category.id_comp _).symm

/-- On underlying sheaves, the inverse of `twistTrivialIso E` is the inverse right unitor followed
by the identification of the monoidal unit with `𝒪_X`. -/
@[simp]
theorem twistTrivialIso_inv_hom_hom (E : FixedRank X r) :
    (twistTrivialIso E).inv.hom.hom =
      ((ρ_ E.obj.obj).inv ≫ E.obj.obj ◁ (InvertibleSheaf.trivialObjIsoUnit X).inv) ≫
        eqToHom (twist_obj_obj E _).symm :=
  (Category.comp_id _).symm

/-- Twisting twice is twisting by the tensor product: `(E ⊗ L) ⊗ M ≅ E ⊗ (L ⊗ M)`. -/
def twistTensorProductIso (E : FixedRank X r) (L M : InvertibleSheaf X) :
    (E.twist L).twist M ≅ E.twist (InvertibleSheaf.tensorProduct L M) :=
  ObjectProperty.isoMk _
    (α_ _ _ _ ≪≫ whiskerLeftIso E.obj
      (ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
        (InvertibleSheaf.tensorProductObjIso L M).symm))

/-- On underlying sheaves, `twistTensorProductIso E L M` is the associator followed by the
identification of `L ⊗ M` with the tensor product of line bundles. -/
@[simp]
theorem twistTensorProductIso_hom_hom_hom (E : FixedRank X r) (L M : InvertibleSheaf X) :
    (twistTensorProductIso E L M).hom.hom.hom =
      eqToHom (by simp only [twist_obj_obj]) ≫
        ((α_ E.obj.obj L.obj M.obj).hom ≫
          E.obj.obj ◁ (InvertibleSheaf.tensorProductObjIso L M).inv) ≫
        eqToHom (twist_obj_obj E _).symm :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- On underlying sheaves, the inverse of `twistTensorProductIso E L M` is the identification of
the tensor product of line bundles with `L ⊗ M` followed by the inverse associator. -/
@[simp]
theorem twistTensorProductIso_inv_hom_hom (E : FixedRank X r) (L M : InvertibleSheaf X) :
    (twistTensorProductIso E L M).inv.hom.hom =
      eqToHom (twist_obj_obj E _) ≫
        (E.obj.obj ◁ (InvertibleSheaf.tensorProductObjIso L M).hom ≫
          (α_ E.obj.obj L.obj M.obj).inv) ≫
        eqToHom (by simp only [twist_obj_obj]) :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- The tensor product `E ⊗ F` of finite locally free sheaves of constant ranks `r` and `s`, of
constant rank `r * s`. -/
def tensor {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) : FixedRank X (r * s) :=
  ⟨E.obj ⊗ F.obj, fun x ↦ by rw [rank_tensor_apply, rank_apply, rank_apply]⟩

/-- The underlying sheaf of the tensor product `E ⊗ F` is the tensor product of the underlying
sheaves. -/
@[simp]
theorem tensor_obj_obj {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    (E.tensor F).obj.obj = E.obj.obj ⊗ F.obj.obj :=
  (rfl)

/-- The direct sum `E ⊞ F` of finite locally free sheaves of constant ranks `r` and `s`, of
constant rank `r + s`. -/
def biprod {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) : FixedRank X (r + s) :=
  ⟨E.obj ⊞ F.obj, fun x ↦ by rw [rank_biprod_apply, rank_apply, rank_apply]⟩

/-- Forgetting the fixed rank of the direct sum `E ⊞ F` gives the direct sum of the underlying
finite locally free sheaves. -/
@[simp]
theorem biprod_obj {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    (E.biprod F).obj = (E.obj ⊞ F.obj) :=
  (rfl)

/-- The underlying sheaf of the direct sum `E ⊞ F` is the direct sum of the underlying sheaves. -/
def biprodObjIso {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    (E.biprod F).obj.obj ≅ E.obj.obj ⊞ F.obj.obj :=
  -- The inclusion of finite locally free sheaves preserves binary products, hence biproducts.
  have := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts
    (Scheme.Modules.isFiniteLocallyFree X).ι
  (Scheme.Modules.isFiniteLocallyFree X).ι.mapBiprod E.obj F.obj

/-- The first component of `biprodObjIso` is the first projection of `E ⊞ F`, transported along
`biprod_obj`. -/
@[reassoc (attr := simp)]
theorem biprodObjIso_hom_fst {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    (biprodObjIso E F).hom ≫ Limits.biprod.fst =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (biprod_obj E F)) ≫
        (Limits.biprod.fst : E.obj ⊞ F.obj ⟶ E.obj).hom := by
  simp only [biprodObjIso, Functor.mapBiprod_hom, ObjectProperty.ι_map]
  exact (Limits.biprod.lift_fst _ _).trans (Category.id_comp _).symm

/-- The second component of `biprodObjIso` is the second projection of `E ⊞ F`, transported along
`biprod_obj`. -/
@[reassoc (attr := simp)]
theorem biprodObjIso_hom_snd {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    (biprodObjIso E F).hom ≫ Limits.biprod.snd =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (biprod_obj E F)) ≫
        (Limits.biprod.snd : E.obj ⊞ F.obj ⟶ F.obj).hom := by
  simp only [biprodObjIso, Functor.mapBiprod_hom, ObjectProperty.ι_map]
  exact (Limits.biprod.lift_snd _ _).trans (Category.id_comp _).symm

/-- The inverse of `biprodObjIso` restricts on the first summand to the first inclusion of
`E ⊞ F`, transported along `biprod_obj`. -/
@[reassoc (attr := simp)]
theorem inl_biprodObjIso_inv {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    Limits.biprod.inl ≫ (biprodObjIso E F).inv =
      (Limits.biprod.inl : E.obj ⟶ E.obj ⊞ F.obj).hom ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj (biprod_obj E F).symm) := by
  simp only [biprodObjIso, Functor.mapBiprod_inv, ObjectProperty.ι_map]
  exact (Limits.biprod.inl_desc _ _).trans (Category.comp_id _).symm

/-- The inverse of `biprodObjIso` restricts on the second summand to the second inclusion of
`E ⊞ F`, transported along `biprod_obj`. -/
@[reassoc (attr := simp)]
theorem inr_biprodObjIso_inv {s : ℕ} (E : FixedRank X r) (F : FixedRank X s) :
    Limits.biprod.inr ≫ (biprodObjIso E F).inv =
      (Limits.biprod.inr : F.obj ⟶ E.obj ⊞ F.obj).hom ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj (biprod_obj E F).symm) := by
  simp only [biprodObjIso, Functor.mapBiprod_inv, ObjectProperty.ι_map]
  exact (Limits.biprod.inr_desc _ _).trans (Category.comp_id _).symm

end FixedRank

/-- The pullback of a finite locally free sheaf `E` along a morphism `f : X ⟶ Y` such that `E` has
rank `r` at every point of the image of `f`, as a sheaf of fixed rank `r` on `X`. It is the pullback
`f^* E` (`pullbackFixedRank_obj`); for the inclusion of an open `U`, it is the restriction of `E`
to an open on which `E` has constant rank `r`. Its underlying module is, by definition, the module
pullback of `E`, so that the pullbacks of morphisms out of and into `E` are morphisms out of and
into it. -/
@[expose]
def pullbackFixedRank {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) {r : ℕ}
    (hE : ∀ x, E.rank (f x) = r) : FixedRank X r :=
  ⟨⟨(Scheme.Modules.pullback f).obj E.obj, Scheme.Modules.isLocallyFree_pullback f E.obj,
      Scheme.Modules.isFinitePresentation_pullback f E.obj⟩,
    (isConstantRank_iff _ r).2 fun x ↦
      -- The underlying finite locally free sheaf is `(pullback f).obj E`.
      (congrArg (fun F : FiniteLocallyFreeSheaf X ↦ F.rank x)
        (ObjectProperty.FullSubcategory.ext (pullback_obj_obj f E).symm)).trans
        ((rank_pullback_apply f E x).trans (hE x))⟩

/-- The underlying finite locally free sheaf of `pullbackFixedRank f E hE` is the pullback of `E`
along `f`. -/
@[simp]
theorem pullbackFixedRank_obj {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    {r : ℕ} (hE : ∀ x, E.rank (f x) = r) : (pullbackFixedRank f E hE).obj = (pullback f).obj E :=
  ObjectProperty.FullSubcategory.ext (pullback_obj_obj f E).symm

/-- The pullback of a morphism `φ : E ⟶ F` of finite locally free sheaves along `f : X ⟶ Y`, when
both `E` and `F` have rank `r` at every point of the image of `f`, as a morphism of the fixed-rank
pullbacks `pullbackFixedRank`. Its underlying morphism is the module pullback of `φ`
(`pullbackFixedRankMap_hom_hom`). -/
def pullbackFixedRankMap {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r) :
    pullbackFixedRank f E hE ⟶ pullbackFixedRank f F hF :=
  ObjectProperty.homMk (ObjectProperty.homMk ((Scheme.Modules.pullback f).map φ.hom))

/-- The underlying morphism of `pullbackFixedRankMap f φ hE hF` is the module pullback of `φ`. -/
@[simp]
theorem pullbackFixedRankMap_hom_hom {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r) :
    (pullbackFixedRankMap f φ hE hF).hom.hom = (Scheme.Modules.pullback f).map φ.hom :=
  (rfl)

/-- The fixed-rank pullback of an identity morphism is the identity. -/
@[simp]
theorem pullbackFixedRankMap_id {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) {r : ℕ}
    (hE : ∀ x, E.rank (f x) = r) : pullbackFixedRankMap f (𝟙 E) hE hE = 𝟙 _ := by
  ext1
  ext1
  rw [pullbackFixedRankMap_hom_hom]
  exact (Scheme.Modules.pullback f).map_id E.obj

/-- The fixed-rank pullback of a composite is the composite of the fixed-rank pullbacks. -/
@[reassoc]
theorem pullbackFixedRankMap_comp {Y : Scheme.{u}} (f : X ⟶ Y) {E F G : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) (ψ : F ⟶ G) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r)
    (hG : ∀ x, G.rank (f x) = r) :
    pullbackFixedRankMap f (φ ≫ ψ) hE hG =
      pullbackFixedRankMap f φ hE hF ≫ pullbackFixedRankMap f ψ hF hG := by
  ext1
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackFixedRankMap_hom_hom]
  exact (Scheme.Modules.pullback f).map_comp φ.hom ψ.hom

/-- The pullback of an isomorphism `e : E ≅ F` of finite locally free sheaves along `f : X ⟶ Y`,
when both `E` and `F` have rank `r` at every point of the image of `f`, as an isomorphism of the
fixed-rank pullbacks `pullbackFixedRank`. -/
def pullbackFixedRankIso {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (e : E ≅ F) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r) :
    pullbackFixedRank f E hE ≅ pullbackFixedRank f F hF :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    ((Scheme.Modules.pullback f).mapIso ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso e)))

/-- The forward morphism of `pullbackFixedRankIso f e hE hF` is the pullback of `e.hom`. -/
@[simp]
theorem pullbackFixedRankIso_hom {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (e : E ≅ F) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r) :
    (pullbackFixedRankIso f e hE hF).hom = pullbackFixedRankMap f e.hom hE hF :=
  (rfl)

/-- The inverse of `pullbackFixedRankIso f e hE hF` is the pullback of `e.inv`. -/
@[simp]
theorem pullbackFixedRankIso_inv {Y : Scheme.{u}} (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (e : E ≅ F) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r) :
    (pullbackFixedRankIso f e hE hF).inv = pullbackFixedRankMap f e.inv hF hE :=
  (rfl)

/-- The fixed-rank pullback of an identity isomorphism is the identity. -/
@[simp]
theorem pullbackFixedRankIso_refl {Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    {r : ℕ} (hE : ∀ x, E.rank (f x) = r) :
    pullbackFixedRankIso f (Iso.refl E) hE hE = Iso.refl _ :=
  Iso.ext <| by simp

/-- The fixed-rank pullback of a composite isomorphism is the composite of the fixed-rank
pullbacks. -/
theorem pullbackFixedRankIso_trans {Y : Scheme.{u}} (f : X ⟶ Y) {E F G : FiniteLocallyFreeSheaf Y}
    (e : E ≅ F) (e' : F ≅ G) {r : ℕ} (hE : ∀ x, E.rank (f x) = r) (hF : ∀ x, F.rank (f x) = r)
    (hG : ∀ x, G.rank (f x) = r) :
    pullbackFixedRankIso f (e ≪≫ e') hE hG =
      pullbackFixedRankIso f e hE hF ≪≫ pullbackFixedRankIso f e' hF hG :=
  Iso.ext <| by simp [← pullbackFixedRankMap_comp]

end FiniteLocallyFreeSheaf

namespace InvertibleSheaf

-- Exposed so that morphisms of the underlying sheaves need no transport.
/-- Regard an invertible sheaf as a finite locally free sheaf of fixed rank one. -/
@[expose] def toFixedRankOne (X : Scheme.{u}) :
    InvertibleSheaf X ⥤ FiniteLocallyFreeSheaf.FixedRank X 1 :=
  (FiniteLocallyFreeSheaf.isConstantRank X 1).lift (toFiniteLocallyFree X)
    fun L ↦ (FiniteLocallyFreeSheaf.isConstantRank_iff _ 1).2 (rank_toFiniteLocallyFree_apply L)

/-- The underlying finite locally free sheaf of an invertible sheaf regarded as a fixed-rank
object is the existing inclusion into finite locally free sheaves. -/
@[simp]
theorem toFixedRankOne_obj_obj (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((toFixedRankOne X).obj L).obj = (toFiniteLocallyFree X).obj L :=
  (rfl)

/-- Pulling back the finite locally free sheaf underlying an invertible sheaf `L` gives the sheaf
underlying the pullback of `L`. Not `@[simp]`: `simp` already reduces both sides to the pullback
of `L.obj`, through `FiniteLocallyFreeSheaf.pullback_obj_obj` and `pullback_obj_obj`. -/
theorem pullback_toFiniteLocallyFree_obj_obj {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : InvertibleSheaf X) :
    ((FiniteLocallyFreeSheaf.pullback f).obj ((toFiniteLocallyFree X).obj L)).obj =
      ((pullback f).obj L).obj := by
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, ObjectProperty.ιOfLE_obj_obj, pullback_obj_obj]

/-- Pullback of a line bundle agrees with pullback of the associated finite locally free
sheaf. -/
def pullbackToFiniteLocallyFreeIso {Y : Scheme.{u}} (f : Y ⟶ X) (L : InvertibleSheaf X) :
    (FiniteLocallyFreeSheaf.pullback f).obj ((toFiniteLocallyFree X).obj L) ≅
      (toFiniteLocallyFree Y).obj ((pullback f).obj L) :=
  eqToIso (ObjectProperty.FullSubcategory.ext (by
    rw [ObjectProperty.ιOfLE_obj_obj]
    exact pullback_toFiniteLocallyFree_obj_obj f L))

/-- The underlying pullback comparison is the canonical transport of the sheaf equality. -/
@[simp]
theorem pullbackToFiniteLocallyFreeIso_hom_hom {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeIso f L).hom.hom =
      eqToHom (pullback_toFiniteLocallyFree_obj_obj f L) := by
  unfold pullbackToFiniteLocallyFreeIso
  rw [eqToIso.hom, ObjectProperty.eqToHom_hom]

/-- The comparison between the two pullbacks is natural in the invertible sheaf. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeIso_naturality {Y : Scheme.{u}} (f : Y ⟶ X)
    {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (FiniteLocallyFreeSheaf.pullback f).map ((toFiniteLocallyFree X).map φ) ≫
        (pullbackToFiniteLocallyFreeIso f M).hom =
      (pullbackToFiniteLocallyFreeIso f L).hom ≫
        (toFiniteLocallyFree Y).map ((pullback f).map φ) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackToFiniteLocallyFreeIso_hom_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, toFiniteLocallyFree_map_hom,
    pullback_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The fixed-rank-one functor acts on morphisms through the existing inclusion of invertible
sheaves into finite locally free sheaves. -/
@[simp]
theorem toFixedRankOne_map_hom (X : Scheme.{u}) {L M : InvertibleSheaf X} (f : L ⟶ M) :
    ((toFixedRankOne X).map f).hom =
      eqToHom (toFixedRankOne_obj_obj X L) ≫ (toFiniteLocallyFree X).map f ≫
        eqToHom (toFixedRankOne_obj_obj X M).symm :=
  (rfl)

end InvertibleSheaf

namespace FiniteLocallyFreeSheaf.FixedRank

/-- Regard a finite locally free sheaf of fixed rank one as an invertible sheaf. -/
def toInvertible (X : Scheme.{u}) :
    FiniteLocallyFreeSheaf.FixedRank X 1 ⥤ InvertibleSheaf X :=
  (SheafOfModules.isInvertible X).lift
    ((FiniteLocallyFreeSheaf.isConstantRank X 1).ι ⋙
      (Scheme.Modules.isFiniteLocallyFree X).ι)
    fun E ↦ (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E.obj).mpr E.property

/-- The underlying sheaf of a fixed-rank-one object regarded as invertible is unchanged. -/
@[simp]
theorem toInvertible_obj_obj (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf.FixedRank X 1) :
    ((toInvertible X).obj E).obj = E.obj.obj :=
  (rfl)

/-- The inverse rank-one functor is the identity on underlying module morphisms. -/
@[simp]
theorem toInvertible_map_hom (X : Scheme.{u})
    {E F : FiniteLocallyFreeSheaf.FixedRank X 1} (f : E ⟶ F) :
    ((toInvertible X).map f).hom =
      eqToHom (toInvertible_obj_obj X E) ≫ f.hom.hom ≫
        eqToHom (toInvertible_obj_obj X F).symm :=
  (rfl)

end FiniteLocallyFreeSheaf.FixedRank

namespace InvertibleSheaf

/-- Invertible sheaves on `X` are equivalent to finite locally free sheaves of fixed rank one.
Both functors preserve the underlying sheaves and module morphisms. -/
def fixedRankOneEquiv (X : Scheme.{u}) :
    InvertibleSheaf X ≌ FiniteLocallyFreeSheaf.FixedRank X 1 where
  functor := toFixedRankOne X
  inverse := FiniteLocallyFreeSheaf.FixedRank.toInvertible X
  unitIso := NatIso.ofComponents (fun L ↦ ObjectProperty.isoMk _ (Iso.refl L.obj))
  counitIso := NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
    (ObjectProperty.isoMk _ (Iso.refl E.obj.obj)))

/-- The forward functor of the rank-one equivalence is the canonical inclusion of invertible
sheaves into fixed-rank finite locally free sheaves. -/
theorem fixedRankOneEquiv_functor (X : Scheme.{u}) :
    (fixedRankOneEquiv X).functor = toFixedRankOne X :=
  (rfl)

/-- The inverse functor of the rank-one equivalence only changes the bundled rank-one witness. -/
theorem fixedRankOneEquiv_inverse (X : Scheme.{u}) :
    (fixedRankOneEquiv X).inverse = FiniteLocallyFreeSheaf.FixedRank.toInvertible X :=
  (rfl)

/-- The forward rank-one equivalence leaves the underlying sheaf unchanged. -/
@[simp]
theorem fixedRankOneEquiv_functor_obj_obj (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((fixedRankOneEquiv X).functor.obj L).obj.obj = L.obj :=
  (rfl)

/-- The inverse rank-one equivalence leaves the underlying sheaf unchanged. -/
@[simp]
theorem fixedRankOneEquiv_inverse_obj_obj (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf.FixedRank X 1) :
    ((fixedRankOneEquiv X).inverse.obj E).obj = E.obj.obj :=
  (rfl)

/-- The composite underlying sheaf appearing in the unit of the rank-one equivalence is the
original sheaf. This equality supplies the transport in the unit's characteristic equation. -/
theorem fixedRankOneEquiv_unit_obj (X : Scheme.{u}) (L : InvertibleSheaf X) :
    (((fixedRankOneEquiv X).functor ⋙ (fixedRankOneEquiv X).inverse).obj L).obj = L.obj :=
  (rfl)

/-- The unit of the rank-one equivalence is the identity map after identifying its target with
the original underlying sheaf. -/
@[simp]
theorem fixedRankOneEquiv_unitIso_hom_app_hom (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((fixedRankOneEquiv X).unitIso.hom.app L).hom =
      eqToHom (fixedRankOneEquiv_unit_obj X L).symm :=
  (rfl)

/-- The composite underlying sheaf appearing in the counit of the rank-one equivalence is the
original sheaf. This equality supplies the transport in the counit's characteristic equation. -/
theorem fixedRankOneEquiv_counit_obj (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf.FixedRank X 1) :
    (((fixedRankOneEquiv X).inverse ⋙ (fixedRankOneEquiv X).functor).obj E).obj.obj = E.obj.obj :=
  (rfl)

/-- The counit of the rank-one equivalence is the identity map after identifying its source with
the original underlying sheaf. -/
@[simp]
theorem fixedRankOneEquiv_counitIso_hom_app_hom_hom (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf.FixedRank X 1) :
    ((fixedRankOneEquiv X).counitIso.hom.app E).hom.hom =
      eqToHom (fixedRankOneEquiv_counit_obj X E) :=
  (rfl)

end InvertibleSheaf

/-- A module over a scheme is a vector bundle of rank `n` if it is finite locally free and its rank
is `n` at every point. -/
def _root_.AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank (X : Scheme.{u}) (n : ℕ) :
    ObjectProperty X.Modules :=
  fun M ↦ ∃ h : Scheme.Modules.isFiniteLocallyFree X M,
    FiniteLocallyFreeSheaf.isConstantRank X n ⟨M, h⟩

section IsVectorBundleOfRank

variable {n : ℕ}

/-- A module is a vector bundle of rank `n` exactly when it is finite locally free and, as a finite
locally free sheaf, has constant rank `n`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_iff {M : X.Modules} :
    Scheme.Modules.isVectorBundleOfRank X n M ↔ ∃ h : Scheme.Modules.isFiniteLocallyFree X M,
      FiniteLocallyFreeSheaf.isConstantRank X n ⟨M, h⟩ :=
  Iff.rfl

/-- The module underlying a finite locally free sheaf of fixed rank `n` is a vector bundle of
rank `n`. -/
lemma FiniteLocallyFreeSheaf.FixedRank.isVectorBundleOfRank_obj_obj
    (E : FiniteLocallyFreeSheaf.FixedRank X n) :
    Scheme.Modules.isVectorBundleOfRank X n E.obj.obj :=
  Scheme.Modules.isVectorBundleOfRank_iff.2 ⟨E.obj.property, E.property⟩

-- Exposed, so that morphisms of the underlying modules can be used as morphisms of the bundled
-- sheaves.
/-- A vector bundle of rank `n`, as a finite locally free sheaf of fixed rank `n`. -/
@[expose]
def FiniteLocallyFreeSheaf.FixedRank.ofIsVectorBundleOfRank {M : X.Modules}
    (h : Scheme.Modules.isVectorBundleOfRank X n M) : FiniteLocallyFreeSheaf.FixedRank X n :=
  have h := Scheme.Modules.isVectorBundleOfRank_iff.1 h
  ⟨⟨M, h.choose⟩, h.choose_spec⟩

/-- The module underlying `FixedRank.ofIsVectorBundleOfRank h` is the given one. -/
@[simp]
lemma FiniteLocallyFreeSheaf.FixedRank.ofIsVectorBundleOfRank_obj_obj {M : X.Modules}
    (h : Scheme.Modules.isVectorBundleOfRank X n M) :
    (FiniteLocallyFreeSheaf.FixedRank.ofIsVectorBundleOfRank h).obj.obj = M :=
  rfl

instance (X : Scheme.{u}) (n : ℕ) :
    (Scheme.Modules.isVectorBundleOfRank X n).IsClosedUnderIsomorphisms where
  of_iso {M M'} e hM := by
    obtain ⟨h, hn⟩ := Scheme.Modules.isVectorBundleOfRank_iff.1 hM
    have h' := (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso e h
    exact Scheme.Modules.isVectorBundleOfRank_iff.2 ⟨h',
      (FiniteLocallyFreeSheaf.isConstantRank X n).prop_of_iso (ObjectProperty.isoMk _ e :
        (⟨M, h⟩ : FiniteLocallyFreeSheaf X) ≅ ⟨M', h'⟩) hn⟩

variable (X n) in
/-- A vector bundle of rank `n` is finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.isVectorBundleOfRank_le_isFiniteLocallyFree :
    Scheme.Modules.isVectorBundleOfRank X n ≤ Scheme.Modules.isFiniteLocallyFree X :=
  fun _ h ↦ (Scheme.Modules.isVectorBundleOfRank_iff.1 h).choose

/-- The module underlying a finite locally free sheaf is a vector bundle of rank `n` exactly when
the rank of the sheaf is `n` at every point. -/
@[simp]
theorem FiniteLocallyFreeSheaf.isVectorBundleOfRank_obj_iff (E : FiniteLocallyFreeSheaf X) :
    Scheme.Modules.isVectorBundleOfRank X n E.obj ↔ ∀ x, E.rank x = n := by
  rw [Scheme.Modules.isVectorBundleOfRank_iff, ← FiniteLocallyFreeSheaf.isConstantRank_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨E.property, h⟩⟩

/-- The vector bundles of rank zero are the zero modules. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_zero_iff {M : X.Modules} :
    Scheme.Modules.isVectorBundleOfRank X 0 M ↔ Limits.IsZero M := by
  suffices hM : Scheme.Modules.isFiniteLocallyFree X M →
      (Scheme.Modules.isVectorBundleOfRank X 0 M ↔ Limits.IsZero M) from
    ⟨fun h ↦ (hM (Scheme.isVectorBundleOfRank_le_isFiniteLocallyFree X 0 _ h)).1 h,
      fun h ↦ (hM ((Scheme.Modules.isFiniteLocallyFree X).prop_of_isZero h)).2 h⟩
  exact fun hM ↦ (FiniteLocallyFreeSheaf.isVectorBundleOfRank_obj_iff ⟨M, hM⟩).trans
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero ⟨M, hM⟩).symm

/-- The pullback of a vector bundle of rank `n` is a vector bundle of rank `n`. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_pullback {Y : Scheme.{u}}
    (f : X ⟶ Y) {M : Y.Modules} (hM : Scheme.Modules.isVectorBundleOfRank Y n M) :
    Scheme.Modules.isVectorBundleOfRank X n ((Scheme.Modules.pullback f).obj M) := by
  obtain ⟨h, hn⟩ := Scheme.Modules.isVectorBundleOfRank_iff.1 hM
  -- The module underlying `pullbackFixedRank f ⟨M, h⟩ _` is by definition the pullback of `M`.
  exact (FiniteLocallyFreeSheaf.pullbackFixedRank f ⟨M, h⟩ fun x ↦
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).1 hn (f x)).isVectorBundleOfRank_obj_obj

/-- The vector bundles of rank one are the invertible modules. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Modules.isVectorBundleOfRank_one :
    Scheme.Modules.isVectorBundleOfRank X 1 = SheafOfModules.isInvertible X := by
  ext M
  rw [Scheme.Modules.isVectorBundleOfRank_iff]
  exact ⟨fun ⟨h, hM⟩ ↦
      ((FiniteLocallyFreeSheaf.FixedRank.toInvertible X).obj ⟨⟨M, h⟩, hM⟩).property,
    fun h ↦ ((InvertibleSheaf.toFixedRankOne X).obj ⟨M, h⟩).isVectorBundleOfRank_obj_obj⟩

end IsVectorBundleOfRank

end

end AlgebraicGeometry

end TauCeti
