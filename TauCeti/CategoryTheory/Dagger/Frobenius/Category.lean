/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Rescale
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The category of dagger Frobenius objects

The dagger Frobenius objects of a dagger monoidal category `C` form a category
`TauCeti.DaggerFrobenius C`, whose morphisms are the morphisms of monoid objects which preserve the
involutions (`TauCeti.IsQSystemHom`). Q-systems, in any normalization of their multiplication and
unit, form full subcategories.

Let `C` be linear over a commutative star semiring `R`. Rescaling the unit of a dagger Frobenius
object `Q` by an invertible scalar `c` and its multiplication by `c⁻¹` gives an object
`Q.rescale c`, and `c • 𝟙` is an isomorphism from `Q` to it in `DaggerFrobenius C`. So for any
choice of invertible scalars `c Q` there is a functor `Q ↦ Q.rescale (c Q)`, which sends
`f : P ⟶ Q` to `(c Q * (c P)⁻¹) • f`. If `c` is unchanged by rescaling, and this functor and the
one for the reciprocal scalars exchange two classes of dagger Frobenius objects, then they are
inverse equivalences between the two full subcategories.

## Main declarations

* `TauCeti.DaggerFrobenius`: the category of dagger Frobenius objects.
* `TauCeti.DaggerFrobenius.rescale`, `TauCeti.DaggerFrobenius.rescaleIso`: the rescaled object and
  the isomorphism `c • 𝟙` onto it.
* `TauCeti.DaggerFrobenius.rescaleFunctor`, `TauCeti.DaggerFrobenius.rescaleFunctor_map_hom`:
  rescaling by chosen invertible scalars, as a functor.
* `TauCeti.DaggerFrobenius.rescaleEquivalence`: the equivalence between two classes of dagger
  Frobenius objects exchanged by rescaling and reciprocal rescaling. The values of its functors on
  objects and morphisms, and the components of its unit and counit, are given by `simp` lemmas such
  as `TauCeti.DaggerFrobenius.rescaleEquivalence_functor_map_hom_hom`.

## References

* C. Jones and D. Penneys, *Q-systems and compact W*-algebra objects*, arXiv:1707.02155,
  Definition 2.14, for the morphisms.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TauCeti

variable (C : Type*) [Category* C] [MonoidalCategory C] [DaggerCategory C]

/-- A bundled dagger Frobenius object of a dagger monoidal category `C`. -/
structure DaggerFrobenius where
  /-- The underlying object. -/
  X : C
  /-- The multiplication and the unit. -/
  [monObj : MonObj X]
  /-- The Frobenius equations. -/
  [daggerFrobeniusObj : DaggerFrobeniusObj X]

namespace DaggerFrobenius

attribute [instance] monObj daggerFrobeniusObj

variable {C}

/-- A morphism of dagger Frobenius objects is a morphism of monoid objects which preserves the
involutions. -/
@[ext]
structure Hom (P Q : DaggerFrobenius C) where
  /-- The underlying morphism. -/
  hom : P.X ⟶ Q.X
  /-- It preserves the multiplications, the units and the involutions. -/
  [isQSystemHom : IsQSystemHom hom]

attribute [instance] Hom.isQSystemHom

instance : Category (DaggerFrobenius C) where
  Hom := Hom
  id Q := ⟨𝟙 Q.X⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

@[ext]
theorem hom_ext {P Q : DaggerFrobenius C} {f g : P ⟶ Q} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (Q : DaggerFrobenius C) : Hom.hom (𝟙 Q) = 𝟙 Q.X := (rfl)

@[simp, reassoc]
theorem comp_hom {P Q S : DaggerFrobenius C} (f : P ⟶ Q) (g : Q ⟶ S) :
    (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

/-! ### Rescaling -/

variable [Preadditive C] [MonoidalPreadditive C]
  {R : Type*} [CommSemiring R] [StarRing R] [Linear R C] [DaggerLinear R C] [MonoidalLinear R C]

/-- The dagger Frobenius object with the unit multiplied by `c` and the multiplication by `c⁻¹`.

The `simp` lemma `rescale_monObj` identifies its monoid structure with
`CategoryTheory.MonObj.rescale`, whose unit and multiplication are given by
`CategoryTheory.MonObj.rescale_one` and `CategoryTheory.MonObj.rescale_mul`. It is exposed because
the types of morphisms into and out of it mention its underlying object. -/
@[expose, implicit_reducible, simps X monObj]
def rescale (Q : DaggerFrobenius C) (c : Rˣ) : DaggerFrobenius C where
  X := Q.X
  monObj := Q.monObj.rescale c
  daggerFrobeniusObj := DaggerFrobeniusObj.rescale Q.X c

/-- The isomorphism `c • 𝟙` from a dagger Frobenius object to its rescaling by `c`. -/
def rescaleIso (Q : DaggerFrobenius C) (c : Rˣ) : Q ≅ Q.rescale c where
  hom :=
    { hom := (c : R) • 𝟙 Q.X
      isQSystemHom := by
        have h := IsQSystemHom.rescale (𝟙 Q.X) (1 : Rˣ) c
        rwa [MonObj.rescale_one_right, inv_one, mul_one] at h }
  inv :=
    { hom := (↑c⁻¹ : R) • 𝟙 Q.X
      isQSystemHom := by
        have h := IsQSystemHom.rescale (𝟙 Q.X) c (1 : Rˣ)
        rwa [MonObj.rescale_one_right, one_mul] at h }
  hom_inv_id := by ext; simp [smul_smul]
  inv_hom_id := by ext; simp [smul_smul]

@[simp]
theorem rescaleIso_hom_hom (Q : DaggerFrobenius C) (c : Rˣ) :
    (Q.rescaleIso c).hom.hom = (c : R) • 𝟙 Q.X := (rfl)

@[simp]
theorem rescaleIso_inv_hom (Q : DaggerFrobenius C) (c : Rˣ) :
    (Q.rescaleIso c).inv.hom = (↑c⁻¹ : R) • 𝟙 Q.X := (rfl)

/-- Rescaling by `a` and then by `b` with `a * b = 1` gives the original dagger Frobenius object,
through an isomorphism which is the identity of the underlying object. -/
def rescaleRescaleIso (Q : DaggerFrobenius C) {a b : Rˣ} (h : a * b = 1) :
    (Q.rescale a).rescale b ≅ Q where
  hom :=
    { hom := 𝟙 Q.X
      isQSystemHom := by
        have key : @IsQSystemHom _ _ _ _ _ _ ((Q.monObj.rescale a).rescale b) Q.monObj (𝟙 Q.X) := by
          rw [Q.monObj.rescale_rescale, h, Q.monObj.rescale_one_right]
          infer_instance
        exact key }
  inv :=
    { hom := 𝟙 Q.X
      isQSystemHom := by
        have key : @IsQSystemHom _ _ _ _ _ _ Q.monObj ((Q.monObj.rescale a).rescale b) (𝟙 Q.X) := by
          rw [Q.monObj.rescale_rescale, h, Q.monObj.rescale_one_right]
          infer_instance
        exact key }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp]
theorem rescaleRescaleIso_hom_hom (Q : DaggerFrobenius C) {a b : Rˣ} (h : a * b = 1) :
    (Q.rescaleRescaleIso h).hom.hom = 𝟙 Q.X := (rfl)

@[simp]
theorem rescaleRescaleIso_inv_hom (Q : DaggerFrobenius C) {a b : Rˣ} (h : a * b = 1) :
    (Q.rescaleRescaleIso h).inv.hom = 𝟙 Q.X := (rfl)

/-- Rescaling each dagger Frobenius object `Q` by an invertible scalar `c Q`, as a functor. It sends
`f : P ⟶ Q` to `(c Q * (c P)⁻¹) • f`.

It is exposed because the types of the values on morphisms mention the values on objects. -/
@[expose, implicit_reducible, simps! obj]
def rescaleFunctor (c : DaggerFrobenius C → Rˣ) : DaggerFrobenius C ⥤ DaggerFrobenius C :=
  (𝟭 _).copyObj (fun Q => Q.rescale (c Q)) fun Q => Q.rescaleIso (c Q)

@[simp]
theorem rescaleFunctor_map_hom (c : DaggerFrobenius C → Rˣ) {P Q : DaggerFrobenius C} (f : P ⟶ Q) :
    ((rescaleFunctor c).map f).hom = ((c Q : R) * ↑(c P)⁻¹) • f.hom := by
  simp [rescaleFunctor, Functor.copyObj, smul_smul]

/-- Rescaling by `c` and then by `d` does not change the underlying morphisms if the scalars `c Q`
and `d (Q.rescale (c Q))` are reciprocal for every `Q`. -/
theorem rescaleFunctor_map_rescaleFunctor_map_hom {c d : DaggerFrobenius C → Rˣ}
    (h : ∀ Q : DaggerFrobenius C, c Q * d (Q.rescale (c Q)) = 1) {P Q : DaggerFrobenius C}
    (f : P ⟶ Q) : ((rescaleFunctor d).map ((rescaleFunctor c).map f)).hom = f.hom := by
  have hd (Q : DaggerFrobenius C) : d (Q.rescale (c Q)) = (c Q)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (h Q)).symm
  have hs : ((c Q)⁻¹ * c P) * (c Q * (c P)⁻¹) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel, mul_inv_cancel, one_mul]
  simp only [rescaleFunctor_map_hom, rescaleFunctor_obj, hd, inv_inv]
  refine (smul_smul _ _ f.hom).trans ?_
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, hs, Units.val_one, one_smul]

/-- Let `c` assign to each dagger Frobenius object an invertible scalar which does not change under
rescaling. If rescaling by `c Q` takes the class `A` of dagger Frobenius objects into the class
`B`, and rescaling by `(c Q)⁻¹` takes `B` into `A`, then these rescalings are inverse equivalences
between the full subcategories on `A` and `B`. The unit and the counit are identities on underlying
objects.

It is exposed because the types of the values on morphisms, and of the components of the unit and
the counit, mention the values on objects. -/
@[expose, implicit_reducible]
def rescaleEquivalence (A B : ObjectProperty (DaggerFrobenius C)) (c : DaggerFrobenius C → Rˣ)
    (hc : ∀ (Q : DaggerFrobenius C) (a : Rˣ), c (Q.rescale a) = c Q)
    (hA : ∀ Q, A Q → B (Q.rescale (c Q))) (hB : ∀ Q, B Q → A (Q.rescale (c Q)⁻¹)) :
    A.FullSubcategory ≌ B.FullSubcategory where
  functor := B.lift (A.ι ⋙ rescaleFunctor c) fun Q => hA _ Q.property
  inverse := A.lift (B.ι ⋙ rescaleFunctor fun Q => (c Q)⁻¹) fun Q => hB _ Q.property
  -- Lifting a functor to a full subcategory does not change its values, so the naturality squares
  -- and the triangle identity are those of rescaling by reciprocal scalars. The proofs use that
  -- `rescaleRescaleIso` is the identity on underlying objects. Its definition is not exposed, so
  -- they are tactic blocks, which can unfold it.
  unitIso := NatIso.ofComponents
    (fun Q => A.isoMk (Q.obj.rescaleRescaleIso (mul_inv_eq_one.2 (hc _ _).symm)).symm)
    fun f => by exact ObjectProperty.hom_ext _ <| hom_ext <| (Category.comp_id _).trans <|
      (rescaleFunctor_map_rescaleFunctor_map_hom (d := fun Q => (c Q)⁻¹)
        (fun _ => mul_inv_eq_one.2 (hc _ _).symm) f.hom).symm.trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents
    (fun Q => B.isoMk (Q.obj.rescaleRescaleIso (inv_mul_eq_one.2 (hc _ _).symm)))
    fun f => by exact ObjectProperty.hom_ext _ <| hom_ext <| (Category.comp_id _).trans <|
      (rescaleFunctor_map_rescaleFunctor_map_hom (c := fun Q => (c Q)⁻¹)
        (fun _ => inv_mul_eq_one.2 (hc _ _).symm) f.hom).trans (Category.id_comp _).symm
  functor_unitIso_comp Q := by
    refine ObjectProperty.hom_ext _ <| hom_ext <| (Category.comp_id _).trans ?_
    refine (rescaleFunctor_map_hom c (Q.obj.rescaleRescaleIso
      (mul_inv_eq_one.2 (hc Q.obj (c Q.obj)).symm)).inv).trans ?_
    -- Both sides are endomorphisms of the underlying object of the image of `Q` under `functor`,
    -- which is `Q.obj.X` because rescaling does not change underlying objects. Stating the goal on
    -- `Q.obj.X` lets `simp` cancel the scalars.
    change _ = 𝟙 Q.obj.X
    simp [hc]

section

variable (A B : ObjectProperty (DaggerFrobenius C)) (c : DaggerFrobenius C → Rˣ)
    (hc : ∀ (Q : DaggerFrobenius C) (a : Rˣ), c (Q.rescale a) = c Q)
    (hA : ∀ Q, A Q → B (Q.rescale (c Q))) (hB : ∀ Q, B Q → A (Q.rescale (c Q)⁻¹))

/-- The functor of `rescaleEquivalence` is rescaling by `c`. -/
theorem rescaleEquivalence_functor : (rescaleEquivalence A B c hc hA hB).functor =
    B.lift (A.ι ⋙ rescaleFunctor c) fun Q => hA _ Q.property := (rfl)

/-- The inverse of `rescaleEquivalence` is rescaling by the reciprocals of `c`. -/
theorem rescaleEquivalence_inverse : (rescaleEquivalence A B c hc hA hB).inverse =
    A.lift (B.ι ⋙ rescaleFunctor fun Q => (c Q)⁻¹) fun Q => hB _ Q.property := (rfl)

@[simp]
theorem rescaleEquivalence_functor_obj_obj (Q : A.FullSubcategory) :
    ((rescaleEquivalence A B c hc hA hB).functor.obj Q).obj = Q.obj.rescale (c Q.obj) := (rfl)

@[simp]
theorem rescaleEquivalence_inverse_obj_obj (Q : B.FullSubcategory) :
    ((rescaleEquivalence A B c hc hA hB).inverse.obj Q).obj = Q.obj.rescale (c Q.obj)⁻¹ := (rfl)

/-- The functor of `rescaleEquivalence` multiplies `f : P ⟶ Q` by `c Q * (c P)⁻¹`. -/
@[simp]
theorem rescaleEquivalence_functor_map_hom_hom {P Q : A.FullSubcategory} (f : P ⟶ Q) :
    ((rescaleEquivalence A B c hc hA hB).functor.map f).hom.hom =
      ((c Q.obj : R) * ↑(c P.obj)⁻¹) • f.hom.hom :=
  rescaleFunctor_map_hom c f.hom

/-- The inverse of `rescaleEquivalence` multiplies `f : P ⟶ Q` by `(c Q)⁻¹ * c P`. -/
@[simp]
theorem rescaleEquivalence_inverse_map_hom_hom {P Q : B.FullSubcategory} (f : P ⟶ Q) :
    ((rescaleEquivalence A B c hc hA hB).inverse.map f).hom.hom =
      ((↑(c Q.obj)⁻¹ : R) * c P.obj) • f.hom.hom :=
  (rescaleFunctor_map_hom (fun Q => (c Q)⁻¹) f.hom).trans <| by rw [inv_inv]

@[simp]
theorem rescaleEquivalence_unitIso_hom_app_hom_hom (Q : A.FullSubcategory) :
    ((rescaleEquivalence A B c hc hA hB).unitIso.hom.app Q).hom.hom = 𝟙 Q.obj.X := (rfl)

@[simp]
theorem rescaleEquivalence_unitIso_inv_app_hom_hom (Q : A.FullSubcategory) :
    ((rescaleEquivalence A B c hc hA hB).unitIso.inv.app Q).hom.hom = 𝟙 Q.obj.X := (rfl)

@[simp]
theorem rescaleEquivalence_counitIso_hom_app_hom_hom (Q : B.FullSubcategory) :
    ((rescaleEquivalence A B c hc hA hB).counitIso.hom.app Q).hom.hom = 𝟙 Q.obj.X := (rfl)

@[simp]
theorem rescaleEquivalence_counitIso_inv_app_hom_hom (Q : B.FullSubcategory) :
    ((rescaleEquivalence A B c hc hA hB).counitIso.inv.app Q).hom.hom = 𝟙 Q.obj.X := (rfl)

end

end DaggerFrobenius

end TauCeti
