/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.HomotopyGroup
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The pointed homotopy category of connected pointed CW complexes

`TauCeti.ConnectedPointedCWHomotopyCat` is the full subcategory of the pointed homotopy category on
the path-connected pointed CW complexes. For CW complexes path-connected and connected are the same.
It is the domain of the functors of Brown's representability theorem. This file shows:

* it has all coproducts, the wedge sums (`TauCeti.ConnectedPointedCWHomotopyCat.wedgeIsColimit`);
* the spheres of positive dimension detect its isomorphisms
  (`TauCeti.ConnectedPointedCWHomotopyCat.isIso_iff_forall_bijective_sphere`): a morphism `X ⟶ Y` is
  an isomorphism exactly when it induces bijections `[Sⁿ⁺¹, X]_* → [Sⁿ⁺¹, Y]_*` for all `n`. This is
  Whitehead's theorem, with the homotopy groups replaced by pointed homotopy classes of maps from
  spheres. `TauCeti.ConnectedPointedCWHomotopyCat.isDetecting_ofObj_sphereSucc` states it with
  Mathlib's `ObjectProperty.IsDetecting`.

Connectedness cannot be dropped in the second statement, even with `S⁰` added to the spheres: the
homotopy groups at one basepoint do not see the higher homotopy of the other components.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1
  (Whitehead's theorem) and Section 4.E.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace TauCeti

/-- The objects of the pointed homotopy category that are path-connected pointed CW complexes. -/
def PointedHomotopyCat.isConnectedPointedCW : ObjectProperty PointedHomotopyCat.{u} :=
  fun X ↦ isPointedCW X ∧ PathConnectedSpace X.as.carrier

/-- The property `TauCeti.PointedHomotopyCat.isConnectedPointedCW` unfolded. -/
theorem PointedHomotopyCat.isConnectedPointedCW_iff {X : PointedHomotopyCat.{u}} :
    isConnectedPointedCW X ↔ isPointedCW X ∧ PathConnectedSpace X.as.carrier :=
  (Iff.rfl)

/-- The **pointed homotopy category of connected pointed CW complexes**. -/
abbrev ConnectedPointedCWHomotopyCat : Type (u + 1) :=
  PointedHomotopyCat.isConnectedPointedCW.{u}.FullSubcategory

namespace ConnectedPointedCWHomotopyCat

/-- The inclusion into the pointed homotopy category of all pointed CW complexes. -/
abbrev toPointedCW : ConnectedPointedCWHomotopyCat.{u} ⥤ PointedCWHomotopyCat.{u} :=
  ObjectProperty.ιOfLE fun _ h ↦ (PointedHomotopyCat.isConnectedPointedCW_iff.1 h).1

instance (X : ConnectedPointedCWHomotopyCat.{u}) :
    PathConnectedSpace (toPointedCW.obj X).obj.as.carrier :=
  (PointedHomotopyCat.isConnectedPointedCW_iff.1 X.property).2

/-- A path-connected pointed CW complex, as an object of
`TauCeti.ConnectedPointedCWHomotopyCat`. -/
abbrev ofPointedCW (X : PointedCWHomotopyCat.{u}) (h : PathConnectedSpace X.obj.as.carrier) :
    ConnectedPointedCWHomotopyCat.{u} :=
  ⟨X.obj, PointedHomotopyCat.isConnectedPointedCW_iff.2 ⟨X.property, h⟩⟩

/-- Forgetting that a pointed CW complex is connected gives the complex back. -/
@[simp]
theorem toPointedCW_obj_ofPointedCW (X : PointedCWHomotopyCat.{u})
    (h : PathConnectedSpace X.obj.as.carrier) : toPointedCW.obj (ofPointedCW X h) = X :=
  (rfl)

/-- A pointed homotopy class of maps of connected pointed CW complexes, as a morphism of
`TauCeti.ConnectedPointedCWHomotopyCat`. -/
abbrev ofHom {X Y : ConnectedPointedCWHomotopyCat.{u}}
    (f : toPointedCW.obj X ⟶ toPointedCW.obj Y) : X ⟶ Y :=
  ObjectProperty.homMk f.hom

/-! ### Wedge sums -/

section Wedge

variable {ι : Type u} (X : ι → ConnectedPointedCWHomotopyCat.{u})

/-- The **wedge sum** of a family of connected pointed CW complexes. -/
abbrev wedge : ConnectedPointedCWHomotopyCat.{u} :=
  ofPointedCW (PointedCWHomotopyCat.wedge fun i ↦ toPointedCW.obj (X i))
    (have (i : ι) : PathConnectedSpace (X i).obj.as.carrier :=
      (PointedHomotopyCat.isConnectedPointedCW_iff.1 (X i).property).2
    -- The space underlying the wedge in the homotopy category is the wedge sum, by definition.
    inferInstanceAs (PathConnectedSpace (WedgeSum fun i ↦ (X i).obj.as.basepoint)))

/-- The inclusion of a summand into the wedge sum. -/
abbrev wedgeι (i : ι) : X i ⟶ wedge X :=
  ofHom (PointedCWHomotopyCat.wedgeι (fun i ↦ toPointedCW.obj (X i)) i)

/-- **The wedge sum is the coproduct** of connected pointed CW complexes. -/
def wedgeIsColimit : IsColimit (Cofan.mk (wedge X) (wedgeι X)) :=
  isColimitOfReflects toPointedCW
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
      (PointedCWHomotopyCat.wedgeIsColimit fun i ↦ toPointedCW.obj (X i)))

instance : HasCoproducts.{u} ConnectedPointedCWHomotopyCat.{u} :=
  hasCoproducts_of_colimit_cofans _ fun X ↦ wedgeIsColimit X

end Wedge

/-! ### Spheres -/

/-- The sphere `Sⁿ⁺¹`, as a connected pointed CW complex. -/
def sphereSucc (n : ℕ) : ConnectedPointedCWHomotopyCat.{u} :=
  ofPointedCW (PointedCWHomotopyCat.sphere (n + 1)) (TauCeti.TopCat.pathConnectedSpace_sphere n)

/-- The pointed CW complex underlying `sphereSucc n` is the pointed sphere `Sⁿ⁺¹`. -/
@[simp]
theorem toPointedCW_obj_sphereSucc (n : ℕ) :
    toPointedCW.obj (sphereSucc.{u} n) = PointedCWHomotopyCat.sphere (n + 1) :=
  (rfl)

instance (n : ℕ) : CompactSpace (sphereSucc.{u} n).obj.as.carrier :=
  -- The carrier of the pointed sphere is Mathlib's sphere `TopCat.sphere`, by definition.
  inferInstanceAs (CompactSpace (TopCat.sphere.{u} (n + 1)))

/-- **Whitehead's theorem in terms of maps from spheres.** A morphism of connected pointed CW
complexes is an isomorphism exactly when composition with it is a bijection on the pointed homotopy
classes of maps from every sphere of positive dimension. -/
theorem isIso_iff_forall_bijective_sphere {X Y : ConnectedPointedCWHomotopyCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n, Function.Bijective fun g : sphereSucc n ⟶ X ↦ g ≫ f := by
  have : PathConnectedSpace X.obj.as.carrier :=
    (PointedHomotopyCat.isConnectedPointedCW_iff.1 X.property).2
  have : PathConnectedSpace Y.obj.as.carrier :=
    (PointedHomotopyCat.isConnectedPointedCW_iff.1 Y.property).2
  rw [← isIso_iff_of_reflects_iso f toPointedCW, PointedCWHomotopyCat.isIso_iff_weakEquivalences]
  refine (PointedHomotopyCat.weakEquivalences_iff_forall_bijective_sphere f.hom).trans
    (forall_congr' fun n ↦ ?_)
  -- The object of the pointed homotopy category underlying `sphereSucc n` is the sphere, by
  -- definition, and the morphisms of a full subcategory are those of the category.
  let e (Z : ConnectedPointedCWHomotopyCat.{u}) :=
    PointedHomotopyCat.isConnectedPointedCW.fullyFaithfulι.homEquiv (X := sphereSucc n) (Y := Z)
  rw [← (e Y).bijective.of_comp_iff', iff_comm]
  exact Function.Bijective.of_comp_iff
    (fun g : PointedHomotopyCat.quotient.obj (.sphere (n + 1)) ⟶ X.obj ↦ g ≫ f.hom) (e X).bijective

/-- **The spheres of positive dimension detect isomorphisms** of connected pointed CW complexes. -/
theorem isDetecting_ofObj_sphereSucc :
    (ObjectProperty.ofObj sphereSucc.{u}).IsDetecting := fun _ _ f hf ↦
  (isIso_iff_forall_bijective_sphere f).2 fun n ↦
    (Function.bijective_iff_existsUnique _).2 (hf _ ⟨n⟩)

end ConnectedPointedCWHomotopyCat

end TauCeti
