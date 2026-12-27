/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Morphisms in a groupoid form a torsor under the vertex group

In any category the endomorphisms of `Y` act on the morphisms `X ⟶ Y` by postcomposition,
`r • f = f ≫ r` (Mathlib's `CategoryTheory.End.mulActionRight`). In a groupoid this action is
free and transitive: two morphisms `f g : X ⟶ Y` differ by the unique endomorphism
`f /ₛ g = g⁻¹ ≫ f` of `Y`. So whenever `X ⟶ Y` is nonempty it is a torsor under the vertex group
`End Y` (`CategoryTheory.End.torsorRight`).

For the fundamental groupoid of a space this says that the homotopy classes of paths from `x` to
`y` form a torsor under the fundamental group at `y`. Applied to the fundamental groupoid of a loop
space, it says that the homotopy classes of null-homotopies of a contractible loop form a torsor
under the second homotopy group.

## Main results

* `CategoryTheory.End.torsorRight` gives the torsor on a nonempty hom type in a groupoid.
* `CategoryTheory.End.precompMulActionHom` bundles precomposition in any category.
* `CategoryTheory.End.precompSubgroupMulActionHom_orbitRelQuotientMap_bijective`
  identifies the orbits of morphisms into `Y` under a subgroup of `End Y` when the
  source changes along an arrow of a groupoid.

## References

P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry* (2020),
Proposition 23.3.3, for the motivating example of trivializations modulo a subgroup.
-/

public section

namespace CategoryTheory.End

section Category

variable {C : Type*} [Category C] {W X Y Z : C}

/-- Precomposition by `a : Z ⟶ X` as an `End Y`-equivariant map `f ↦ a ≫ f`
from `X ⟶ Y` to `Z ⟶ Y`. -/
def precompMulActionHom (Y : C) (a : Z ⟶ X) : (X ⟶ Y) →[End Y] (Z ⟶ Y) where
  toFun f := a ≫ f
  map_smul' r f := by simp only [id_eq, End.smul_right, Category.assoc]

@[simp]
theorem precompMulActionHom_apply (a : Z ⟶ X) (f : X ⟶ Y) :
    precompMulActionHom Y a f = a ≫ f := (rfl)

/-- Precomposition by the identity is the identity equivariant map. -/
@[simp]
theorem precompMulActionHom_id (Y : C) :
    precompMulActionHom Y (𝟙 X) = MulActionHom.id (End Y) := by
  ext f
  simp only [precompMulActionHom_apply, MulActionHom.id_apply, Category.id_comp]

/-- Precomposition reverses the order of composition. -/
@[simp]
theorem precompMulActionHom_comp (Y : C) (b : W ⟶ Z) (a : Z ⟶ X) :
    precompMulActionHom Y (b ≫ a) =
      (precompMulActionHom Y b).comp (precompMulActionHom Y a) := by
  ext f
  simp only [precompMulActionHom_apply, MulActionHom.comp_apply, Category.assoc]

end Category

variable {C : Type*} [Groupoid C] {X Y : C}

/-- The endomorphism of `Y` relating two morphisms `f g : X ⟶ Y` of a groupoid:
`f /ₛ g = g⁻¹ ≫ f`, so that `(f /ₛ g) • g = f`. -/
instance sdivRight : SDiv (End Y) (X ⟶ Y) where
  sdiv f g := .of (Groupoid.inv g ≫ f)

@[simp]
theorem sdiv_asHom (f g : X ⟶ Y) : (f /ₛ g).asHom = inv g ≫ f :=
  congrArg (· ≫ f) (Groupoid.inv_eq_inv g)

/-- **Morphisms in a groupoid form a torsor under the vertex group.** If there is a morphism
`X ⟶ Y`, then `End Y` acts freely and transitively on `X ⟶ Y` by postcomposition. -/
instance torsorRight [Nonempty (X ⟶ Y)] : Torsor (End Y) (X ⟶ Y) where
  sdiv_smul' f g := by simp [End.smul_right]
  smul_sdiv' r f := by ext; simp [End.smul_right]

variable {Z : C}

/-- Precomposition `f ↦ a ≫ f` from `X ⟶ Y` to `Z ⟶ Y`, with the action restricted
to a subgroup `K` of the vertex group at `Y`. -/
def precompSubgroupMulActionHom (K : Subgroup (End Y)) (a : Z ⟶ X) :
    (X ⟶ Y) →[K] (Z ⟶ Y) where
  toFun := precompMulActionHom Y a
  map_smul' k f := (precompMulActionHom Y a).map_smul (k : End Y) f

@[simp]
theorem precompSubgroupMulActionHom_apply (K : Subgroup (End Y)) (a : Z ⟶ X) (f : X ⟶ Y) :
    precompSubgroupMulActionHom K a f = a ≫ f := (rfl)

/-- Precomposition by the inverse arrow inverts the map on morphisms. -/
theorem precompSubgroupMulActionHom_bijective (K : Subgroup (End Y)) (a : Z ⟶ X) :
    Function.Bijective (precompSubgroupMulActionHom K a) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨precompSubgroupMulActionHom K (inv a), ?_, ?_⟩
  · intro f
    simp
  · intro f
    simp

/-- An arrow `a : Z ⟶ X` in a groupoid identifies the `K`-orbits of morphisms
`X ⟶ Y` with those of morphisms `Z ⟶ Y`, even when both hom types are empty. -/
theorem precompSubgroupMulActionHom_orbitRelQuotientMap_bijective
    (K : Subgroup (End Y)) (a : Z ⟶ X) :
    Function.Bijective (precompSubgroupMulActionHom K a).orbitRelQuotientMap := by
  have h := precompSubgroupMulActionHom_bijective K a
  exact ⟨MulActionHom.orbitRelQuotientMap_injective _ h.1 (fun k ↦ ⟨k, rfl⟩),
    MulActionHom.orbitRelQuotientMap_surjective _ h.2⟩

end CategoryTheory.End
