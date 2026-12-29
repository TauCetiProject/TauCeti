/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.CategoryTheory.Endomorphism.Precomp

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
* `Subgroup.precompMulActionHom` restricts equivariant precomposition to a subgroup.
* `Subgroup.precompMulActionHom_orbitRelQuotientMap_bijective`
  identifies the orbits of morphisms into `Y` under a subgroup of `End Y` when the
  source changes along an arrow of a groupoid.

## References

P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry* (2020),
Proposition 23.3.3, for the motivating example of trivializations modulo a subgroup.
-/

public section

namespace CategoryTheory.End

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

end CategoryTheory.End

open CategoryTheory

namespace Subgroup

variable {C : Type*} [Groupoid C] {W X Y Z : C}

/-- Precomposition `f ↦ a ≫ f` from `X ⟶ Y` to `Z ⟶ Y`, with the action restricted
to a subgroup `K` of the vertex group at `Y`. -/
def precompMulActionHom (K : Subgroup (End Y)) (a : Z ⟶ X) :
    (X ⟶ Y) →[K] (Z ⟶ Y) where
  toFun := End.precompMulActionHom Y a
  map_smul' k f := (End.precompMulActionHom Y a).map_smul (k : End Y) f

/-- The equivariant map sends a morphism to its composite with `a`. -/
@[simp]
theorem precompMulActionHom_apply (K : Subgroup (End Y)) (a : Z ⟶ X) (f : X ⟶ Y) :
    precompMulActionHom K a f = a ≫ f :=
  End.precompMulActionHom_apply a f

/-- Precomposition by the identity is the identity equivariant map. -/
@[simp]
theorem precompMulActionHom_id (K : Subgroup (End Y)) :
    precompMulActionHom K (𝟙 X) = MulActionHom.id K := by
  ext f
  simp only [precompMulActionHom_apply, MulActionHom.id_apply, Category.id_comp]

/-- Precomposition reverses the order of composition. -/
@[simp]
theorem precompMulActionHom_comp (K : Subgroup (End Y)) (b : W ⟶ Z) (a : Z ⟶ X) :
    precompMulActionHom K (b ≫ a) =
      (precompMulActionHom K b).comp (precompMulActionHom K a) := by
  ext f
  simp only [precompMulActionHom_apply, MulActionHom.comp_apply, Category.assoc]

/-- Precomposition by the inverse arrow inverts the map on morphisms. -/
theorem precompMulActionHom_bijective (K : Subgroup (End Y)) (a : Z ⟶ X) :
    Function.Bijective (precompMulActionHom K a) := by
  rw [show ⇑(precompMulActionHom K a) = fun f ↦ a ≫ f from
    funext (precompMulActionHom_apply K a)]
  exact ((asIso a).symm.homFromEquiv (Z := Y)).bijective

/-- An arrow `a : Z ⟶ X` in a groupoid identifies the `K`-orbits of morphisms
`X ⟶ Y` with those of morphisms `Z ⟶ Y`, even when both hom types are empty. -/
theorem precompMulActionHom_orbitRelQuotientMap_bijective
    (K : Subgroup (End Y)) (a : Z ⟶ X) :
    Function.Bijective (precompMulActionHom K a).orbitRelQuotientMap := by
  have h := precompMulActionHom_bijective K a
  exact ⟨MulActionHom.orbitRelQuotientMap_injective _ h.1 (fun k ↦ ⟨k, rfl⟩),
    MulActionHom.orbitRelQuotientMap_surjective _ h.2⟩

end Subgroup
