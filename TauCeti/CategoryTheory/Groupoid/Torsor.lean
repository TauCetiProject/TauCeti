/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Morphisms in a groupoid form a torsor under the vertex group

In any category the endomorphisms of `Y` act on the morphisms `X ⟶ Y` by postcomposition,
`r • f = f ≫ r` (Mathlib's `CategoryTheory.End.mulActionRight`). In a groupoid this action is
free and transitive: two morphisms `f g : X ⟶ Y` differ by the unique endomorphism
`f /ₛ g = g⁻¹ ≫ f` of `Y`. So whenever `X ⟶ Y` is nonempty it is a torsor under the vertex group
`End Y` (`CategoryTheory.End.torsorRight`).

## Main results

* `torsorRight` gives the torsor on an inhabited hom type in a groupoid.
* `precompEndHom` transports inverse frames by precomposition for each subgroup of the
  vertex group, including on empty fibres.
* `existsUnique_precomp_of_equivariant` recovers the unique comparison arrow from an
  equivariant map on an inhabited fibre.
* `nonempty_orbitRelQuotient_iff` identifies the support of the orbit spaces.

## References

P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry* (2020),
Proposition 23.3.3, for the trivialization torsor and its levels. Here we treat only
the groupoid calculation on individual fibres.

For the fundamental groupoid of a space this says that the homotopy classes of paths from `x` to
`y` form a torsor under the fundamental group at `y`. Applied to the fundamental groupoid of a loop
space, it says that the homotopy classes of null-homotopies of a contractible loop form a torsor
under the second homotopy group.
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

variable {Z W : C}

/-- Precomposition of inverse frames is equivariant for every subgroup of the vertex group. -/
def precompEndHom (K : Subgroup (End Y)) (a : Z ⟶ X) :
    (X ⟶ Y) →ₑ[(id : K → K)] (Z ⟶ Y) where
  toFun f := a ≫ f
  map_smul' k f := by
    simp only [id_eq, Subgroup.smul_def, End.smul_right, Category.assoc]

/-- Precomposition sends an inverse frame to its composite with the comparison arrow. -/
@[simp]
theorem precompEndHom_apply (K : Subgroup (End Y)) (a : Z ⟶ X) (f : X ⟶ Y) :
    precompEndHom K a f = a ≫ f := (rfl)

/-- The identity arrow acts by the identity on inverse frames. -/
@[simp]
theorem precompEndHom_id (K : Subgroup (End Y)) :
    precompEndHom K (𝟙 X) = MulActionHom.id K := by
  ext f
  exact Category.id_comp f

/-- Precomposition reverses the order of composition. -/
@[simp]
theorem precompEndHom_comp (K : Subgroup (End Y)) (b : W ⟶ Z) (a : Z ⟶ X) :
    precompEndHom K (b ≫ a) = (precompEndHom K b).comp (precompEndHom K a) := by
  ext f
  exact Category.assoc b a f

/-- On an inhabited fibre every equivariant map of inverse frames comes from a unique
comparison arrow. The full vertex group acts here. -/
theorem existsUnique_precomp_of_equivariant [Nonempty (X ⟶ Y)]
    (φ : (X ⟶ Y) →ₑ[(id : End Y → End Y)] (Z ⟶ Y)) :
    ∃! a : Z ⟶ X, ∀ f : X ⟶ Y, φ f = a ≫ f := by
  obtain ⟨g⟩ := ‹Nonempty (X ⟶ Y)›
  refine ⟨φ g ≫ inv g, ?_, ?_⟩
  · intro f
    calc
      φ f = φ ((f /ₛ g) • g) := congrArg φ (sdiv_smul f g).symm
      _ = (f /ₛ g) • φ g := map_smulₛₗ φ (f /ₛ g) g
      _ = (φ g ≫ inv g) ≫ f := by simp only [smul_right, sdiv_asHom, Category.assoc]
  · intro a ha
    rw [ha g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- At every subgroup level the orbit space is inhabited precisely when a frame exists. -/
@[simp]
theorem nonempty_orbitRelQuotient_iff (K : Subgroup (End Y)) :
    Nonempty (MulAction.orbitRel.Quotient K (X ⟶ Y)) ↔ Nonempty (Y ≅ X) := by
  constructor
  · rintro ⟨q⟩
    obtain ⟨f, _⟩ := Quotient.exists_rep q
    exact ⟨(asIso f).symm⟩
  · rintro ⟨e⟩
    exact ⟨Quotient.mk _ e.inv⟩

end CategoryTheory.End
