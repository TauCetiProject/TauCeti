/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Basic

/-!
# Morphisms and unitary equivalences of Q-systems

A *morphism of Q-systems* `f : P ⟶ Q` is a morphism of monoid objects that preserves the
involutions. The involution of a Q-system is encoded by its self-duality with cap `i†m`, and `f`
preserves it when `f†` is the transpose of `f` for the self-dualities of `P` and `Q`:
`i†m (1 ⊗ f) = i†m (f† ⊗ 1)` as morphisms `Q ⊗ P ⟶ 𝟙_ C`. For Q-systems in Hilbert spaces
the cap is `(a, b) ↦ ⟪a*, b⟫`, which defines the involution `a ↦ a*`, and the condition
says that `f` commutes with the involutions.

A *unitary equivalence of Q-systems* is a unitary morphism of monoid objects. It is automatically
a morphism of Q-systems, and so is its inverse. Neither notion includes the bimodules between
Q-systems, nor arbitrary morphisms of the underlying objects.

## Main declarations

* `TauCeti.IsQSystemHom`, with identities and composites, and
  `TauCeti.IsQSystemHom.iff_rightMate_eq_dagger`: the condition on the involutions says that the
  transpose of `f` is `f†`.
* `TauCeti.IsQSystemEquiv`, with identities, composites and inverses, and
  `TauCeti.IsQSystemEquiv.isQSystemHom`.
* `TauCeti.IsQSystemEquiv.isQSystem`: a monoid object unitarily equivalent to a Q-system is a
  Q-system.

## References

* C. Jones and D. Penneys, *Q-systems and compact W*-algebra objects*, arXiv:1707.02155,
  Definition 2.14, for involutive algebra morphisms.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R : C} [MonObj P] [MonObj Q] [MonObj R]

/-- A morphism of Q-systems is a morphism of monoid objects `f` which preserves the involutions:
`f†` is the transpose of `f` for the caps `i†m` of the source and target. -/
class IsQSystemHom (f : P ⟶ Q) : Prop extends IsMonHom f where
  /-- Moving `f` across the caps `i†m` turns it into `f†`. -/
  whiskerLeft_comp_cap (f) : Q ◁ f ≫ μ[Q] ≫ dagger η[Q] = dagger f ▷ P ≫ μ[P] ≫ dagger η[P]

attribute [reassoc] IsQSystemHom.whiskerLeft_comp_cap

/-- A unitary equivalence of Q-systems is a morphism of monoid objects which is unitary. -/
class IsQSystemEquiv (u : P ⟶ Q) : Prop extends IsMonHom u where
  /-- The underlying morphism is unitary. -/
  isUnitary (u) : IsUnitary u

namespace IsQSystemHom

/-- Identities are morphisms of Q-systems. -/
instance : IsQSystemHom (𝟙 Q) where
  whiskerLeft_comp_cap := by simp

/-- Composites of morphisms of Q-systems are morphisms of Q-systems. -/
instance (f : P ⟶ Q) (g : Q ⟶ R) [IsQSystemHom f] [IsQSystemHom g] : IsQSystemHom (f ≫ g) where
  whiskerLeft_comp_cap := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_comp_cap g,
      whisker_exchange_assoc, whiskerLeft_comp_cap f, dagger_comp, comp_whiskerRight,
      Category.assoc]

/-- A morphism of monoid objects between dagger Frobenius objects is a morphism of Q-systems
exactly when its transpose for the self-dualities is its dagger. -/
theorem iff_rightMate_eq_dagger [DaggerMonoidalCategory C] [DaggerFrobeniusObj P]
    [DaggerFrobeniusObj Q] (f : P ⟶ Q) [IsMonHom f] :
    IsQSystemHom f ↔ ExactPairing.rightMate (DaggerFrobeniusObj.exactPairing P)
      (DaggerFrobeniusObj.exactPairing Q) f = dagger f := by
  let := DaggerFrobeniusObj.exactPairing P
  have h := ExactPairing.rightMate_comp_evaluation (DaggerFrobeniusObj.exactPairing P)
    (DaggerFrobeniusObj.exactPairing Q) f
  rw [DaggerFrobeniusObj.exactPairing_evaluation, DaggerFrobeniusObj.exactPairing_evaluation] at h
  refine ⟨fun hf => ExactPairing.rightHom_ext (X := P) ?_, fun hf => ⟨?_⟩⟩
  · rw [DaggerFrobeniusObj.exactPairing_evaluation, h, hf.whiskerLeft_comp_cap]
  · rw [← hf, h]

end IsQSystemHom

namespace IsQSystemEquiv

/-- Identities are unitary equivalences of Q-systems. -/
instance : IsQSystemEquiv (𝟙 Q) where
  isUnitary := .id Q

/-- Composites of unitary equivalences of Q-systems are unitary equivalences of Q-systems. -/
instance (u : P ⟶ Q) (w : Q ⟶ R) [IsQSystemEquiv u] [IsQSystemEquiv w] :
    IsQSystemEquiv (u ≫ w) where
  isUnitary := (isUnitary u).comp (isUnitary w)

/-- The dagger, that is the inverse, of a unitary equivalence of Q-systems is a unitary equivalence
of Q-systems. -/
instance (u : P ⟶ Q) [IsQSystemEquiv u] : IsQSystemEquiv (dagger u) where
  toIsMonHom := by
    have : IsMonHom (isUnitary u).toIso.hom := by rw [IsUnitary.toIso_hom]; infer_instance
    rw [← IsUnitary.toIso_inv (isUnitary u)]
    infer_instance
  isUnitary := (isUnitary u).dagger

variable [DaggerMonoidalCategory C] (u : P ⟶ Q) [IsQSystemEquiv u]

/-- A unitary equivalence of Q-systems is a morphism of Q-systems. -/
instance isQSystemHom : IsQSystemHom u where
  whiskerLeft_comp_cap := by
    have hu := isUnitary u
    have hη : dagger η[Q] = dagger u ≫ dagger η[P] := by rw [← dagger_comp, IsMonHom.one_hom]
    rw [hη, IsMonHom.mul_hom_assoc (dagger u), tensorHom_def'_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hu.hom_dagger_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

include u in
/-- A monoid object unitarily equivalent to a Q-system is a Q-system. -/
theorem isQSystem [IsQSystem P] : IsQSystem Q := by
  have hu := isUnitary u
  have := hu.isIso
  have hΔ : u ≫ dagger μ[Q] = dagger μ[P] ≫ (u ⊗ₘ u) := by
    simpa only [dagger_comp, dagger_tensorHom, dagger_dagger] using
      congrArg dagger (IsMonHom.mul_hom (dagger u))
  refine { mul_comp_dagger_mul := ?_, dagger_mul_comp_mul := ?_ }
  · rw [← cancel_epi (u ⊗ₘ u)]
    calc
      _ = (μ[P] ≫ dagger μ[P]) ≫ (u ⊗ₘ u) := by
        rw [← IsMonHom.mul_hom_assoc, hΔ, Category.assoc]
      _ = P ◁ dagger μ[P] ≫ (u ⊗ₘ (u ⊗ₘ u)) ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q := by
        rw [DaggerFrobeniusObj.mul_comp_dagger_mul, associator_inv_naturality_assoc,
          Category.assoc, Category.assoc, tensorHom_comp_whiskerRight, ← IsMonHom.mul_hom,
          whiskerRight_comp_tensorHom]
      _ = _ := by
        rw [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, hΔ]
  · rw [← cancel_epi u, reassoc_of% hΔ, ← IsMonHom.mul_hom, IsQSystem.dagger_mul_comp_mul_assoc,
      Category.comp_id]

end IsQSystemEquiv

end TauCeti
