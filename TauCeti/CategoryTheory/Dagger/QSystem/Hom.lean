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
involutions. A Q-system has an involution on its elements `x : 𝟙_ C ⟶ P`, given by
`x* = (x† ⊗ 1) m†i` (`CategoryTheory.MonObj.starPoint`). Since `C` may have few morphisms out of
the unit, preservation of involutions is imposed as the equation
`i†m (f ⊗ 1) = i†m (1 ⊗ f†)` of morphisms `P ⊗ Q ⟶ 𝟙_ C`.

For Q-systems in Hilbert spaces the cap `i†m` is `(a, b) ↦ ⟪a*, b⟫`, so the condition reads
`⟪(f a)*, b⟫ = ⟪a*, f† b⟫ = ⟪f (a*), b⟫`, that is `(f a)* = f (a*)`. The mirrored equation
`i†m (1 ⊗ f) = i†m (f† ⊗ 1)` says instead that `f†` preserves the involutions; the two can differ
when the functional `i†` is not tracial.

A *unitary equivalence of Q-systems* is a unitary morphism of monoid objects. It is automatically
a morphism of Q-systems, and so is its inverse. Neither notion includes the bimodules between
Q-systems, nor arbitrary morphisms of the underlying objects.

## Main declarations

* `TauCeti.IsQSystemHom`, with identities and composites, and
  `TauCeti.IsQSystemHom.iff_leftMate_eq_dagger`: the condition on the involutions says that the
  left transpose of `f` is `f†`.
* `CategoryTheory.MonObj.starPoint`: the involution on elements, which is involutive
  (`TauCeti.DaggerFrobeniusObj.starPoint_starPoint`) and preserved by morphisms of Q-systems
  (`TauCeti.IsQSystemHom.starPoint_comp`).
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

/-! ### The involution on elements -/

namespace CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P : C} [MonObj P]

/-- The involution `x* = (x† ⊗ 1) m†i` on the elements `x : 𝟙_ C ⟶ P` of a monoid object of a
dagger monoidal category. -/
def starPoint (x : 𝟙_ C ⟶ P) : 𝟙_ C ⟶ P :=
  η[P] ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom

/-- Unfolding `CategoryTheory.MonObj.starPoint`. -/
theorem starPoint_def (x : 𝟙_ C ⟶ P) :
    starPoint x = η[P] ≫ dagger μ[P] ≫ dagger x ▷ P ≫ (λ_ P).hom := (rfl)

/-- The involution on elements preserves the unit. -/
@[simp]
theorem starPoint_one [DaggerMonoidalCategory C] : starPoint η[P] = η[P] := by
  simp [starPoint_def]

end CategoryTheory.MonObj

namespace TauCeti

namespace DaggerFrobeniusObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] {P : C} [MonObj P] [DaggerFrobeniusObj P]

/-- The cap `i†m` pairs `x*` with `y` to `x†y`; in Hilbert spaces, `i†m (x* ⊗ y) = ⟪x, y⟫`. -/
@[reassoc]
theorem starPoint_whiskerRight_comp_cap (x : 𝟙_ C ⟶ P) :
    MonObj.starPoint x ▷ P ≫ μ[P] ≫ dagger η[P] = (λ_ P).hom ≫ dagger x := by
  let := exactPairing P
  have h := ExactPairing.evaluation_coevaluation P P
  rw [exactPairing_coevaluation, exactPairing_evaluation] at h
  calc
    _ = ((η[P] ≫ dagger μ[P]) ▷ P ≫ (α_ P P P).hom ≫ P ◁ (μ[P] ≫ dagger η[P])) ≫
        dagger x ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
      simp only [Category.assoc]
      rw [whisker_exchange_assoc, leftUnitor_naturality]
      simp [MonObj.starPoint_def]
    _ = (λ_ P).hom ≫ dagger x := by
      rw [h, Category.assoc, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The involution on the elements of a dagger Frobenius object is involutive. -/
@[simp]
theorem starPoint_starPoint (x : 𝟙_ C ⟶ P) : MonObj.starPoint (MonObj.starPoint x) = x := by
  rw [← dagger_inj, MonObj.starPoint_def (MonObj.starPoint x)]
  simp only [dagger_comp, dagger_whiskerRight, dagger_dagger, dagger_leftUnitor_hom,
    Category.assoc]
  rw [starPoint_whiskerRight_comp_cap, Iso.inv_hom_id_assoc]

end DaggerFrobeniusObj

/-! ### Morphisms and equivalences -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R : C} [MonObj P] [MonObj Q] [MonObj R]

/-- A morphism of Q-systems is a morphism of monoid objects `f` which preserves the involutions:
`i†m (f ⊗ 1) = i†m (1 ⊗ f†)`, so that `f†` is the left transpose of `f` for the caps `i†m` of the
source and target. In Hilbert spaces this says that `(f a)* = f (a*)`. -/
class IsQSystemHom (f : P ⟶ Q) : Prop extends IsMonHom f where
  /-- Moving `f` from the first to the second argument of the caps `i†m` turns it into `f†`. -/
  whiskerRight_comp_cap (f) : f ▷ Q ≫ μ[Q] ≫ dagger η[Q] = P ◁ dagger f ≫ μ[P] ≫ dagger η[P]

attribute [reassoc] IsQSystemHom.whiskerRight_comp_cap

/-- A unitary equivalence of Q-systems is a morphism of monoid objects which is unitary. -/
class IsQSystemEquiv (u : P ⟶ Q) : Prop extends IsMonHom u where
  /-- The underlying morphism is unitary. -/
  isUnitary (u) : IsUnitary u

namespace IsQSystemHom

/-- Identities are morphisms of Q-systems. -/
instance : IsQSystemHom (𝟙 Q) where
  whiskerRight_comp_cap := by simp

/-- Composites of morphisms of Q-systems are morphisms of Q-systems. -/
instance (f : P ⟶ Q) (g : Q ⟶ R) [IsQSystemHom f] [IsQSystemHom g] : IsQSystemHom (f ≫ g) where
  whiskerRight_comp_cap := by
    rw [comp_whiskerRight, Category.assoc, whiskerRight_comp_cap g, ← whisker_exchange_assoc,
      whiskerRight_comp_cap f, dagger_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A morphism of monoid objects between dagger Frobenius objects is a morphism of Q-systems
exactly when its left transpose for the self-dualities is its dagger. -/
theorem iff_leftMate_eq_dagger [DaggerMonoidalCategory C] [DaggerFrobeniusObj P]
    [DaggerFrobeniusObj Q] (f : P ⟶ Q) [IsMonHom f] :
    IsQSystemHom f ↔ ExactPairing.leftMate (DaggerFrobeniusObj.exactPairing P)
      (DaggerFrobeniusObj.exactPairing Q) f = dagger f := by
  let := DaggerFrobeniusObj.exactPairing P
  have h := ExactPairing.leftMate_comp_evaluation (DaggerFrobeniusObj.exactPairing P)
    (DaggerFrobeniusObj.exactPairing Q) f
  rw [DaggerFrobeniusObj.exactPairing_evaluation, DaggerFrobeniusObj.exactPairing_evaluation] at h
  refine ⟨fun hf => ExactPairing.leftDualHom_ext (Y := P) ?_, fun hf => ⟨?_⟩⟩
  · rw [DaggerFrobeniusObj.exactPairing_evaluation, h, hf.whiskerRight_comp_cap]
  · rw [← hf, h]

/-- The dagger of the condition on the involutions: `(f† ⊗ 1) m†i = (1 ⊗ f) m†i`. -/
@[reassoc]
theorem cup_comp_dagger_whiskerRight [DaggerMonoidalCategory C] (f : P ⟶ Q) [IsQSystemHom f] :
    η[Q] ≫ dagger μ[Q] ≫ dagger f ▷ Q = η[P] ≫ dagger μ[P] ≫ P ◁ f := by
  simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_dagger,
    Category.assoc] using congrArg dagger (whiskerRight_comp_cap f)

/-- A morphism of Q-systems preserves the involution on elements: `f (x*) = (f x)*`. -/
@[reassoc]
theorem starPoint_comp [DaggerMonoidalCategory C] (f : P ⟶ Q) [IsQSystemHom f] (x : 𝟙_ C ⟶ P) :
    MonObj.starPoint x ≫ f = MonObj.starPoint (x ≫ f) := by
  simp only [MonObj.starPoint_def, dagger_comp, comp_whiskerRight, Category.assoc]
  rw [cup_comp_dagger_whiskerRight_assoc f, whisker_exchange_assoc, leftUnitor_naturality]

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
  whiskerRight_comp_cap := by
    have hu := isUnitary u
    have hη : dagger η[Q] = dagger u ≫ dagger η[P] := by rw [← dagger_comp, IsMonHom.one_hom]
    rw [hη, IsMonHom.mul_hom_assoc (dagger u), tensorHom_def_assoc, ← comp_whiskerRight_assoc,
      hu.hom_dagger_id, id_whiskerRight, Category.id_comp]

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
