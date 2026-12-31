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

For Q-systems in Hilbert spaces the pairing `i†m` is `(a, b) ↦ ⟪a*, b⟫`, so the condition reads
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
* `TauCeti.IsQSystemHom.starPoint_comp`: morphisms of Q-systems preserve the involution on elements.
* `TauCeti.IsQSystemEquiv`, with identities, composites and inverses, and
  `TauCeti.IsQSystemEquiv.isQSystemHom`.
* `TauCeti.IsQSystemEquiv.daggerFrobeniusObj`, `TauCeti.IsQSystemEquiv.isQSystem`: a monoid object
  unitarily equivalent to a dagger Frobenius object, respectively a Q-system, is one.

## References

* C. Jones and D. Penneys, *Q-systems and compact W*-algebra objects*, arXiv:1707.02155,
  Definition 2.14, for involutive algebra morphisms.
-/

public section

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P Q R : C} [MonObj P] [MonObj Q] [MonObj R]

/-- A morphism of Q-systems is a morphism of monoid objects `f` which preserves the involutions:
`i†m (f ⊗ 1) = i†m (1 ⊗ f†)`, so that `f†` is the left transpose of `f` for the pairings `i†m` of
the source and target. In Hilbert spaces this says that `(f a)* = f (a*)`.

The definition makes sense for all monoid objects; the maps `x ↦ x*` are known to be involutions for
dagger Frobenius objects. -/
class IsQSystemHom (f : P ⟶ Q) : Prop extends IsMonHom f where
  /-- Moving `f` from the first to the second argument of the pairings `i†m` turns it into `f†`. -/
  whiskerRight_comp_pairing (f) : f ▷ Q ≫ μ[Q] ≫ dagger η[Q] = P ◁ dagger f ≫ μ[P] ≫ dagger η[P]

attribute [reassoc] IsQSystemHom.whiskerRight_comp_pairing

/-- A unitary equivalence of Q-systems is a morphism of monoid objects which is unitary. -/
class IsQSystemEquiv (u : P ⟶ Q) : Prop extends IsMonHom u where
  /-- The underlying morphism is unitary. -/
  isUnitary (u) : IsUnitary u

namespace IsQSystemHom

/-- Identities are morphisms of Q-systems. -/
instance : IsQSystemHom (𝟙 Q) where
  whiskerRight_comp_pairing := by simp

/-- Composites of morphisms of Q-systems are morphisms of Q-systems. -/
instance (f : P ⟶ Q) (g : Q ⟶ R) [IsQSystemHom f] [IsQSystemHom g] : IsQSystemHom (f ≫ g) where
  whiskerRight_comp_pairing := by
    rw [comp_whiskerRight, Category.assoc, whiskerRight_comp_pairing g, ← whisker_exchange_assoc,
      whiskerRight_comp_pairing f, dagger_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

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
  · rw [DaggerFrobeniusObj.exactPairing_evaluation, h, hf.whiskerRight_comp_pairing]
  · rw [← hf, h]

/-- The dagger of the condition on the involutions: `(f† ⊗ 1) m†i = (1 ⊗ f) m†i`. -/
@[reassoc]
theorem copairing_comp_dagger_whiskerRight [DaggerMonoidalCategory C] (f : P ⟶ Q) [IsQSystemHom f] :
    η[Q] ≫ dagger μ[Q] ≫ dagger f ▷ Q = η[P] ≫ dagger μ[P] ≫ P ◁ f := by
  simpa only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_dagger,
    Category.assoc] using congrArg dagger (whiskerRight_comp_pairing f)

/-- A morphism of Q-systems commutes with `x ↦ x*` on elements: `f (x*) = (f x)*`. -/
@[reassoc]
theorem starPoint_comp [DaggerMonoidalCategory C] (f : P ⟶ Q) [IsQSystemHom f] (x : 𝟙_ C ⟶ P) :
    MonObj.starPoint x ≫ f = MonObj.starPoint (x ≫ f) := by
  simp only [MonObj.starPoint_def, dagger_comp, comp_whiskerRight, Category.assoc]
  rw [copairing_comp_dagger_whiskerRight_assoc f, whisker_exchange_assoc, leftUnitor_naturality]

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

/-- A unitary equivalence intertwines the daggers of the units. -/
@[reassoc]
theorem comp_dagger_one (u : P ⟶ Q) [IsQSystemEquiv u] : u ≫ dagger η[Q] = dagger η[P] := by
  simpa only [dagger_comp, dagger_dagger] using congrArg dagger (IsMonHom.one_hom (dagger u))

variable [DaggerMonoidalCategory C] (u : P ⟶ Q) [IsQSystemEquiv u]

/-- A unitary equivalence intertwines the daggers of the multiplications. -/
@[reassoc]
theorem comp_dagger_mul : u ≫ dagger μ[Q] = dagger μ[P] ≫ (u ⊗ₘ u) := by
  simpa only [dagger_comp, dagger_tensorHom, dagger_dagger] using
    congrArg dagger (IsMonHom.mul_hom (dagger u))

include u in
omit [DaggerMonoidalCategory C] in
/-- Unitarily equivalent monoid objects have the same scalar `i†i`. -/
theorem one_comp_dagger_one : η[Q] ≫ dagger η[Q] = η[P] ≫ dagger η[P] := by
  rw [← IsMonHom.one_hom u, dagger_comp, Category.assoc, (isUnitary u).hom_dagger_id_assoc]

/-- A unitary equivalence intertwines the endomorphisms `m m†`. -/
@[reassoc]
theorem comp_dagger_mul_comp_mul :
    u ≫ dagger μ[Q] ≫ μ[Q] = (dagger μ[P] ≫ μ[P]) ≫ u := by
  rw [comp_dagger_mul_assoc, ← IsMonHom.mul_hom, Category.assoc]

/-- A unitary equivalence of Q-systems is a morphism of Q-systems. -/
instance isQSystemHom : IsQSystemHom u where
  whiskerRight_comp_pairing := by
    have hu := isUnitary u
    rw [← comp_dagger_one (dagger u), IsMonHom.mul_hom_assoc (dagger u), tensorHom_def_assoc,
      ← comp_whiskerRight_assoc, hu.hom_dagger_id, id_whiskerRight, Category.id_comp]

include u in
/-- A monoid object unitarily equivalent to a dagger Frobenius object is a dagger Frobenius
object. -/
theorem daggerFrobeniusObj [DaggerFrobeniusObj P] : DaggerFrobeniusObj Q where
  frobenius_right := by
    have := (isUnitary u).isIso
    rw [← cancel_epi (u ⊗ₘ u)]
    calc
      _ = (μ[P] ≫ dagger μ[P]) ≫ (u ⊗ₘ u) := by
        rw [← IsMonHom.mul_hom_assoc, comp_dagger_mul, Category.assoc]
      _ = P ◁ dagger μ[P] ≫ (u ⊗ₘ (u ⊗ₘ u)) ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q := by
        rw [DaggerFrobeniusObj.frobenius_right, associator_inv_naturality_assoc,
          Category.assoc, Category.assoc, tensorHom_comp_whiskerRight, ← IsMonHom.mul_hom,
          whiskerRight_comp_tensorHom]
      _ = _ := by
        rw [whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, comp_dagger_mul]

include u in
/-- A monoid object unitarily equivalent to a Q-system is a Q-system. -/
theorem isQSystem [IsQSystem P] : IsQSystem Q where
  toDaggerFrobeniusObj := daggerFrobeniusObj u
  dagger_mul_comp_mul := by
    have := (isUnitary u).isIso
    rw [← cancel_epi u, comp_dagger_mul_comp_mul, IsQSystem.dagger_mul_comp_mul, Category.id_comp,
      Category.comp_id]

end IsQSystemEquiv

end TauCeti
