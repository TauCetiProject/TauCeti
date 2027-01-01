/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Frobenius.Connected
public import TauCeti.CategoryTheory.Dagger.QSystem.Pairing

/-!
# Standardness of the self-duality of a dagger Frobenius object

A dagger Frobenius object `Q` is its own dual, with copairing `m†i`. For the monoid object `X ⊗ Y`
of an exact pairing of `X` with `Y`, this self-duality is the tensor product of the pairing and its
dagger. It is therefore standard when the pairing is standard. Standardness of the self-duality is
also invariant under unitary equivalence.

## Main declarations

* `CategoryTheory.ExactPairing.exactPairing_monObj`: the self-duality of `X ⊗ Y`.
* `CategoryTheory.ExactPairing.IsStandard.isStandard_exactPairing_monObj`: it is standard when the
  pairing of `X` with `Y` is.
* `TauCeti.IsQSystemEquiv.isStandard_exactPairing_iff`: invariance under unitary equivalence.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, §3.1, the example after Definition 3.2, for the dagger
  Frobenius object of a standard pairing, and Corollary 3.9, for the self-duality.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C]

namespace CategoryTheory.ExactPairing

variable {X Y : C}

/-- The self-duality of the dagger Frobenius object `X ⊗ Y` of an exact pairing is the tensor
product of the pairing and its dagger. -/
theorem exactPairing_monObj (P : ExactPairing X Y) :
    @DaggerFrobeniusObj.exactPairing _ _ _ _ (X ⊗ Y) P.monObj _ P.daggerFrobeniusObj_monObj =
      @ExactPairing.tensor _ _ _ X Y Y X P P.dagger := by
  let := P.monObj
  have := P.daggerFrobeniusObj_monObj
  let := P.dagger
  refine ext_of_evaluation_eq _ _ ?_
  rw [DaggerFrobeniusObj.exactPairing_evaluation, tensor_evaluation_eq_comp, dagger_evaluation,
    P.monObj_mul, P.monObj_one]
  simp

/-- The self-duality of the dagger Frobenius object `X ⊗ Y` of a standard pairing is standard. -/
theorem IsStandard.isStandard_exactPairing_monObj {P : ExactPairing X Y} (hP : P.IsStandard) :
    (@DaggerFrobeniusObj.exactPairing _ _ _ _ (X ⊗ Y) P.monObj _
      P.daggerFrobeniusObj_monObj).IsStandard := by
  rw [exactPairing_monObj]
  exact hP.tensor hP.dagger

end CategoryTheory.ExactPairing

namespace TauCeti.IsQSystemEquiv

variable {P Q : C} [MonObj P] [MonObj Q] [DaggerFrobeniusObj P] [DaggerFrobeniusObj Q]

/-- If the self-duality of a dagger Frobenius object is standard, then so is that of any unitarily
equivalent one. -/
theorem isStandard_exactPairing (u : P ⟶ Q) [IsQSystemEquiv u]
    (h : (DaggerFrobeniusObj.exactPairing P).IsStandard) :
    (DaggerFrobeniusObj.exactPairing Q).IsStandard := by
  rw [DaggerFrobeniusObj.isStandard_exactPairing_iff] at h ⊢
  intro f
  have hu := (isUnitary u).hom_dagger_id
  -- Conjugating by `u` turns the closures of `f` into those of `u ≫ f ≫ dagger u`.
  have key (g : Q ⊗ Q ⟶ Q ⊗ Q) : η[Q] ≫ (dagger μ[Q] ≫ g ≫ μ[Q]) ≫ dagger η[Q] =
      η[P] ≫ (dagger μ[P] ≫ ((u ⊗ₘ u) ≫ g ≫ (dagger u ⊗ₘ dagger u)) ≫ μ[P]) ≫ dagger η[P] := by
    rw [← comp_dagger_one (dagger u), ← IsMonHom.one_hom u]
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom_assoc (dagger u), comp_dagger_mul_assoc]
  have h₁ : (u ⊗ₘ u) ≫ f ▷ Q ≫ (dagger u ⊗ₘ dagger u) = (u ≫ f ≫ dagger u) ▷ P := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, hu]
  have h₂ : (u ⊗ₘ u) ≫ Q ◁ f ≫ (dagger u ⊗ₘ dagger u) = P ◁ (u ≫ f ≫ dagger u) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, hu]
  rw [key, key, h₁, h₂]
  exact h _

/-- Standardness of the self-duality is invariant under unitary equivalence. -/
theorem isStandard_exactPairing_iff (u : P ⟶ Q) [IsQSystemEquiv u] :
    (DaggerFrobeniusObj.exactPairing P).IsStandard ↔
      (DaggerFrobeniusObj.exactPairing Q).IsStandard :=
  ⟨isStandard_exactPairing u, isStandard_exactPairing (dagger u)⟩

end TauCeti.IsQSystemEquiv
