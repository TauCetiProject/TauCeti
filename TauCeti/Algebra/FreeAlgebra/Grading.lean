/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.RingTheory.GradedAlgebra.Generators

import TauCeti.Algebra.FreeAlgebra.Rescale
import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Basic

/-!
# Gradings of free algebras by generator degrees

An assignment of degrees to the generators of a free algebra gives a grading whose pieces are
the spans of words of the corresponding total degree. When the degrees count occurrences of
each generator, every piece is a finite module.
-/

public section

open scoped DirectSum

namespace FreeAlgebra

open TauCeti.GradedAlgebra (finite_wordSpan_single isInternal_wordSpan_of_algHom
  mem_wordSpan_self wordSpan)

variable {R I Γ : Type*} [CommSemiring R] [AddMonoid Γ] [DecidableEq Γ]

/-- Word spans for any assignment of degrees to free generators form an internal direct sum. -/
theorem isInternal_wordSpan_ι (deg : I → Γ) :
    DirectSum.IsInternal (wordSpan R (ι R) deg) := by
  let G := fun n => ↥(wordSpan R (ι R) deg n)
  let e (i : I) := DirectSum.of G (deg i) ⟨ι R i, mem_wordSpan_self (ι R) deg i⟩
  apply isInternal_wordSpan_of_algHom (ι R) deg (lift R e)
  · ext i
    simp only [Function.comp_apply, AlgHom.comp_apply, lift_ι_apply, AlgHom.id_apply]
    exact DirectSum.coeAlgHom_of (wordSpan R (ι R) deg) (deg i) _
  · intro i
    rw [lift_ι_apply]
    exact DirectSum.of_mem_summand _ _

/-- The grading of the free algebra induced by an assignment of generator degrees. -/
noncomputable instance instGradedAlgebraWordSpan (deg : I → Γ) :
    GradedAlgebra (wordSpan R (ι R) deg) :=
  (isInternal_wordSpan_ι deg).gradedAlgebra

/-- At each multidegree, the finitely many words span a finite module. -/
instance instFiniteWordSpanSingle (ν : I →₀ ℕ) :
    Module.Finite R (wordSpan R (ι R) (fun i : I => Finsupp.single i 1) ν) :=
  finite_wordSpan_single R (ι R) ν

section BraidedCommutation

open TauCeti.BraidedTensorProduct (rightRescaleChar rightRescaleChar_apply)
open TauCeti.GradedAlgebra

variable {S J A G : Type*} [CommSemiring S] [Semiring A] [Algebra S A] [AddCommMonoid G]
  [DecidableEq G] (𝒯 : G → Submodule S (FreeAlgebra S J)) [GradedAlgebra 𝒯] {deg : J → G}
  (hι : ∀ i, ι S i ∈ 𝒯 (deg i)) (χ : AddChar G (AddChar G S))

include hι in
/-- Families satisfying a braided commutation relation satisfy it on homogeneous elements of the
free algebra. -/
theorem lift_mul_lift_of_mem_grade {a b : J → A}
    (hab : ∀ i j, b j * a i = χ (deg j) (deg i) • (a i * b j)) {m n : G} {x y : FreeAlgebra S J}
    (hx : x ∈ 𝒯 m) (hy : y ∈ 𝒯 n) :
    lift S b y * lift S a x = χ n m • (lift S a x * lift S b y) := by
  rw [grade_eq_wordSpan 𝒯 (ι S) deg (adjoin_range_ι S J) hι] at hx hy
  have h₁ (j : J) : b j * lift S a x = χ (deg j) m • (lift S a x * b j) := by
    rw [TauCeti.mul_lift_eq_lift_diagScale_mul (fun i => χ (deg j) (deg i)) (fun i => hab i j) x,
      AlgHom.apply_eq_smul_of_mem_wordSpan _ (χ (deg j)) (fun i => diagScale_ι _ i) hx, map_smul,
      smul_mul_assoc]
  have h₂ := AlgHom.apply_eq_smul_of_mem_wordSpan (diagScale (fun j => χ (deg j) m))
    (rightRescaleChar χ m) (fun j => by rw [rightRescaleChar_apply, diagScale_ι]) hy
  rw [TauCeti.lift_mul_eq_mul_lift_diagScale (fun j => χ (deg j) m) h₁ y, h₂,
    rightRescaleChar_apply, map_smul, mul_smul_comm]

end BraidedCommutation

end FreeAlgebra
