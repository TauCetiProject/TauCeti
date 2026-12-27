/-
Copyright (c) 2026 The Tau Ceti contributors, Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Xavier Roblot
-/
module

public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.IsGaloisGroup.FractionRing

/-!
# Hilbert theory over arbitrary residue fields

Let the automorphism group of a field extension `L/K` act on a ring extension `B/A` with
invariant ring `A`. Write `D` and `E` for the fixed fields of the decomposition and inertia
groups of a prime `P` of `B`.

* For finite Galois `L/K`, the degree `[D : K]` counts the primes over `P.under A`.
* For maximal `P` and a finite automorphism group, `[E : D]` is the separable residue degree.
* For a finite flat extension of domains `B/A` with faithful action, `[L : D] = e * f`.
  For maximal `P`, `[L : E] = e * fᵢ`, where `fᵢ` is the inseparable residue degree.
  When the residue extension is separable, `[L : E] = e`.

Now let `K`, `D` and `L` be the fraction fields of `A`, `𝓞D` and `B` respectively, with `L/K`
Galois and compatible actions on `B` and `L`. Suppose `B` is finite over `A` and flat over both
`A` and `𝓞D`. The contraction of `P` to `𝓞D` has ramification index and residue degree one over
`A`, even when these rings are not integrally closed. Thus all the ramification and residue
degree at `P` remain above `𝓞D`, including the inseparable part.

## References

* J. Neukirch, *Algebraic Number Theory*, Ch. I (9.3) and (9.6).
* Xavier Roblot's decomposition-ring results in
  `Mathlib/NumberTheory/RamificationInertia/HilbertTheory.lean`.
-/

public section

open Ideal MulAction
open scoped Pointwise

namespace TauCeti

attribute [local instance] Ideal.Quotient.field

section Degrees

variable (A K L : Type*) {B : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra K L] [MulSemiringAction Gal(L/K) B] (P : Ideal B)
  (D : Type*) [Field D] [Algebra D L] [IsGaloisGroup (stabilizer Gal(L/K) P) D L]
  (E : Type*) [Field E] [Algebra E L] [IsGaloisGroup (inertia Gal(L/K) P) E L]

section FiniteAction

variable [Finite Gal(L/K)]

/-- The degree of the decomposition field is the number of primes above the contracted prime. -/
theorem IsDecompositionField.finrank_eq_ncard_primesOver [Algebra.IsInvariant A B Gal(L/K)]
    [SMulCommClass Gal(L/K) A B] [IsGalois K L] [P.IsPrime] [Algebra K D] [IsScalarTower K D L] :
    Module.finrank K D = ((P.under A).primesOver B).ncard := by
  have := IsGaloisGroup.finiteDimensional (stabilizer Gal(L/K) P) D L
  rw [← IsGaloisGroup.index_eq_finrank (stabilizer Gal(L/K) P) K D L,
    ← P.card_primesOver_eq_index_stabilizer (P.under A), Nat.card_coe_set_eq]

/-- The degree of the inertia field over the decomposition field is the separable residue
degree. -/
theorem IsInertiaField.finrank_eq_finSepDegree [IsGaloisGroup Gal(L/K) A B] [P.IsMaximal]
    [Algebra D E] [IsScalarTower D E L] :
    letI := Algebra.IsInvariant.isIntegral A B Gal(L/K)
    Module.finrank D E = Field.finSepDegree (A ⧸ P.under A) (B ⧸ P) := by
  have := Algebra.IsInvariant.isIntegral A B Gal(L/K)
  have h := Module.finrank_mul_finrank D E L
  rw [← IsGaloisGroup.card_eq_finrank (stabilizer Gal(L/K) P) D L,
    ← IsGaloisGroup.card_eq_finrank (inertia Gal(L/K) P) E L,
    card_stabilizer_eq_card_inertia_mul_finSepDegree (G := Gal(L/K)) (P.under A) P,
    mul_comm (Nat.card _)] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

end FiniteAction

section FiniteFlat

variable [IsGaloisGroup Gal(L/K) A B] [IsDomain A] [IsDomain B] [Module.Finite A B]
  [Module.Flat A B]

include K

/-- The degree above the decomposition field is `e * f` at every prime. -/
theorem IsDecompositionField.finrank_eq_ramificationIdx_mul_inertiaDeg [P.IsPrime] :
    Module.finrank D L = P.ramificationIdx A * P.inertiaDeg A := by
  rw [← IsGaloisGroup.card_eq_finrank (stabilizer Gal(L/K) P) D L]
  exact P.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := A) (G := Gal(L/K))

variable [P.IsMaximal]

/-- The degree above the inertia field is the ramification index times the inseparable
residue degree. -/
theorem IsInertiaField.finrank_eq_ramificationIdx_mul_finInsepDegree :
    Module.finrank E L =
      P.ramificationIdx A * Field.finInsepDegree (A ⧸ P.under A) (B ⧸ P) := by
  rw [← IsGaloisGroup.card_eq_finrank (inertia Gal(L/K) P) E L]
  exact P.card_inertia_eq_ramificationIdx_mul_finInsepDegree (R := A) (G := Gal(L/K))

/-- If the residue extension at `P` is separable, the degree above the inertia field equals
the ramification index. -/
theorem IsInertiaField.finrank_eq_ramificationIdx [Algebra.IsSeparable (A ⧸ P.under A) (B ⧸ P)] :
    Module.finrank E L = P.ramificationIdx A := by
  rw [← IsGaloisGroup.card_eq_finrank (inertia Gal(L/K) P) E L]
  exact P.card_inertia_eq_ramificationIdx_of_isSeparable (R := A) (G := Gal(L/K))

end FiniteFlat

end Degrees

namespace IsDecompositionField

variable (A K L : Type*) {B : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [CommRing A] [CommRing B] [Algebra A B] (P : Ideal B)
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsScalarTower A B L] [IsFractionRing B L] [MulSemiringAction Gal(L/K) B]
  [SMulDistribClass Gal(L/K) B L]
  (D 𝓞D : Type*) [Field D] [Algebra D L] [IsGaloisGroup (stabilizer Gal(L/K) P) D L]
  [CommRing 𝓞D] [Algebra 𝓞D D] [IsFractionRing 𝓞D D] [Algebra 𝓞D B] [Algebra 𝓞D L]
  [IsScalarTower 𝓞D D L] [IsScalarTower 𝓞D B L] [Algebra A 𝓞D] [IsScalarTower A 𝓞D B]
  [Module.Finite A B] [Module.Flat A B] [Module.Flat 𝓞D B]

include K L D

section Contraction

variable [P.IsPrime]

private theorem ramificationIdx_and_inertiaDeg_under_eq_one :
    (P.under 𝓞D).ramificationIdx A = 1 ∧ (P.under 𝓞D).inertiaDeg A = 1 := by
  have : IsDomain A := .of_faithfulSMul A K
  have : IsDomain 𝓞D := .of_faithfulSMul 𝓞D D
  have : IsDomain B := .of_faithfulSMul B L
  have : Module.Finite 𝓞D B := Module.Finite.right A 𝓞D B
  have := isGaloisGroup_of_isFractionRing_of_faithfullyFlat Gal(L/K) A B K L
  have := isGaloisGroup_of_isFractionRing_of_faithfullyFlat (stabilizer Gal(L/K) P) 𝓞D B D L
  exact ⟨P.ramificationIdx_under_eq_one_of_stabilizer_le (H := stabilizer Gal(L/K) P) 𝓞D le_rfl,
    P.inertiaDeg_under_eq_one_of_stabilizer_le (H := stabilizer Gal(L/K) P) 𝓞D le_rfl⟩

/-- The prime contracted to the decomposition ring has ramification index one over the base. -/
theorem ramificationIdx_under_eq_one : (P.under 𝓞D).ramificationIdx A = 1 :=
  (ramificationIdx_and_inertiaDeg_under_eq_one A K L P D 𝓞D).1

/-- The prime contracted to the decomposition ring has residue degree one over the base,
even when the residue extension at `P` is inseparable. -/
theorem inertiaDeg_under_eq_one : (P.under 𝓞D).inertiaDeg A = 1 :=
  (ramificationIdx_and_inertiaDeg_under_eq_one A K L P D 𝓞D).2

end Contraction

/-- Passing to the decomposition ring preserves the ramification index at `P`. -/
theorem ramificationIdx_eq : P.ramificationIdx 𝓞D = P.ramificationIdx A := by
  by_cases hP : P.IsPrime
  · rw [ramificationIdx_tower (R := A) (P.under 𝓞D) P,
      ramificationIdx_under_eq_one A K L P D 𝓞D, one_mul]
  · rw [ramificationIdx_of_not_isPrime P 𝓞D hP, ramificationIdx_of_not_isPrime P A hP]

/-- Passing to the decomposition ring preserves the full residue degree at `P`, including its
inseparable part. -/
theorem inertiaDeg_eq : P.inertiaDeg 𝓞D = P.inertiaDeg A := by
  by_cases hP : P.IsPrime
  · rw [inertiaDeg_tower (R := A) (P.under 𝓞D) P,
      inertiaDeg_under_eq_one A K L P D 𝓞D, one_mul]
  · rw [inertiaDeg_of_not_isPrime P 𝓞D hP, inertiaDeg_of_not_isPrime P A hP]

end IsDecompositionField

end TauCeti
