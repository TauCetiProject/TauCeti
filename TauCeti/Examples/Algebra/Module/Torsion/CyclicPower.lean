/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Module.Torsion.CyclicPower.AutCount
public import TauCeti.Algebra.Module.Torsion.CyclicPower.InjectionCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.Module.Torsion.CyclicPower.Card
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Examples: automorphisms and injective maps of finite sums of cyclic modules

Worked values of the counts of `TauCeti.Algebra.Module.Torsion.CyclicPower`.

* A cyclic module `R ⧸ (f ^ (k + 1))` has `Q ^ (k + 1) - Q ^ k` automorphisms.
* The sum of `m` copies of the field `R ⧸ (f)` has as many automorphisms as there are invertible
  `m × m` matrices over that field.
* `ℤ ⧸ 4 × ℤ ⧸ 2` has `8` automorphisms.
* `ℤ ⧸ 2 × ℤ ⧸ 4` has `8` injective maps to itself and `24` to `ℤ ⧸ 4 × ℤ ⧸ 4`.
-/

public section

open Function

namespace TauCeti.Examples.CyclicPower

section General

variable {R : Type*} [CommRing R] {f : R}

/-- `|Aut (R ⧸ (f ^ (k + 1)))| = Q ^ (k + 1) - Q ^ k`. -/
theorem natCard_linearEquiv_cyclic (hf : f ∈ nonZeroDivisors R) [(Ideal.span {f}).IsMaximal]
    [Finite (R ⧸ Ideal.span {f})] (k : ℕ) :
    Nat.card ((Fin 1 → R ⧸ Ideal.span {f ^ (k + 1)}) ≃ₗ[R] (Fin 1 → R ⧸ Ideal.span {f ^ (k + 1)})) =
      Nat.card (R ⧸ Ideal.span {f}) ^ (k + 1) - Nat.card (R ⧸ Ideal.span {f}) ^ k := by
  rw [natCard_linearEquiv_pi_quotient_span_singleton_pow hf (fun _ : Fin 1 ↦ k + 1) fun _ ↦ le_rfl,
    Finset.prod_range_succ, Finset.prod_eq_one]
  · simp
  · intro i hi
    have : k ≠ i := (Finset.mem_range.1 hi).ne'
    simp [this]

/-- `|Aut ((R ⧸ (f)) ^ m)| = |GL_m (R ⧸ (f))|`. -/
theorem natCard_linearEquiv_elementary (hf : f ∈ nonZeroDivisors R)
    [(Ideal.span {f}).IsMaximal] [Finite (R ⧸ Ideal.span {f})] (m : ℕ) :
    Nat.card ((Fin m → R ⧸ Ideal.span {f ^ 1}) ≃ₗ[R] (Fin m → R ⧸ Ideal.span {f ^ 1})) =
      Nat.card (Matrix.GeneralLinearGroup (Fin m) (R ⧸ Ideal.span {f})) := by
  let _ := Ideal.Quotient.field (Ideal.span {f})
  have := Fintype.ofFinite (R ⧸ Ideal.span {f})
  rw [natCard_linearEquiv_pi_quotient_span_singleton_pow hf (fun _ : Fin m ↦ 1) fun _ ↦ le_rfl,
    Matrix.card_GL_field, Fin.prod_univ_eq_prod_range fun i ↦
      Fintype.card (R ⧸ Ideal.span {f}) ^ m - Fintype.card (R ⧸ Ideal.span {f}) ^ i]
  refine Eq.trans ?_ (Finset.prod_range_reflect _ m)
  simp [Nat.sub_sub, add_comm 1]

end General

section Integers

private theorem two_mem : (2 : ℤ) ∈ nonZeroDivisors ℤ := by simp

private instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 2

private theorem natCard_quotient_two : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 :=
  Int.card_ideal_quot 2

private instance : Finite (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
  Nat.finite_of_card_ne_zero (by simp [natCard_quotient_two])

private theorem finite_pi (e : Fin 2 → ℕ) : Finite (∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ e i}) := by
  have (i : Fin 2) : Finite (ℤ ⧸ Ideal.span {(2 : ℤ) ^ e i}) :=
    Nat.finite_of_card_ne_zero <| by
      rw [Ideal.natCard_quotient_span_singleton_pow two_mem, natCard_quotient_two]
      positivity
  infer_instance

/-- `|Aut (ℤ ⧸ 4 × ℤ ⧸ 2)| = (2 ^ 2 - 2) (2 ^ 3 - 2 ^ 2) = 8`. -/
example : Nat.card ((∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ ![2, 1] i}) ≃ₗ[ℤ]
    ∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ ![2, 1] i}) = 8 := by
  rw [natCard_linearEquiv_pi_quotient_span_singleton_pow two_mem ![2, 1] (N := 2) (by decide),
    natCard_quotient_two]
  decide

/-- There are `(4 - 2 * 1) (8 - 1 * 4) = 8` injective maps from `ℤ ⧸ 2 × ℤ ⧸ 4` to itself. -/
example : Nat.card {φ : (∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ ![1, 2] i}) →ₗ[ℤ]
    ∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ ![1, 2] i} // Injective φ} = 8 := by
  have := finite_pi ![1, 2]
  rw [natCard_injective_pi_quotient_span_singleton_pow two_mem ![1, 2] (N := 2) (by decide)]
  simp only [Submodule.natCard_torsionBy_pi_quotient_span_singleton_pow two_mem,
    natCard_quotient_two]
  decide

/-- There are `(4 - 2 * 1) (16 - 1 * 4) = 24` injective maps from `ℤ ⧸ 2 × ℤ ⧸ 4` to
`ℤ ⧸ 4 × ℤ ⧸ 4`. -/
example : Nat.card {φ : (∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ ![1, 2] i}) →ₗ[ℤ]
    ∀ i, ℤ ⧸ Ideal.span {(2 : ℤ) ^ ![2, 2] i} // Injective φ} = 24 := by
  have := finite_pi ![2, 2]
  rw [natCard_injective_pi_quotient_span_singleton_pow two_mem ![1, 2] (N := 2) (by decide)]
  simp only [Submodule.natCard_torsionBy_pi_quotient_span_singleton_pow two_mem,
    natCard_quotient_two]
  decide

end Integers

end TauCeti.Examples.CyclicPower
