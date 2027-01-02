/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Maynard.Gram
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Computing the quadratic power-sum moments

Split a weak composition into two shorter tuples. The resulting convolution
allows the dimension to be doubled in one step, without ever enumerating
the weak compositions of 10 into 105 parts.
-/

public section

namespace TauCeti.SieveMaynard

open Finset Finset.Nat

/-- Coefficient of degree `n` in the `k`-th power of the series with
coefficients `(2r)! / r!`. This includes the empty product when `k = 0`. -/
@[expose] def quadraticMomentCoeff (k n : ℕ) : ℚ :=
  ∑ v ∈ antidiagonalTuple k n, ∏ i, ((2 * v i).factorial : ℚ) / (v i).factorial

/-- Separate the factorial factor from the composition sum. -/
theorem simplexMoment_two (k a b : ℕ) :
    simplexMoment k a 2 b =
      (a.factorial * b.factorial : ℚ) / (k + a + 2 * b).factorial * quadraticMomentCoeff k b :=
  rfl

/-- The one-dimensional coefficient is the weight itself. -/
@[simp] theorem quadraticMomentCoeff_one (n : ℕ) :
    quadraticMomentCoeff 1 n = ((2 * n).factorial : ℚ) / n.factorial := by
  simp [quadraticMomentCoeff]

/-- Convolution in the dimension parameter of the composition sum. -/
theorem quadraticMomentCoeff_add (k l n : ℕ) :
    quadraticMomentCoeff (k + l) n =
      ∑ i ∈ range (n + 1), quadraticMomentCoeff k i * quadraticMomentCoeff l (n - i) := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ quadraticMomentCoeff k i * quadraticMomentCoeff l j)]
  let t (p : ℕ × ℕ) := antidiagonalTuple k p.1 ×ˢ antidiagonalTuple l p.2
  let w {m : ℕ} (v : Fin m → ℕ) := ∏ i, ((2 * v i).factorial : ℚ) / (v i).factorial
  have he (p : ℕ × ℕ) : quadraticMomentCoeff k p.1 * quadraticMomentCoeff l p.2 =
      ∑ v ∈ t p, w v.1 * w v.2 := by
    rw [sum_product, quadraticMomentCoeff, quadraticMomentCoeff, sum_mul]
    simp only [mul_sum, w]
  simp_rw [he]
  rw [sum_sigma' _ t (fun _ v ↦ w v.1 * w v.2)]
  symm
  refine sum_bij (fun z _ ↦ Fin.append z.2.1 z.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, x, y⟩ hz
    simp only [mem_sigma, mem_antidiagonal, t, mem_product, mem_antidiagonalTuple] at hz
    simpa [mem_antidiagonalTuple, Fin.sum_univ_add, hz.2.1, hz.2.2] using hz.1
  · rintro ⟨⟨a, b⟩, x, y⟩ hz ⟨⟨c, d⟩, u, v⟩ hz' h
    have he : (x, y) = (u, v) := (Fin.appendEquiv k l).injective h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp only [mem_sigma, t, mem_product, mem_antidiagonalTuple] at hz hz'
    obtain ⟨rfl, rfl⟩ := hz.2
    obtain ⟨rfl, rfl⟩ := hz'.2
    rfl
  · intro z hz
    refine ⟨⟨(∑ i : Fin k, z (Fin.castAdd l i), ∑ i : Fin l, z (Fin.natAdd k i)),
      fun i ↦ z (Fin.castAdd l i), fun i ↦ z (Fin.natAdd k i)⟩, ?_, ?_⟩
    · simpa [mem_sigma, t, mem_antidiagonalTuple, Fin.sum_univ_add] using hz
    · exact Fin.append_castAdd_natAdd
  · rintro ⟨p, x, y⟩ _
    simp only [w, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

end TauCeti.SieveMaynard
