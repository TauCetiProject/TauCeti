/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# Quantum integers at a loop parameter

For an element `δ` of a commutative ring, the quantum integers `[n]` at `δ` are defined by
`[0] = 0`, `[1] = 1` and `[n + 2] = δ [n + 1] - [n]`. When `δ = q + q⁻¹` for a unit `q` they are
the symmetric quantum integers `[n] = q^(n-1) + q^(n-3) + ⋯ + q^(1-n)`, but no `q` is needed to
define them: `[n]` is the value at `δ` of the rescaled Chebyshev polynomial of the second kind
`S_(n-1)`, Mathlib's `Polynomial.Chebyshev.S` at the integer index `n - 1`. This is the form in
which they enter diagrammatic algebra, where `δ` is the value of a closed loop: the Jones–Wenzl
recursions, the trace of the Jones–Wenzl projections and the Gram determinants of Temperley–Lieb
cell modules are all expressed through `[n]` at the loop value `δ`.

This file defines `TauCeti.qInt R δ n` as that Chebyshev evaluation, absorbing the shift of the
index by one, and transfers the polynomial identities of
`TauCeti/RingTheory/Polynomial/Chebyshev/Divisibility.lean` to it. Note that `[0] = 0` for every
`δ`, so nonvanishing hypotheses on quantum integers concern the indices `n ≥ 1` only.

Since Mathlib's polynomials are noncomputable, so is `qInt`; the evaluator `TauCeti.qIntAux`
computes the same values from the three-term recurrence.

## Main definitions

* `TauCeti.qInt R δ n`: the quantum integer `[n]` at the loop parameter `δ`.
* `TauCeti.qIntAux δ n`: a computable evaluator, equal to `qInt R δ n` by `qIntAux_eq_qInt`.

## Main results

* `TauCeti.qInt_add_two`: the recurrence `[n + 2] = δ [n + 1] - [n]`.
* `TauCeti.qInt_add_two_mul_inverse`: the recurrence divided by a unit `[n + 1]`, the scalar
  identity behind the Jones–Wenzl recursion.
* `TauCeti.qInt_add_add_one`: `[m + n + 1] = [m + 1] [n + 1] - [m] [n]`.
* `TauCeti.qInt_mul`: `[mn]` at `δ` is `[m]` at `δ` times `[n]` at `Cₘ(δ)`, where `Cₘ` is the
  rescaled Chebyshev polynomial of the first kind, so that `Cₘ(q + q⁻¹) = qᵐ + q⁻ᵐ`.
* `TauCeti.qInt_dvd_qInt`: `[m] ∣ [n]` whenever `m ∣ n`.
* `TauCeti.qInt_neg`: negating the loop parameter multiplies `[n]` by `(-1) ^ (n + 1)`.
* `TauCeti.qInt_two_left`, `TauCeti.qInt_neg_two_left`: at `δ = 2` and `δ = -2`, `[n]` is `n` and
  `(-1)^(n+1) n`; in characteristic zero these never vanish for `n ≥ 1`, while in characteristic
  `p` they vanish at `n = p`.
* `TauCeti.isUnit_qInt_one_left`: at `δ = 1`, `[1]` and `[2]` are units.
* `TauCeti.qInt_five_of_sq_eq_add_one`: if `δ ^ 2 = δ + 1`, as at the golden ratio, then `[5] = 0`.
* `TauCeti.qInt_six_of_mul_self_eq_three`: if `δ * δ = 3`, as at `δ = √3`, then `[6] = 0`; the
  lemmas `qInt_three_of_mul_self_eq_three` to `qInt_five_of_mul_self_eq_three` give
  `[3], [4], [5] = 2, δ, 1`.
* `RingHom.map_qInt`: quantum integers commute with ring homomorphisms.
* `IsSelfAdjoint.qInt`: the quantum integers at a self-adjoint loop parameter are self-adjoint.

## References

* L. H. Kauffman and S. L. Lins, *Temperley–Lieb Recoupling Theory and Invariants of
  3-Manifolds*, Annals of Mathematics Studies 134, Princeton University Press, 1994, for the
  quantum integers as functions of the loop value.
-/

public section

open Polynomial Polynomial.Chebyshev

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The **quantum integer** `[n]` at the loop parameter `δ`: the value at `δ` of the rescaled
Chebyshev polynomial of the second kind `S_(n-1)`, with the index taken in `ℤ` so that
`[0] = S_(-1)(δ) = 0`. It satisfies `[1] = 1`, `[2] = δ` and `[n + 2] = δ [n + 1] - [n]`
(`TauCeti.qInt_add_two`), and for a unit `q` with `δ = q + q⁻¹` it is
`q^(n-1) + q^(n-3) + ⋯ + q^(1-n)`. -/
noncomputable def qInt (δ : R) (n : ℕ) : R :=
  (S R ((n : ℤ) - 1)).eval δ

variable {R}

/-- Unfolding `TauCeti.qInt` as the value at `δ` of the Chebyshev polynomial `S_(n-1)`. -/
theorem qInt_def (δ : R) (n : ℕ) : qInt R δ n = (S R ((n : ℤ) - 1)).eval δ := (rfl)

/-- `[0] = 0` at every loop parameter. -/
@[simp]
theorem qInt_zero (δ : R) : qInt R δ 0 = 0 := by
  simp [qInt_def]

/-- `[1] = 1` at every loop parameter. -/
@[simp]
theorem qInt_one (δ : R) : qInt R δ 1 = 1 := by
  simp [qInt_def]

/-- `[2] = δ`. -/
@[simp]
theorem qInt_two (δ : R) : qInt R δ 2 = δ := by
  simp [qInt_def]

/-- The defining recurrence of the quantum integers: `[n + 2] = δ [n + 1] - [n]`. -/
theorem qInt_add_two (δ : R) (n : ℕ) :
    qInt R δ (n + 2) = δ * qInt R δ (n + 1) - qInt R δ n := by
  have h : ((n + 2 : ℕ) : ℤ) - 1 = n + 1 := by push_cast; ring
  rw [qInt_def, h, S_add_one]
  simp [qInt_def]

/-- The recurrence divided by `[n + 1]`: `[n + 2] / [n + 1] = δ - [n] / [n + 1]` when `[n + 1]` is
a unit, with division `Ring.inverse`. -/
theorem qInt_add_two_mul_inverse (δ : R) (n : ℕ) (h : IsUnit (qInt R δ (n + 1))) :
    qInt R δ (n + 2) * Ring.inverse (qInt R δ (n + 1)) =
      δ - qInt R δ n * Ring.inverse (qInt R δ (n + 1)) := by
  rw [qInt_add_two, sub_mul, mul_assoc, Ring.mul_inverse_cancel _ h, mul_one]

/-- If `[1], …, [b]` are units and `a ≤ b`, then `[1], …, [a]` are units. -/
theorem isUnit_qInt_of_le {δ : R} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k ∈ Finset.Icc 1 b, IsUnit (qInt R δ k)) :
    ∀ k ∈ Finset.Icc 1 a, IsUnit (qInt R δ k) :=
  fun k hk ↦ h k (Finset.Icc_subset_Icc le_rfl hab hk)

/-- The **addition formula** for quantum integers: `[m + n + 1] = [m + 1] [n + 1] - [m] [n]`. -/
theorem qInt_add_add_one (δ : R) (m n : ℕ) :
    qInt R δ (m + n + 1) = qInt R δ (m + 1) * qInt R δ (n + 1) - qInt R δ m * qInt R δ n := by
  have h := congrArg (eval δ) (S_add R m n)
  simp only [eval_sub, eval_mul] at h
  simpa [qInt_def] using h

/-- The **multiplication formula** for quantum integers: `[mn]` at `δ` is `[m]` at `δ` times `[n]`
at `Cₘ(δ)`, where `Cₘ` is the rescaled Chebyshev polynomial of the first kind. For a unit `q` with
`δ = q + q⁻¹` this is `[mn]_q = [m]_q [n]_{qᵐ}`, since `Cₘ(q + q⁻¹) = qᵐ + q⁻ᵐ`. -/
theorem qInt_mul (δ : R) (m n : ℕ) :
    qInt R δ (m * n) = qInt R δ m * qInt R ((C R m).eval δ) n := by
  have h := congrArg (eval δ) (S_mul_sub_one R m n)
  simpa [qInt_def, eval_comp] using h

/-- **Divisibility** of quantum integers: `[m] ∣ [n]` whenever `m ∣ n`. -/
theorem qInt_dvd_qInt (δ : R) {m n : ℕ} (h : m ∣ n) : qInt R δ m ∣ qInt R δ n := by
  obtain ⟨k, rfl⟩ := h
  exact Dvd.intro _ (qInt_mul δ m k).symm

/-- Negating the loop parameter multiplies the quantum integer `[n]` by `(-1) ^ (n + 1)`. -/
theorem qInt_neg (δ : R) (n : ℕ) : qInt R (-δ) n = (-1) ^ (n + 1) * qInt R δ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [qInt_add_two, qInt_add_two, ih1, ih2]
    simp only [pow_succ]
    ring

/-- Vanishing of a quantum integer is invariant under negating the loop parameter. -/
@[simp]
theorem qInt_neg_eq_zero_iff {δ : R} {n : ℕ} : qInt R (-δ) n = 0 ↔ qInt R δ n = 0 := by
  rw [qInt_neg, (isUnit_one.neg.pow (n + 1)).mul_right_eq_zero]

/-- Invertibility of a quantum integer is invariant under negating the loop parameter. -/
@[simp]
theorem isUnit_qInt_neg_iff {δ : R} {n : ℕ} : IsUnit (qInt R (-δ) n) ↔ IsUnit (qInt R δ n) := by
  rw [qInt_neg, IsUnit.mul_iff, and_iff_right (isUnit_one.neg.pow (n + 1))]

/-- At the loop parameter `δ = 2` the quantum integer `[n]` is the integer `n`. -/
@[simp]
theorem qInt_two_left (n : ℕ) : qInt R 2 n = n := by
  simp [qInt_def]

/-- At the loop parameter `δ = -2` the quantum integer `[n]` is `(-1)^(n+1) n`. -/
@[simp]
theorem qInt_neg_two_left (n : ℕ) : qInt R (-2) n = (-1) ^ (n + 1) * n := by
  rcases n with _ | n
  · simp
  · simp [qInt_def, pow_succ]

/-- At the loop parameter `δ = 1` the quantum integers `[1]` and `[2]` are units. -/
theorem isUnit_qInt_one_left : ∀ k ∈ Finset.Icc 1 2, IsUnit (qInt R 1 k) := by
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  obtain rfl | rfl : k = 1 ∨ k = 2 := by lia
  · simp
  · simp

/-- At the loop parameter `δ = -2` the quantum integers `[1], …, [n]` are units if `n !` is. -/
theorem isUnit_qInt_neg_two_of_isUnit_factorial {n j : ℕ} (hn : IsUnit (n.factorial : R))
    (hj : j ∈ Finset.Icc 1 n) : IsUnit (qInt R (-2) j) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  rw [qInt_neg_two_left]
  exact (isUnit_one.neg.pow _).mul (hn.natCast_of_natCast_factorial h1 h2)

/-- If `δ ^ 2 = δ + 1`, as at the golden ratio `δ = 2 cos (π / 5)`, then `[5] = 0`. -/
theorem qInt_five_of_sq_eq_add_one {δ : R} (h : δ ^ 2 = δ + 1) : qInt R δ 5 = 0 := by
  simp only [qInt_add_two, zero_add, qInt_one, qInt_zero]
  linear_combination (δ ^ 2 + δ - 1) * h

/-- If `δ * δ = 3`, as at `δ = √3 = 2 cos (π / 6)`, then `[3] = 2`. -/
theorem qInt_three_of_mul_self_eq_three {δ : R} (h : δ * δ = 3) : qInt R δ 3 = 2 := by
  rw [qInt_add_two δ 1, qInt_two, qInt_one, h]
  norm_num

/-- If `δ * δ = 3`, as at `δ = √3 = 2 cos (π / 6)`, then `[4] = δ`. -/
theorem qInt_four_of_mul_self_eq_three {δ : R} (h : δ * δ = 3) : qInt R δ 4 = δ := by
  rw [qInt_add_two δ 2, qInt_three_of_mul_self_eq_three h, qInt_two]
  ring

/-- If `δ * δ = 3`, as at `δ = √3 = 2 cos (π / 6)`, then `[5] = 1`. -/
theorem qInt_five_of_mul_self_eq_three {δ : R} (h : δ * δ = 3) : qInt R δ 5 = 1 := by
  rw [qInt_add_two δ 3, qInt_four_of_mul_self_eq_three h, qInt_three_of_mul_self_eq_three h, h]
  norm_num

/-- If `δ * δ = 3`, as at `δ = √3 = 2 cos (π / 6)`, then `[6] = 0`. -/
theorem qInt_six_of_mul_self_eq_three {δ : R} (h : δ * δ = 3) : qInt R δ 6 = 0 := by
  rw [qInt_add_two δ 4, qInt_five_of_mul_self_eq_three h, qInt_four_of_mul_self_eq_three h]
  ring

end TauCeti

namespace RingHom

open TauCeti

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Quantum integers commute with ring homomorphisms: `f [n]_δ = [n]_{f δ}`. -/
@[simp]
theorem map_qInt (f : R →+* R') (δ : R) (n : ℕ) :
    f (qInt R δ n) = qInt R' (f δ) n := by
  rw [qInt_def, qInt_def, ← eval_map_apply, map_S]

end RingHom

namespace IsSelfAdjoint

variable {R : Type*} [CommRing R] [StarRing R]

/-- The quantum integers at a self-adjoint loop parameter are self-adjoint. -/
theorem qInt {δ : R} (hδ : IsSelfAdjoint δ) (n : ℕ) : IsSelfAdjoint (TauCeti.qInt R δ n) := by
  rw [IsSelfAdjoint, ← starRingEnd_apply, RingHom.map_qInt, starRingEnd_apply, hδ.star_eq]

end IsSelfAdjoint

namespace TauCeti

/-! ### A computable evaluator -/

section Aux

variable {R : Type*} [CommRing R]

/-- A **computable evaluator for the quantum integers**: `qIntAux δ n` iterates
`([k], [k + 1]) ↦ ([k + 1], δ [k + 1] - [k])` starting from `([0], [1]) = (0, 1)`, and so agrees
with the noncomputable `qInt R δ n` (`qIntAux_eq_qInt`). The body is exposed so that values can
be computed by evaluation or by `decide` in other modules. -/
@[expose]
def qIntAux (δ : R) (n : ℕ) : R :=
  ((fun p : R × R ↦ (p.2, δ * p.2 - p.1))^[n] (0, 1)).1

/-- The computable evaluator `qIntAux` computes the quantum integers. -/
@[simp]
theorem qIntAux_eq_qInt (δ : R) (n : ℕ) : qIntAux δ n = qInt R δ n := by
  have key : ∀ n : ℕ, (fun p : R × R ↦ (p.2, δ * p.2 - p.1))^[n] (0, 1) =
      (qInt R δ n, qInt R δ (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, qInt_add_two]
  rw [qIntAux, key]

end Aux

end TauCeti
