/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Solution spaces of first-order polynomial recurrences

A hypergeometric term belongs to the kernel of some `Polynomial.firstOrderRecurrenceMap p q`
with `p ≠ 0`. A solution is determined by its initial value and its values just after the
natural roots of `p`. Over a field of characteristic zero this gives the dimension bound
`Polynomial.finrank_ker_firstOrderRecurrenceMap_le`.

Kauers and Paule, *The Concrete Tetrahedron* (2011), §5.3, p. 94, impose the recurrence
only away from the roots of `p`. Here the relation at a root `n` still requires
`q(n) t(n) = 0`. For example, with `p = X` and `q = 1` this forces the initial value to
vanish. When `q` vanishes at every natural root of `p`, all the indicated values are free,
giving their dimension formula (`Polynomial.finrank_ker_firstOrderRecurrenceMap_eq`).
-/

public section

open LinearMap Module

namespace Polynomial

section Ring

variable {R : Type*} [CommRing R] {p q : R[X]}

/-- The residual of the first-order recurrence with polynomial coefficients `p` and `q`. -/
def firstOrderRecurrenceMap (p q : R[X]) : (ℕ → R) →ₗ[R] (ℕ → R) :=
  LinearMap.pi fun n : ℕ ↦
    p.eval (n : R) • LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ R) (n + 1) -
      q.eval (n : R) • LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ R) n

@[simp]
theorem firstOrderRecurrenceMap_apply (p q : R[X]) (t : ℕ → R) (n : ℕ) :
    firstOrderRecurrenceMap p q t n = p.eval (n : R) * t (n + 1) - q.eval (n : R) * t n :=
  (rfl)

/-- Kernel membership imposes the recurrence even at singular indices. -/
theorem mem_ker_firstOrderRecurrenceMap_iff {t : ℕ → R} :
    t ∈ ker (firstOrderRecurrenceMap p q) ↔
      ∀ n : ℕ, p.eval (n : R) * t (n + 1) = q.eval (n : R) * t n := by
  simp [LinearMap.mem_ker, funext_iff, sub_eq_zero]

/-- Initial data of a solution, indexed by `none` for the initial value and `some n`
for the value immediately after a singular index `n`. -/
def firstOrderRecurrenceData (p q : R[X]) :
    ker (firstOrderRecurrenceMap p q) →ₗ[R] (Option {n : ℕ // p.eval (n : R) = 0} → R) :=
  (LinearMap.funLeft R R (fun i ↦ i.elim 0 fun n ↦ n.val + 1)).comp
    (ker (firstOrderRecurrenceMap p q)).subtype

@[simp]
theorem firstOrderRecurrenceData_none (t : ker (firstOrderRecurrenceMap p q)) :
    firstOrderRecurrenceData p q t none = t.val 0 := (rfl)

@[simp]
theorem firstOrderRecurrenceData_some (t : ker (firstOrderRecurrenceMap p q))
    (n : {n : ℕ // p.eval (n : R) = 0}) :
    firstOrderRecurrenceData p q t (some n) = t.val (n.val + 1) := (rfl)

/-- Solutions agreeing initially and just after every singularity agree everywhere. -/
theorem firstOrderRecurrenceData_injective [NoZeroDivisors R] (p q : R[X]) :
    Function.Injective (firstOrderRecurrenceData p q) := by
  intro s t h
  apply Subtype.ext
  funext n
  induction n with
  | zero => simpa using congrFun h none
  | succ n ih =>
    by_cases hn : p.eval (n : R) = 0
    · simpa using congrFun h (some ⟨n, hn⟩)
    apply mul_left_cancel₀ hn
    rw [mem_ker_firstOrderRecurrenceMap_iff.mp s.property n,
      mem_ker_firstOrderRecurrenceMap_iff.mp t.property n, ih]

end Ring

variable {K : Type*} [Field K] {p q : K[X]}

/-- Every assignment of initial data extends to a solution if the equation at each
singular index is automatic. This holds even with infinitely many singularities. -/
theorem firstOrderRecurrenceData_surjective
    (hq : ∀ n : ℕ, p.eval (n : K) = 0 → q.eval (n : K) = 0) :
    Function.Surjective (firstOrderRecurrenceData p q) := by
  classical
  intro d
  let t : ℕ → K := Nat.rec (d none) fun n x ↦
    if h : p.eval (n : K) = 0 then d (some ⟨n, h⟩) else q.eval (n : K) * x / p.eval (n : K)
  have step (n : ℕ) : t (n + 1) =
      if h : p.eval (n : K) = 0 then d (some ⟨n, h⟩) else q.eval (n : K) * t n / p.eval (n : K) :=
    rfl
  have ht : t ∈ ker (firstOrderRecurrenceMap p q) := by
    refine mem_ker_firstOrderRecurrenceMap_iff.mpr fun n ↦ ?_
    rw [step]
    split
    next hn => simp [hn, hq n hn]
    next hn => exact mul_div_cancel₀ _ hn
  refine ⟨⟨t, ht⟩, ?_⟩
  funext i
  cases i with
  | none => rw [firstOrderRecurrenceData_none]; rfl
  | some n => simp [step, n.property]

/-- A nonzero leading polynomial gives a finite-dimensional solution space of dimension
at most one plus its number of distinct natural roots. -/
theorem finrank_ker_firstOrderRecurrenceMap_le [CharZero K] (hp : p ≠ 0) (q : K[X]) :
    FiniteDimensional K (ker (firstOrderRecurrenceMap p q)) ∧
      finrank K (ker (firstOrderRecurrenceMap p q)) ≤
        Nat.card {n : ℕ // p.eval (n : K) = 0} + 1 := by
  let _ : Fintype {n : ℕ // p.eval (n : K) = 0} :=
    ((finite_setOfPred_isRoot hp).preimage Nat.cast_injective.injOn).fintype
  have hi := firstOrderRecurrenceData_injective p q
  refine ⟨FiniteDimensional.of_injective _ hi, ?_⟩
  simpa [finrank_pi, Nat.card_eq_fintype_card] using finrank_le_finrank_of_injective hi

/-- If the trailing coefficient vanishes at every natural root of the leading coefficient,
the initial value and the values after the singularities contribute one dimension each. -/
theorem finrank_ker_firstOrderRecurrenceMap_eq [CharZero K] (hp : p ≠ 0)
    (hq : ∀ n : ℕ, p.eval (n : K) = 0 → q.eval (n : K) = 0) :
    finrank K (ker (firstOrderRecurrenceMap p q)) =
      Nat.card {n : ℕ // p.eval (n : K) = 0} + 1 := by
  let _ : Fintype {n : ℕ // p.eval (n : K) = 0} :=
    ((finite_setOfPred_isRoot hp).preimage Nat.cast_injective.injOn).fintype
  let e := LinearEquiv.ofBijective _ ⟨firstOrderRecurrenceData_injective p q,
    firstOrderRecurrenceData_surjective hq⟩
  rw [e.finrank_eq, finrank_pi, Fintype.card_option, Nat.card_eq_fintype_card]

end Polynomial

namespace TauCeti

open Polynomial

/-- Hypergeometric terms are precisely the solutions of first-order polynomial recurrences
with nonzero leading polynomial. -/
theorem isHypergeometricTerm_iff_mem_ker {K : Type*} [Field K] {t : ℕ → K} :
    IsHypergeometricTerm t ↔ ∃ p q : K[X], p ≠ 0 ∧ t ∈ ker (firstOrderRecurrenceMap p q) := by
  simp only [isHypergeometricTerm_iff, mem_ker_firstOrderRecurrenceMap_iff]

end TauCeti
