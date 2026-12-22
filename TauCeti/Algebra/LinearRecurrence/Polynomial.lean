/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.Pi.Telescope
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Solution spaces of first-order polynomial recurrences

A solution is determined by its initial value and its values just after the
natural roots of `p`. Over a field of characteristic zero, if `p ≠ 0`, then `p` has only
finitely many natural roots. This gives finite dimensionality
(`Polynomial.finiteDimensional_ker_firstOrderRecurrenceMap`) and the dimension bound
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
  TauCeti.weightedShift R (fun n ↦ p.eval (n : R)) -
    LinearMap.mulLeft R (fun n : ℕ ↦ q.eval (n : R))

@[simp]
theorem firstOrderRecurrenceMap_apply (p q : R[X]) (t : ℕ → R) (n : ℕ) :
    firstOrderRecurrenceMap p q t n = p.eval (n : R) * t (n + 1) - q.eval (n : R) * t n := by
  simp [firstOrderRecurrenceMap]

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

private theorem finite_natRoots [IsDomain R] [CharZero R] (hp : p ≠ 0) :
    Finite {n : ℕ // p.eval (n : R) = 0} := by
  have h := (finite_setOfPred_isRoot hp).preimage Nat.cast_injective.injOn
  simp only [Set.preimage_ofPred_eq, IsRoot] at h
  exact h.to_subtype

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

/-- A nonzero leading polynomial gives a finite-dimensional solution space. -/
theorem finiteDimensional_ker_firstOrderRecurrenceMap [CharZero K] (hp : p ≠ 0) (q : K[X]) :
    FiniteDimensional K (ker (firstOrderRecurrenceMap p q)) := by
  have := finite_natRoots hp
  exact FiniteDimensional.of_injective _ (firstOrderRecurrenceData_injective p q)

/-- The dimension is at most one plus the number of distinct natural roots of the
nonzero leading polynomial. -/
theorem finrank_ker_firstOrderRecurrenceMap_le [CharZero K] (hp : p ≠ 0) (q : K[X]) :
    finrank K (ker (firstOrderRecurrenceMap p q)) ≤
      Nat.card {n : ℕ // p.eval (n : K) = 0} + 1 := by
  have := finite_natRoots hp
  let _ := Fintype.ofFinite {n : ℕ // p.eval (n : K) = 0}
  simpa [finrank_pi, Nat.card_eq_fintype_card] using
    finrank_le_finrank_of_injective (firstOrderRecurrenceData_injective p q)

/-- If `q` vanishes at every natural root of `p`,
the initial value and the values after the singularities contribute one dimension each. -/
theorem finrank_ker_firstOrderRecurrenceMap_eq [CharZero K] (hp : p ≠ 0)
    (hq : ∀ n : ℕ, p.eval (n : K) = 0 → q.eval (n : K) = 0) :
    finrank K (ker (firstOrderRecurrenceMap p q)) =
      Nat.card {n : ℕ // p.eval (n : K) = 0} + 1 := by
  have := finite_natRoots hp
  let _ := Fintype.ofFinite {n : ℕ // p.eval (n : K) = 0}
  let e := LinearEquiv.ofBijective _ ⟨firstOrderRecurrenceData_injective p q,
    firstOrderRecurrenceData_surjective hq⟩
  rw [e.finrank_eq, finrank_pi, Fintype.card_option, Nat.card_eq_fintype_card]

end Polynomial
