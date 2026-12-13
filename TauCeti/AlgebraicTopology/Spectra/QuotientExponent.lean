/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even

/-!
# Quotient exponent conditions

The predicates `E1QuotientExponent` and `E2QuotientExponent` record the arithmetic
bounds for the higher-power quotient constructions in Wagner's Remark 4.23 and
Examples 6.8–6.9 below. In those settings, the bounds on each `αᵢ` suffice for
the spectral quotient `T/(y₁^{α₁}, …, yᵣ^{αᵣ})` to admit an E₁- or E₂-algebra
structure over `T`, respectively. At `p = 2`, the construction treats
`yᵢ^{αᵢ}` as the `(αᵢ / 2)`-th power of `yᵢ²`.
This file formalizes only the arithmetic bounds, with no primality assumption.

## References

* Ferdinand Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2,
  Remark 4.23, p. 63.
* Ferdinand Wagner, *q-de Rham cohomology and topological Hochschild homology over ku*,
  arXiv:2510.06057v1, Examples 6.8–6.9, pp. 82–83.
-/

namespace TauCeti

/-- The arithmetic exponent condition for an E₁ quotient: at `p = 2` the
exponent is even and at least four; otherwise it is at least two. -/
public def E1QuotientExponent (p α : ℕ) : Prop :=
  if p = 2 then Even α ∧ 4 ≤ α else 2 ≤ α

/-- The arithmetic exponent condition for an E₂ quotient: at `p = 2` the
exponent is even and at least six; otherwise it is at least three. -/
public def E2QuotientExponent (p α : ℕ) : Prop :=
  if p = 2 then Even α ∧ 6 ≤ α else 3 ≤ α

/-- Unfold `E1QuotientExponent` as a conditional, without unfolding it during
simplification when neither branch is known. -/
public theorem e1QuotientExponent_iff_ite (p α : ℕ) :
    E1QuotientExponent p α ↔ (if p = 2 then Even α ∧ 4 ≤ α else 2 ≤ α) := Iff.rfl

/-- Unfold `E2QuotientExponent` as a conditional, without unfolding it during
simplification when neither branch is known. -/
public theorem e2QuotientExponent_iff_ite (p α : ℕ) :
    E2QuotientExponent p α ↔ (if p = 2 then Even α ∧ 6 ≤ α else 3 ≤ α) := Iff.rfl

/-- At `p = 2`, `E1QuotientExponent` requires an even exponent at least four. -/
@[simp]
public theorem e1QuotientExponent_two (α : ℕ) : E1QuotientExponent 2 α ↔ Even α ∧ 4 ≤ α := by
  simp only [e1QuotientExponent_iff_ite, ↓reduceIte]

/-- Away from `p = 2`, `E1QuotientExponent` requires an exponent at least two. -/
@[simp]
public theorem e1QuotientExponent_of_ne_two {p : ℕ} (hp : p ≠ 2) (α : ℕ) :
    E1QuotientExponent p α ↔ 2 ≤ α := by
  simp only [e1QuotientExponent_iff_ite, hp, ↓reduceIte]

/-- At `p = 2`, `E2QuotientExponent` requires an even exponent at least six. -/
@[simp]
public theorem e2QuotientExponent_two (α : ℕ) : E2QuotientExponent 2 α ↔ Even α ∧ 6 ≤ α := by
  simp only [e2QuotientExponent_iff_ite, ↓reduceIte]

/-- Away from `p = 2`, `E2QuotientExponent` requires an exponent at least three. -/
@[simp]
public theorem e2QuotientExponent_of_ne_two {p : ℕ} (hp : p ≠ 2) (α : ℕ) :
    E2QuotientExponent p α ↔ 3 ≤ α := by
  simp only [e2QuotientExponent_iff_ite, hp, ↓reduceIte]

/-- `E1QuotientExponent` requires at least two for every `p`, with the
additional evenness and lower bound of four only at `p = 2`.
This is not a simp lemma: only the branch rules simplify the predicate, when
`p = 2` or `p ≠ 2` is known. -/
public theorem e1QuotientExponent_iff (p α : ℕ) :
    E1QuotientExponent p α ↔ 2 ≤ α ∧ (p = 2 → Even α ∧ 4 ≤ α) := by
  by_cases hp : p = 2 <;> simp [hp]
  omega

/-- `E2QuotientExponent` requires at least three for every `p`, with the
additional evenness and lower bound of six only at `p = 2`.
This is not a simp lemma: only the branch rules simplify the predicate, when
`p = 2` or `p ≠ 2` is known. -/
public theorem e2QuotientExponent_iff (p α : ℕ) :
    E2QuotientExponent p α ↔ 3 ≤ α ∧ (p = 2 → Even α ∧ 6 ≤ α) := by
  by_cases hp : p = 2 <;> simp [hp]
  omega

/-- The stronger bounds in `E2QuotientExponent` imply `E1QuotientExponent`
for all natural `p` and `α`. -/
public theorem E2QuotientExponent.e1QuotientExponent {p α : ℕ}
    (h : E2QuotientExponent p α) : E1QuotientExponent p α := by
  rw [e2QuotientExponent_iff] at h
  rw [e1QuotientExponent_iff]
  grind

end TauCeti
