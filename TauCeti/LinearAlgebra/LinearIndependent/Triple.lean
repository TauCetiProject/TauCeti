/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Linear independence of three vectors

Three vectors `x`, `y`, `z` are linearly independent exactly when `r • x + s • y + t • z = 0`
forces `r = s = t = 0` (`LinearIndependent.triple_iff`), the analogue for three vectors of
Mathlib's `LinearIndependent.pair_iff`. Then a combination with a nonzero coefficient is nonzero
(`LinearIndependent.smul_add_smul_add_smul_ne_zero`), and over a ring without zero divisors `x`
stays independent of every combination of `y` and `z` with a nonzero coefficient
(`LinearIndependent.pair_smul_add_smul`). Over a semiring, coefficients of a linear combination of
three linearly independent vectors are unique (`LinearIndependent.eq_of_triple`). Over a division
ring, three vectors `x`, `y`, `z` are linearly independent exactly when `x`, `y` are linearly
independent and `z` lies outside their span (`LinearIndependent.triple_iff_pair_and_notMem_span`),
so replacing `y` by a vector in `Submodule.span K {x, y}` independent of `x` preserves independence
(`LinearIndependent.triple_of_mem_span_pair`).

## Main statements

* `LinearIndependent.triple_iff`: three vectors are linearly independent exactly when their only
  relation is the trivial one.
* `LinearIndependent.eq_of_triple`: coefficients of a linear combination of three linearly
  independent vectors are unique.
* `LinearIndependent.smul_add_smul_add_smul_ne_zero`: a combination of three linearly independent
  vectors with a nonzero coefficient is nonzero.
* `LinearIndependent.pair_smul_add_smul`: `x` and `a • y + b • z` are linearly independent when
  `a ≠ 0` or `b ≠ 0`.
* `LinearIndependent.triple_iff_pair_and_notMem_span`: over a division ring, `![x, y, z]` is
  linearly independent iff `![x, y]` is and `z ∉ Submodule.span K {x, y}`.
* `LinearIndependent.triple_of_mem_span_pair`: over a division ring, replacing `y` by a vector in
  `Submodule.span K {x, y}` independent of `x` preserves independence of `![x, y, z]`.
-/

public section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {x y z : M}

/-- Three vectors are linearly independent exactly when their only relation is the trivial
one. -/
theorem LinearIndependent.triple_iff :
    LinearIndependent R ![x, y, z] ↔
      ∀ r s t : R, r • x + s • y + t • z = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h r s t hrst => ?_, fun h g hg => ?_⟩
  · have := h ![r, s, t] (by simpa [Fin.sum_univ_three] using hrst)
    exact ⟨this 0, this 1, this 2⟩
  · obtain ⟨h₀, h₁, h₂⟩ := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    intro i
    fin_cases i
    exacts [h₀, h₁, h₂]

/-- A combination of three linearly independent vectors with a nonzero coefficient is
nonzero. -/
theorem LinearIndependent.smul_add_smul_add_smul_ne_zero (h : LinearIndependent R ![x, y, z])
    {r s t : R} (hrst : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) : r • x + s • y + t • z ≠ 0 := fun h₀ => by
  obtain ⟨rfl, rfl, rfl⟩ := triple_iff.1 h r s t h₀
  simp at hrst

/-- Over a ring without zero divisors, if `x`, `y`, `z` are linearly independent, then so are `x`
and every combination `a • y + b • z` with `a ≠ 0` or `b ≠ 0`. -/
theorem LinearIndependent.pair_smul_add_smul [NoZeroDivisors R] (h : LinearIndependent R ![x, y, z])
    {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) : LinearIndependent R ![x, a • y + b • z] := by
  refine LinearIndependent.pair_iff.2 fun r s hrs ↦ ?_
  obtain ⟨hr, hsa, hsb⟩ := triple_iff.1 h r (s * a) (s * b) <| by
    rwa [mul_smul, mul_smul, add_assoc, ← smul_add]
  exact ⟨hr, hab.elim (fun ha ↦ (mul_eq_zero.1 hsa).resolve_right ha)
    fun hb ↦ (mul_eq_zero.1 hsb).resolve_right hb⟩

/-- Coefficients of a linear combination of three linearly independent vectors are unique. -/
theorem LinearIndependent.eq_of_triple {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {x y z : M} (h : LinearIndependent R ![x, y, z])
    {a b c a' b' c' : R} (heq : a • x + b • y + c • z = a' • x + b' • y + c' • z) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hg := Fintype.linearIndependent_iffₛ.1 h ![a, b, c] ![a', b', c']
    (by simpa [Fin.sum_univ_three] using heq)
  exact ⟨hg 0, hg 1, hg 2⟩

/-- Over a division ring, three vectors `x`, `y`, `z` are linearly independent exactly when
`x`, `y` are linearly independent and `z` does not lie in their span. -/
theorem LinearIndependent.triple_iff_pair_and_notMem_span {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {x y z : V} :
    LinearIndependent K ![x, y, z] ↔
      LinearIndependent K ![x, y] ∧ z ∉ Submodule.span K {x, y} := by
  simpa [Matrix.range_cons_cons_empty, Set.pair_comm] using
    (linearIndependent_finSnoc (K := K) (v := ![x, y]) (x := z))

/-- Over a division ring, in a linearly independent triple `x, y, z`, replacing `y` by a
vector `w` in `span {x, y}` that is linearly independent of `x` preserves linear
independence. -/
theorem LinearIndependent.triple_of_mem_span_pair {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {x y z w : V}
    (h : LinearIndependent K ![x, y, z]) (hw : w ∈ Submodule.span K {x, y})
    (hxw : LinearIndependent K ![x, w]) : LinearIndependent K ![x, w, z] :=
  triple_iff_pair_and_notMem_span.2
    ⟨hxw, fun hz ↦ (triple_iff_pair_and_notMem_span.1 h).2
      (Submodule.span_le.2 (Set.pair_subset (Submodule.subset_span (by simp)) hw) hz)⟩
