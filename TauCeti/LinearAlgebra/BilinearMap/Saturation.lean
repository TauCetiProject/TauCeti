/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Vectors vanishing on the common kernel of finitely many vectors

Let `p : M → N → R` be a bilinear pairing over a nonzero commutative ring `R` with no left kernel,
and let `v` be a finite family in `M`. If `x ∈ M` vanishes at every `y ∈ N` at which all `v i`
vanish, then a nonzero multiple of `x` is in the span of the `v i`
(`LinearMap.exists_smul_mem_span_range_of_forall_eq_zero`). Over a field this says that `x` is in
the span. Over `ℤ` it describes the saturation of a sublattice.

The multiple is a nonzero minor of maximal size of the matrix with entries `p (v i) y`, as in
Cramer's rule, so `R` may have zero divisors.
-/

public section

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) {v : ι → M}

/-- For a finite family `v` there is a nonzero minor of the matrix `p (v i) y` such that all minors
with one more row and column vanish. -/
private theorem exists_det_ne_zero_and_forall_det_eq_zero [Finite ι] (v : ι → M) :
    ∃ (n : ℕ) (i : Fin n → ι) (y : Fin n → N), (Matrix.of fun a b ↦ p (v (i a)) (y b)).det ≠ 0 ∧
      ∀ (j : Fin (n + 1) → ι) (z : Fin (n + 1) → N),
        (Matrix.of fun a b ↦ p (v (j a)) (z b)).det = 0 := by
  have := Fintype.ofFinite ι
  by_contra! h
  have key (n : ℕ) : ∃ (i : Fin n → ι) (y : Fin n → N),
      (Matrix.of fun a b ↦ p (v (i a)) (y b)).det ≠ 0 := by
    induction n with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ n ih =>
      obtain ⟨i, y, hd⟩ := ih
      exact h n i y hd
  -- a minor with more rows than the family has members has two equal rows
  obtain ⟨i, y, hd⟩ := key (Fintype.card ι + 1)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  exact hd (Matrix.det_zero_of_row_eq hab (by ext c; simp [he]))

/-- If `x` vanishes wherever all members of a finite family `v` vanish, then a nonzero multiple of
`x` is in the span of the family. -/
theorem exists_smul_mem_span_range_of_forall_eq_zero [Finite ι] (hp : Function.Injective p) {x : M}
    (hx : ∀ y, (∀ i, p (v i) y = 0) → p x y = 0) :
    ∃ m : R, m ≠ 0 ∧ m • x ∈ Submodule.span R (Set.range v) := by
  obtain ⟨n, i, y, hd, hmax⟩ := p.exists_det_ne_zero_and_forall_det_eq_zero v
  -- the matrix of the minor with a row `u` and a column `w` added in front
  let r (u : M) : Fin (n + 1) → M := Fin.cons u (v ∘ i)
  let c (w : N) : Fin (n + 1) → N := Fin.cons w y
  let B (u : M) (w : N) : Matrix (Fin (n + 1)) (Fin (n + 1)) R := .of fun a b ↦ p (r u a) (c w b)
  -- expanding along the row `u`, the determinant is the value of `u` at a vector `z w`
  let z (w : N) : N :=
    ∑ b : Fin (n + 1), ((-1) ^ (b : ℕ) * ((B 0 w).submatrix Fin.succ b.succAbove).det) • c w b
  have hrow (u : M) (w : N) : (B u w).det = p u (z w) := by
    have hentry (b : Fin (n + 1)) : B u w 0 b = p u (c w b) := by
      simp only [B, r, Matrix.of_apply, Fin.cons_zero]
    -- without its first row the matrix does not depend on `u`
    have hminor (b : Fin (n + 1)) :
        (B u w).submatrix Fin.succ b.succAbove = (B 0 w).submatrix Fin.succ b.succAbove := by
      ext
      simp only [B, r, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
    rw [Matrix.det_succ_row_zero, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hentry, hminor, map_smul, smul_eq_mul, mul_right_comm]
  -- all members of the family vanish at `z w`, so `x` does
  have hzero (w : N) : (B x w).det = 0 := by
    rw [hrow]
    refine hx _ fun j ↦ ?_
    rw [← hrow, ← hmax (Fin.cons j i) (c w)]
    congr 1
    ext a b
    refine Fin.cases ?_ (fun a ↦ ?_) a <;>
      simp only [B, r, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  -- expanding along the column `w` gives a relation between `x` and the `v (i a)`
  have hcol : ∑ a : Fin (n + 1),
      ((-1) ^ (a : ℕ) * ((B x 0).submatrix a.succAbove Fin.succ).det) • r x a = 0 := by
    refine hp (LinearMap.ext fun w ↦ ?_)
    have hentry (a : Fin (n + 1)) : B x w a 0 = p (r x a) w := by
      simp only [B, c, Matrix.of_apply, Fin.cons_zero]
    -- without its first column the matrix does not depend on `w`
    have hminor (a : Fin (n + 1)) :
        (B x w).submatrix a.succAbove Fin.succ = (B x 0).submatrix a.succAbove Fin.succ := by
      ext
      simp only [B, c, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
    rw [map_zero, LinearMap.zero_apply, ← hzero w, Matrix.det_succ_column_zero, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hentry, hminor, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_right_comm]
  rw [Fin.sum_univ_succ] at hcol
  refine ⟨_, hd, ?_⟩
  have h0 : (Matrix.of fun a b ↦ p (v (i a)) (y b)).det • x =
      -∑ a : Fin n, ((-1) ^ (a.succ : ℕ) *
        ((B x 0).submatrix a.succ.succAbove Fin.succ).det) • r x a.succ := by
    have hminor : (B x 0).submatrix (Fin.succAbove 0) Fin.succ =
        .of fun a b ↦ p (v (i a)) (y b) := by
      ext
      simp only [B, r, c, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero,
        Fin.cons_succ, Function.comp_apply]
    have hr : r x 0 = x := by simp only [r, Fin.cons_zero]
    rw [← add_eq_zero_iff_eq_neg, ← hcol, hminor, hr, Fin.val_zero, pow_zero, one_mul]
  rw [h0]
  have hr (a : Fin n) : v (i a) = r x a.succ := by
    simp only [r, Fin.cons_succ, Function.comp_apply]
  exact neg_mem (sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i a, hr a⟩))

end LinearMap
