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
vanish, then there is a nonzero scalar `m` with `m • x` in the span of the `v i`
(`LinearMap.exists_smul_mem_span_range_of_forall_eq_zero`). Over a field this says that `x` is in
the span. Over `ℤ` it describes the saturation of a sublattice.

The scalar `m` is a nonzero minor of maximal size of the matrix with entries `p (v i) y`, as in
Cramer's rule. The ring `R` may have zero divisors; then `m • x` may be zero.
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

omit [Nontrivial R] in
/-- Laplace expansion of the matrix `p (r a) (c b)` with a row `u` added in front: the determinant
is the value of `u` at a combination of the `c b` that does not depend on `u`. -/
private theorem det_of_cons {n : ℕ} (u : M) (r : Fin n → M) (c : Fin (n + 1) → N) :
    (Matrix.of fun a b ↦ p ((Fin.cons u r : Fin (n + 1) → M) a) (c b)).det =
      p u (∑ b : Fin (n + 1), ((-1) ^ (b : ℕ) *
        (Matrix.of fun a b' ↦ p (r a) (c (b.succAbove b'))).det) • c b) := by
  rw [Matrix.det_succ_row_zero, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hminor : (Matrix.of fun a b ↦ p ((Fin.cons u r : Fin (n + 1) → M) a) (c b)).submatrix
      Fin.succ b.succAbove = .of fun a b' ↦ p (r a) (c (b.succAbove b')) := by
    ext
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
  rw [hminor, Matrix.of_apply, Fin.cons_zero, map_smul, smul_eq_mul, mul_right_comm]

omit [Nontrivial R] in
/-- The matrix of the flipped pairing is the transpose, so it has the same determinant. -/
private theorem det_of_flip {n : ℕ} (r : Fin n → M) (c : Fin n → N) :
    (Matrix.of fun a b ↦ p.flip (c a) (r b)).det = (Matrix.of fun a b ↦ p (r a) (c b)).det := by
  rw [← Matrix.det_transpose]
  refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
  simp only [Matrix.transpose_apply, Matrix.of_apply, flip_apply]

/-- Let `p` be a pairing with no left kernel. If `x` vanishes wherever all members of a finite
family `v` vanish, then there is a nonzero scalar `m` with `m • x` in the span of the family. If `R`
has zero divisors, `m • x` may be zero. -/
theorem exists_smul_mem_span_range_of_forall_eq_zero [Finite ι] (hp : Function.Injective p) {x : M}
    (hx : ∀ y, (∀ i, p (v i) y = 0) → p x y = 0) :
    ∃ m : R, m ≠ 0 ∧ m • x ∈ Submodule.span R (Set.range v) := by
  obtain ⟨n, i, y, hd, hmax⟩ := p.exists_det_ne_zero_and_forall_det_eq_zero v
  let r : Fin (n + 1) → M := Fin.cons x (v ∘ i)
  -- the minor with the row `x` and a column `w` added vanishes: expand it along the row `x`
  have hzero (w : N) :
      (Matrix.of fun a b ↦ p (r a) ((Fin.cons w y : Fin (n + 1) → N) b)).det = 0 := by
    rw [det_of_cons]
    refine hx _ fun j ↦ ?_
    rw [← det_of_cons, ← hmax (Fin.cons j i) (Fin.cons w y)]
    congr 1
    ext a b
    refine Fin.cases ?_ (fun a ↦ ?_) a <;>
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  -- its expansion along the column `w` gives a relation between `x` and the `v (i a)`
  have hrel : ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) *
      (Matrix.of fun b a' ↦ p.flip (y b) (r (a.succAbove a'))).det) • r a = 0 := by
    refine hp (LinearMap.ext fun w ↦ ?_)
    rw [← flip_apply p, ← det_of_cons, det_of_flip, hzero, map_zero, LinearMap.zero_apply]
  simp only [r, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hrel
  refine ⟨_, hd, ?_⟩
  rw [← det_of_flip, eq_neg_of_add_eq_zero_left hrel]
  exact neg_mem (sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i a, rfl⟩))

end LinearMap
