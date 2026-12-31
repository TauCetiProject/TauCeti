/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Determinant.Update
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# Determinants of families with a distinguished first vector

Let `b` be a basis of `M` indexed by `Fin (m + 1)`. This file computes the determinant in `b` of
families that single out the first basis vector `b 0` or a first vector put in front of basis
vectors.

* If the remaining vectors `b l.succ` are the images `f (b' l)` of a basis `b'` of a module `N`
  under a linear map `f : N → M`, then a family made of a multiple `a • b 0` followed by images
  `f (v l)` has determinant `a` times the determinant of `v` in `b'`
  (`Module.Basis.det_cons_smul_comp`). Inserting `b 0` at the position `p` instead multiplies the
  determinant of `v` by the sign `(-1) ^ p` of moving it to the front
  (`Module.Basis.det_insertNth_comp`). This is the determinant of a block diagonal family, in a
  basis split as the line through `b 0` and the image of `b'`, without assuming `f` injective.
  The same holds for families split into two blocks by `Fin.append`, with the multiple of `b 0`
  at the front of the first block (`Module.Basis.det_append_cons_smul_comp`) or `b 0` at the
  front of the second, after `q` vectors (`Module.Basis.det_append_cons_comp`).
* Adding multiples `t l • x` of a first vector `x` to the remaining basis vectors `b l.succ` does
  not change the determinant, which is then the coordinate of `x` along `b 0`
  (`Module.Basis.det_cons_add_smul`). This is the determinant of a unitriangular change of basis
  when `x` has coordinate `1` along `b 0`.
* A vector `x` followed by the basis vectors other than `b j` has determinant `(-1) ^ j` times the
  coordinate of `x` along `b j` (`Module.Basis.det_vecCons_succAbove`).
* For a basis indexed by `Fin 2`, the family `![b 0, b 1]` has determinant `1`
  (`Module.Basis.det_vecCons_fin_two_self`), and a pair `![v, w]` has determinant `v₀ w₁ - v₁ w₀`
  in the coordinates of `b` (`Module.Basis.det_vecCons_fin_two`). The rank-two Cramer identity
  `det_b [u, w] • v = det_b [v, w] • u - det_b [v, u] • w` follows
  (`Module.Basis.det_vecCons_fin_two_smul_eq_sub`).

These are the changes of basis by which a based chain complex splits off an elementary two-term
complex, as in the cancellation of a pair of generators joined by an invertible entry of the
differential.

A first vector also splits off the determinant `det (f j (v i))` of linear functionals `f j`
evaluated at vectors `v i`, with no basis: putting a vector `x` in front of `v` and a functional `φ`
in front of `f` gives `φ x` times the determinant, minus the sum of `φ (v i)` times the determinant
in which `x` replaces `v i` (`TauCeti.det_cons_cons`). If every `f j` kills `x`, the sum vanishes
(`TauCeti.det_cons_of_apply_eq_zero`).
-/

public section

namespace Module.Basis

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {m : ℕ} (b : Basis (Fin (m + 1)) R M)

section Comp

variable (b' : Basis (Fin m) R N) {f : N →ₗ[R] M}

/-- If the basis vectors `b l.succ` are the images `f (b' l)` of a basis `b'`, the determinant in
`b` of the family `a • b 0, f (v 0), …, f (v (m - 1))` is `a` times the determinant of `v` in
`b'`. -/
theorem det_cons_smul_comp (hb : ∀ l, b l.succ = f (b' l)) (a : R) (v : Fin m → N) :
    b.det (Fin.cons (a • b 0) (f ∘ v)) = a * b'.det v := by
  -- With its first argument `b 0` fixed, `b.det` precomposed with `f` is an alternating map on
  -- `N` taking the value `1` on `b'`, so it is `b'.det`.
  have h₁ : (b.det.curryLeft (b 0)).compLinearMap f b' = 1 := by
    rw [AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
    convert b.det_self
    ext l
    induction l using Fin.cases <;> simp [hb]
  have h₂ := ((b.det.curryLeft (b 0)).compLinearMap f).eq_smul_basis_det b'
  rw [h₁, one_smul] at h₂
  calc b.det (Fin.cons (a • b 0) (f ∘ v)) = b.det.curryLeft (a • b 0) (f ∘ v) := by
        rw [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
    _ = a * (b.det.curryLeft (b 0)).compLinearMap f v := by
        rw [map_smul, smul_apply, smul_eq_mul, AlternatingMap.compLinearMap_apply,
          Function.comp_def]
    _ = a * b'.det v := by rw [h₂]

/-- If the basis vectors `b l.succ` are the images `f (b' l)` of a basis `b'`, inserting `b 0` at
the position `p` into the family `f ∘ v` gives a family whose determinant in `b` is `(-1) ^ p`
times the determinant of `v` in `b'`. -/
theorem det_insertNth_comp (hb : ∀ l, b l.succ = f (b' l)) (p : Fin (m + 1)) (v : Fin m → N) :
    b.det (p.insertNth (b 0) (f ∘ v)) = (-1) ^ (p : ℕ) * b'.det v := by
  rw [AlternatingMap.map_insertNth, Matrix.vecCons, ← one_smul R (b 0),
    det_cons_smul_comp b b' hb, one_mul]
  simp

/-- The block form of `Module.Basis.det_cons_smul_comp`: if the basis vectors `b l.succ` are the
images `f (b' l)` of a basis `b'`, the determinant in `b` of the family `a • b 0, f (u 0), …`
followed by the family `f (v 0), …` is `a` times the determinant of `u` followed by `v` in `b'`. -/
theorem det_append_cons_smul_comp (hb : ∀ l, b l.succ = f (b' l)) (a : R) {p q : ℕ}
    (u : Fin p → N) (v : Fin q → N) (h : m + 1 = p + 1 + q) (h' : m = p + q) :
    b.det (Fin.append (Fin.cons (a • b 0) fun l ↦ f (u l)) (fun l ↦ f (v l)) ∘ Fin.cast h) =
      a * b'.det (Fin.append u v ∘ Fin.cast h') := by
  have key : Fin.append (Fin.cons (a • b 0) fun l ↦ f (u l)) (fun l ↦ f (v l)) ∘ Fin.cast h =
      Fin.cons (a • b 0) (f ∘ (Fin.append u v ∘ Fin.cast h')) := by
    funext k
    induction k using Fin.cases with
    | zero =>
      have : Fin.cast h 0 = Fin.castAdd q 0 := Fin.ext rfl
      simp only [Function.comp_apply, this, Fin.append_left, Fin.cons_zero]
    | succ k =>
      by_cases hk : (k : ℕ) < p
      · have h₁ : Fin.cast h k.succ = Fin.castAdd q (Fin.succ ⟨k, hk⟩) := Fin.ext rfl
        have h₂ : Fin.cast h' k = Fin.castAdd q ⟨k, hk⟩ := Fin.ext rfl
        simp only [Function.comp_apply, h₁, h₂, Fin.append_left, Fin.cons_succ]
      · have h₁ : Fin.cast h k.succ = Fin.natAdd (p + 1) ⟨k - p, by omega⟩ :=
          Fin.ext (by simp; omega)
        have h₂ : Fin.cast h' k = Fin.natAdd p ⟨k - p, by omega⟩ := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, h₁, h₂, Fin.append_right, Fin.cons_succ]
  rw [key, b.det_cons_smul_comp b' hb]

/-- The block form of `Module.Basis.det_insertNth_comp`: if the basis vectors `b l.succ` are the
images `f (b' l)` of a basis `b'`, the determinant in `b` of the family `f (u 0), …, f (u (q - 1))`
followed by the family `b 0, f (v 0), …` is `(-1) ^ q` times the determinant of `u` followed by `v`
in `b'`, the sign of moving `b 0` to the front. -/
theorem det_append_cons_comp (hb : ∀ l, b l.succ = f (b' l)) {p q : ℕ} (u : Fin q → N)
    (v : Fin p → N) (h : m + 1 = q + (p + 1)) (h' : m = q + p) :
    b.det (Fin.append (fun l ↦ f (u l)) (Fin.cons (b 0) fun l ↦ f (v l)) ∘ Fin.cast h) =
      (-1) ^ q * b'.det (Fin.append u v ∘ Fin.cast h') := by
  have key : Fin.append (fun l ↦ f (u l)) (Fin.cons (b 0) fun l ↦ f (v l)) ∘ Fin.cast h =
      (⟨q, by omega⟩ : Fin (m + 1)).insertNth (b 0) (f ∘ (Fin.append u v ∘ Fin.cast h')) := by
    funext k
    induction k using Fin.succAboveCases (⟨q, by omega⟩ : Fin (m + 1)) with
    | x =>
      have : Fin.cast h ⟨q, by omega⟩ = Fin.natAdd q 0 := Fin.ext (by simp)
      simp [this]
    | p i =>
      rw [Fin.insertNth_apply_succAbove]
      by_cases hi : (i : ℕ) < q
      · have h₁ : Fin.cast h ((⟨q, by omega⟩ : Fin (m + 1)).succAbove i) =
            Fin.castAdd (p + 1) ⟨i, hi⟩ := Fin.ext (by simp [Fin.succAbove, Fin.lt_def, hi])
        have h₂ : Fin.cast h' i = Fin.castAdd p ⟨i, hi⟩ := Fin.ext (by simp)
        simp only [Function.comp_apply, h₁, h₂, Fin.append_left]
      · have h₁ : Fin.cast h ((⟨q, by omega⟩ : Fin (m + 1)).succAbove i) =
            Fin.natAdd q (Fin.succ ⟨i - q, by omega⟩) :=
          Fin.ext (by simp [Fin.succAbove, Fin.lt_def, hi]; omega)
        have h₂ : Fin.cast h' i = Fin.natAdd q ⟨i - q, by omega⟩ := Fin.ext (by simp; omega)
        simp only [Function.comp_apply, h₁, h₂, Fin.append_right, Fin.cons_succ]
  rw [key, b.det_insertNth_comp b' hb]

end Comp

/-- Adding multiples `t l • x` of a vector `x` to the basis vectors `b l.succ` gives, after `x`
itself, a family whose determinant in `b` is the coordinate of `x` along `b 0`. In particular it
is `1` when `x = b 0`. -/
theorem det_cons_add_smul (x : M) (t : Fin m → R) :
    b.det (Fin.cons x fun l ↦ b l.succ + t l • x) = b.repr x 0 := by
  classical
  -- In coordinates, the columns `l.succ` are those of the identity plus `t l` times the column of
  -- `x`; subtracting these multiples leaves a lower triangular matrix with diagonal `x 0, 1, …, 1`.
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := b.toMatrix (Fin.cons x fun l ↦ b l.succ)
  rw [det_apply, ← Matrix.det_transpose,
    Matrix.det_eq_of_forall_row_eq_smul_add_const (B := B.transpose) (Fin.cons 0 t) 0 rfl ?_,
    Matrix.det_transpose, Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [B, Basis.toMatrix_apply]
  · intro r k hrk
    induction k using Fin.cases with
    | zero => exact absurd hrk (Fin.not_lt_zero _)
    | succ k =>
      simp only [B, Basis.toMatrix_apply, Fin.cons_succ, repr_self, Finsupp.single_apply]
      exact ite_eq_right_iff.2 fun h ↦ absurd (h ▸ hrk) (lt_irrefl _)
  · intro r k
    induction r using Fin.cases <;> simp [B, Basis.toMatrix_apply]

/-- The determinant of `x` followed by the basis vectors `b i` for `i ≠ j` is, up to sign, the
`j`-th coordinate of `x`. -/
theorem det_vecCons_succAbove (x : M) (j : Fin (m + 1)) :
    b.det (Matrix.vecCons x (b ∘ j.succAbove)) = (-1) ^ (j : ℕ) * b.repr x j := by
  -- `b ∘ j.succAbove` is `j.removeNth b` by definition.
  have h : j.insertNth x (b ∘ j.succAbove) = Function.update b j x :=
    Fin.insertNth_removeNth j x b
  rw [← AlternatingMap.neg_one_pow_smul_map_insertNth _ j, h, ← det_mul_coord_eq_det_update,
    det_self, one_mul, coord_apply]
  simp

/-- The determinant in a basis `b` indexed by `Fin 2` of its own vectors, listed as `![b 0, b 1]`,
is `1`: the case `Fin 2` of `Module.Basis.det_self`, in vector notation. -/
theorem det_vecCons_fin_two_self (b : Basis (Fin 2) R M) : b.det ![b 0, b 1] = 1 := by
  have hb : ![b 0, b 1] = ⇑b := by
    ext i
    fin_cases i <;> rfl
  rw [hb, det_self]

/-- The determinant in a basis `b` indexed by `Fin 2` of a pair `![v, w]` is `v₀ w₁ - v₁ w₀` in
the coordinates of `b`. -/
theorem det_vecCons_fin_two (b : Basis (Fin 2) R M) (v w : M) :
    b.det ![v, w] = b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0 := by
  rw [det_apply, Matrix.det_fin_two]
  simp [toMatrix_apply, mul_comm]

/-- **The rank-two Cramer identity.** For a basis `b` indexed by `Fin 2` and vectors `u`, `w`, `v`,
`det_b [u, w] • v = det_b [v, w] • u - det_b [v, u] • w`. When `det_b [u, w]` is a unit, this
expresses `v` in the basis `(u, w)`. -/
theorem det_vecCons_fin_two_smul_eq_sub (b : Basis (Fin 2) R M) (u w v : M) :
    b.det ![u, w] • v = b.det ![v, w] • u - b.det ![v, u] • w := by
  refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
  simp only [det_vecCons_fin_two]
  fin_cases i <;> simp <;> ring

end Module.Basis

namespace TauCeti

variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]

/-- **Expansion of a bordered determinant.** The determinant `det (f j (v i))` bordered by a row `x`
and a column `φ` is `φ x` times the original determinant, minus the sum over `i` of `φ (v i)` times
the determinant in which `x` replaces `v i`. -/
theorem det_cons_cons {p : ℕ} (φ : Module.Dual R F) (f : Fin p → Module.Dual R F)
    (x : F) (v : Fin p → F) :
    (Matrix.of fun i j ↦ (Fin.cons φ f : Fin (p + 1) → Module.Dual R F) j
      ((Fin.cons x v : Fin (p + 1) → F) i)).det =
      φ x * (Matrix.of fun i j ↦ f j (v i)).det -
        ∑ i, (Matrix.of fun l j ↦ f j (Function.update v i x l)).det * φ (v i) := by
  let M : Matrix F (Module.Dual R F) R := Matrix.of fun y g ↦ g y
  -- Rotate the border to the end, where it is a bordered determinant with an adjugate.
  have h := Matrix.det_submatrix_snoc_snoc M v f x φ
  have hrot : M.submatrix (Fin.snoc v x : Fin (p + 1) → F)
      (Fin.snoc f φ : Fin (p + 1) → Module.Dual R F) =
      (M.submatrix (Fin.cons x v : Fin (p + 1) → F)
        (Fin.cons φ f : Fin (p + 1) → Module.Dual R F)).submatrix (finRotate _) (finRotate _) := by
    rw [Fin.snoc_eq_cons_rotate, Fin.snoc_eq_cons_rotate]
    rfl
  rw [hrot, Matrix.det_submatrix_equiv_self, Finset.sum_comm] at h
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
  have hrow : (Matrix.of fun l j ↦ f j (Function.update v i x l)) =
      (M.submatrix v f).updateRow i fun j ↦ f j x := by
    ext l j
    rcases eq_or_ne l i with rfl | hl <;> simp [M, *]
  rw [hrow, Matrix.det_updateRow_eq_dotProduct_adjugate, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [M]; ring

/-- A determinant `det (f j (v i))` bordered by a row `x` and a column `φ` with `f j x = 0` for
all `j` is `φ x` times the original determinant. -/
theorem det_cons_of_apply_eq_zero {p : ℕ} (φ : Module.Dual R F) (f : Fin p → Module.Dual R F)
    (x : F) (v : Fin p → F) (hx : ∀ j, f j x = 0) :
    (Matrix.of fun i j ↦ (Fin.cons φ f : Fin (p + 1) → Module.Dual R F) j
      ((Fin.cons x v : Fin (p + 1) → F) i)).det = φ x * (Matrix.of fun i j ↦ f j (v i)).det := by
  rw [det_cons_cons, sub_eq_self]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [hx], zero_mul]

end TauCeti
