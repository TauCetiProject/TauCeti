/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.EuclideanDomain.Int
-- `TauCeti.coe_sign_mul_coe_sign_of_ne_zero`, used only inside a proof below.
import TauCeti.Data.SignType.Basic
-- `finOneSumEquivFinSucc`, used only inside private declarations below.
import TauCeti.Data.Fin.Sum
-- `dvd_mul_mul_apply`, `dvd_diag_of_dvd_entries` and the minor divisibility of
-- `prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq`, used only inside proofs
-- below.
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
-- `prod_eq_det_of_mul_mul_eq_diagonal`, `exists_SL_mul_mul_eq_of_mul_mul_eq` and
-- `TauCeti.fin_two_eq_of_normalize_eq_of_dvd_of_dvd_of_mul_eq_mul`, used only inside the `2 × 2`
-- classification below.
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence
import TauCeti.Algebra.GCDMonoid.Fin2Tuple
import Mathlib.Data.Int.GCD
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Smith normal form over `ℤ` with special linear transformations

Every square integer matrix with positive determinant can be brought to diagonal form with
positive diagonal entries in which each entry divides the next, using row and column
operations of determinant one:

* `Matrix.exists_smith_normal_form_of_det_pos`: for `A : Matrix (Fin n) (Fin n) ℤ` with
  `0 < A.det` there are `L R : SpecialLinearGroup (Fin n) ℤ` and a positive `d : Fin n → ℤ`,
  monotone under divisibility, with `L * A * R = diagonal d`.
* `Matrix.exists_smith_normal_form_of_det_ne_zero`: without a sign assumption, the same positive
  diagonal is obtained using general-linear transformations.
* `Matrix.smith_normal_form_unique`: two nonnegative chained diagonals in the same
  `GL_n(ℤ)`-equivalence class are equal, so the invariant factors of `A` are well defined.
* `Matrix.invariant_factor_zero_dvd_entries`: the first entry of a chained diagonal form
  divides every entry of `A`. The converse direction, and the general fact both rest on, are
  `Matrix.dvd_diag_of_dvd_entries` and `Matrix.dvd_mul_mul_apply` in
  `TauCeti/LinearAlgebra/Matrix/Divisibility.lean` — neither carries a Smith-normal-form
  hypothesis, so neither lives here.
* `Matrix.associated_invariant_factor_zero_gcd` and `Matrix.invariant_factor_zero_eq_gcd`: hence
  the first entry is an associate of the gcd of the entries of `A`, and equals it once its sign
  is known — so it is readable off the matrix without choosing a factorisation.
* `Matrix.exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff`: consequently a nonsingular `2 × 2`
  integer matrix is determined up to `SL₂(ℤ)`-equivalence by its determinant and the common
  divisors of its entries.
* `Matrix.exists_SL_mul_diagonal_mul_eq_of_det_pos`: a `2 × 2` integer matrix of positive
  determinant is `P * diag(c m, c) * Q` with `P, Q ∈ SL₂(ℤ)` and `0 < c, m`.

`Matrix.exists_mul_mul_eq_diagonal` in
`TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal` diagonalises over a PID with transformations
of unit determinant, allowing singular matrices; this file refines its nonsingular case over `ℤ`
in three ways that the general result does not
give: the transforming matrices have determinant `1` (not merely unit
determinant), the diagonal entries are positive, and successive entries divide each other
(the invariant-factor chain).  The proof first diagonalises using the general theorem,
corrects signs, and then establishes the divisibility chain by repeated Bézout pivot steps
on `2 × 2` blocks.

This is the elementary divisor theorem in the form needed for the theory of Hecke rings of
`GL_n`: it produces the diagonal double coset representatives of Shimura, chapter 3.

Ported from the AINTLIB `LeanModularForms` project (Chris Birkbeck), Apache-2.0, at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`: the diagonalisation and uniqueness half from
[`LeanModularForms/HeckeRIngs/GLn/DiagonalCosets.lean`](https://github.com/CBirkbeck/AINTLIB)
— the pure-matrix part of that file, its Hecke-theoretic part being ported separately on top of
the arithmetic Hecke triple — and the content characterisation from
[`HeckeRIngs/GLn/CongruenceHecke/AtkinLehner.lean`](https://github.com/CBirkbeck/AINTLIB).

## References

* Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §3.2
-/

public section

namespace Matrix

open TauCeti (finOneSumEquivFinSucc finOneSumEquivFinSucc_inr)

variable {n : ℕ}

/-! ## Diagonalisation with special linear transformations -/

/-- The diagonal matrix flipping the sign of the zeroth coordinate. It is an involution of
determinant `-1`, so multiplying by it reverses the sign of a determinant without disturbing the
`SL`/`GL` bookkeeping elsewhere. -/
private def coordFlip (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℤ :=
  diagonal (Function.update 1 0 (-1))

private lemma det_coordFlip (n : ℕ) [NeZero n] : (coordFlip n).det = -1 := by
  rw [coordFlip, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ 0)]; simp

private lemma coordFlip_mul_self (n : ℕ) [NeZero n] : coordFlip n * coordFlip n = 1 := by
  rw [coordFlip, diagonal_mul_diagonal]; ext i j
  simp only [diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; by_cases hi : i = 0 <;> simp [hi]
  · simp [h]

/-- Given `L * A * Q = diag(d)` with `d` positive and `det(L) * det(Q) = 1`, produce
`SL_n(ℤ)` matrices `L', Q'` with `L' * A * Q' = diag(d)`. When both determinants are
already `+1` the original matrices work; when both are `-1` a coordinate-flip corrects
the signs. -/
private lemma sign_correct_unit_transform (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (L_mat Q_mat : Matrix (Fin n) (Fin n) ℤ)
    (hL_eq : L_mat * A * Q_mat = diagonal d) (hLQ_one : L_mat.det * Q_mat.det = 1) :
    ∃ (L R : SpecialLinearGroup (Fin n) ℤ),
      (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) =
      diagonal d := by
  have hL_unit : IsUnit L_mat.det := IsUnit.of_mul_eq_one _ hLQ_one
  have hQ_unit : IsUnit Q_mat.det :=
    IsUnit.of_mul_eq_one _ ((mul_comm Q_mat.det L_mat.det).trans hLQ_one)
  rcases Int.isUnit_iff.mp hL_unit with hLd | hLd <;>
    rcases Int.isUnit_iff.mp hQ_unit with hQd | hQd
  · exact ⟨⟨L_mat, hLd⟩, ⟨Q_mat, hQd⟩, hL_eq⟩
  · exfalso; nlinarith [hLQ_one]
  · exfalso; nlinarith [hLQ_one]
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [det_isEmpty] at hLd
      · exact hn
    have : NeZero n := ⟨by omega⟩
    have hflip_det : (coordFlip n).det = -1 := det_coordFlip n
    have hflip_sq : coordFlip n * coordFlip n = 1 := coordFlip_mul_self n
    have hflip_diag :
        coordFlip n * diagonal d * coordFlip n = diagonal d := by
      have hcomm : coordFlip n * diagonal d = diagonal d * coordFlip n := by
        rw [coordFlip, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i
        simp only [Function.update_apply]; by_cases hi : i = 0 <;> simp [hi, mul_comm]
      rw [hcomm, mul_assoc, hflip_sq, mul_one]
    have hflip_L_det : (coordFlip n * L_mat).det = 1 := by
      rw [det_mul, hflip_det, hLd]; norm_num
    have hflip_Q_det : (Q_mat * coordFlip n).det = 1 := by
      rw [det_mul, hQd, hflip_det]; norm_num
    refine ⟨⟨coordFlip n * L_mat, hflip_L_det⟩, ⟨Q_mat * coordFlip n, hflip_Q_det⟩, ?_⟩
    -- reassociate so the flip conjugation surrounds the diagonalised core
    rw [show coordFlip n * L_mat * A * (Q_mat * coordFlip n) =
        coordFlip n * (L_mat * A * Q_mat) * coordFlip n from by
      simp only [mul_assoc], hL_eq, hflip_diag]

/-- **A diagonal matrix with nonzero entries in a strictly ordered commutative ring splits as a
self-inverse matrix of unit determinant times a positive diagonal.** -/
private lemma exists_involution_isUnit_det_mul_diagonal_pos {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {a : ι → R}
    (ha_ne : ∀ i, a i ≠ 0) :
    ∃ (s : Matrix ι ι R) (d : ι → R), (∀ i, 0 < d i) ∧ s * s = 1 ∧
      IsUnit s.det ∧ diagonal a = s * diagonal d := by
  set sv := fun i ↦ ((SignType.sign (a i) : SignType) : R)
  have hss : diagonal sv * diagonal sv = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    ext i
    exact TauCeti.coe_sign_mul_coe_sign_of_ne_zero (ha_ne i)
  refine ⟨diagonal sv, fun i ↦ |a i|, fun i ↦ abs_pos.mpr (ha_ne i), hss,
    isUnit_det_of_right_inverse hss, ?_⟩
  · rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact (sign_mul_abs (a i)).symm

/-- Refine a unit-determinant diagonalization `P * A * Q = diag a` (with `a i ≠ 0`) of a
positive-determinant matrix to an `SL_n(ℤ)`-diagonalization with the positive diagonal `|a|`:
absorb the signs of `a` into a diagonal `±1` matrix, then sign-correct the unit factors. -/
private lemma exists_SL_diagonal_of_unit_diagonalization (A P Q : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n → ℤ) (hdet : 0 < A.det) (ha_ne : ∀ i, a i ≠ 0) (hP_unit : IsUnit P.det)
    (hQ_unit : IsUnit Q.det) (hdiag : P * A * Q = diagonal a) :
    ∃ (d : Fin n → ℤ) (_ : ∀ i, 0 < d i), ∃ (L R : SpecialLinearGroup (Fin n) ℤ),
      (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) =
      diagonal d := by
  obtain ⟨s, d, hd_pos, hss, hs_det_unit, h_sd⟩ :=
    exists_involution_isUnit_det_mul_diagonal_pos ha_ne
  set L_mat := s * P with hL_def
  have hL_eq : L_mat * A * Q = diagonal d := by
    calc L_mat * A * Q
        = s * (P * A * Q) := by rw [hL_def]; simp only [mul_assoc]
      _ = s * diagonal a := by rw [hdiag]
      _ = s * (s * diagonal d) := by rw [h_sd]
      _ = (s * s) * diagonal d := by rw [mul_assoc]
      _ = diagonal d := by rw [hss, one_mul]
  have hL_unit : IsUnit L_mat.det := by
    rw [hL_def, det_mul]; exact IsUnit.mul hs_det_unit hP_unit
  have hLQ_one : L_mat.det * Q.det = 1 := by
    have h_prod : L_mat.det * A.det * Q.det = ∏ i, d i := by
      rw [← det_mul, ← det_mul, hL_eq, det_diagonal]
    rcases Int.isUnit_iff.mp (IsUnit.mul hL_unit hQ_unit) with hone | hneg
    · exact hone
    · exfalso
      have hmul_eq : L_mat.det * Q.det * A.det = ∏ i, d i := by
        rw [mul_right_comm]; exact h_prod
      rw [hneg] at hmul_eq
      have hprod_pos : (0 : ℤ) < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd_pos i
      nlinarith
  exact ⟨d, hd_pos, sign_correct_unit_transform A d L_mat Q hL_eq hLQ_one⟩

/-- Every integer matrix with positive determinant is `SL_n(ℤ)`-equivalent to a positive
diagonal. -/
private theorem exists_diagonal_of_det_pos (A : Matrix (Fin n) (Fin n) ℤ) (hdet : 0 < A.det) :
    ∃ (d : Fin n → ℤ) (_ : ∀ i, 0 < d i), ∃ (L R : SpecialLinearGroup (Fin n) ℤ),
      (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) =
      diagonal d := by
  obtain ⟨P, Q, a, hP_unit, hQ_unit, hdiag⟩ :=
    exists_mul_mul_eq_diagonal A
  have ha_ne : ∀ i, a i ≠ 0 := by
    have hprod : P.det * A.det * Q.det = ∏ i, a i := by
      rw [← det_mul, ← det_mul, hdiag, det_diagonal]
    have hne : ∏ i, a i ≠ 0 :=
      hprod ▸ mul_ne_zero (mul_ne_zero hP_unit.ne_zero hdet.ne') hQ_unit.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
  exact exists_SL_diagonal_of_unit_diagonalization A P Q a hdet ha_ne hP_unit hQ_unit hdiag

/-! ## The divisibility chain

Bézout pivot steps on `2 × 2` blocks replace a pair of diagonal entries `a, b` by
`gcd a b` and `(a / g) * (b / g) * g`, strictly decreasing the head entry unless it already
divides `b`.  Iterating produces a diagonal in which each entry divides the next. -/

private noncomputable def finEquivSum (k : ℕ) : Fin (k + 2) ≃ Fin 2 ⊕ Fin k :=
  (Fin.castOrderIso (by omega : k + 2 = 2 + k)).toEquiv.trans finSumFinEquiv.symm

private lemma gcd_2x2_det_L (a b : ℤ) (ha : 0 < a) :
    let g : ℤ := ↑(a.gcd b); let s := a.gcdA b; let t := a.gcdB b
    (!![s, t; -(b / g), a / g] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  simp only [det_fin_two_of, mul_neg, sub_neg_eq_add]
  have hg_pos : (0 : ℤ) < ↑(a.gcd b) := by positivity
  suffices h : (a.gcdA b * (a / ↑(a.gcd b)) + a.gcdB b * (b / ↑(a.gcd b))) * ↑(a.gcd b) =
      1 * ↑(a.gcd b) from mul_right_cancel₀ (ne_of_gt hg_pos) h
  rw [one_mul]
  calc (a.gcdA b * (a / ↑(a.gcd b)) + a.gcdB b * (b / ↑(a.gcd b))) * ↑(a.gcd b)
      = a.gcdA b * (a / ↑(a.gcd b) * ↑(a.gcd b)) +
        a.gcdB b * (b / ↑(a.gcd b) * ↑(a.gcd b)) := by ring
    _ = a.gcdA b * a + a.gcdB b * b := by
        rw [Int.ediv_mul_cancel (Int.gcd_dvd_left a b),
          Int.ediv_mul_cancel (Int.gcd_dvd_right a b)]
    _ = a * a.gcdA b + b * a.gcdB b := by ring
    _ = ↑(a.gcd b) := (Int.gcd_eq_gcd_ab a b).symm

private lemma gcd_2x2_det_R (a b : ℤ) :
    let g : ℤ := ↑(a.gcd b); let t := a.gcdB b; let q := b / g
    (!![(1 : ℤ), -(t * q); 1, 1 - t * q] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  simp [det_fin_two]

private lemma gcd_2x2_mul (a b : ℤ) :
    let g : ℤ := ↑(a.gcd b); let s := a.gcdA b; let t := a.gcdB b
    let p := a / g; let q := b / g
    !![s, t; -q, p] * !![a, (0 : ℤ); 0, b] * !![1, -(t * q); 1, 1 - t * q] =
    (!![g, 0; 0, p * q * g] : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro g s t p q
  have hpg : p * g = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hqg : q * g = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have hbez : s * a + t * b = g := by linarith [Int.gcd_eq_gcd_ab a b]
  have h1 : !![s, t; -q, p] * (!![a, (0 : ℤ); 0, b] : Matrix (Fin 2) (Fin 2) ℤ) =
      !![s * a, t * b; -(q * a), p * b] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two, mul_zero, add_zero,
        zero_add, neg_mul]
  rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two, mul_one, mul_neg,
      neg_mul, neg_neg]
  · linarith
  · have key : -(s * a * (t * q)) + t * b * (1 - t * q) =
        (1 - (s * p + t * q)) * (t * q * g) := by rw [← hpg, ← hqg]; ring
    rw [key]
    have h2 : (1 - (s * p + t * q)) * g = 0 := by
      have : (s * p + t * q) * g = g := by
        calc (s * p + t * q) * g = s * (p * g) + t * (q * g) := by ring
          _ = s * a + t * b := by rw [hpg, hqg]
          _ = g := hbez
      linarith
    calc (1 - (s * p + t * q)) * (t * q * g) =
          t * q * ((1 - (s * p + t * q)) * g) := by ring
      _ = t * q * 0 := by rw [h2]
      _ = 0 := by ring
  · rw [← hpg, ← hqg]; ring
  · rw [← hpg, ← hqg]; ring

private lemma gcd_natAbs_le_left (a b : ℤ) (ha : 0 < a) :
    (↑(a.gcd b) : ℤ).natAbs ≤ a.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt ha))
    (Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left a b))

private lemma gcd_natAbs_lt_left_of_not_dvd (a b : ℤ) (ha : 0 < a) (hndvd : ¬ a ∣ b) :
    (↑(a.gcd b) : ℤ).natAbs < a.natAbs :=
  lt_of_le_of_ne (gcd_natAbs_le_left a b ha) (fun heq ↦ hndvd (by
    have h1 : (↑(a.gcd b) : ℤ).natAbs = a.gcd b := by simp
    have h2 : a.gcd b = a.natAbs := by omega
    exact Int.natAbs_dvd_natAbs.mp (h2 ▸ Nat.gcd_dvd_right a.natAbs b.natAbs)))

/-- Embedding a `2 × 2` left/right multiplication into `Fin (k + 2)` via an equivalence `e`:
the block matrices `(fromBlocks L22 0 0 1).submatrix e e` act on `diagonal d` exactly as `L22`,
`R22` act on the `2 × 2` head block (selected by `e.symm ∘ inl`), leaving the tail untouched. -/
private lemma blockEmbed_mul_diagonal_eq (k : ℕ) (e : Fin (k + 2) ≃ Fin 2 ⊕ Fin k)
    (d d' : Fin (k + 2) → ℤ) (L22 R22 H H' : Matrix (Fin 2) (Fin 2) ℤ)
    (hH : diagonal (fun i : Fin 2 ↦ (d ∘ e.symm) (Sum.inl i)) = H)
    (hH' : diagonal (fun i : Fin 2 ↦ (d' ∘ e.symm) (Sum.inl i)) = H')
    (hmul : L22 * H * R22 = H')
    (htail : ∀ i : Fin k, (d' ∘ e.symm) (Sum.inr i) = (d ∘ e.symm) (Sum.inr i)) :
    ((fromBlocks L22 0 0 (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix e e) * diagonal d *
      ((fromBlocks R22 0 0 (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix e e) =
    diagonal d' := by
  have hsub : ∀ f : Fin (k + 2) → ℤ,
      (diagonal (f ∘ e.symm)).submatrix e e = diagonal f := fun f ↦ by
    simp [Function.comp_def]
  -- re-express the diagonal through the reindexing, via the named identity `hsub`
  rw [show diagonal d = (diagonal (d ∘ e.symm)).submatrix e e from (hsub d).symm]
  simp only [submatrix_mul_equiv]
  -- re-express the target diagonal through the same reindexing
  rw [show diagonal d' = (diagonal (d' ∘ e.symm)).submatrix e e from (hsub d').symm]
  congr 1
  have hdecomp : ∀ f : Fin (k + 2) → ℤ, diagonal (f ∘ e.symm) =
      fromBlocks (diagonal (fun i : Fin 2 ↦ (f ∘ e.symm) (Sum.inl i)))
        0 0 (diagonal (fun i : Fin k ↦ (f ∘ e.symm) (Sum.inr i))) := by
    intro f
    rw [fromBlocks_diagonal]
    congr 1
    funext x
    cases x <;> rfl
  rw [hdecomp d, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, one_mul]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one]
  rw [hdecomp d']; congr 1
  · rw [hH, hmul, hH']
  · congr 1; ext i; exact (htail i).symm

/-- The pivot step on positions `0` and `j₁` (chosen by an equivalence `e` sending
`0 ↦ inl 0`, `j₁ ↦ inl 1`): conjugating `diagonal d` by the embedded Bézout matrices replaces the
entries `a = d 0`, `b = d j₁` by `gcd a b` and `(a/g)(b/g)g`, leaving all other entries fixed. -/
private lemma gcd_step_matrix_eq (k : ℕ) (e : Fin (k + 2) ≃ Fin 2 ⊕ Fin k) (j₁ : Fin (k + 2))
    (d d' : Fin (k + 2) → ℤ) (a b : ℤ) (hda : d (0 : Fin (k + 2)) = a) (hdb : d j₁ = b)
    (hd'0 : d' (0 : Fin (k + 2)) = ↑(a.gcd b))
    (hd'j : d' j₁ = (a / ↑(a.gcd b)) * (b / ↑(a.gcd b)) * ↑(a.gcd b))
    (hrest : ∀ i, i ≠ (0 : Fin (k + 2)) → i ≠ j₁ → d' i = d i)
    (he0 : e.symm (Sum.inl (0 : Fin 2)) = (0 : Fin (k + 2)))
    (he1 : e.symm (Sum.inl (1 : Fin 2)) = j₁)
    (hinr0 : ∀ i : Fin k, e.symm (Sum.inr i) ≠ (0 : Fin (k + 2)))
    (hinrj : ∀ i : Fin k, e.symm (Sum.inr i) ≠ j₁) :
    ((fromBlocks !![a.gcdA b, a.gcdB b; -(b / ↑(a.gcd b)), a / ↑(a.gcd b)] 0 0
        (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix e e) * diagonal d *
      ((fromBlocks !![(1 : ℤ), -(a.gcdB b * (b / ↑(a.gcd b)));
        1, 1 - a.gcdB b * (b / ↑(a.gcd b))] 0 0 (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix e e) =
    diagonal d' := by
  have hH : diagonal (fun i : Fin 2 ↦ (d ∘ e.symm) (Sum.inl i)) =
      !![a, (0 : ℤ); 0, b] := by
    ext i m; fin_cases i <;> fin_cases m <;> simp [Function.comp, he0, he1, hda, hdb]
  have hH' : diagonal (fun i : Fin 2 ↦ (d' ∘ e.symm) (Sum.inl i)) =
      !![↑(a.gcd b), (0 : ℤ); 0, (a / ↑(a.gcd b)) * (b / ↑(a.gcd b)) * ↑(a.gcd b)] := by
    ext i m; fin_cases i <;> fin_cases m <;> simp [Function.comp, he0, he1, hd'0, hd'j]
  exact blockEmbed_mul_diagonal_eq k e d d' _ _ _ _ hH hH' (gcd_2x2_mul a b)
    (fun i ↦ by simp only [Function.comp]; exact hrest _ (hinr0 i) (hinrj i))

private noncomputable def genEquiv (k : ℕ) (j : Fin (k + 2)) (_hj : j.val ≠ 0) :
    Fin (k + 2) ≃ Fin 2 ⊕ Fin k :=
  (Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) j).trans (finEquivSum k)

private lemma genEquiv_zero (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    genEquiv k j hj ⟨0, by omega⟩ = Sum.inl ⟨0, by omega⟩ := by
  simp only [genEquiv, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by intro h; simp at h) (fun h ↦ hj (by rw [← h]))]
  -- the swap fixes `0`, so the composite reduces to `finEquivSum k` definitionally
  show finEquivSum k ⟨0, by omega⟩ = _
  unfold finEquivSum; simp [Equiv.trans_apply, Fin.castOrderIso]; rfl

private lemma genEquiv_j (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    genEquiv k j hj j = Sum.inl ⟨1, by omega⟩ := by
  simp only [genEquiv, Equiv.trans_apply, Equiv.swap_apply_right]
  -- the swap sends `j` to `⟨1, _⟩`, so the composite reduces to `finEquivSum k`
  change finEquivSum k ⟨1, by omega⟩ = _; unfold finEquivSum
  simp [Equiv.trans_apply, Fin.castOrderIso]; rfl

private lemma genEquiv_symm_inl0 (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    (genEquiv k j hj).symm (Sum.inl (0 : Fin 2)) = (0 : Fin (k + 2)) :=
  (genEquiv k j hj).symm_apply_eq.mpr (genEquiv_zero k j hj).symm

private lemma genEquiv_symm_inl1 (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    (genEquiv k j hj).symm (Sum.inl (1 : Fin 2)) = j :=
  (genEquiv k j hj).symm_apply_eq.mpr (genEquiv_j k j hj).symm

private lemma genEquiv_symm_inr_ne_zero (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) (i : Fin k) :
    (genEquiv k j hj).symm (Sum.inr i) ≠ ⟨0, by omega⟩ := fun h ↦ by
  have := Equiv.apply_symm_apply (genEquiv k j hj) (Sum.inr i)
  rw [h, genEquiv_zero] at this; nomatch this

private lemma genEquiv_symm_inr_ne_j (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) (i : Fin k) :
    (genEquiv k j hj).symm (Sum.inr i) ≠ j := fun h ↦ by
  have := Equiv.apply_symm_apply (genEquiv k j hj) (Sum.inr i)
  rw [h, genEquiv_j] at this; nomatch this

private lemma gcd_step_general (k : ℕ) (d : Fin (k + 2) → ℤ) (hd : ∀ i, 0 < d i)
    (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    let a := d ⟨0, by omega⟩; let b := d j; let g : ℤ := ↑(a.gcd b)
    ∃ (L R : SpecialLinearGroup (Fin (k + 2)) ℤ) (d' : Fin (k + 2) → ℤ),
      (∀ i, 0 < d' i) ∧ d' ⟨0, by omega⟩ = g ∧
      (∀ i, i ≠ ⟨0, by omega⟩ → i ≠ j → d' i = d i) ∧
      (g.natAbs ≤ a.natAbs) ∧ (¬(a ∣ b) → g.natAbs < a.natAbs) ∧
      (L : Matrix _ _ ℤ) * diagonal d * (R : Matrix _ _ ℤ) = diagonal d' := by
  intro a b g
  set e := genEquiv k j hj
  set p := a / g; set q := b / g
  set d' : Fin (k + 2) → ℤ := fun i ↦
    if i = (0 : Fin (k + 2)) then g else if i = j then p * q * g else d i
  have ha : 0 < a := hd ⟨0, by omega⟩; have hb : 0 < b := hd j
  have hg_pos : (0 : ℤ) < g :=
    Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt ha)))
  have hp_pos : 0 < p := Int.ediv_pos_of_pos_of_dvd ha (le_of_lt hg_pos) (Int.gcd_dvd_left a b)
  have hq_pos : 0 < q := Int.ediv_pos_of_pos_of_dvd hb (le_of_lt hg_pos) (Int.gcd_dvd_right a b)
  have hd'_pos : ∀ i, 0 < d' i := fun i ↦ by
    simp only [d']; split_ifs <;> [exact hg_pos; positivity; exact hd i]
  set L22 := !![a.gcdA b, a.gcdB b; -(b / g), a / g]
  set R22 := !![(1 : ℤ), -(a.gcdB b * (b / g)); 1, 1 - a.gcdB b * (b / g)]
  set L_big : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
    (fromBlocks L22 0 0 (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix e e
  set R_big : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
    (fromBlocks R22 0 0 (1 : Matrix (Fin k) (Fin k) ℤ)).submatrix e e
  have hL_det_big : L_big.det = 1 := by
    simp only [L_big]; rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one,
      gcd_2x2_det_L a b ha]
  have hR_det_big : R_big.det = 1 := by
    simp only [R_big]; rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one,
      gcd_2x2_det_R a b]
  refine ⟨⟨L_big, hL_det_big⟩, ⟨R_big, hR_det_big⟩, d', hd'_pos,
    by simp [d'], ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    simp only [d']; rw [ite_eq_right (show i ≠ (0 : Fin (k + 2)) from hi1), ite_eq_right hi2]
  · exact gcd_natAbs_le_left a b ha
  · exact gcd_natAbs_lt_left_of_not_dvd a b ha
  -- definitional: the values of the constructed `SL` elements are `L_big` and `R_big`
  · change L_big * diagonal d * R_big = diagonal d'
    refine gcd_step_matrix_eq k e j d d' a b rfl rfl rfl ?_ ?_
      (by simp only [e]; exact genEquiv_symm_inl0 k j hj)
      (by simp only [e]; exact genEquiv_symm_inl1 k j hj)
      (fun i ↦ by simp only [e]; exact genEquiv_symm_inr_ne_zero k j hj i)
      (fun i ↦ by simp only [e]; exact genEquiv_symm_inr_ne_j k j hj i)
    -- definitional: unfold the local abbreviation `d'` at the pivot index
    · change (if j = (0 : Fin (k + 2)) then g else if j = j then p * q * g else d j) = _
      rw [ite_eq_right (fun h ↦ hj (by rw [h]; rfl)), ite_eq_left rfl]
    · intro i hi0 hij; simp only [d', ite_eq_right hi0, ite_eq_right hij]

/-- **A diagonal reindexed by the head-tail splitting is the block diagonal of its head entry and
its tail.** Under `finOneSumEquivFinSucc k`, the diagonal matrix of `f` is the block diagonal with
the `1 × 1` block `f 0` and the tail block `fun i ↦ f (i + 1)`. -/
private lemma diagonal_comp_finOneSumEquivFinSucc {α : Type*} [Zero α] {k : ℕ}
    (f : Fin (k + 1) → α) :
    diagonal (f ∘ finOneSumEquivFinSucc k) =
      fromBlocks (diagonal (fun _ : Fin 1 ↦ f 0)) 0 0
        (diagonal (fun i : Fin k ↦ f ⟨i.val + 1, by omega⟩)) := by
  rw [fromBlocks_diagonal]
  congr 1
  funext x
  cases x with
  | inl i => simp
  | inr i =>
    rw [Function.comp_apply, finOneSumEquivFinSucc_inr, Sum.elim_inr]
    exact congrArg f (Fin.ext (Fin.val_succ i))

private lemma make_first_divide_all (k : ℕ) (d : Fin (k + 2) → ℤ) (hd : ∀ i, 0 < d i) :
    ∃ (d' : Fin (k + 2) → ℤ) (_ : ∀ i, 0 < d' i) (_ : ∀ j, d' (0 : Fin (k + 2)) ∣ d' j),
    ∃ (L R : SpecialLinearGroup (Fin (k + 2)) ℤ),
      (L : Matrix _ _ ℤ) * diagonal d * (R : Matrix _ _ ℤ) = diagonal d' := by
  have ha_pos : 0 < d (0 : Fin (k + 2)) := hd 0
  obtain ⟨N, hN⟩ : ∃ N, (d (0 : Fin (k + 2))).natAbs = N := ⟨_, rfl⟩
  revert d hd ha_pos
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro d hd _ hN
    by_cases hall : ∀ j, d (0 : Fin (k + 2)) ∣ d j
    · exact ⟨d, hd, hall, 1, 1, by simp⟩
    · push Not at hall
      obtain ⟨j, hj_ndvd⟩ := hall
      have hj_ne : j.val ≠ 0 := fun h ↦ hj_ndvd ((Fin.ext h : j = 0) ▸ dvd_refl _)
      obtain ⟨L₁, R₁, d₁, hd₁_pos, hd₁_zero, _, _, hlt, hmul₁⟩ :=
        gcd_step_general k d hd j hj_ne
      have hN₁ : (d₁ (0 : Fin (k + 2))).natAbs < N := by
        -- definitional: the literal `0` and the constructor `⟨0, _⟩` coincide in `Fin (k + 2)`
        rw [show d₁ (0 : Fin (k + 2)) = d₁ ⟨0, by omega⟩ from rfl, hd₁_zero, ← hN]
        exact hlt hj_ndvd
      obtain ⟨d₂, hd₂_pos, hd₂_div, L₂, R₂, hmul₂⟩ :=
        ih _ hN₁ d₁ hd₁_pos (hd₁_pos 0) rfl
      refine ⟨d₂, hd₂_pos, hd₂_div, L₂ * L₁, R₁ * R₂, ?_⟩
      simp only [SpecialLinearGroup.coe_mul]
      -- reassociate to expose `L₁ * diagonal d * R₁`, the shape `hmul₁` rewrites
      rw [show ((L₂ : Matrix _ _ ℤ) * (L₁ : Matrix _ _ ℤ)) * diagonal d *
        ((R₁ : Matrix _ _ ℤ) * (R₂ : Matrix _ _ ℤ)) = (L₂ : Matrix _ _ ℤ) *
        ((L₁ : Matrix _ _ ℤ) * diagonal d * (R₁ : Matrix _ _ ℤ)) * (R₂ : Matrix _ _ ℤ)
        by simp [mul_assoc], hmul₁, hmul₂]

private noncomputable def slSuccEmbed {k : ℕ} (M : SpecialLinearGroup (Fin (k + 1)) ℤ) :
    SpecialLinearGroup (Fin (k + 2)) ℤ := by
  let e := (finOneSumEquivFinSucc (k + 1)).symm
  refine ⟨(fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)).submatrix e e, ?_⟩
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul, M.prop]

private lemma slSuccEmbed_mul_diagonal (k : ℕ) (d : Fin (k + 2) → ℤ)
    (L R : SpecialLinearGroup (Fin (k + 1)) ℤ) (d'_tail : Fin (k + 1) → ℤ) (hmul :
    (L : Matrix _ _ ℤ) * diagonal (fun i : Fin (k + 1) ↦ d ⟨i.val + 1, by omega⟩) *
    (R : Matrix _ _ ℤ) = diagonal d'_tail) :
    let d_out : Fin (k + 2) → ℤ := fun i ↦
      if i = (0 : Fin (k + 2)) then d 0 else d'_tail ⟨i.val - 1, by omega⟩
    (slSuccEmbed L : Matrix _ _ ℤ) * diagonal d *
      (slSuccEmbed R : Matrix _ _ ℤ) = diagonal d_out := by
  intro d_out
  -- no `set` for the splitting: `diagonal_comp_finOneSumEquivFinSucc` spells it out
  have hsub : ∀ f : Fin (k + 2) → ℤ,
      (diagonal (f ∘ finOneSumEquivFinSucc (k + 1))).submatrix
        (finOneSumEquivFinSucc (k + 1)).symm (finOneSumEquivFinSucc (k + 1)).symm =
        diagonal f := fun f ↦ by
    simp [Function.comp_def]
  -- re-express the diagonal through the reindexing, via the named identity `hsub`
  rw [show diagonal d =
      (diagonal (d ∘ finOneSumEquivFinSucc (k + 1))).submatrix
        (finOneSumEquivFinSucc (k + 1)).symm (finOneSumEquivFinSucc (k + 1)).symm
      from (hsub d).symm]
  -- definitional: `slSuccEmbed` is the embedded block matrix
  change (fromBlocks 1 0 0 (L : Matrix _ _ ℤ)).submatrix
      (finOneSumEquivFinSucc (k + 1)).symm (finOneSumEquivFinSucc (k + 1)).symm *
    (diagonal (d ∘ finOneSumEquivFinSucc (k + 1))).submatrix
      (finOneSumEquivFinSucc (k + 1)).symm (finOneSumEquivFinSucc (k + 1)).symm *
    (fromBlocks 1 0 0 (R : Matrix _ _ ℤ)).submatrix
      (finOneSumEquivFinSucc (k + 1)).symm (finOneSumEquivFinSucc (k + 1)).symm = _
  simp only [submatrix_mul_equiv]
  rw [diagonal_comp_finOneSumEquivFinSucc d]
  rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    one_mul]
  rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_one]
  -- re-express the output diagonal through the reindexing before comparing blocks
  rw [show diagonal d_out =
      (diagonal (d_out ∘ finOneSumEquivFinSucc (k + 1))).submatrix
        (finOneSumEquivFinSucc (k + 1)).symm (finOneSumEquivFinSucc (k + 1)).symm
      from (hsub d_out).symm]; congr 1
  have h_out_decomp : diagonal (d_out ∘ finOneSumEquivFinSucc (k + 1)) =
      fromBlocks (diagonal (fun _ : Fin 1 ↦ d 0)) 0 0 (diagonal d'_tail) := by
    rw [diagonal_comp_finOneSumEquivFinSucc d_out]
    have h0 : d_out 0 = d 0 := by simp [d_out]
    have htail : (fun i : Fin (k + 1) ↦ d_out ⟨i.val + 1, by omega⟩) = d'_tail := by
      funext i; simp [d_out]
    rw [h0, htail]
  rw [h_out_decomp, hmul]

/-- Prepending a head entry `c` that divides every entry of `d_tail'` to a divisibility chain
again yields a divisibility chain: the head step is `c ∣ d_tail' 0`, the later steps are the
tail chain. -/
private lemma divChain_prepend (k : ℕ) (c : ℤ) (d_tail' : Fin (k + 1) → ℤ)
    (hc : ∀ i, c ∣ d_tail' i)
    (htail : ∀ (i : ℕ) (hi : i + 1 < k + 1), d_tail' ⟨i, by omega⟩ ∣ d_tail' ⟨i + 1, hi⟩)
    (i : ℕ) (hi : i + 1 < k + 2) :
    (if (⟨i, by omega⟩ : Fin (k + 2)) = 0 then c else d_tail' ⟨i - 1, by omega⟩) ∣
    (if (⟨i + 1, hi⟩ : Fin (k + 2)) = 0 then c else d_tail' ⟨i + 1 - 1, by omega⟩) := by
  cases i with
  | zero =>
    -- definitional: the constructor `⟨0, _⟩` is the literal `0` in `Fin (k + 2)`
    rw [ite_eq_left (show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl),
      ite_eq_right (show (⟨1, hi⟩ : Fin (k + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp))]
    exact hc ⟨0, by omega⟩
  | succ i =>
    rw [ite_eq_right (show (⟨i + 1, by omega⟩ : Fin (k + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp)),
      ite_eq_right (show (⟨i + 2, hi⟩ : Fin (k + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp))]
    -- definitional: `i + 1 - 1` reduces to `i`
    change d_tail' ⟨i, by omega⟩ ∣ d_tail' ⟨i + 1, by omega⟩
    exact htail i (by omega)

/-- Assuming the divisibility-chain normalisation in dimension `k + 1`, every positive diagonal of
length `k + 2` is `SL`-equivalent to a positive diagonal in divisibility-chain form. -/
private lemma exists_divChain_of_pos_diagonal_succ {k : ℕ}
    (ih : ∀ d : Fin (k + 1) → ℤ, (∀ i, 0 < d i) →
      ∃ (d' : Fin (k + 1) → ℤ) (_ : ∀ i, 0 < d' i)
        (_ : ∀ (i : ℕ) (hi : i + 1 < k + 1), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
      ∃ (L R : SpecialLinearGroup (Fin (k + 1)) ℤ),
        (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) * diagonal d *
          (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) = diagonal d')
    (d : Fin (k + 2) → ℤ) (hd : ∀ i, 0 < d i) :
      ∃ (d' : Fin (k + 2) → ℤ) (_ : ∀ i, 0 < d' i)
        (_ : ∀ (i : ℕ) (hi : i + 1 < k + 2), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
      ∃ (L R : SpecialLinearGroup (Fin (k + 2)) ℤ),
        (L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ) * diagonal d *
          (R : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ) = diagonal d' := by
  obtain ⟨d₁, hd₁_pos, hd₁_div, L₁, R₁, hmul₁⟩ := make_first_divide_all k d hd
  obtain ⟨d_tail', hd_tail'_pos, hd_tail'_chain, L_tail, R_tail, hmul_tail⟩ :=
    ih (fun i : Fin (k + 1) ↦ d₁ ⟨i.val + 1, by omega⟩)
      (fun i ↦ hd₁_pos ⟨i.val + 1, by omega⟩)
  set d₂ : Fin (k + 2) → ℤ := fun i ↦
    if i = (0 : Fin (k + 2)) then d₁ 0
    else d_tail' ⟨i.val - 1, by omega⟩
  have hd₂_pos : ∀ i, 0 < d₂ i := by
    intro i; simp only [d₂]; split_ifs <;> [exact hd₁_pos 0; exact hd_tail'_pos _]
  have hd₂_chain : ∀ (i : ℕ) (hi : i + 1 < k + 2),
      d₂ ⟨i, by omega⟩ ∣ d₂ ⟨i + 1, hi⟩ :=
    divChain_prepend k (d₁ 0) d_tail'
      (fun i ↦ dvd_diag_of_dvd_entries
        (diagonal fun i : Fin (k + 1) ↦ d₁ ⟨i.val + 1, by omega⟩) (d₁ 0) d_tail'
        (L_tail : Matrix _ _ ℤ) (R_tail : Matrix _ _ ℤ) hmul_tail
        (fun p q ↦ by
          rcases eq_or_ne p q with rfl | hpq
          · simpa using hd₁_div ⟨p.val + 1, by omega⟩
          · simp [diagonal_apply_ne _ hpq]) i) hd_tail'_chain
  refine ⟨d₂, hd₂_pos, hd₂_chain, slSuccEmbed L_tail * L₁, R₁ * slSuccEmbed R_tail, ?_⟩
  simp only [SpecialLinearGroup.coe_mul]
  -- reassociate to expose `L₁ * diagonal d * R₁`, the shape `hmul₁` rewrites
  rw [show ((slSuccEmbed L_tail : Matrix _ _ ℤ) * (L₁ : Matrix _ _ ℤ)) * diagonal d *
    ((R₁ : Matrix _ _ ℤ) * (slSuccEmbed R_tail : Matrix _ _ ℤ)) =
    (slSuccEmbed L_tail : Matrix _ _ ℤ) * ((L₁ : Matrix _ _ ℤ) * diagonal d *
    (R₁ : Matrix _ _ ℤ)) * (slSuccEmbed R_tail : Matrix _ _ ℤ)
    by simp [mul_assoc], hmul₁,
    slSuccEmbed_mul_diagonal k d₁ L_tail R_tail d_tail' hmul_tail]

private lemma exists_divChain_of_pos_diagonal (d : Fin n → ℤ) (hd : ∀ i, 0 < d i) :
    ∃ (d' : Fin n → ℤ) (_ : ∀ i, 0 < d' i)
      (_ : ∀ (i : ℕ) (hi : i + 1 < n), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
    ∃ (L R : SpecialLinearGroup (Fin n) ℤ),
      (L : Matrix (Fin n) (Fin n) ℤ) * diagonal d *
        (R : Matrix (Fin n) (Fin n) ℤ) = diagonal d' := by
  suffices h : ∀ (m : ℕ) (d : Fin m → ℤ), (∀ i, 0 < d i) →
    ∃ (d' : Fin m → ℤ) (_ : ∀ i, 0 < d' i)
      (_ : ∀ (i : ℕ) (hi : i + 1 < m), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
    ∃ (L R : SpecialLinearGroup (Fin m) ℤ),
      (L : Matrix (Fin m) (Fin m) ℤ) * diagonal d *
        (R : Matrix (Fin m) (Fin m) ℤ) = diagonal d' from h n d hd
  intro m
  induction m with
  | zero => exact fun d hd ↦ ⟨d, hd, fun i hi ↦ by omega, 1, 1, by simp⟩
  | succ m ih =>
    cases m with
    | zero => exact fun d hd ↦ ⟨d, hd, fun i hi ↦ by omega, 1, 1, by simp⟩
    | succ k => exact exists_divChain_of_pos_diagonal_succ ih

/-- Successive divisibility upgrades to divisibility along any `i ≤ j`. -/
private lemma dvd_of_le_of_chain {d : Fin n → ℤ}
    (hchain : ∀ (i : ℕ) (hi : i + 1 < n), d ⟨i, by omega⟩ ∣ d ⟨i + 1, hi⟩)
    {i j : Fin n} (hij : i ≤ j) : d i ∣ d j := by
  suffices h : ∀ (t : ℕ) (ht : i.val + t < n), d i ∣ d ⟨i.val + t, ht⟩ by
    simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.val - i.val) (by omega)
  intro t
  induction t with
  | zero => intro _; exact dvd_rfl
  | succ m ih => exact fun ht ↦ dvd_trans (ih (by omega)) (hchain (i.val + m) ht)

/-- **Smith normal form over `ℤ` with special linear transformations.** Every square integer
matrix `A` with positive determinant can be brought to diagonal form by determinant-one row and
column operations, with positive diagonal entries each dividing the next (the invariant
factors of `A`). -/
theorem exists_smith_normal_form_of_det_pos (A : Matrix (Fin n) (Fin n) ℤ) (hA : 0 < A.det) :
    ∃ (L R : SpecialLinearGroup (Fin n) ℤ) (d : Fin n → ℤ), (∀ i, 0 < d i) ∧
      (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) =
        diagonal d := by
  obtain ⟨d₀, hd₀_pos, L₀, R₀, hLR₀⟩ := exists_diagonal_of_det_pos A hA
  obtain ⟨d, hd_pos, hd_chain, L₁, R₁, hLR₁⟩ := exists_divChain_of_pos_diagonal d₀ hd₀_pos
  refine ⟨L₁ * L₀, R₀ * R₁, d, hd_pos, fun i j hij ↦ dvd_of_le_of_chain hd_chain hij, ?_⟩
  simp only [SpecialLinearGroup.coe_mul]
  calc (↑L₁ : Matrix _ _ ℤ) * ↑L₀ * A * (↑R₀ * ↑R₁)
      = ↑L₁ * (↑L₀ * A * ↑R₀) * ↑R₁ := by simp only [mul_assoc]
    _ = ↑L₁ * diagonal d₀ * ↑R₁ := by rw [hLR₀]
    _ = diagonal d := hLR₁

/-- **Smith normal form for every nonsingular integer matrix.** Every square integer matrix with
nonzero determinant is equivalent under general-linear row and column operations to a positive
diagonal whose entries form a divisibility chain.

When the determinant is positive, the transformations can be chosen special linear by
`exists_smith_normal_form_of_det_pos`. For a negative determinant, changing the sign of one row
makes it positive; the resulting single-coordinate sign matrix is absorbed into the left
general-linear factor. -/
theorem exists_smith_normal_form_of_det_ne_zero (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (L R : GeneralLinearGroup (Fin n) ℤ) (d : Fin n → ℤ), (∀ i, 0 < d i) ∧
      (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) =
        diagonal d := by
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [det_isEmpty] at hneg
      · exact hn
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    let S : Matrix (Fin n) (Fin n) ℤ := coordFlip n
    have hS_det : S.det = -1 := det_coordFlip n
    have hS_sq : S * S = 1 := coordFlip_mul_self n
    let S' : GeneralLinearGroup (Fin n) ℤ := ⟨S, S, hS_sq, hS_sq⟩
    have hSA : 0 < (S * A).det := by
      rw [det_mul, hS_det]
      linarith
    obtain ⟨L, R, d, hd_pos, hd_dvd, hLR⟩ :=
      exists_smith_normal_form_of_det_pos (S * A) hSA
    refine ⟨(L : GeneralLinearGroup (Fin n) ℤ) * S', R, d, hd_pos, hd_dvd, ?_⟩
    simpa only [Units.val_mul, SpecialLinearGroup.coe_GL_coe_matrix, mul_assoc] using hLR
  · obtain ⟨L, R, d, hd_pos, hd_dvd, hLR⟩ :=
      exists_smith_normal_form_of_det_pos A hpos
    exact ⟨L, R, d, hd_pos, hd_dvd, hLR⟩

/-! ## Uniqueness of the invariant factors

The partial products `d 0 * ⋯ * d (k-1)` of a chained diagonal are determined by the
`GL_n(ℤ)`-equivalence class, by a Cauchy–Binet expansion of the leading `k × k` minor. -/

/-- One direction of the invariant-factor comparison: the case `c₂ = 1` of
`Matrix.prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq`. -/
private lemma prod_take_dvd_of_mul_diagonal_mul_eq {c d : Fin n → ℤ}
    (hc : ∀ ⦃i j : Fin n⦄, i ≤ j → c i ∣ c j) (P Q : Matrix (Fin n) (Fin n) ℤ)
    (hcd : P * diagonal c * Q = diagonal d) (k : ℕ) (hk : k ≤ n) :
    (∏ j : Fin k, c ⟨j.val, by omega⟩) ∣ (∏ j : Fin k, d ⟨j.val, by omega⟩) := by
  have h := prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq hc
    (c₂ := fun _ ↦ 1) (d := d) (fun _ _ _ ↦ dvd_rfl) P 1 Q
    (by rw [diagonal_one, mul_one, mul_one, hcd]) hk
  rw [Finset.prod_const_one, mul_one] at h
  -- `Fin.castLE hk j` is by definition the element `⟨j.val, _⟩` of `Fin n`
  exact h

/-- **Uniqueness of the Smith normal form**: two nonnegative diagonals with divisibility
chains in the same `GL_n(ℤ)`-equivalence class are equal — including singular forms, whose
chains vanish from the first zero on.  Together with
`Matrix.exists_smith_normal_form_of_det_pos` this makes the invariant factors of a
positive-determinant integer matrix well defined. -/
theorem smith_normal_form_unique {c d : Fin n → ℤ} (hc_pos : ∀ i, 0 ≤ c i)
    (hd_pos : ∀ i, 0 ≤ d i) (hc : ∀ ⦃i j : Fin n⦄, i ≤ j → c i ∣ c j)
    (hd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) (L R : GeneralLinearGroup (Fin n) ℤ)
    (h : (L : Matrix (Fin n) (Fin n) ℤ) * diagonal c *
      (R : Matrix (Fin n) (Fin n) ℤ) = diagonal d) : c = d := by
  have h' : (↑L⁻¹ : Matrix (Fin n) (Fin n) ℤ) * diagonal d *
      (↑R⁻¹ : Matrix (Fin n) (Fin n) ℤ) = diagonal c :=
    (L.inv_mul_mul_inv_eq_iff_mul_mul_eq R).2 h
  have key : ∀ k (hk : k ≤ n),
      ∏ j : Fin k, c ⟨j.val, by omega⟩ = ∏ j : Fin k, d ⟨j.val, by omega⟩ := fun k hk ↦
    Int.dvd_antisymm
      (Finset.prod_nonneg fun j _ ↦ hc_pos _)
      (Finset.prod_nonneg fun j _ ↦ hd_pos _)
      (prod_take_dvd_of_mul_diagonal_mul_eq hc _ _ h k hk)
      (prod_take_dvd_of_mul_diagonal_mul_eq hd _ _ h' k hk)
  have split_eq : ∀ (a : Fin n → ℤ) (i : Fin n),
      ∏ j : Fin (i.val + 1), a ⟨j.val, by omega⟩ =
      (∏ j : Fin i.val, a ⟨j.val, by omega⟩) * a i := by
    intro a i; rw [Fin.prod_univ_castSucc]; congr 1
  -- entries agree below the first zero by cancellation, and a chained sequence vanishes
  -- from its first zero on; equal partial products force the same vanishing threshold
  have chain_zero : ∀ {a : Fin n → ℤ}, (∀ ⦃i j : Fin n⦄, i ≤ j → a i ∣ a j) →
      ∀ {i : Fin n}, (∏ j : Fin i.val, a ⟨j.val, by omega⟩) = 0 → a i = 0 := by
    intro a ha i hpre
    obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.mp hpre
    have := ha (show (⟨l.val, by omega⟩ : Fin n) ≤ i from by
      simp [Fin.le_def, l.isLt.le])
    rw [hl] at this
    simpa using this
  funext i
  have hprod₁ := key (i.val + 1) (by omega)
  rw [split_eq c i, split_eq d i, key i.val (by omega)] at hprod₁
  by_cases hpre : (∏ j : Fin i.val, d ⟨j.val, by omega⟩) = 0
  · rw [chain_zero hd hpre, chain_zero hc (by rw [key i.val (by omega)]; exact hpre)]
  · exact mul_left_cancel₀ hpre hprod₁

/-! ## The first entry of a chained diagonal form is the content

The first entry of a chained diagonal form is a common divisor of the entries of the original
matrix, and every common divisor divides it — so it is an **associate** of the gcd of the
entries (equal to it up to a unit), and in particular depends only on the matrix and not on the
chosen factorisation. Over `ℤ`, where the units are `±1`, the nonnegativity that
`Matrix.exists_smith_normal_form_of_det_pos` supplies pins the sign and the equality is
exact.

Adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) (Chris Birkbeck), Apache-2.0, at
commit `2baa76f742bdb4fb8ee323fabba41203bd390e08`,
`LeanModularForms/HeckeRIngs/GLn/CongruenceHecke/AtkinLehner.lean`. The source states the two
divisibility directions privately at `Fin 2` as `snf_first_dvd_entry₂` and
`dvd_snf_first_of_dvd_entries`, proved by entrywise cofactor algebra; the proofs here are a
re-derivation at general `n`, where inverting the unimodular factors removes the need for that
algebra. -/

/-- **The first entry of a chained diagonal form divides every entry.** If
`L * A * R = diagonal d` with `L`, `R` unimodular and `d 0` dividing every `d k`, then `d 0`
divides every entry of `A`.

Inverting the unimodular factors writes `A = L⁻¹ * diagonal d * R⁻¹`, and `d 0` divides every
entry of `diagonal d`, so `dvd_mul_mul_apply` carries it to every entry of `A`. No step is
integer-specific, so this holds over any commutative semiring. -/
theorem invariant_factor_zero_dvd_entries {S : Type*} [CommSemiring S] [NeZero n]
    (A : Matrix (Fin n) (Fin n) S) (d : Fin n → S) (hd0 : ∀ k, d 0 ∣ d k)
    (L R : GeneralLinearGroup (Fin n) S)
    (h : (L : Matrix (Fin n) (Fin n) S) * A * (R : Matrix (Fin n) (Fin n) S) =
      diagonal d) (i j : Fin n) : d 0 ∣ A i j := by
  rw [← (L.inv_mul_mul_inv_eq_iff_mul_mul_eq R).2 h]
  refine dvd_mul_mul_apply (fun p q ↦ ?_) _ _ i j
  rcases eq_or_ne p q with rfl | hpq
  · simpa using hd0 p
  · simp [diagonal_apply_ne _ hpq]

/-- **The first entry is an associate of the content.** It equals the gcd of the entries up to
a unit, so up to that unit it is determined by the matrix alone — the factorisation may be
chosen freely.

`Matrix.smith_normal_form_unique` says the whole chained diagonal is determined; this says the
first entry is determined, up to a unit, by something directly readable off the matrix. The
hypotheses are exactly what `Finset.gcd` needs; over `ℤ` they hold by instance, and
`Matrix.invariant_factor_zero_eq_gcd` then pins the sign when `d 0` is known nonnegative. -/
theorem associated_invariant_factor_zero_gcd {S : Type*} [CommSemiring S]
    [NormalizedGCDMonoid S] [NeZero n] (A : Matrix (Fin n) (Fin n) S) (d : Fin n → S)
    (hd0 : ∀ k, d 0 ∣ d k) (L R : GeneralLinearGroup (Fin n) S)
    (h : (L : Matrix (Fin n) (Fin n) S) * A * (R : Matrix (Fin n) (Fin n) S) =
      diagonal d) :
    Associated (d 0) (Finset.univ.gcd fun p : Fin n × Fin n ↦ A p.1 p.2) :=
  associated_of_dvd_dvd
    (Finset.dvd_gcd fun p _ ↦ invariant_factor_zero_dvd_entries A d hd0 L R h p.1 p.2)
    (dvd_diag_of_dvd_entries A _ d _ _ h
      (fun i j ↦ Finset.gcd_dvd (Finset.mem_univ (i, j))) 0)

/-- **The first entry *is* the content**, once its sign is known. This is the integer
specialization of `Matrix.associated_invariant_factor_zero_gcd`: `Finset.gcd` over `ℤ` is
normalized, so nonnegativity of `d 0` — which `Matrix.exists_smith_normal_form_of_det_pos`
supplies — upgrades the associate relation to an equality, and consumers need not redo the
sign argument. The sign is the only integer-specific part; the two results above hold over a
commutative semiring and a normalized GCD monoid respectively. -/
theorem invariant_factor_zero_eq_gcd [NeZero n] (A : Matrix (Fin n) (Fin n) ℤ)
    (d : Fin n → ℤ) (hd0 : ∀ k, d 0 ∣ d k) (hnonneg : 0 ≤ d 0)
    (L R : GeneralLinearGroup (Fin n) ℤ)
    (h : (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) =
      diagonal d) :
    d 0 = Finset.univ.gcd fun p : Fin n × Fin n ↦ A p.1 p.2 :=
  Int.eq_of_associated_of_nonneg (associated_invariant_factor_zero_gcd A d hd0 L R h) hnonneg
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)

private theorem exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff_of_pos
    {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : 0 < A.det) (hdet : B.det = A.det)
    (hdvd : ∀ e : ℤ, (∀ i j, e ∣ A i j) ↔ ∀ i j, e ∣ B i j) :
    ∃ P Q : SpecialLinearGroup (Fin 2) ℤ,
      (P : Matrix (Fin 2) (Fin 2) ℤ) * A * (Q : Matrix (Fin 2) (Fin 2) ℤ) = B := by
  obtain ⟨LA, RA, dA, hdA_pos, hdA_div, hA_snf⟩ := A.exists_smith_normal_form_of_det_pos hA
  obtain ⟨LB, RB, dB, hdB_pos, hdB_div, hB_snf⟩ :=
    B.exists_smith_normal_form_of_det_pos (hdet ▸ hA)
  have hdA_A : ∀ i j, dA 0 ∣ A i j :=
    invariant_factor_zero_dvd_entries A dA (fun k ↦ hdA_div (Fin.zero_le k)) LA.toGL RA.toGL
      hA_snf
  have hdB_B : ∀ i j, dB 0 ∣ B i j :=
    invariant_factor_zero_dvd_entries B dB (fun k ↦ hdB_div (Fin.zero_le k)) LB.toGL RB.toGL
      hB_snf
  have hprodA : dA 0 * dA 1 = A.det := by
    simpa [Fin.prod_univ_two] using prod_eq_det_of_mul_mul_eq_diagonal hA_snf
  have hprodB : dB 0 * dB 1 = B.det := by
    simpa [Fin.prod_univ_two] using prod_eq_det_of_mul_mul_eq_diagonal hB_snf
  have hd : dA = dB := TauCeti.fin_two_eq_of_normalize_eq_of_dvd_of_dvd_of_mul_eq_mul
    (Int.normalize_of_nonneg (hdA_pos 0).le) (Int.normalize_of_nonneg (hdB_pos 0).le)
    (hdA_pos 0).ne'
    (dvd_diag_of_dvd_entries B (dA 0) dB LB RB hB_snf ((hdvd _).mp hdA_A) 0)
    (dvd_diag_of_dvd_entries A (dB 0) dA LA RA hA_snf ((hdvd _).mpr hdB_B) 0)
    (by rw [hprodA, hprodB, hdet])
  exact exists_SL_mul_mul_eq_of_mul_mul_eq (hA_snf.trans (by rw [hd]; exact hB_snf.symm))

/-- **The `2 × 2` elementary divisor classification.** Two nonsingular integer matrices with
the same determinant, whose entries have the same common divisors, are equivalent under
`SL₂(ℤ)` on both sides: `P * A * Q = B`.

At size two the invariant factors are the content `d₀` and `det / d₀`, and the hypothesis says
exactly that the contents agree. For negative determinant, multiplying both matrices on the left
by `diag(-1, 1)` reduces to the positive case. -/
theorem exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det ≠ 0) (hdet : B.det = A.det)
    (hdvd : ∀ e : ℤ, (∀ i j, e ∣ A i j) ↔ ∀ i j, e ∣ B i j) :
    ∃ P Q : SpecialLinearGroup (Fin 2) ℤ,
      (P : Matrix (Fin 2) (Fin 2) ℤ) * A * (Q : Matrix (Fin 2) (Fin 2) ℤ) = B := by
  by_cases hpos : 0 < A.det
  · exact exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff_of_pos hpos hdet hdvd
  · let J : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]
    have hneg : A.det < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hA
    have hJdet : J.det = -1 := by simp [J, det_fin_two_of]
    have hJJ : J * J = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    have hJA : 0 < (J * A).det := by
      rw [det_mul, hJdet]
      omega
    have hJBdet : (J * B).det = (J * A).det := by
      simp [det_mul, hdet]
    have hdvdJ : ∀ e : ℤ, (∀ i j, e ∣ (J * A) i j) ↔ ∀ i j, e ∣ (J * B) i j := by
      intro e
      simpa [J, Matrix.mul_apply, Fin.sum_univ_two] using hdvd e
    obtain ⟨P, Q, hPQ⟩ :=
      exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff_of_pos hJA hJBdet hdvdJ
    let P' : SpecialLinearGroup (Fin 2) ℤ :=
      ⟨J * (P : Matrix (Fin 2) (Fin 2) ℤ) * J, by
        rw [det_mul, det_mul, hJdet, P.prop]
        norm_num⟩
    have hP' : (P' : Matrix (Fin 2) (Fin 2) ℤ) = J * P * J := rfl
    refine ⟨P', Q, ?_⟩
    rw [hP']
    calc
      (J * (P : Matrix (Fin 2) (Fin 2) ℤ) * J) * A *
          (Q : Matrix (Fin 2) (Fin 2) ℤ) = J *
            ((P : Matrix (Fin 2) (Fin 2) ℤ) * (J * A) * Q) := by
              simp only [mul_assoc]
      _ = J * (J * B) := by rw [hPQ]
      _ = B := by rw [← mul_assoc, hJJ, one_mul]

/-- **The `2 × 2` Smith normal form with the larger elementary divisor first.** An integer matrix
of positive determinant is `P * diag(c m, c) * Q` with `P, Q ∈ SL₂(ℤ)` and `0 < c`, `0 < m`: the
elementary divisors are `c ∣ c m`. Conjugating `diag(c, c m)` by the rotation `(0 -1; 1 0)`
exchanges the two diagonal entries. -/
theorem exists_SL_mul_diagonal_mul_eq_of_det_pos (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    ∃ (P Q : SpecialLinearGroup (Fin 2) ℤ) (c m : ℤ), 0 < c ∧ 0 < m ∧
      (P : Matrix (Fin 2) (Fin 2) ℤ) * !![c * m, 0; 0, c] * (Q : Matrix (Fin 2) (Fin 2) ℤ) =
        A := by
  obtain ⟨L, R, d, hd, hdvd, hLR⟩ := exists_smith_normal_form_of_det_pos A hA
  obtain ⟨m, hm⟩ := hdvd (Fin.zero_le 1)
  let S : SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
  have hSinv : ((S⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, 1; -1, 0] := by
    rw [SpecialLinearGroup.coe_inv]
    simp [S, adjugate_fin_two]
  have hS : (S : Matrix (Fin 2) (Fin 2) ℤ) * !![d 0 * m, 0; 0, d 0] *
      ((S⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, hSinv, Matrix.mul_apply, Fin.sum_univ_two, hm]
  refine ⟨L⁻¹ * S, S⁻¹ * R⁻¹, d 0, m, hd 0, (pos_iff_pos_of_mul_pos (hm ▸ hd 1)).1 (hd 0), ?_⟩
  calc _ = ((L⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((L : Matrix (Fin 2) (Fin 2) ℤ) * A * (R : Matrix (Fin 2) (Fin 2) ℤ)) *
          ((R⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
        rw [hLR, ← hS]
        simp only [SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = A := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
          SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_assoc,
          ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
          Matrix.mul_one]

end Matrix
