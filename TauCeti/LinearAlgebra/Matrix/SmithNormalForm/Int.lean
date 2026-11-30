/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.EuclideanDomain.Int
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
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Determinant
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
    ∃ (s : Matrix ι ι R) (d : ι → R), (∀ i, 0 < d i) ∧ (∀ i, d i = |a i|) ∧ s * s = 1 ∧
      IsUnit s.det ∧ diagonal a = s * diagonal d := by
  set sv := fun i ↦ ((SignType.sign (a i) : SignType) : R) with hsv_def
  have hsv_sq : ∀ i, sv i * sv i = 1 := fun i ↦ by
    have h : SignType.sign (a i) * SignType.sign (a i) = 1 := by
      simpa [pow_two] using
        SignType.pow_even (SignType.sign (a i)) (by decide : Even 2)
          (sign_ne_zero.mpr (ha_ne i))
    simp only [hsv_def, ← SignType.coe_mul, h, SignType.coe_one]
  have hss : diagonal sv * diagonal sv = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]
    ext i
    exact hsv_sq i
  refine ⟨diagonal sv, fun i ↦ |a i|, fun i ↦ abs_pos.mpr (ha_ne i), fun _ ↦ rfl, hss,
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
  obtain ⟨s, d, hd_pos, _, hss, hs_det_unit, h_sd⟩ :=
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
  obtain ⟨L₁, R₁, d₁, hd₁_ne, hd₁_chain, hLR₁⟩ :=
    exists_SL_diagonal_dvd_of_ne_zero d₀ (fun i ↦ (hd₀_pos i).ne')
  obtain ⟨s, d, hd_pos, hd_abs, hss, hs_unit, h_sd⟩ :=
    exists_involution_isUnit_det_mul_diagonal_pos hd₁_ne
  have hs_det : s.det = 1 := by
    have hprod : ∏ i, d₀ i = s.det * ∏ i, d i := by
      have hdet := congrArg Matrix.det hLR₁
      rwa [Matrix.det_mul, Matrix.det_mul, L₁.prop, R₁.prop, one_mul, mul_one,
        Matrix.det_diagonal, h_sd, Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hd₀_prod : 0 < ∏ i, d₀ i := Finset.prod_pos fun i _ ↦ hd₀_pos i
    have hd_prod : 0 < ∏ i, d i := Finset.prod_pos fun i _ ↦ hd_pos i
    rcases Int.isUnit_iff.mp hs_unit with hs1 | hs1
    · exact hs1
    · exfalso; nlinarith
  have hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j := fun i j hij ↦ by
    rw [hd_abs i, hd_abs j]
    exact (abs_dvd_abs _ _).mpr (hd₁_chain hij)
  refine ⟨⟨s, hs_det⟩ * L₁ * L₀, R₀ * R₁, d, hd_pos, hd_dvd, ?_⟩
  simp only [SpecialLinearGroup.coe_mul]
  calc s * (L₁ : Matrix _ _ ℤ) * (L₀ : Matrix _ _ ℤ) * A *
        ((R₀ : Matrix _ _ ℤ) * (R₁ : Matrix _ _ ℤ))
      = s * ((L₁ : Matrix _ _ ℤ) * ((L₀ : Matrix _ _ ℤ) * A * (R₀ : Matrix _ _ ℤ)) *
          (R₁ : Matrix _ _ ℤ)) := by simp only [mul_assoc]
    _ = s * diagonal d₁ := by rw [hLR₀, hLR₁]
    _ = (s * s) * diagonal d := by rw [h_sd, mul_assoc]
    _ = diagonal d := by rw [hss, one_mul]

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

end Matrix
