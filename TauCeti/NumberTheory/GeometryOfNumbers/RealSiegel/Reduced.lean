/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.LLL.Existence
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.FormSpace

/-!
# Reduced positive definite forms

A positive definite real matrix `b` is `C`-*reduced* when its entries are controlled by its
diagonal, its diagonal does not decrease by more than a factor `C`, and the product of its diagonal
entries is at most `C` times its determinant. This is the notion of reduced form used in the
definability of period maps, where Siegel sets of `GLₙ(ℝ)` are replaced by inequalities on forms.

The inequalities are the same, up to the constant, as bounds on the Cholesky coordinates. Every
positive definite `b` is uniquely `Nᵀ * diagonal d * N` with `N` upper unitriangular and `d`
positive. For fixed size and fixed `C`, all `C`-reduced forms have bounded `N` and bounded ratios
`dᵢ / dⱼ` for `i < j`; conversely bounds on `N` and on the ratios of successive `dᵢ` give one
constant `C` for which all such forms are `C`-reduced. In both directions the constant does not
depend on the form.

**Reduction** says that one constant suffices for all forms of a given size, up to integral change
of variables: there is `C`, depending only on `n`, such that every positive definite form in `n`
variables is `GLₙ(ℤ)`-equivalent to a `C`-reduced one. The proof takes a Lenstra–Lenstra–Lovász
reduced basis of the lattice `ℤⁿ` with the inner product given by the form. Its Gram–Schmidt
coefficients are at most `1 / 2` and its squared residuals drop by at most a factor `2`, which are
bounds on the Cholesky coordinates.

## Main declarations

* `TauCeti.RealSiegel.IsReduced`: the three inequalities defining a `C`-reduced matrix.
* `TauCeti.RealSiegel.isReduced_smul_iff`: reducedness is invariant under positive scaling.
* `TauCeti.RealSiegel.exists_bound_of_isReduced`: the Cholesky coordinates of `C`-reduced forms are
  uniformly bounded.
* `TauCeti.RealSiegel.exists_isReduced_of_bound`: bounded Cholesky coordinates give reduced forms.
* `TauCeti.PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul`: every form is integrally
  equivalent to one with Cholesky coordinates bounded by `1 / 2` and `2`.
* `TauCeti.RealSiegel.exists_isReduced_actGL`: **reduction theory for positive definite forms**.

## References

* B. Bakker, B. Klingler, J. Tsimerman, *Tame topology of arithmetic quotients and algebraicity of
  Hodge loci*, J. Amer. Math. Soc. 33 (2020), Section 4.5, Definition 4.11 (reduced forms).
* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, volume 1, second
  edition, Cambridge University Press, 2023, Section 4.2 (reduction in `GLₙ(ℝ)`).
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational coefficients*,
  Math. Ann. 261 (1982), 515–534.
-/

public section

open Finset Matrix

namespace TauCeti

variable {n : ℕ}

namespace RealSiegel

variable {C C' : ℝ} {b : Matrix (Fin n) (Fin n) ℝ}

/-- A real square matrix `b` is **`C`-reduced** if `|bᵢⱼ| < C bᵢᵢ` for all `i` and `j`, if
`bᵢᵢ < C bⱼⱼ` for `i < j`, and if `∏ᵢ bᵢᵢ < C det b`. The notion is meant for symmetric positive
definite `b`, but the definition does not require this. -/
structure IsReduced (C : ℝ) (b : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Every entry is bounded by the diagonal entry of its row. -/
  abs_apply_lt (i j : Fin n) : |b i j| < C * b i i
  /-- The diagonal decreases by less than a factor `C`. -/
  diag_lt {i j : Fin n} (hij : i < j) : b i i < C * b j j
  /-- Hadamard's inequality is sharp up to the factor `C`. -/
  prod_diag_lt : ∏ i, b i i < C * b.det

theorem isReduced_iff : IsReduced C b ↔ (∀ i j, |b i j| < C * b i i) ∧
    (∀ i j, i < j → b i i < C * b j j) ∧ ∏ i, b i i < C * b.det :=
  ⟨fun h ↦ ⟨h.abs_apply_lt, fun _ _ ↦ h.diag_lt, h.prod_diag_lt⟩,
    fun h ↦ ⟨h.1, fun {i j} ↦ h.2.1 i j, h.2.2⟩⟩

/-- For `0 ≤ C`, the diagonal entries of a `C`-reduced matrix are positive. -/
theorem IsReduced.diag_pos (h : IsReduced C b) (hC : 0 ≤ C) (i : Fin n) : 0 < b i i :=
  pos_of_mul_pos_right ((abs_nonneg _).trans_lt (h.abs_apply_lt i i)) hC

/-- For `0 ≤ C`, the determinant of a `C`-reduced matrix is positive. -/
theorem IsReduced.det_pos (h : IsReduced C b) (hC : 0 ≤ C) : 0 < b.det :=
  pos_of_mul_pos_right ((prod_pos fun i _ ↦ h.diag_pos hC i).trans h.prod_diag_lt) hC

/-- A `C`-reduced matrix is `C'`-reduced for every `C' ≥ C`. -/
theorem IsReduced.mono (h : IsReduced C b) (hC : 0 ≤ C) (hCC' : C ≤ C') : IsReduced C' b where
  abs_apply_lt i j := (h.abs_apply_lt i j).trans_le <|
    mul_le_mul_of_nonneg_right hCC' (h.diag_pos hC i).le
  diag_lt {_ j} hij := (h.diag_lt hij).trans_le <|
    mul_le_mul_of_nonneg_right hCC' (h.diag_pos hC j).le
  prod_diag_lt := h.prod_diag_lt.trans_le <| mul_le_mul_of_nonneg_right hCC' (h.det_pos hC).le

/-- By Hadamard's inequality, a positive definite matrix can be `C`-reduced only for `1 < C`. -/
theorem IsReduced.one_lt (h : IsReduced C b) (hb : b.PosDef) : 1 < C := by
  have h1 : b.det < C * b.det := hb.posSemidef.det_le_prod_diag.trans_lt h.prod_diag_lt
  exact (lt_mul_iff_one_lt_left hb.det_pos).1 h1

/-- **Scalar invariance of reduced forms**: reducedness depends only on the ray of the form. -/
@[simp]
theorem isReduced_smul_iff {c : ℝ} (hc : 0 < c) : IsReduced C (c • b) ↔ IsReduced C b := by
  simp only [isReduced_iff, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, det_smul,
    prod_mul_distrib, prod_const, card_univ, mul_left_comm C, mul_lt_mul_iff_right₀ hc,
    mul_lt_mul_iff_right₀ (pow_pos hc _)]

/-- A diagonal matrix with positive entries is `C`-reduced exactly when `1 < C` and its entries
decrease by less than a factor `C`. -/
theorem isReduced_diagonal_iff {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsReduced C (diagonal d) ↔ 1 < C ∧ ∀ i j, i < j → d i < C * d j := by
  refine ⟨fun h ↦ ⟨h.one_lt (.diagonal hd), fun i j hij ↦ by simpa using h.diag_lt hij⟩,
    fun h ↦ ⟨fun i j ↦ ?_, fun {i j} hij ↦ by simpa using h.2 i j hij, ?_⟩⟩
  · have hi := lt_mul_of_one_lt_left (hd i) h.1
    obtain rfl | hij := eq_or_ne i j
    · simpa [abs_of_pos (hd i)] using hi
    · simpa [hij] using (hd i).trans hi
  · simpa using lt_mul_of_one_lt_left (prod_pos fun i _ ↦ hd i) h.1

/-- The identity matrix is `C`-reduced exactly when `1 < C`. -/
@[simp]
theorem isReduced_one_iff : IsReduced C (1 : Matrix (Fin n) (Fin n) ℝ) ↔ 1 < C := by
  rw [← diagonal_one, isReduced_diagonal_iff fun _ ↦ one_pos]
  simpa using fun h _ _ _ ↦ h

/-! ### Reducedness in Cholesky coordinates -/

section Cholesky

variable {N : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

private theorem cholesky_apply (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i j : Fin n) :
    (Nᵀ * diagonal d * N) i j = ∑ k, N k i * d k * N k j := by
  simp only [Matrix.mul_apply (M := Nᵀ * diagonal d), mul_diagonal, transpose_apply]

private theorem le_cholesky_diag (hN : N.IsUpperUnitriangular) (hd : ∀ i, 0 < d i) (i : Fin n) :
    d i ≤ (Nᵀ * diagonal d * N) i i := by
  rw [cholesky_apply]
  refine le_of_eq_of_le (by simp [hN.apply_diag])
    (single_le_sum (f := fun k ↦ N k i * d k * N k i) (fun k _ ↦ ?_) (mem_univ i))
  have := mul_nonneg (hd k).le (mul_self_nonneg (N k i))
  linarith

private theorem det_cholesky (hN : N.IsUpperUnitriangular) (d : Fin n → ℝ) :
    (Nᵀ * diagonal d * N).det = ∏ i, d i := by
  simp [hN.det_eq_one]

/-- In a reduced form, each diagonal entry is comparable to the Cholesky coordinate `dᵢ`. -/
private theorem IsReduced.cholesky_diag_lt (hN : N.IsUpperUnitriangular) (hd : ∀ i, 0 < d i)
    (h : IsReduced C (Nᵀ * diagonal d * N)) (i : Fin n) :
    (Nᵀ * diagonal d * N) i i < C * d i := by
  have hprod := h.prod_diag_lt
  rw [det_cholesky hN, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ d (mem_univ i),
    ← mul_assoc] at hprod
  refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hprod)
    (prod_pos fun k (_ : k ∈ univ.erase i) ↦ hd k).le
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun k _ ↦ (hd k).le) fun k _ ↦ le_cholesky_diag hN hd k)
    ((hd i).le.trans (le_cholesky_diag hN hd i))

/-- The Cholesky coordinates `dᵢ` of a reduced form decrease by less than a factor `C²`. -/
private theorem IsReduced.cholesky_lt (hN : N.IsUpperUnitriangular) (hd : ∀ i, 0 < d i)
    (h : IsReduced C (Nᵀ * diagonal d * N)) (hC : 0 < C) {i j : Fin n} (hij : i < j) :
    d i < C ^ 2 * d j :=
  calc d i ≤ _ := le_cholesky_diag hN hd i
    _ < C * _ := h.diag_lt hij
    _ < C * (C * d j) := mul_lt_mul_of_pos_left (h.cholesky_diag_lt hN hd j) hC
    _ = C ^ 2 * d j := by ring

/-- One step of the bound for the rows of `N`: bounds on the earlier rows bound row `i`. -/
private theorem IsReduced.abs_cholesky_apply_le (hN : N.IsUpperUnitriangular)
    (hd : ∀ i, 0 < d i) (h : IsReduced C (Nᵀ * diagonal d * N)) (hC : 0 < C) {M : ℝ}
    {i j : Fin n} (hij : i < j) (hM : ∀ k l, k < i → k < l → |N k l| ≤ M) :
    |N i j| ≤ C ^ 2 + n * (C ^ 2 * M ^ 2) := by
  have hrest : |∑ k ∈ univ.erase i, N k i * d k * N k j| ≤ n * (C ^ 2 * M ^ 2 * d i) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ (C ^ 2 * M ^ 2 * d i) ?_).trans ?_)
    · intro k hk
      obtain hki | hik := lt_or_gt_of_ne (ne_of_mem_erase hk)
      · have hdk := (h.cholesky_lt hN hd hC hki).le
        have h1 := hM k i hki hki
        have h2 := hM k j hki (hki.trans hij)
        rw [abs_mul, abs_mul, abs_of_pos (hd k)]
        calc |N k i| * d k * |N k j| = d k * (|N k i| * |N k j|) := by ring
          _ ≤ C ^ 2 * d i * (M * M) := mul_le_mul hdk
              (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) (by positivity)
              ((hd k).le.trans hdk)
          _ = _ := by ring
      · rw [hN.isUpperTriangular hik]
        have := hd i
        simp only [zero_mul, abs_zero]
        positivity
    · rw [nsmul_eq_mul]
      have := hd i
      gcongr
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hentry : |(Nᵀ * diagonal d * N) i j| ≤ C ^ 2 * d i :=
    ((h.abs_apply_lt i j).trans
      (mul_lt_mul_of_pos_left (h.cholesky_diag_lt hN hd i) hC)).le.trans_eq (by ring)
  rw [cholesky_apply, ← add_sum_erase _ _ (mem_univ i), hN.apply_diag, one_mul] at hentry
  refine le_of_mul_le_mul_left ?_ (hd i)
  calc d i * |N i j| = |d i * N i j| := by rw [abs_mul, abs_of_pos (hd i)]
    _ ≤ |d i * N i j + ∑ k ∈ univ.erase i, N k i * d k * N k j| +
        |∑ k ∈ univ.erase i, N k i * d k * N k j| := by
      simpa using abs_sub (d i * N i j + ∑ k ∈ univ.erase i, N k i * d k * N k j)
        (∑ k ∈ univ.erase i, N k i * d k * N k j)
    _ ≤ C ^ 2 * d i + n * (C ^ 2 * M ^ 2 * d i) := add_le_add hentry hrest
    _ = _ := by ring

/-- **Reduced forms have bounded Cholesky coordinates.** For fixed `n` and `C` there is one bound
`R` such that every `C`-reduced form `Nᵀ * diagonal d * N`, with `N` upper unitriangular and `d`
positive, satisfies `|Nᵢⱼ| ≤ R` and `dᵢ ≤ R dⱼ` for all `i < j`. -/
theorem exists_bound_of_isReduced (n : ℕ) (C : ℝ) :
    ∃ R, 0 < R ∧ ∀ (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), N.IsUpperUnitriangular →
      (∀ i, 0 < d i) → IsReduced C (Nᵀ * diagonal d * N) →
        ∀ i j, i < j → |N i j| ≤ R ∧ d i ≤ R * d j := by
  obtain hC | hC := le_or_gt C 0
  · -- For `C ≤ 0` there are no reduced forms: the product of the diagonal is positive.
    refine ⟨1, one_pos, fun N d hN hd h ↦ absurd h.prod_diag_lt (not_lt.2 ?_)⟩
    rw [det_cholesky hN]
    exact (mul_nonpos_of_nonpos_of_nonneg hC (prod_nonneg fun i _ ↦ (hd i).le)).trans
      (prod_nonneg fun i _ ↦ (hd i).le.trans (le_cholesky_diag hN hd i))
  have key (m : ℕ) : ∃ M, ∀ (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      N.IsUpperUnitriangular → (∀ i, 0 < d i) → IsReduced C (Nᵀ * diagonal d * N) →
        ∀ i j : Fin n, i.val < m → i < j → |N i j| ≤ M := by
    induction m with
    | zero => exact ⟨0, fun _ _ _ _ _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max M (C ^ 2 + n * (C ^ 2 * M ^ 2)), fun N d hN hd h i j hi hij ↦ ?_⟩
      obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact (hM N d hN hd h i j hi hij).trans (le_max_left _ _)
      · exact (h.abs_cholesky_apply_le hN hd hC hij fun k l hk ↦ hM N d hN hd h k l hk).trans
          (le_max_right _ _)
  obtain ⟨M, hM⟩ := key n
  refine ⟨max M (C ^ 2), lt_max_of_lt_right (by positivity), fun N d hN hd h i j hij ↦
    ⟨(hM N d hN hd h i j i.isLt hij).trans (le_max_left _ _), ?_⟩⟩
  exact (h.cholesky_lt hN hd hC hij).le.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd j).le)

/-- If successive terms decrease by at most a factor `R ≥ 1`, then any two terms decrease by at
most a factor `R ^ n`. -/
private theorem le_pow_mul_of_covBy {R : ℝ} (hR : 1 ≤ R) (hd : ∀ i, 0 < d i)
    (h : ∀ i j, i ⋖ j → d i ≤ R * d j) {i j : Fin n} (hij : i ≤ j) : d i ≤ R ^ n * d j := by
  have key (m : ℕ) : ∀ j : Fin n, j.val = i.val + m → d i ≤ R ^ m * d j := by
    induction m with
    | zero => exact fun j hj ↦ by simp [Fin.ext (a := j) (b := i) (by simpa using hj)]
    | succ m ih =>
      intro j hj
      have hm : i.val + m < n := by omega
      have hcov : (⟨i.val + m, hm⟩ : Fin n) ⋖ j := by
        rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
        simp only
        omega
      calc d i ≤ R ^ m * d ⟨i.val + m, hm⟩ := ih _ rfl
        _ ≤ R ^ m * (R * d j) := by gcongr; exact h _ _ hcov
        _ = R ^ (m + 1) * d j := by ring
  refine (key (j.val - i.val) j (by omega)).trans ?_
  have := (hd j).le
  gcongr
  omega

/-- Bounds on the entries of `N` and on the ratios of the `dₖ` bound the entries of the form. -/
private theorem abs_cholesky_apply_le_of_bound {R Q : ℝ} (hR : 1 ≤ R) (hQ : 0 ≤ Q)
    (hN : N.IsUpperUnitriangular) (hd : ∀ i, 0 < d i) (hNR : ∀ i j, i < j → |N i j| ≤ R)
    (hdQ : ∀ i j, i ≤ j → d i ≤ Q * d j) (i j : Fin n) :
    |(Nᵀ * diagonal d * N) i j| ≤ n * (R ^ 2 * Q) * d i := by
  have hN' (k l : Fin n) : |N k l| ≤ R := by
    obtain hkl | rfl | hkl := lt_trichotomy k l
    · exact hNR k l hkl
    · simpa [hN.apply_diag] using hR
    · simpa [hN.isUpperTriangular hkl] using zero_le_one.trans hR
  rw [cholesky_apply]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (R ^ 2 * Q * d i) fun k _ ↦ ?_).trans_eq ?_)
  · have := hd i
    obtain hki | hik := le_or_gt k i
    · rw [abs_mul, abs_mul, abs_of_pos (hd k)]
      calc |N k i| * d k * |N k j| ≤ R * (Q * d i) * R := by
            have := hd k
            gcongr
            exacts [hN' k i, hdQ k i hki, hN' k j]
        _ = _ := by ring
    · simp only [hN.isUpperTriangular hik, zero_mul, abs_zero]
      positivity
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (n : ℝ)]

/-- **Forms with bounded Cholesky coordinates are reduced.** For fixed `n` and `R` there is one
constant `C` such that every form `Nᵀ * diagonal d * N`, with `N` upper unitriangular, `d`
positive, `|Nᵢⱼ| ≤ R` for `i < j` and `dᵢ ≤ R dᵢ₊₁`, is `C`-reduced. -/
theorem exists_isReduced_of_bound (n : ℕ) (R : ℝ) :
    ∃ C, 1 < C ∧ ∀ (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), N.IsUpperUnitriangular →
      (∀ i, 0 < d i) → (∀ i j, i < j → |N i j| ≤ R) → (∀ i j, i ⋖ j → d i ≤ R * d j) →
        IsReduced C (Nᵀ * diagonal d * N) := by
  set S : ℝ := max R 1
  have hS : 1 ≤ S := le_max_right _ _
  set K : ℝ := n * (S ^ 2 * S ^ n)
  have hK : 0 ≤ K := by positivity
  have hKS : 0 ≤ K * S ^ n := by positivity
  have hKn : 0 ≤ K ^ n := by positivity
  refine ⟨K + K * S ^ n + K ^ n + 2, by linarith, fun N d hN hd hNR hdR ↦ ?_⟩
  set b := Nᵀ * diagonal d * N with hb
  have hchain (i j : Fin n) : i ≤ j → d i ≤ S ^ n * d j :=
    le_pow_mul_of_covBy hS hd fun i j hij ↦ (hdR i j hij).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hd j).le
  have hentry (i j : Fin n) : |b i j| ≤ K * d i :=
    abs_cholesky_apply_le_of_bound hS (by positivity) hN hd
      (fun i j hij ↦ (hNR i j hij).trans (le_max_left _ _)) hchain i j
  have hdiag (i : Fin n) : d i ≤ b i i := le_cholesky_diag hN hd i
  have hpos (i : Fin n) : 0 < b i i := (hd i).trans_le (hdiag i)
  have hb_le (i : Fin n) : b i i ≤ K * d i := (le_abs_self _).trans (hentry i i)
  refine ⟨fun i j ↦ ?_, fun {i j} hij ↦ ?_, ?_⟩
  · calc |b i j| ≤ K * b i i := (hentry i j).trans (mul_le_mul_of_nonneg_left (hdiag i) hK)
      _ < _ := mul_lt_mul_of_pos_right (by linarith) (hpos i)
  · calc b i i ≤ K * (S ^ n * b j j) := (hb_le i).trans <| mul_le_mul_of_nonneg_left
          ((hchain i j hij.le).trans (mul_le_mul_of_nonneg_left (hdiag j) (by positivity))) hK
      _ = K * S ^ n * b j j := by ring
      _ < _ := mul_lt_mul_of_pos_right (by linarith) (hpos j)
  · have hdet : 0 < b.det := by
      rw [hb, det_cholesky hN]
      exact prod_pos fun i _ ↦ hd i
    calc ∏ i, b i i ≤ ∏ i, K * d i := prod_le_prod₀ (fun i _ ↦ (hpos i).le) fun i _ ↦ hb_le i
      _ = K ^ n * b.det := by simp [prod_mul_distrib, hb, det_cholesky hN]
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hdet

end Cholesky

end RealSiegel

/-! ### Reduction -/

open InnerProductSpace Module in
/-- **Every positive definite form is integrally equivalent to one with bounded Cholesky
coordinates**: `UᵀAU = Nᵀ * diagonal d * N` with `U` in `GLₙ(ℤ)`, `N` upper unitriangular with
entries at most `1 / 2` above the diagonal, and `d` positive with `dᵢ ≤ 2 dᵢ₊₁`. The columns of `U`
are a Lenstra–Lenstra–Lovász reduced basis of `ℤⁿ` for the inner product given by `A`. -/
theorem PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul (A : PosDefForm n) :
    ∃ (U : GL (Fin n) ℤ) (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      N.IsUpperUnitriangular ∧ (∀ i, 0 < d i) ∧ (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧
        (∀ i j, i ⋖ j → d i ≤ 2 * d j) ∧ (actGL U A).val = Nᵀ * diagonal d * N := by
  obtain ⟨v, hspan, hv⟩ := (stdBasis A).linearIndependent.exists_isLLLReduced
  have hvℤ : LinearIndependent ℤ v := hv.linearIndependent.restrict_scalars' ℤ
  let b : Basis (Fin n) ℤ (stdLattice A) := (Basis.span hvℤ).map
    (LinearEquiv.ofEq _ _ (hspan.trans (stdLattice_eq_span A).symm))
  have hb (i : Fin n) : (b i : FormSpace A) = v i := by simp [b, Basis.span_apply]
  refine ⟨(stdLatticeBasis A).toGL ((stdLatticeBasis A).equiv b (.refl _)),
    gramSchmidtCoeffs (𝕜 := ℝ) v, fun i ↦ ‖gramSchmidt ℝ v i‖ ^ 2,
    isUpperUnitriangular_gramSchmidtCoeffs hv.linearIndependent,
    norm_gramSchmidt_sq_pos hv.linearIndependent, fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [← lllCoefficient_eq_gramSchmidtCoeffs]
    exact hv.abs_lllCoefficient_le hij
  · exact hv.norm_gramSchmidt_sq_le_two_mul
      (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 hij))
  · simp only [coe_actGL_toGL_equiv, hb, gram_eq_conjTranspose_gramSchmidtCoeffs_mul,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id]

/-- **Reduction theory for positive definite forms.** There is a constant `C`, depending only on
`n`, such that every positive definite form in `n` variables is `GLₙ(ℤ)`-equivalent to a
`C`-reduced form. -/
theorem RealSiegel.exists_isReduced_actGL (n : ℕ) :
    ∃ C, 1 < C ∧ ∀ A : PosDefForm n,
      ∃ U : GL (Fin n) ℤ, IsReduced C (PosDefForm.actGL U A).val := by
  obtain ⟨C, hC, h⟩ := exists_isReduced_of_bound n 2
  refine ⟨C, hC, fun A ↦ ?_⟩
  obtain ⟨U, N, d, hN, hd, hNb, hdb, hU⟩ := A.exists_actGL_eq_transpose_mul_diagonal_mul
  exact ⟨U, hU ▸ h N d hN hd (fun i j hij ↦ (hNb i j hij).trans (by norm_num)) hdb⟩

end TauCeti
