/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic
import TauCeti.Algebra.Order.Ring.MulGrowth
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.LinearAlgebra.Matrix.Triangular.DiagonalCongruence
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.LLL

/-!
# Reduced positive definite forms

A positive definite real matrix `b` is `C`-*reduced* when its entries are controlled by its
diagonal, its diagonal does not decrease by more than a factor `C`, and the product of its diagonal
entries is at most `C` times its determinant. This is the notion of reduced form used in the
definability of period maps, where Siegel sets of `GLₙ(ℝ)` are replaced by inequalities on forms.

The inequalities are the same, up to the constant, as bounds in Cholesky coordinates. Every
positive definite `b` is uniquely `Nᵀ * diagonal d * N` with `N` upper unitriangular and `d`
positive. For fixed size and fixed `C`, all `C`-reduced forms have bounded `N` and bounded ratios
`dᵢ / dⱼ` for `i < j`; conversely bounds on `N` and on the ratios of successive `dᵢ` give one
constant `C` for which all such forms are `C`-reduced. In both directions the constant does not
depend on the form.

**Reduction** says that one constant suffices for all forms of a given size, up to integral change
of variables: there is `C`, depending only on `n`, such that every positive definite form in `n`
variables is `GLₙ(ℤ)`-equivalent to a `C`-reduced one. By Lenstra–Lenstra–Lovász reduction
(`TauCeti.PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul`), an integral change of variables
makes the entries of `N` above the diagonal at most `1 / 2` in absolute value and lets the `dᵢ` drop
by at most a factor `2` from one index to the next.

## Main declarations

* `TauCeti.RealSiegel.IsReduced`: the three inequalities defining a `C`-reduced matrix.
* `TauCeti.RealSiegel.isReduced_smul_iff`: reducedness is invariant under positive scaling.
* `TauCeti.RealSiegel.exists_bound_of_isReduced`: for `C`-reduced forms `Nᵀ * diagonal d * N`,
  the entries of `N` and the ratios `dᵢ / dⱼ` for `i < j` are uniformly bounded.
* `TauCeti.RealSiegel.exists_isReduced_of_bound`: bounds on the entries of `N` and on the successive
  ratios `dᵢ / dᵢ₊₁` make the forms `Nᵀ * diagonal d * N` uniformly reduced.
* `TauCeti.RealSiegel.exists_isReduced_actGL`: **reduction theory for positive definite forms**.

## References

* B. Bakker, B. Klingler, J. Tsimerman, *Tame topology of arithmetic quotients and algebraicity of
  Hodge loci*, J. Amer. Math. Soc. 33 (2020), Section 4.5, Definition 4.11 (reduced forms).
* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, volume 1, second
  edition, Cambridge University Press, 2023, Section 4.2 (reduction in `GLₙ(ℝ)`).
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
  /-- Every entry is less than `C` times the diagonal entry of its row in absolute value. -/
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

/-- For `0 ≤ C`, a `C`-reduced matrix is `C'`-reduced for every `C' ≥ C`. -/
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
  rw [← diagonal_one, isReduced_diagonal_iff fun _ ↦ one_pos, mul_one]
  exact and_iff_left_of_imp fun h _ _ _ ↦ h

/-! ### Reducedness in Cholesky coordinates -/

section Cholesky

variable {N : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

/-- In a reduced form, each diagonal entry is comparable to the Cholesky coordinate `dᵢ`. -/
private theorem IsReduced.cholesky_diag_lt (hN : N.IsUpperUnitriangular) (hd : ∀ i, 0 < d i)
    (h : IsReduced C (Nᵀ * diagonal d * N)) (i : Fin n) :
    (Nᵀ * diagonal d * N) i i < C * d i := by
  have hle (k : Fin n) : d k ≤ (Nᵀ * diagonal d * N) k k :=
    hN.le_transpose_mul_diagonal_mul_apply_self fun l _ ↦ (hd l).le
  have hprod := h.prod_diag_lt
  rw [hN.det_transpose_mul_diagonal_mul, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ d (mem_univ i), ← mul_assoc] at hprod
  refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hprod)
    (prod_pos fun k (_ : k ∈ univ.erase i) ↦ hd k).le
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun k _ ↦ (hd k).le) fun k _ ↦ hle k) ((hd i).le.trans (hle i))

/-- The Cholesky coordinates `dᵢ` of a reduced form decrease by less than a factor `C²`. -/
private theorem IsReduced.cholesky_lt (hN : N.IsUpperUnitriangular) (hd : ∀ i, 0 < d i)
    (h : IsReduced C (Nᵀ * diagonal d * N)) {i j : Fin n} (hij : i < j) :
    d i < C ^ 2 * d j := by
  have hle : d i ≤ (Nᵀ * diagonal d * N) i i :=
    hN.le_transpose_mul_diagonal_mul_apply_self fun k _ ↦ (hd k).le
  have hC : 0 < C := pos_of_mul_pos_left
    ((hd i).trans_le (hle.trans (h.cholesky_diag_lt hN hd i).le)) (hd i).le
  calc d i ≤ _ := hle
    _ < C * _ := h.diag_lt hij
    _ < C * (C * d j) := mul_lt_mul_of_pos_left (h.cholesky_diag_lt hN hd j) hC
    _ = C ^ 2 * d j := by ring

/-- One step of the bound for the rows of `N`: bounds on the earlier rows bound row `i`. -/
private theorem IsReduced.abs_cholesky_apply_le (hN : N.IsUpperUnitriangular)
    (hd : ∀ i, 0 < d i) (h : IsReduced C (Nᵀ * diagonal d * N)) {M : ℝ} {i j : Fin n}
    (hM : ∀ k l, k < i → k < l → |N k l| ≤ M) :
    |N i j| ≤ C ^ 2 + n * (C ^ 2 * M ^ 2) := by
  have hC : 1 < C := (lt_mul_iff_one_lt_left (hd i)).1 <|
    (hN.le_transpose_mul_diagonal_mul_apply_self fun k _ ↦ (hd k).le).trans_lt
      (h.cholesky_diag_lt hN hd i)
  obtain hji | hij := le_or_gt j i
  · have hN1 : |N i j| ≤ 1 := by
      obtain rfl | hji := hji.eq_or_lt
      · simp [hN.apply_diag]
      · simp [hN.isUpperTriangular hji]
    exact hN1.trans ((one_le_pow₀ hC.le).trans (le_add_of_nonneg_right (by positivity)))
  have hrest : |∑ k ∈ univ.erase i, N k i * d k * N k j| ≤ n * (C ^ 2 * M ^ 2 * d i) := by
    have hdi := hd i
    have hcard : (#(univ.erase i) : ℝ) ≤ n :=
      mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
    have hlt {k : Fin n} (hk : k ∈ univ.erase i) (hki : k ≤ i) : k < i :=
      hki.lt_of_ne (ne_of_mem_erase hk)
    calc _ ≤ #(univ.erase i) * (M ^ 2 * C ^ 2) * d i :=
          hN.isUpperTriangular.abs_sum_mul_mul_apply_le (by positivity)
            (fun k hk hki ↦ ⟨hM k i (hlt hk hki) (hlt hk hki),
              hM k j (hlt hk hki) ((hlt hk hki).trans hij)⟩)
            fun k hk hki ↦ ⟨(hd k).le, (h.cholesky_lt hN hd (hlt hk hki)).le⟩
      _ ≤ n * (M ^ 2 * C ^ 2) * d i := by gcongr
      _ = _ := by ring
  have hentry : |(Nᵀ * diagonal d * N) i j| ≤ C ^ 2 * d i :=
    ((h.abs_apply_lt i j).trans
      (mul_lt_mul_of_pos_left (h.cholesky_diag_lt hN hd i) (by linarith))).le.trans_eq (by ring)
  rw [transpose_mul_diagonal_mul_apply_of_apply_self_eq_one (hN.apply_diag i)] at hentry
  refine le_of_mul_le_mul_left ?_ (hd i)
  calc d i * |N i j| = |d i * N i j| := by rw [abs_mul, abs_of_pos (hd i)]
    _ ≤ |d i * N i j + ∑ k ∈ univ.erase i, N k i * d k * N k j| +
        |∑ k ∈ univ.erase i, N k i * d k * N k j| := by
      simpa using abs_sub (d i * N i j + ∑ k ∈ univ.erase i, N k i * d k * N k j)
        (∑ k ∈ univ.erase i, N k i * d k * N k j)
    _ ≤ C ^ 2 * d i + n * (C ^ 2 * M ^ 2 * d i) := add_le_add hentry hrest
    _ = _ := by ring

/-- **Reducedness bounds the Cholesky coordinates.** For fixed `n` and `C` there is one bound
`R` such that every `C`-reduced form `Nᵀ * diagonal d * N`, with `N` upper unitriangular and `d`
positive, satisfies `|Nᵢⱼ| ≤ R` and `dᵢ ≤ R dⱼ` for all `i < j`. -/
theorem exists_bound_of_isReduced (n : ℕ) (C : ℝ) :
    ∃ R, 0 < R ∧ ∀ (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), N.IsUpperUnitriangular →
      (∀ i, 0 < d i) → IsReduced C (Nᵀ * diagonal d * N) →
        ∀ i j, i < j → |N i j| ≤ R ∧ d i ≤ R * d j := by
  obtain hC | hC := le_or_gt C 0
  · -- For `C ≤ 0` there are no reduced forms: the product of the diagonal is positive.
    refine ⟨1, one_pos, fun N d hN hd h ↦ absurd h.prod_diag_lt (not_lt.2 ?_)⟩
    rw [hN.det_transpose_mul_diagonal_mul]
    exact (mul_nonpos_of_nonpos_of_nonneg hC (prod_nonneg fun i _ ↦ (hd i).le)).trans
      (prod_nonneg fun i _ ↦ (hd i).le.trans
        (hN.le_transpose_mul_diagonal_mul_apply_self fun k _ ↦ (hd k).le))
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
      · exact (h.abs_cholesky_apply_le hN hd fun k l hk ↦ hM N d hN hd h k l hk).trans
          (le_max_right _ _)
  obtain ⟨M, hM⟩ := key n
  refine ⟨max M (C ^ 2), lt_max_of_lt_right (by positivity), fun N d hN hd h i j hij ↦
    ⟨(hM N d hN hd h i j i.isLt hij).trans (le_max_left _ _), ?_⟩⟩
  exact (h.cholesky_lt hN hd hij).le.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd j).le)

/-- **Bounds in Cholesky coordinates give reduced forms.** For fixed `n` and `R` there is one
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
  have hstep (i j : Fin n) (hij : i ⋖ j) : d i ≤ S * d j :=
    (hdR i j hij).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd j).le)
  have hchain (i j : Fin n) (hij : i ≤ j) : d i ≤ S ^ n * d j :=
    (le_pow_sub_mul_of_forall_covBy (zero_le_one.trans hS) hstep hij).trans <|
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hS (by omega)) (hd j).le
  have hNS (i j : Fin n) : |N i j| ≤ S := by
    obtain hij | rfl | hij := lt_trichotomy i j
    · exact (hNR i j hij).trans (le_max_left _ _)
    · simpa [hN.apply_diag] using hS
    · simpa [hN.isUpperTriangular hij] using zero_le_one.trans hS
  have hentry (i j : Fin n) : |b i j| ≤ K * d i := by
    simpa only [Fintype.card_fin] using
      hN.isUpperTriangular.abs_transpose_mul_diagonal_mul_apply_le (fun k _ ↦ hNS k)
        (fun k _ ↦ (hd k).le) (fun k hki ↦ hchain k i hki) j
  have hdiag (i : Fin n) : d i ≤ b i i :=
    hN.le_transpose_mul_diagonal_mul_apply_self fun k _ ↦ (hd k).le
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
      rw [hb, hN.det_transpose_mul_diagonal_mul]
      exact prod_pos fun i _ ↦ hd i
    calc ∏ i, b i i ≤ ∏ i, K * d i := prod_le_prod₀ (fun i _ ↦ (hpos i).le) fun i _ ↦ hb_le i
      _ = K ^ n * b.det := by simp [prod_mul_distrib, hb, hN.det_transpose_mul_diagonal_mul]
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hdet

end Cholesky

end RealSiegel

/-! ### Reduction -/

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
