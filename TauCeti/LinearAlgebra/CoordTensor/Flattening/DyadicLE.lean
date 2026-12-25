/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.DyadicLE
public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Flattening ranks under the two-error comparison

If `DyadicLE X Y` (`TauCeti.CoordTensor.DyadicLE`), then across every cut `S` the flattening
rank of `X` is at most that of `Y` (`TauCeti.CoordTensor.flatRank_le_of_dyadicLE`).

Suppose that `s = Y.flatRank S < X.flatRank S = r`. Choose an invertible `r × r` block `B` of the
flattening of `X`, an integer `D ≠ 0` with `D • B` integral and `det (D • B) = 2 ^ e u` with `u`
odd, an `ε > 0` with `2 ^ ε s < r` and an integer `c > e` with `r |D| < 2 ^ c`. For large `n`, the
power `X ^ n` is `(c n)`-close to a sum `P` of at most `2 ^ (ε n)` restrictions of `Y ^ n` by
matrices of height at most `C n`, so the block `B ^ {⊗ n}` of the flattening of `X ^ n` is
`B ^ {⊗ n} = P' + G + L` with `P'` the corresponding block of `P`, `G` in `2 ^ (c n) ℤ` and the
entries of `L` at most `2 ^ (-c n)`. The block `P'` has rank at most `2 ^ (ε n) s ^ n`, by the
submultiplicativity of flattening ranks, and entries at most exponential in `n`.

The integral matrix `M = D ^ n (B ^ {⊗ n} - G) = D ^ n (P' + L)` has nonzero determinant: after
multiplication by the Kronecker power of the adjugate of `D • B` it is `2 ^ (e n)` times a matrix
congruent to the identity modulo `2`. So `1 ≤ ‖det M‖ ≤ ‖M‖ ^ k ‖D ^ n L‖ ^ (r ^ n - k)` with
`k = rank P'` (`Matrix.norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow`), with
`‖M‖ ≤ K ^ n` and `‖D ^ n L‖ ≤ ρ ^ n` for constants `K` and `ρ = r |D| / 2 ^ c < 1`. Taking
logarithms gives `r ^ n ≤ Λ k ≤ Λ (2 ^ ε s) ^ n` for a constant `Λ`, which fails for large `n`.

The theorem needs neither dyadic entries of `X` and `Y` (the
denominator `D` of the block may be any nonzero integer) nor a nonempty proper cut.

## Main results

* `TauCeti.CoordTensor.flatRank_le_of_dyadicLE`: the flattening rank is monotone under `DyadicLE`.

## References

* OpenAI, *Arithmetic tensor geometry*, 2026, Lemma 5.2, last clause.
-/

public section

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace TauCeti.CoordTensor

/-- If `det B = 2 ^ e u` with `u` odd, the Kronecker power `B ^ {⊗ n}` minus an integral matrix
whose entries are divisible by `2 ^ (e n + 1)` has nonzero determinant: multiplied by the
Kronecker power of the adjugate of `B`, it is `2 ^ (e n)` times a matrix congruent to `1`
modulo `2`. -/
private theorem det_kroneckerPi_sub_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℤ} {e : ℕ} {u : ℤ} (hu : Odd u) (hB : B.det = 2 ^ e * u) (n : ℕ)
    {G : Matrix (Fin n → ι) (Fin n → ι) ℤ} (hG : ∀ k l, 2 ^ (e * n + 1) ∣ G k l) :
    (kroneckerPi (fun _ : Fin n => B) - G).det ≠ 0 := by
  set adj := kroneckerPi fun _ : Fin n => B.adjugate
  have hadj : adj * kroneckerPi (fun _ : Fin n => B) = (2 ^ (e * n) * u ^ n) • 1 := by
    rw [← kroneckerPi_mul]
    simp only [adjugate_mul, hB, kroneckerPi_smul, kroneckerPi_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_pow, pow_mul]
  have hdvd (k l : Fin n → ι) : 2 ^ (e * n) * 2 ∣ (adj * G) k l := by
    rw [← pow_succ, Matrix.mul_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hG j l) _
  choose W hW using hdvd
  have hmul : adj * (kroneckerPi (fun _ : Fin n => B) - G) =
      (2 ^ (e * n) : ℤ) • (u ^ n • (1 : Matrix (Fin n → ι) (Fin n → ι) ℤ) - 2 • of W) := by
    rw [mul_sub, hadj]
    ext k l
    simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, hW, smul_eq_mul]
    ring
  -- The matrix `u ^ n • 1 - 2 • W` is congruent to `1` modulo `2`, as `u ^ n` is odd.
  have hdet : (u ^ n • (1 : Matrix (Fin n → ι) (Fin n → ι) ℤ) - 2 • of W).det ≠ 0 := by
    obtain ⟨t, ht⟩ := hu.pow (n := n)
    refine det_ne_zero_of_sub_one_mem (I := Ideal.span {2})
      (Ideal.span_singleton_ne_top (by decide)) fun k l => Ideal.mem_span_singleton.2
        ⟨(if k = l then t else 0) - W k l, ?_⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply, smul_eq_mul, ht]
    split_ifs <;> ring
  intro h0
  have h := congrArg det hmul
  rw [det_mul, h0, mul_zero, det_smul] at h
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)) hdet h.symm

/-- The counting step: if `1 ≤ (K ^ n) ^ k (ρ ^ n) ^ (N - k)` with `n ≥ 1` and `0 < ρ < 1`, then
`N ≤ (1 + log K / (-log ρ)) k`. -/
private theorem le_mul_of_one_le_pow_mul_pow {K ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n k N : ℕ}
    (hn : 0 < n) (h : 1 ≤ (K ^ n) ^ k * (ρ ^ n) ^ (N - k)) :
    (N : ℝ) ≤ (1 + Real.log K / -Real.log ρ) * k := by
  have hL : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have hlog := Real.log_nonneg h
  rw [Real.log_mul (left_ne_zero_of_mul (one_pos.trans_le h).ne') (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  -- Divide by `n > 0`: `(N - k) (-log ρ) ≤ k log K`, with `N - k` truncated.
  have h' : ((N - k : ℕ) : ℝ) * -Real.log ρ ≤ k * Real.log K := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    nlinarith
  have hNk : (N : ℝ) ≤ k + ((N - k : ℕ) : ℝ) := by exact_mod_cast le_add_tsub
  have hdiv : ((N - k : ℕ) : ℝ) ≤ Real.log K * k / -Real.log ρ := by
    rw [le_div_iff₀ hL]
    linarith
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith

/-- The integral approximation at a power `n`. Let `D • B` be integral with determinant `2 ^ e u`,
`u` odd, and `e n < c n`. If `B ^ {⊗ n}` is entrywise `(c n)`-close to `P`, some integral matrix
with nonzero determinant lies entrywise within `|D| ^ n 2 ^ (-c n)` of `D ^ n P`. -/
private theorem exists_det_ne_zero_abs_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℚ} {B' : Matrix ι ι ℤ} {D : ℤ} (hB' : ∀ i j, (B' i j : ℚ) = D * B i j)
    {e c n : ℕ} {u : ℤ} (hu : Odd u) (hdet : B'.det = 2 ^ e * u) (hecn : e * n < c * n)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℚ}
    (hclose : ∀ k l,
      IsPClose (c * n) ((kroneckerPi (fun _ : Fin n => B) k l : ℚ) : ℂ) ((P k l : ℚ) : ℂ)) :
    ∃ M : Matrix (Fin n → ι) (Fin n → ι) ℤ, M.det ≠ 0 ∧
      ∀ k l, |(M k l : ℝ) - D ^ n * P k l| ≤ |(D : ℝ)| ^ n * ((2 : ℝ) ^ (c * n))⁻¹ := by
  -- The large error: `B ^ {⊗ n} - P - 2 ^ (c n) g` has entries at most `2 ^ (-c n)`.
  have hg (k l : Fin n → ι) : ∃ g : ℤ, |((kroneckerPi (fun _ : Fin n => B) k l : ℚ) : ℝ) -
      P k l - 2 ^ (c * n) * g| ≤ ((2 : ℝ) ^ (c * n))⁻¹ :=
    isPClose_ofReal_iff.1 (by simpa only [Complex.ofReal_ratCast] using hclose k l)
  choose g hg using hg
  -- The matrix `M = D ^ n (B ^ {⊗ n} - 2 ^ (c n) g)` is integral.
  refine ⟨kroneckerPi (fun _ : Fin n => B') - (D ^ n * 2 ^ (c * n)) • of g,
    det_kroneckerPi_sub_ne_zero hu hdet n fun k l => ?_, fun k l => ?_⟩
  · rw [Matrix.smul_apply, of_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 hecn) _) _
  · have hB'r (i j : ι) : (B' i j : ℝ) = D * (B i j : ℝ) := by
      have h := congrArg (Rat.cast : ℚ → ℝ) (hB' i j)
      push_cast at h
      exact h
    have hgkl := hg k l
    simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      kroneckerPi_apply] at hgkl ⊢
    push_cast at hgkl ⊢
    rw [Finset.prod_congr rfl fun i _ => hB'r _ _, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    calc _ = |(D : ℝ) ^ n * ((∏ i, (B (k i) (l i) : ℝ)) - P k l - 2 ^ (c * n) * g k l)| := by
          ring_nf
      _ ≤ |(D : ℝ)| ^ n * ((2 : ℝ) ^ (c * n))⁻¹ := by
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left hgkl (by positivity)

/-- The estimate at the powers `n ≥ 1`. Let `B` be a square matrix over `ℚ`
with `r` rows, such that `D • B` is integral of determinant `2 ^ e u` with `u` odd, and let `c > e`
with `r |D| < 2 ^ c`. There is a constant `Λ` such that, whenever `B ^ {⊗ n}` is entrywise
`(c n)`-close to a matrix `P` with entries at most `a ^ n`, `r ^ n ≤ Λ rank P`. -/
private theorem exists_pow_le_mul_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℚ} {B' : Matrix ι ι ℤ} {D : ℤ} (hD : D ≠ 0)
    (hB' : ∀ i j, (B' i j : ℚ) = D * B i j) {e c : ℕ} {u : ℤ} (hu : Odd u)
    (hdet : B'.det = 2 ^ e * u) (hec : e < c) (hc : (Fintype.card ι : ℝ) * |(D : ℝ)| < 2 ^ c)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ n, 0 < n → ∀ P : Matrix (Fin n → ι) (Fin n → ι) ℚ,
      (∀ k l, |(P k l : ℝ)| ≤ a ^ n) →
      (∀ k l, IsPClose (c * n) ((kroneckerPi (fun _ : Fin n => B) k l : ℚ) : ℂ) ((P k l : ℚ) : ℂ)) →
      (Fintype.card ι : ℝ) ^ n ≤ Λ * P.rank := by
  set r := Fintype.card ι
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exact ⟨0, le_rfl, fun n hn _ _ _ => by simp [hr, zero_pow hn.ne']⟩
  have hD' : 1 ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hK : 1 ≤ (r : ℝ) * |(D : ℝ)| * (a + 1) := by
    nlinarith [mul_le_mul hr' hD' zero_le_one (by positivity)]
  have hρ0 : 0 < (r : ℝ) * |(D : ℝ)| / 2 ^ c := by positivity
  have hρ1 : (r : ℝ) * |(D : ℝ)| / 2 ^ c < 1 := (div_lt_one (by positivity)).2 hc
  refine ⟨_, add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hK)
    (neg_pos.2 (Real.log_neg hρ0 hρ1)).le), fun n hn P hP hclose => ?_⟩
  obtain ⟨M, hM, hMP⟩ :=
    exists_det_ne_zero_abs_sub_le hB' hu hdet (Nat.mul_lt_mul_of_pos_right hec hn) hclose
  -- In the `ℓ²` operator norm, `‖M‖ ≤ K ^ n` and `‖M - D ^ n P‖ ≤ ρ ^ n`.
  set Mr := M.map (Int.cast : ℤ → ℝ)
  set Z := ((D : ℝ) ^ n) • P.map (Rat.cast : ℚ → ℝ)
  have hsub (k l : Fin n → ι) : ‖(Mr - Z) k l‖ ≤ |(D : ℝ)| ^ n * ((2 : ℝ) ^ (c * n))⁻¹ := by
    simpa [Mr, Z] using hMP k l
  have hMle (k l : Fin n → ι) : ‖Mr k l‖ ≤ |(D : ℝ)| ^ n * (a + 1) ^ n := by
    have hZ : ‖Z k l‖ ≤ |(D : ℝ)| ^ n * a ^ n := by
      simp only [Z, Matrix.smul_apply, map_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hP k l) (by positivity)
    have h2 : ((2 : ℝ) ^ (c * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    calc ‖Mr k l‖ ≤ ‖Z k l‖ + ‖(Mr - Z) k l‖ := by
          simpa [Matrix.sub_apply] using norm_add_le (Z k l) ((Mr - Z) k l)
      _ ≤ |(D : ℝ)| ^ n * a ^ n + |(D : ℝ)| ^ n * 1 :=
        add_le_add hZ ((hsub k l).trans (by gcongr))
      _ ≤ |(D : ℝ)| ^ n * (a + 1) ^ n := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [one_pow] using pow_add_pow_le ha zero_le_one hn.ne'
  have hcard : (Fintype.card (Fin n → ι) : ℝ) = (r : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hnormM : ‖Mr‖ ≤ ((r : ℝ) * |(D : ℝ)| * (a + 1)) ^ n :=
    (l2_opNorm_le_card_mul_of_norm_apply_le hMle).trans_eq (by rw [hcard, mul_pow, mul_pow]; ring)
  have hnormE : ‖Mr - Z‖ ≤ ((r : ℝ) * |(D : ℝ)| / 2 ^ c) ^ n :=
    (l2_opNorm_le_card_mul_of_norm_apply_le hsub).trans_eq (by rw [hcard, pow_mul]; ring)
  -- The determinant bound with `k = rank Z = rank P`, then the counting step.
  have hrank : Z.rank = P.rank := by
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))]
    exact P.rank_map (Rat.castHom ℝ)
  have hkN : Z.rank ≤ Fintype.card (Fin n → ι) := rank_le_card_height Z
  have hdet1 : 1 ≤ ‖Mr.det‖ := by
    rw [← Int.cast_det, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have hbound := (hdet1.trans (norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow Mr Z le_rfl
    hkN)).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnormM _)
      (pow_le_pow_left₀ (norm_nonneg _) hnormE _) (by positivity) (by positivity))
  have h := le_mul_of_one_le_pow_mul_pow hρ0 hρ1 hn hbound
  rwa [hcard, hrank] at h

/-- A sum of `m` restrictions of `T` by matrices with entries at most `2 ^ h` in absolute value has
coordinates at most `m (2 ^ h) ^ |J|` times the sum of the absolute values of the coordinates of
`T`. -/
private theorem abs_sum_kroneckerPi_mulVec_apply_le {J : Type*} [Fintype J] [DecidableEq J]
    {T : CoordTensor ℚ J} {d : J → ℕ} {m : ℕ} {h : ℝ}
    {A : Fin m → ∀ p, Matrix (Fin (d p)) (Fin (T.dim p)) ℚ}
    (hA : ∀ k p i j, |(A k p i j : ℝ)| ≤ 2 ^ h) (x : ∀ p, Fin (d p)) :
    |(((∑ k, kroneckerPi (A k) *ᵥ T.coeff) x : ℚ) : ℝ)| ≤
      m * ((2 : ℝ) ^ h) ^ Fintype.card J * ∑ y, |(T.coeff y : ℝ)| := by
  simp only [Finset.sum_apply, mulVec, dotProduct, kroneckerPi_apply]
  push_cast
  calc _ ≤ ∑ k, ∑ y, |∏ p, (A k p (x p) (y p) : ℝ)| * |(T.coeff y : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul]))
    _ ≤ ∑ _k : Fin m, ∑ y, ((2 : ℝ) ^ h) ^ Fintype.card J * |(T.coeff y : ℝ)| := by
        gcongr with k _ y _
        rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => hA k p _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, mul_assoc]

/-- The block at the power `n`. If `X ^ n` is `(c n)`-close to a sum of `m`
restrictions of `Y ^ n` by matrices with entries at most `2 ^ h`, then the Kronecker power of a
block `B` of the flattening of `X` at `S` is `(c n)`-close to a matrix `P` of rank at most
`m (Y.flatRank S) ^ n`, with entries at most `m (2 ^ h) ^ |J| σ ^ n`, where `σ` is the sum of the
absolute values of the coordinates of `Y`. -/
private theorem exists_isPClose_kroneckerPi_submatrix_flattening {J : Type*} [Fintype J]
    [DecidableEq J] {X Y : CoordTensor ℚ J} (S : Finset J) {r : ℕ}
    (f : Fin r → ∀ p : {p // p ∈ S}, Fin (X.dim p)) (g : Fin r → ∀ p : {p // p ∉ S}, Fin (X.dim p))
    {n m c : ℕ} {h : ℝ}
    {A : Fin m → ∀ p, Matrix (Fin ((npowRec n X).dim p)) (Fin ((npowRec n Y).dim p)) ℚ}
    (hA : ∀ k p i j, |(A k p i j : ℝ)| ≤ 2 ^ h)
    (hclose : ∀ x, IsPClose (c * n) ((npowRec n X).coeff x)
      (∑ k, (kroneckerPi (A k) *ᵥ (npowRec n Y).coeff) x)) :
    ∃ P : Matrix (Fin n → Fin r) (Fin n → Fin r) ℚ,
      (∀ k l, IsPClose (c * n)
        ((kroneckerPi (fun _ : Fin n => (X.flattening S).submatrix f g) k l : ℚ) : ℂ)
        ((P k l : ℚ) : ℂ)) ∧
      (∀ k l, |(P k l : ℝ)| ≤
        m * ((2 : ℝ) ^ h) ^ Fintype.card J * (∑ y, |(Y.coeff y : ℝ)|) ^ n) ∧
      P.rank ≤ m * Y.flatRank S ^ n := by
  obtain ⟨ρ, γ, hργ⟩ := exists_submatrix_flattening_npowRec_eq_kroneckerPi S X n
  set rows := fun k : Fin n → Fin r => ρ fun i => f (k i)
  set cols := fun l : Fin n → Fin r => γ fun i => g (l i)
  have hXb : ((npowRec n X).flattening S).submatrix rows cols =
      kroneckerPi fun _ : Fin n => (X.flattening S).submatrix f g := by
    rw [kroneckerPi_submatrix (fun _ => f) (fun _ => g), ← hργ, submatrix_submatrix]
    -- `rows` and `cols` are the compositions `ρ ∘ (f ∘ ·)` and `γ ∘ (g ∘ ·)`.
    rfl
  -- `P` is the block of the tensor `Pn` whose coordinates are the sum of the restrictions.
  let Pn : CoordTensor ℚ J := ⟨(npowRec n X).dim, ∑ k, kroneckerPi (A k) *ᵥ (npowRec n Y).coeff⟩
  have hσ : ∑ y, |((npowRec n Y).coeff y : ℝ)| = (∑ y, |(Y.coeff y : ℝ)|) ^ n := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (sum_abs_coeff_npowRec Y n)
    push_cast at h
    exact h
  refine ⟨(Pn.flattening S).submatrix rows cols, fun k l => ?_, fun k l => ?_, ?_⟩
  · rw [← hXb]
    simpa [Pn, flattening_apply, Finset.sum_apply] using
      hclose ((Equiv.piEquivPiSubtypeProd (· ∈ S) _).symm (rows k, cols l))
  · simp only [Pn, submatrix_apply, flattening_apply]
    rw [← hσ]
    exact abs_sum_kroneckerPi_mulVec_apply_le hA _
  · calc ((Pn.flattening S).submatrix rows cols).rank ≤ Pn.flatRank S := by
          rw [flatRank_def]
          exact rank_submatrix_le_of_finite_width _ _ _
      _ ≤ Fintype.card (Fin m) * (npowRec n Y).flatRank S :=
        flatRank_le_card_mul_of_coeff_eq_sum S (A := A) rfl
      _ ≤ m * Y.flatRank S ^ n := by
        rw [Fintype.card_fin]
        exact Nat.mul_le_mul le_rfl (flatRank_npowRec_le S Y n)

/-- Clearing the denominators of a square matrix `B` over `ℚ` with nonzero determinant: some
`D • B`, `D ≠ 0`, is integral, with determinant `2 ^ e u` for some odd `u`. -/
private theorem exists_intCast_eq_mul_det_eq_two_pow_mul_odd {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℚ} (hB : B.det ≠ 0) :
    ∃ (D : ℤ) (B' : Matrix ι ι ℤ) (e : ℕ) (u : ℤ), D ≠ 0 ∧ (∀ i j, (B' i j : ℚ) = D * B i j) ∧
      Odd u ∧ B'.det = 2 ^ e * u := by
  obtain ⟨⟨D, hD⟩, hDB⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (ι × ι)) fun ij => B ij.1 ij.2
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hD
  choose B' hB' using fun i j => hDB (i, j) (Finset.mem_univ _)
  have hB'q (i j : ι) : (B' i j : ℚ) = D * B i j := by
    simpa [zsmul_eq_mul] using hB' i j
  have hdet0 : (of B').det ≠ 0 := by
    have h := Int.cast_det (R := ℚ) (of B')
    have hmap : (of B').map (Int.cast : ℤ → ℚ) = (D : ℚ) • B := by
      ext i j
      simp [hB'q]
    rw [hmap, det_smul] at h
    exact_mod_cast h ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hD0)) hB
  obtain ⟨e, u₀, hu₀, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hdet0)
  have hu₀' : Odd (u₀ : ℤ) := by exact_mod_cast hu₀
  rcases Int.natAbs_eq (of B').det with h | h
  · exact ⟨D, of B', e, u₀, hD0, hB'q, hu₀', by rw [h, he]; push_cast; ring⟩
  · exact ⟨D, of B', e, -u₀, hD0, hB'q, hu₀'.neg, by rw [h, he]; push_cast; ring⟩

/-- **Modularity of flattening ranks**: if `DyadicLE X Y`, then across every cut `S`
the flattening rank of `X` is at most that of `Y`. -/
theorem flatRank_le_of_dyadicLE {J : Type*} [Fintype J] [DecidableEq J]
    {X Y : CoordTensor ℚ J} (hXY : DyadicLE X Y) (S : Finset J) :
    X.flatRank S ≤ Y.flatRank S := by
  by_contra! hlt
  set r := X.flatRank S
  set s := Y.flatRank S
  have hr : 0 < r := hlt.trans_le' (Nat.zero_le s)
  -- An invertible `r × r` block `B` of the flattening of `X`, and `D ≠ 0` with `D • B` integral.
  obtain ⟨f, g, hB⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (flatRank_def X S).le
  obtain ⟨D, B', e, u, hD0, hB', hu, hdet⟩ := exists_intCast_eq_mul_det_eq_two_pow_mul_odd hB
  -- The constants `c`, `ε` and `C`.
  set c := e + r * D.natAbs + 1
  have hc : (Fintype.card (Fin r) : ℝ) * |(D : ℝ)| < 2 ^ c := by
    rw [Fintype.card_fin, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast (show r * D.natAbs < c by omega).trans c.lt_two_pow_self
  set ε := Real.logb 2 (2 * r / (2 * s + 1))
  have hrs : (2 * s + 1 : ℝ) < 2 * r := by exact_mod_cast (by omega : 2 * s + 1 < 2 * r)
  have hε0 : 0 < ε := Real.logb_pos one_lt_two ((one_lt_div (by positivity)).2 hrs)
  have h2ε : (2 : ℝ) ^ ε = 2 * r / (2 * s + 1) :=
    Real.rpow_logb two_pos (by norm_num) (by positivity)
  obtain ⟨C, hC⟩ := dyadicLE_iff.1 hXY ε hε0 c (by omega)
  -- The constant `Λ`, uniform in `n`, and `q = 2 ^ ε s / r < 1`.
  set a := (2 : ℝ) ^ ε * ((2 : ℝ) ^ C) ^ Fintype.card J * ∑ y, |(Y.coeff y : ℝ)|
  obtain ⟨Λ, hΛ, hpow⟩ := exists_pow_le_mul_rank hD0 hB' hu hdet (by omega) hc
    (a := a) (by positivity)
  set q := (2 : ℝ) ^ ε * s / r
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity), h2ε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < r by exact_mod_cast hr]
  have hev : ∀ᶠ n : ℕ in atTop, Λ * q ^ n < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul Λ
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 1 one_pos
  obtain ⟨n, ⟨m, A, hm, hA, hclose⟩, hΛn, hn⟩ :=
    (hC.and (hev.and (eventually_gt_atTop 0))).exists
  -- At the power `n`: `r ^ n ≤ Λ rank P ≤ Λ m s ^ n ≤ Λ (2 ^ ε s) ^ n`, against `Λ q ^ n < 1`.
  obtain ⟨P, hPclose, hP, hrankP⟩ := exists_isPClose_kroneckerPi_submatrix_flattening S f g
    (fun k p i j => (hA k p i j).abs_le) hclose
  have hPa (k l : Fin n → Fin r) : |(P k l : ℝ)| ≤ a ^ n := by
    refine (hP k l).trans ?_
    rw [Real.rpow_mul_natCast zero_le_two] at hm ⊢
    calc _ ≤ ((2 : ℝ) ^ ε) ^ n * (((2 : ℝ) ^ C) ^ n) ^ Fintype.card J *
          (∑ y, |(Y.coeff y : ℝ)|) ^ n := by gcongr
      _ = a ^ n := by simp only [a]; ring
  have hmain : (r : ℝ) ^ n ≤ Λ * ((2 : ℝ) ^ ε * s) ^ n := by
    have h := hpow n hn P hPa hPclose
    rw [Fintype.card_fin] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    calc (P.rank : ℝ) ≤ m * (s : ℝ) ^ n := by exact_mod_cast hrankP
      _ ≤ 2 ^ (ε * n) * (s : ℝ) ^ n := by gcongr
      _ = ((2 : ℝ) ^ ε * s) ^ n := by rw [Real.rpow_mul_natCast zero_le_two, mul_pow]
  refine absurd hΛn (not_lt.2 ?_)
  rwa [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), one_mul]

end TauCeti.CoordTensor
