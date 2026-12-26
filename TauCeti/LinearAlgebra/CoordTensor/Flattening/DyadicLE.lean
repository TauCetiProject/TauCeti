/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.DyadicLE
public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Prime.Int
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Data.Int.Factorization.Basic
import TauCeti.LinearAlgebra.Matrix.Integer
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Flattening ranks under the two-error comparison

If `DyadicLE X Y` (`TauCeti.CoordTensor.DyadicLE`), then across every cut `S` the flattening
rank of `X` is at most that of `Y` (`TauCeti.CoordTensor.flatRank_le_of_dyadicLE`).

Suppose that `s = Y.flatRank S < X.flatRank S = r`. Choose an invertible `r × r` block `B` of the
flattening of `X`, with denominator `D = B.den`, so that `D • B = B.num` is integral, and write
`det (D • B) = 2 ^ e u` with `u` odd. Choose an `ε > 0` with `2 ^ ε s < r` and an integer `c > e`
with `r D < 2 ^ c`. For large `n`, the power `X ^ n` is `(c n)`-close to a sum `P` of at most
`2 ^ (ε n)` restrictions of `Y ^ n` by matrices of height at most `C n`, so the block `B ^ {⊗ n}`
of the flattening of `X ^ n` is `B ^ {⊗ n} = P' + G + L` with `P'` the corresponding block of `P`,
`G` in `2 ^ (c n) ℤ` and the entries of `L` at most `2 ^ (-c n)`. The block `P'` has rank at most
`2 ^ (ε n) s ^ n`, by the submultiplicativity of flattening ranks, and entries at most exponential
in `n`.

The integral matrix `M = D ^ n (B ^ {⊗ n} - G) = D ^ n (P' + L)` has nonzero determinant: after
multiplication by the Kronecker power of the adjugate of `D • B` it is `2 ^ (e n)` times a matrix
congruent to the identity modulo `2` (`Matrix.det_kroneckerPi_sub_ne_zero`). So
`1 ≤ ‖det M‖ ≤ ‖M‖ ^ k ‖D ^ n L‖ ^ (r ^ n - k)` with `k = rank P'`
(`Matrix.norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow`), with
`‖M‖ ≤ K ^ n` and `‖D ^ n L‖ ≤ ρ ^ n` for constants `K` and `ρ = r D / 2 ^ c < 1`. Taking
logarithms gives `r ^ n ≤ Λ k ≤ Λ (2 ^ ε s) ^ n` for a constant `Λ`, which fails for large `n`.

The theorem needs neither dyadic entries of `X` and `Y` (the denominator `D` of the block need not
be a power of `2`) nor a nonempty proper cut.

## Main results

* `TauCeti.CoordTensor.flatRank_le_of_dyadicLE`: the flattening rank is monotone under `DyadicLE`.

## References

* OpenAI, *Arithmetic tensor geometry*, 2026, Lemma 5.2, last clause.
-/

public section

open Filter Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace TauCeti.CoordTensor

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

/-- The integral approximation at a power `n`. Let `D` be the denominator of `B`, so that the
numerator `D • B` is integral, with determinant `2 ^ e u`, `u` odd, and let `e n < c n`. If
`B ^ {⊗ n}` is entrywise `(c n)`-close to `P`, some integral matrix with nonzero determinant lies
entrywise within `D ^ n 2 ^ (-c n)` of `D ^ n P`. -/
private theorem exists_det_ne_zero_abs_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℚ} {e c n : ℕ} {u : ℤ} (hu : Odd u) (hdet : B.num.det = 2 ^ e * u)
    (hecn : e * n < c * n)
    {P : Matrix (Fin n → ι) (Fin n → ι) ℚ}
    (hclose : ∀ k l,
      IsPClose (c * n) ((kroneckerPi (fun _ : Fin n => B) k l : ℚ) : ℂ) ((P k l : ℚ) : ℂ)) :
    ∃ M : Matrix (Fin n → ι) (Fin n → ι) ℤ, M.det ≠ 0 ∧
      ∀ k l, |(M k l : ℝ) - (B.den : ℝ) ^ n * P k l| ≤
        (B.den : ℝ) ^ n * ((2 : ℝ) ^ (c * n))⁻¹ := by
  -- The large error: `B ^ {⊗ n} - P - 2 ^ (c n) g` has entries at most `2 ^ (-c n)`.
  have hg (k l : Fin n → ι) : ∃ g : ℤ, |((kroneckerPi (fun _ : Fin n => B) k l : ℚ) : ℝ) -
      P k l - 2 ^ (c * n) * g| ≤ ((2 : ℝ) ^ (c * n))⁻¹ :=
    isPClose_ofReal_iff.1 (by simpa only [Complex.ofReal_ratCast] using hclose k l)
  choose g hg using hg
  -- With `D = B.den`, the matrix `M = D ^ n (B ^ {⊗ n} - 2 ^ (c n) g)` is integral.
  refine ⟨kroneckerPi (fun _ : Fin n => B.num) - ((B.den : ℤ) ^ n * 2 ^ (c * n)) • of g,
    det_kroneckerPi_sub_ne_zero Int.prime_two (fun _ => Int.two_dvd_ne_zero.2 (Int.odd_iff.1 hu))
      (fun _ => hdet) fun k l => ?_, fun k l => ?_⟩
  · rw [Matrix.smul_apply, of_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 hecn) _) _
  · have hB'r (i j : ι) : (B.num i j : ℝ) = B.den * (B i j : ℝ) := by
      have h := congrArg (Rat.cast : ℚ → ℝ) (B.num_apply_eq_den_mul i j)
      push_cast at h
      exact h
    have hgkl := hg k l
    simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      kroneckerPi_apply] at hgkl ⊢
    push_cast at hgkl ⊢
    rw [Finset.prod_congr rfl fun i _ => hB'r _ _, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    calc _ = |(B.den : ℝ) ^ n * ((∏ i, (B (k i) (l i) : ℝ)) - P k l - 2 ^ (c * n) * g k l)| := by
          ring_nf
      _ ≤ (B.den : ℝ) ^ n * ((2 : ℝ) ^ (c * n))⁻¹ := by
          rw [abs_mul, abs_pow, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left hgkl (by positivity)

/-- The estimate at the powers `n ≥ 1`. Let `B` be a square matrix over `ℚ`
with `r` rows and denominator `D`, such that the numerator `D • B` has determinant `2 ^ e u` with
`u` odd, and let `c > e` with `r D < 2 ^ c`. There is a constant `Λ` such that, whenever
`B ^ {⊗ n}` is entrywise `(c n)`-close to a matrix `P` with entries at most `a ^ n`,
`r ^ n ≤ Λ rank P`. -/
private theorem exists_pow_le_mul_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℚ} {e c : ℕ} {u : ℤ} (hu : Odd u) (hdet : B.num.det = 2 ^ e * u)
    (hec : e < c) (hc : (Fintype.card ι : ℝ) * B.den < 2 ^ c)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ n, 0 < n → ∀ P : Matrix (Fin n → ι) (Fin n → ι) ℚ,
      (∀ k l, |(P k l : ℝ)| ≤ a ^ n) →
      (∀ k l, IsPClose (c * n) ((kroneckerPi (fun _ : Fin n => B) k l : ℚ) : ℂ) ((P k l : ℚ) : ℂ)) →
      (Fintype.card ι : ℝ) ^ n ≤ Λ * P.rank := by
  set r := Fintype.card ι
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exact ⟨0, le_rfl, fun n hn _ _ _ => by simp [hr, zero_pow hn.ne']⟩
  have hD : (1 : ℝ) ≤ B.den := by exact_mod_cast Nat.one_le_iff_ne_zero.2 B.den_ne_zero
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hK : 1 ≤ (r : ℝ) * B.den * (a + 1) := by
    nlinarith [mul_le_mul hr' hD zero_le_one (by positivity)]
  have hρ0 : 0 < (r : ℝ) * B.den / 2 ^ c := by positivity
  have hρ1 : (r : ℝ) * B.den / 2 ^ c < 1 := (div_lt_one (by positivity)).2 hc
  refine ⟨_, add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hK)
    (neg_pos.2 (Real.log_neg hρ0 hρ1)).le), fun n hn P hP hclose => ?_⟩
  obtain ⟨M, hM, hMP⟩ :=
    exists_det_ne_zero_abs_sub_le hu hdet (Nat.mul_lt_mul_of_pos_right hec hn) hclose
  -- In the `ℓ²` operator norm, `‖M‖ ≤ K ^ n` and `‖M - D ^ n P‖ ≤ ρ ^ n`, `D = B.den`.
  set Mr := M.map (Int.cast : ℤ → ℝ)
  set Z := ((B.den : ℝ) ^ n) • P.map (Rat.cast : ℚ → ℝ)
  have hsub (k l : Fin n → ι) : ‖(Mr - Z) k l‖ ≤ (B.den : ℝ) ^ n * ((2 : ℝ) ^ (c * n))⁻¹ := by
    simpa [Mr, Z] using hMP k l
  have hMle (k l : Fin n → ι) : ‖Mr k l‖ ≤ (B.den : ℝ) ^ n * (a + 1) ^ n := by
    have hZ : ‖Z k l‖ ≤ (B.den : ℝ) ^ n * a ^ n := by
      simp only [Z, Matrix.smul_apply, map_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
        Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hP k l) (by positivity)
    have h2 : ((2 : ℝ) ^ (c * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    calc ‖Mr k l‖ ≤ ‖Z k l‖ + ‖(Mr - Z) k l‖ := by
          simpa [Matrix.sub_apply] using norm_add_le (Z k l) ((Mr - Z) k l)
      _ ≤ (B.den : ℝ) ^ n * a ^ n + (B.den : ℝ) ^ n * 1 :=
        add_le_add hZ ((hsub k l).trans (by gcongr))
      _ ≤ (B.den : ℝ) ^ n * (a + 1) ^ n := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [one_pow] using pow_add_pow_le ha zero_le_one hn.ne'
  have hcard : (Fintype.card (Fin n → ι) : ℝ) = (r : ℝ) ^ n := by simp [r]
  have hnormM : ‖Mr‖ ≤ ((r : ℝ) * B.den * (a + 1)) ^ n :=
    (l2_opNorm_le_card_mul_of_norm_apply_le hMle).trans_eq (by rw [hcard, mul_pow, mul_pow]; ring)
  have hnormE : ‖Mr - Z‖ ≤ ((r : ℝ) * B.den / 2 ^ c) ^ n :=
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

/-- **Modularity of flattening ranks**: if `DyadicLE X Y`, then across every cut `S`
the flattening rank of `X` is at most that of `Y`. -/
theorem flatRank_le_of_dyadicLE {J : Type*} [Fintype J] [DecidableEq J]
    {X Y : CoordTensor ℚ J} (hXY : DyadicLE X Y) (S : Finset J) :
    X.flatRank S ≤ Y.flatRank S := by
  by_contra! hlt
  set r := X.flatRank S
  set s := Y.flatRank S
  have hr : 0 < r := hlt.trans_le' (Nat.zero_le s)
  -- An invertible `r × r` block `B` of the flattening of `X`; `B.den • B = B.num` is integral.
  obtain ⟨f, g, hB⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (flatRank_def X S).le
  set B := (X.flattening S).submatrix f g
  obtain ⟨e, u, hu, hdet⟩ := Int.exists_eq_two_pow_mul_odd (mt det_num_eq_zero_iff.1 hB)
  -- The constants `c`, `ε` and `C`.
  set c := e + r * B.den + 1
  have hc : (Fintype.card (Fin r) : ℝ) * B.den < 2 ^ c := by
    rw [Fintype.card_fin]
    exact_mod_cast (show r * B.den < c by omega).trans c.lt_two_pow_self
  set ε := Real.logb 2 (2 * r / (2 * s + 1))
  have hrs : (2 * s + 1 : ℝ) < 2 * r := by exact_mod_cast (by omega : 2 * s + 1 < 2 * r)
  have hε0 : 0 < ε := Real.logb_pos one_lt_two ((one_lt_div (by positivity)).2 hrs)
  have h2ε : (2 : ℝ) ^ ε = 2 * r / (2 * s + 1) :=
    Real.rpow_logb two_pos (by norm_num) (by positivity)
  obtain ⟨C, hC⟩ := dyadicLE_iff.1 hXY ε hε0 c (by omega)
  -- The constant `Λ`, uniform in `n`, and `q = 2 ^ ε s / r < 1`.
  set a := (2 : ℝ) ^ ε * ((2 : ℝ) ^ C) ^ Fintype.card J * ∑ y, |(Y.coeff y : ℝ)|
  obtain ⟨Λ, hΛ, hpow⟩ := exists_pow_le_mul_rank hu hdet (by omega) hc
    (a := a) (by positivity)
  set q := (2 : ℝ) ^ ε * s / r
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity), h2ε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < r by exact_mod_cast hr]
  have hev : ∀ᶠ n : ℕ in atTop, Λ * q ^ n < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul Λ
    exact h.eventually_lt_const (by simp)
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
