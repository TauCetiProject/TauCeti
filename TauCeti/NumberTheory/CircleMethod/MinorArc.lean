/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.PrimeExpSum
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.CircleMethod.VaughanBound

/-!
# Vinogradov's minor-arc bound

For an exponential sum over primes `S(α) = ∑_{n=1}^N Λ(n) e(nα)` (`TauCeti.primeExpSum`), this
file proves Vinogradov's minor-arc bound in Vaughan's form.

* `TauCeti.norm_primeExpSum_le_mul` and `TauCeti.norm_primeExpSum_le`: whenever `q ≥ 1`,
  `gcd(c, q) = 1`, and `|α - c / q| ≤ q⁻²`,
  `|S(α)| ≤ 896 (N / √q + N^(4/5) + √(N q)) (log N)⁴`.
  For `q ≤ N` this specializes `TauCeti.norm_sum_vonMangoldt_smul_expTwoPiI_le` at
  `U = V = ⌊N^(2/5)⌋`; for `q > N` it follows directly from the trivial bound `|S(α)| ≤ ψ(N)`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 25.
* R. C. Vaughan, *Sommes trigonométriques sur les nombres premiers*, C. R. Acad. Sci. Paris
  Sér. A 285 (1977), 981–983.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
* I. M. Vinogradov, *Representation of an odd number as a sum of three primes*, Dokl. Akad. Nauk
  SSSR 15 (1937), 291–294.
-/

public section

noncomputable section

open Finset
open scoped Real ArithmeticFunction.vonMangoldt Chebyshev

namespace TauCeti

/-! ### Vaughan's bound at `U = V = ⌊N^(2/5)⌋` -/

-- proof-specific: bounds a type I summand of Vaughan's bound once `M ≤ N^(4/5)` and `K ≤ N`
private theorem vaughan_typeI_term_le {N q M K : ℕ} (hqN : q ≤ N)
    (hM : (M : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ)) (hKN : K ≤ N) :
    ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log K ≤
      12 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
  rcases lt_or_ge N 2 with hN | hN
  · have : K ≤ 1 := by omega
    interval_cases K <;>
      simp only [CharP.cast_eq_zero, Nat.cast_one, Real.log_zero, Real.log_one, mul_zero] <;>
      positivity
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [CharP.cast_eq_zero, div_zero, add_zero, mul_zero, Real.log_zero, zero_mul]
    positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hMN : M ≤ N := by exact_mod_cast hM.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
  have hNq : (N : ℝ) / q ≤ (N : ℝ) / √q := div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_self_iff.2 (.inr hq1))
  have hq_sq : (q : ℝ) ≤ √(N * q) :=
    Real.le_sqrt_of_sq_le (by nlinarith [(Nat.cast_le (α := ℝ)).2 hqN])
  have hL := Real.one_half_le_log_of_two_le (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  -- `log (2 M q) ≤ 3 log N`, as each of the three factors is at most `N`.
  have hlogM : Real.log (2 * M * q) ≤ 3 * Real.log N := by
    have h := Real.log_prod_natCast_le_card_mul_log (s := univ) (f := ![2, M, q]) (N := N)
      (by simp [Fin.forall_fin_succ, hN, hMN, hqN])
    rw [Fin.prod_univ_three, card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hlogK : Real.log K ≤ Real.log N := Real.log_natCast_le_log_natCast hKN
  have hL2 : Real.log N ^ 2 ≤ 4 * Real.log N ^ 4 := by
    have : 1 ≤ 4 * Real.log N ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log N)]
  set S : ℝ := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
  have h0 : 0 ≤ Real.log (2 * M * q) := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul]
    exact Real.log_natCast_nonneg _
  have : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  calc ((N : ℝ) / q + M + q) * Real.log (2 * M * q) * Real.log K
      ≤ S * (3 * Real.log N) * Real.log N := by gcongr; linarith
    _ = 3 * S * Real.log N ^ 2 := by ring
    _ ≤ 3 * S * (4 * Real.log N ^ 4) := by gcongr
    _ = 12 * S * Real.log N ^ 4 := by ring

-- proof-specific: bounds the inner square root of Vaughan's type II term when `N^(2/5) ≤ 2 U`
private theorem sqrt_typeII_inner_le {N q U : ℕ} (hU : (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * U) :
    √(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤
      2 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hU0 : (0 : ℝ) < U := by linarith [Real.rpow_pos_of_pos hN0 (2 / 5 : ℝ)]
  have hNU : (N : ℝ) ^ 2 / U ≤ 2 * (N : ℝ) ^ (8 / 5 : ℝ) := by
    rw [div_le_iff₀ hU0]
    calc (N : ℝ) ^ 2 = (N : ℝ) ^ (8 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
      _ ≤ (N : ℝ) ^ (8 / 5 : ℝ) * (2 * U) := by gcongr
      _ = 2 * (N : ℝ) ^ (8 / 5 : ℝ) * U := by ring
  have h85 : (N : ℝ) ^ (8 / 5 : ℝ) = ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hN0.le]; norm_num
  have hsq : (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) ≤
      (2 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q))) ^ 2 := by
    have h1 : (N : ℝ) * ((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) =
        2 * ((N : ℝ) ^ 2 / U) + ((N : ℝ) / √q) ^ 2 + (√((N : ℝ) * q)) ^ 2 := by
      rw [Real.div_sqrt_sq (Nat.cast_nonneg q), Real.sq_sqrt (by positivity)]; ring
    rw [h1]
    have ha : 0 ≤ (N : ℝ) / √q := by positivity
    have hb : 0 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hc : 0 ≤ √((N : ℝ) * q) := by positivity
    -- `2 N² / U ≤ 4 (N^(4/5))²`, and the three squares are dominated by `(2 (a + b + c))²`.
    nlinarith [hNU, h85]
  rw [← Real.sqrt_mul hN0.le]
  exact (Real.sqrt_le_left (by positivity)).2 hsq

-- proof-specific: bounds the type II term of Vaughan's bound once `N^(2/5) ≤ 2 U`
private theorem vaughan_typeII_le {N q U : ℕ} (hqN : q ≤ N)
    (hU : (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * U) :
    6 * ((Nat.log 2 N : ℝ) + 1) * √N * Real.log N *
        √(((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) * Real.log (2 * N * q)) ≤
      288 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simp
  set S : ℝ := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
  have hL := Real.one_half_le_log_of_two_le (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  have h2 := Real.one_half_le_log_of_two_le (le_refl (2 : ℝ))
  have hnatLog : (Nat.log 2 N : ℝ) + 1 ≤ 4 * Real.log N := by
    have hle := Real.natLog_le_log_div_log (b := 2) (c := 2) one_lt_two (by norm_num) N
    rw [le_div_iff₀ (by linarith)] at hle; nlinarith
  -- `log (2 N q) ≤ 3 log N`, as each of the three factors is at most `N`.
  have hlogNq : Real.log (2 * N * q) ≤ 3 * Real.log N := by
    have h := Real.log_prod_natCast_le_card_mul_log (s := univ) (f := ![2, N, q]) (N := N)
      (by simp [Fin.forall_fin_succ, hN, hqN])
    rw [Fin.prod_univ_three, card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hsqrtLog : √(Real.log (2 * N * q)) ≤ 3 * Real.log N :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have hinner := sqrt_typeII_inner_le (q := q) hU
  have hL3 : Real.log N ^ 3 ≤ 2 * Real.log N ^ 4 := by
    have : 0 ≤ Real.log N ^ 3 := by positivity
    nlinarith
  rw [Real.sqrt_mul (by positivity)]
  calc 6 * ((Nat.log 2 N : ℝ) + 1) * √N * Real.log N *
        (√((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q) * √(Real.log (2 * N * q)))
      = 6 * (((Nat.log 2 N : ℝ) + 1) * Real.log N * √(Real.log (2 * N * q))) *
          (√(N : ℝ) * √((N : ℝ) / U + (N : ℝ) / U + (N : ℝ) / q + q)) := by ring
    _ ≤ 6 * ((4 * Real.log N) * Real.log N * (3 * Real.log N)) * (2 * S) := by gcongr
    _ = 144 * S * Real.log N ^ 3 := by ring
    _ ≤ 144 * S * (2 * Real.log N ^ 4) := by gcongr
    _ = 288 * S * Real.log N ^ 4 := by ring

/-! ### Vinogradov's minor-arc bound -/

/-- **Vinogradov's minor-arc bound (explicit constant).** For every `N`, `q ≥ 1`, integer `c`
coprime to `q`, and real `α` with `|α - c / q| ≤ q⁻²`,
`|S(α)| ≤ 896 (N / √q + N^(4/5) + √(N q)) (log N)⁴`. -/
theorem norm_primeExpSum_le_mul {N q : ℕ} {α : ℝ} {c : ℤ} (hq : 1 ≤ q)
    (hc : Int.gcd c q = 1) (hα : |α - c / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖primeExpSum N α‖ ≤
      896 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL := Real.one_half_le_log_of_two_le (by exact_mod_cast hN : (2 : ℝ) ≤ N)
  have hL4 : 1 ≤ 16 * Real.log N ^ 4 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log N := by linarith
    linarith [pow_le_pow_left₀ zero_le_one h1 4]
  set S : ℝ := (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)
  have hpsi_le : ∀ {M : ℕ}, (M : ℝ) ≤ S → ψ M ≤ 32 * S * Real.log N ^ 4 := fun hM ↦ by
    have hpsi : ψ _ ≤ S * 2 := (Chebyshev.psi_le_mul_log_four (Nat.cast_nonneg _)).trans
      (mul_le_mul hM Real.log_four_le_two (Real.log_nonneg (by norm_num)) (by positivity))
    nlinarith
  rcases le_or_gt q N with hqN | hNq
  · -- Vaughan's bound at `U = V = ⌊N^(2/5)⌋`, using `U ≤ N^(2/5) ≤ 2 U` and `U² ≤ N^(4/5) ≤ N`.
    set U : ℕ := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    have hN25 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hUlo : (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * U := by linarith [Nat.div_two_lt_floor hN25]
    have hU_le : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hU_45 : (U : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
      hU_le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hUU_45 : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * U ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by gcongr
        _ = (N : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hUU_N : U * U ≤ N := by
      exact_mod_cast hUU_45.trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
    have hUS : (U : ℝ) ≤ S :=
      hU_45.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
    -- Both type I terms of Vaughan's bound, at `(M, K) = (U, N)` and `(U², U²)`.
    have hT := fun {M K : ℕ} ↦ vaughan_typeI_term_le (N := N) (M := M) (K := K) hqN
    have hT1 := hT hU_45 le_rfl
    have hT2 := hT hUU_45 hUU_N
    rw [Nat.cast_mul, ← mul_assoc (2 : ℝ)] at hT2
    have h_eq : primeExpSum N α = ∑ n ∈ Ioc 0 N, Λ n • expTwoPiI (n * α) := by
      rw [primeExpSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]
      exact sum_congr rfl fun n _ ↦ (Complex.real_smul ..).symm
    have hU : 0 < U := (Nat.one_le_floor_iff _).2 hN25
    have hv := norm_sum_vonMangoldt_smul_expTwoPiI_le (α := α) (a := c) hq hc hα hU hU N
    rw [← h_eq] at hv
    linarith [hpsi_le hUS, vaughan_typeII_le hqN hUlo]
  · -- For `q > N`, the trivial bound `|S(α)| ≤ ψ(N)` suffices, since `N ≤ √(N q) ≤ S`.
    have hN_sqrt : (N : ℝ) ≤ √(N * q) :=
      Real.le_sqrt_of_sq_le (by nlinarith [(Nat.cast_lt (α := ℝ)).2 hNq])
    have hNS : (N : ℝ) ≤ S := hN_sqrt.trans (le_add_of_nonneg_left (by positivity))
    linarith [norm_primeExpSum_le_psi N α, hpsi_le hNS, (by positivity : 0 ≤ S * Real.log N ^ 4)]

/-- **Vinogradov's minor-arc bound**, in Vaughan's form: there is an absolute constant `C` such
that for every `N`, `q ≥ 1`, integer `c` coprime to `q`, and real `α` with `|α - c / q| ≤ q⁻²`,
`|S(α)| ≤ C (N / √q + N^(4/5) + √(N q)) (log N)⁴`. -/
theorem norm_primeExpSum_le : ∃ C : ℝ, ∀ (N : ℕ) (α : ℝ) (c : ℤ) (q : ℕ),
    1 ≤ q → Int.gcd c q = 1 → |α - c / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖primeExpSum N α‖ ≤
        C * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √(N * q)) * Real.log N ^ 4 :=
  ⟨896, fun _ _ _ _ hq hc hα ↦ norm_primeExpSum_le_mul hq hc hα⟩

end TauCeti
