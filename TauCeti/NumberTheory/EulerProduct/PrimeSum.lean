/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.WeakPNT
import TauCeti.NumberTheory.LSeries.WienerIkehara.Smoothed

/-!
# Prime sums of Satake parameters from the analytic behaviour of an Euler product

Fix for every rational prime `p` finitely many complex numbers `α p j`, `j ∈ ι`, of modulus at
most `1`; these are the (unitarily normalized) Satake parameters of a unitary representation `ρ`
of a compact group at the Frobenius class `x_p`, and `∑ j, α p j` is the character value
`χ_ρ(x_p)`. Their Euler product is

`L(s) = ∏_p ∏_j (1 - α p j p ^ (-s))⁻¹`,

which converges absolutely on `Re s > 1`. Suppose that `L(s) = (s - 1) ^ (-c) M(s)` there, with
`c ∈ ℤ` and `M` holomorphic and nonvanishing at every point of the closed half-plane `Re s ≥ 1`:
so `L` continues to a neighbourhood of `Re s ≥ 1` with no zeros or poles there except one of order
`-c` at `s = 1`. Then

`∑_{p ≤ x} ∑ j, α p j = c x / log x + o(x / log x)`.

This is the analytic half of Serre's equidistribution criterion (Kedlaya, Theorem 24.2), for the
sequence indexed by the rational primes: applied to every nontrivial irreducible representation of
the compact group, with `c = 0`, it gives the vanishing of the averages of the nontrivial
characters over the Frobenius classes. For the trivial character, `ζ(s)` has `c = 1`, and the
statement is the prime number theorem.

## Proof

* The logarithm of the Euler product is the Dirichlet series with coefficient
  `(∑ j, α p j ^ (k + 1)) / (k + 1)` at `p ^ (k + 1)`, bounded by `#ι`; so on `Re s > 1`,
  `L(s)` is the exponential of that series and `-L'(s)/L(s)` is the Dirichlet series with
  coefficient `log p · ∑ j, α p j ^ (k + 1)` at `p ^ (k + 1)`.
* Writing `L = (s - 1) ^ (-c) M`, that series is `c / (s - 1) - M'(s) / M(s)`, and `M' / M` is
  continuous on `Re s ≥ 1`. The coefficients are dominated by `#ι Λ(n)`, whose Dirichlet series
  `-#ι ζ'/ζ` has the required boundary behaviour, so the Wiener–Ikehara theorem for complex
  coefficients under a majorant, `TauCeti.LSeries.wienerIkehara_of_norm_le`, gives
  `∑_{n ≤ x} log p · ∑ j, α p j ^ k = c x + o(x)`.
* The proper prime powers contribute at most `#ι (ψ(x) - θ(x)) = o(x)`, so
  `∑_{p ≤ x} log p · ∑ j, α p j = c x + o(x)`.
* Finally `|∑_{p ≤ x} a_p (log x - log p)| ≤ #ι (π(x) log x - θ(x)) = o(x)` for `|a_p| ≤ #ι`,
  which replaces `log p` by `log x`.

## Main results

* `TauCeti.tendsto_sum_mul_log_div_of_hasProd_eulerFactor`: under the hypotheses above,
  `(∑_{p ≤ x} ∑ j, α p j) · log x / x → c`.
* `TauCeti.tendsto_sum_primesLE_div_of_tendsto_sum_Icc_div`: for coefficients dominated by
  `C Λ(n)`, an asymptotic `A x + o(x)` for the partial sums passes to the sums over the primes.
* `TauCeti.tendsto_sum_primesLE_mul_log_div_of_tendsto_sum_primesLE_log_mul_div`: for bounded
  coefficients at the primes, `∑_{p ≤ x} log p · a p = A x + o(x)` gives
  `∑_{p ≤ x} a p = A x / log x + o(x / log x)`.

## Implementation notes

The identification of the Euler product with the exponential of a Dirichlet series follows
Mathlib's `DirichletCharacter.eulerProduct_log_eq_LSeries`, with the `#ι` local roots of each
factor in place of a single character value.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, §24.2.
* J.-P. Serre, *Abelian `l`-adic representations and elliptic curves*, Chapter I, Appendix.
-/

public section

open Filter Finset Complex Chebyshev
open scoped Topology Chebyshev ArithmeticFunction.vonMangoldt

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α : Nat.Primes → ι → ℂ}

/-- The coefficients of the logarithm of the Euler product `∏_p ∏_j (1 - α p j p ^ (-s))⁻¹`:
`(∑ j, α p j ^ (k + 1)) / (k + 1)` at `p ^ (k + 1)`, and `0` off the prime powers. -/
private noncomputable def logCoeff (α : Nat.Primes → ι → ℂ) (n : ℕ) : ℂ :=
  if h : IsPrimePow n then
    let pk := Nat.Primes.prodNatEquiv.symm ⟨n, h⟩
    (∑ j, α pk.fst j ^ (pk.snd + 1)) / ((pk.snd + 1 : ℕ) : ℂ)
  else 0

private lemma logCoeff_prime_pow (α : Nat.Primes → ι → ℂ) (p : Nat.Primes) (k : ℕ) :
    logCoeff α ((p : ℕ) ^ (k + 1)) = (∑ j, α p j ^ (k + 1)) / ((k + 1 : ℕ) : ℂ) := by
  have h : IsPrimePow ((p : ℕ) ^ (k + 1)) := (Nat.Primes.prodNatEquiv (p, k)).property
  have he : Nat.Primes.prodNatEquiv.symm ⟨_, h⟩ = (p, k) := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [logCoeff, h, ↓reduceDIte, he]

private lemma logCoeff_of_not_isPrimePow {n : ℕ} (h : ¬ IsPrimePow n) : logCoeff α n = 0 := by
  simp [logCoeff, h]

private lemma norm_sum_pow_le (hα : ∀ p j, ‖α p j‖ ≤ 1) (p : Nat.Primes) (k : ℕ) :
    ‖∑ j, α p j ^ k‖ ≤ Fintype.card ι := by
  calc ‖∑ j, α p j ^ k‖ ≤ ∑ j, ‖α p j ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hα p j)
    _ = Fintype.card ι := by simp

private lemma norm_logCoeff_le (hα : ∀ p j, ‖α p j‖ ≤ 1) (n : ℕ) :
    ‖logCoeff α n‖ ≤ Fintype.card ι := by
  by_cases h : IsPrimePow n
  · obtain ⟨⟨p, k⟩, hpk⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n, h⟩
    obtain rfl : (p : ℕ) ^ (k + 1) = n := congrArg Subtype.val hpk
    rw [logCoeff_prime_pow, norm_div]
    refine div_le_of_le_mul₀ (norm_nonneg _) (Nat.cast_nonneg _) ?_
    refine (norm_sum_pow_le hα p (k + 1)).trans ?_
    rw [Complex.norm_natCast]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast k.succ_pos)
  · simp [logCoeff_of_not_isPrimePow h]

private lemma logMul_logCoeff_prime_pow (α : Nat.Primes → ι → ℂ) (p : Nat.Primes) (k : ℕ) :
    LSeries.logMul (logCoeff α) ((p : ℕ) ^ (k + 1)) =
      (Real.log p : ℂ) * ∑ j, α p j ^ (k + 1) := by
  rw [LSeries.logMul, logCoeff_prime_pow, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow]
  have : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  push_cast
  field_simp

private lemma logMul_logCoeff_prime (α : Nat.Primes → ι → ℂ) (p : Nat.Primes) :
    LSeries.logMul (logCoeff α) p = (Real.log p : ℂ) * ∑ j, α p j := by
  simpa using logMul_logCoeff_prime_pow α p 0

private lemma norm_logMul_logCoeff_le (hα : ∀ p j, ‖α p j‖ ≤ 1) (n : ℕ) :
    ‖LSeries.logMul (logCoeff α) n‖ ≤ Fintype.card ι * Λ n := by
  by_cases h : IsPrimePow n
  · obtain ⟨⟨p, k⟩, hpk⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n, h⟩
    obtain rfl : (p : ℕ) ^ (k + 1) = n := congrArg Subtype.val hpk
    rw [logMul_logCoeff_prime_pow, norm_mul, ArithmeticFunction.vonMangoldt_apply_pow
      k.succ_ne_zero, ArithmeticFunction.vonMangoldt_apply_prime p.prop, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_sum_pow_le hα p (k + 1))
      (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
  · simpa [LSeries.logMul, logCoeff_of_not_isPrimePow h] using
      mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

private lemma LSeriesSummable_logCoeff (hα : ∀ p j, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (logCoeff α) s :=
  LSeriesSummable_of_le_const_mul_rpow hs ⟨Fintype.card ι, fun n _ ↦ by
    simpa using norm_logCoeff_le hα n⟩

private lemma abscissaOfAbsConv_logCoeff_lt (hα : ∀ p j, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (logCoeff α) < s.re := by
  refine (LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (x := 0)
    ⟨Fintype.card ι, fun n _ ↦ by simpa using norm_logCoeff_le hα n⟩).trans_lt ?_
  exact_mod_cast (by linarith : (0 : ℝ) + 1 < s.re)

/-- On `Re s > 1` the Euler product is the exponential of the Dirichlet series `logCoeff α`. -/
private lemma hasProd_exp_LSeries_logCoeff (hα : ∀ p j, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (∏ j, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹)
      (exp (LSeries (logCoeff α) s)) := by
  have hz (p : Nat.Primes) (j : ι) : ‖α p j * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖α p j‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * (1 / 2) :=
          mul_le_mul (hα p j) (norm_prime_cpow_le_one_half p hs) (norm_nonneg _) zero_le_one
      _ < 1 := by norm_num
  -- the Dirichlet series of `logCoeff α`, read over the pairs `(p, k)` indexing `p ^ (k + 1)`
  have hF : HasSum (fun pk : Nat.Primes × ℕ ↦ LSeries.term (logCoeff α) s (pk.1 ^ (pk.2 + 1)))
      (LSeries (logCoeff α) s) := by
    have hsupp : Function.support (LSeries.term (logCoeff α) s) ⊆ {n | IsPrimePow n} := by
      intro n hn
      by_contra h
      exact hn (by simp [LSeries.term_def, logCoeff_of_not_isPrimePow h])
    have h := (hasSum_subtype_iff_of_support_subset hsupp).mpr
      (LSeriesSummable_logCoeff hα hs).hasSum
    exact (Nat.Primes.prodNatEquiv.hasSum_iff.mpr h :)
  -- at each prime, the sum over `k` is the sum of the logarithms of the local factors
  have hfib (p : Nat.Primes) : HasSum (fun k : ℕ ↦ LSeries.term (logCoeff α) s (p ^ (k + 1)))
      (∑ j, -log (1 - α p j * (p : ℂ) ^ (-s))) := by
    refine (hasSum_sum fun j _ ↦ hasSum_taylorSeries_neg_log' (hz p j)).congr_fun fun k ↦ ?_
    have hp : ((p : ℕ) ^ (k + 1) : ℕ) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
    rw [LSeries.term_of_ne_zero hp, logCoeff_prime_pow, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← cpow_nat_mul, Nat.cast_pow, ← natCast_cpow_natCast_mul, mul_neg, cpow_neg]
    push_cast
    ring
  refine ((hF.prod_fiberwise hfib).cexp).congr_fun fun p ↦ ?_
  rw [Function.comp_apply, Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : 1 - α p j * (p : ℂ) ^ (-s) ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ ?_
    have := hz p j
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  rw [Complex.exp_neg, Complex.exp_log hne]

/-- If the Euler product is `(s - 1) ^ (-c) M(s)` on `Re s > 1`, then the Dirichlet series of the
coefficients `log p · ∑ j, α p j ^ k`, less the polar part `c / (s - 1)`, is `-M'(s) / M(s)`. -/
private lemma LSeries_logMul_logCoeff_sub_eq (hα : ∀ p j, ‖α p j‖ ≤ 1) {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes ↦ (∏ j, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹)
        ((s - 1) ^ (-c) * M s))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (LSeries.logMul (logCoeff α)) s - c / (s - 1) = -deriv M s / M s := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by simp [sub_eq_zero.mp h] at hs
  have heq : (fun z ↦ exp (LSeries (logCoeff α) z)) =ᶠ[𝓝 s] fun z ↦ (z - 1) ^ (-c) * M z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact (hasProd_exp_LSeries_logCoeff hα hz).unique (hprod z hz)
  have h1 := ((LSeries_hasDerivAt (abscissaOfAbsConv_logCoeff_lt hα hs)).cexp).congr_of_eventuallyEq
    heq.symm
  have h2 := (((hasDerivAt_zpow (-c) (s - 1) (.inl hs1)).comp s
    ((hasDerivAt_id s).sub_const 1)).mul (hM s hs.le).differentiableAt.hasDerivAt)
  have hd := h2.unique h1
  have he : exp (LSeries (logCoeff α) s) = (s - 1) ^ (-c) * M s := heq.self_of_nhds
  simp only [Function.comp_apply, id_eq, mul_one] at hd
  rw [he] at hd
  have hw : (s - 1) ^ (-c) ≠ 0 := zpow_ne_zero _ hs1
  have hM' := hM0 s hs.le
  rw [zpow_sub_one₀ hs1] at hd
  push_cast at hd
  have hd' : -(c : ℂ) * (s - 1)⁻¹ * M s + deriv M s =
      M s * -LSeries (LSeries.logMul (logCoeff α)) s := by
    apply mul_left_cancel₀ hw
    linear_combination hd
  rw [eq_div_iff hM']
  linear_combination hd'

/-- The Wiener–Ikehara step: the coefficients `log p · ∑ j, α p j ^ k` of `-L'/L` have partial sums
`c x + o(x)`. -/
private lemma tendsto_sum_Icc_logMul_logCoeff_div (hα : ∀ p j, ‖α p j‖ ≤ 1) {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes ↦ (∏ j, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, LSeries.logMul (logCoeff α) n) / x) atTop
      (𝓝 (c : ℂ)) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hΛ : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) = fun n ↦ Λ n := by
    ext n
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  -- the majorant `d Λ`, whose Dirichlet series is `-d ζ'/ζ`
  refine LSeries.wienerIkehara_of_norm_le (g := fun n ↦ d * Λ n)
    (H := fun s ↦ d * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1) s)
    (B := d) (G := fun s ↦ -deriv M s / M s) (fun n _ ↦ norm_logMul_logCoeff_le hα n)
    (fun σ hσ ↦ ?_) ?_ (fun s hs ↦ ?_) ?_
    (fun s hs ↦ (LSeries_logMul_logCoeff_sub_eq hα hM hM0 hprod hs).symm)
  · have h := LSeriesSummable.smul (d : ℂ)
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ) (by simpa using hσ))
    exact h.congr' _ (.of_forall fun n ↦ by simp)
  · exact continuousOn_const.mul
      (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux _)
  · rw [ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (isUnit_of_subsingleton _) hs,
      hΛ]
    have : (fun n ↦ ((d * Λ n : ℝ) : ℂ)) = (d : ℂ) • fun n ↦ (Λ n : ℂ) := by
      ext n
      simp
    rw [this, LSeries_smul]
    simp only [Nat.totient_one, Nat.cast_one, inv_one]
    ring
  · intro s hs
    exact (((hM s hs).deriv.continuousAt.neg).div (hM s hs).continuousAt
      (hM0 s hs)).continuousWithinAt

/-- **Removing the proper prime powers.** If `‖f n‖ ≤ C Λ(n)` and the partial sums of `f` are
`A x + o(x)`, then so are its partial sums over the primes: the proper prime powers up to `x`
contribute at most `C (ψ(x) - θ(x)) = o(x)`. -/
theorem tendsto_sum_primesLE_div_of_tendsto_sum_Icc_div {f : ℕ → ℂ} {C : ℝ} {A : ℂ}
    (hf : ∀ n, ‖f n‖ ≤ C * Λ n)
    (h : Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, f n) / x) atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) / x) atTop (𝓝 A) := by
  have hnp : Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊ with ¬ n.Prime, f n) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (mul_zero C ▸ (isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero).const_mul C)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, Pi.sub_apply, id, mul_div_assoc',
      psi_sub_theta_eq_sum_not_prime, ← Finset.Icc_add_one_left_eq_Ioc, zero_add, mul_sum]
    gcongr
    exact (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ hf n)
  have hfilter (N : ℕ) : {n ∈ Icc 1 N | n.Prime} = Nat.primesLE N := by
    ext n
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩⟩
  refine (sub_zero A ▸ h.sub hnp).congr fun x ↦ ?_
  rw [← sub_div, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, add_sub_cancel_right,
    hfilter]

/-- **Replacing `log p` by `log x`.** If `‖a p‖ ≤ C` at the primes and
`∑_{p ≤ x} log p · a p = A x + o(x)`, then `∑_{p ≤ x} a p = A x / log x + o(x / log x)`: the
difference `∑_{p ≤ x} a p (log x - log p)` is at most `C (π(x) log x - θ(x)) = o(x)`. -/
theorem tendsto_sum_primesLE_mul_log_div_of_tendsto_sum_primesLE_log_mul_div {a : ℕ → ℂ} {C : ℝ}
    {A : ℂ} (ha : ∀ p, p.Prime → ‖a p‖ ≤ C)
    (h : Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * a p) / x) atTop
      (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, a p) * (Real.log x : ℂ) / x) atTop (𝓝 A) := by
  have hlog : Tendsto (fun x : ℝ ↦ ((∑ p ∈ Nat.primesLE ⌊x⌋₊, a p) * (Real.log x : ℂ) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * a p) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (mul_zero C ▸ (isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero).const_mul C)
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hle (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) : Real.log p ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
        ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (by linarith)))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), id, mul_div_assoc',
      ← Nat.primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    gcongr
    calc ‖(∑ p ∈ Nat.primesLE ⌊x⌋₊, a p) * (Real.log x : ℂ) -
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * a p‖
        = ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, a p * ((Real.log x - Real.log p : ℝ) : ℂ)‖ := by
          rw [sum_mul, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun p _ ↦ ?_
          push_cast
          ring
      _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, C * (Real.log x - Real.log p) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hle p hp))]
          exact mul_le_mul_of_nonneg_right (ha p (Nat.prime_of_mem_primesLE hp))
            (sub_nonneg.mpr (hle p hp))
      _ = C * (#(Nat.primesLE ⌊x⌋₊) * Real.log x - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p) := by
          rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  refine (add_zero A ▸ h.add hlog).congr fun x ↦ ?_
  rw [← add_div, add_sub_cancel]

/-- **Prime sums of Satake parameters from the Euler product** (Kedlaya, Theorem 24.2, for the
sequence indexed by the rational primes). Let `α p j`, `j ∈ ι`, be complex numbers of modulus at
most `1`, and suppose that the Euler product `∏_p ∏_j (1 - α p j p ^ (-s))⁻¹` equals
`(s - 1) ^ (-c) M(s)` on `Re s > 1`, where `c ∈ ℤ` and `M` is holomorphic and nonvanishing at
every point of the closed half-plane `Re s ≥ 1`. Then the sums `∑_{p ≤ x} ∑ j, α p j` over the
primes `p ≤ x` are `c x / log x + o(x / log x)`. -/
theorem tendsto_sum_mul_log_div_of_hasProd_eulerFactor (hα : ∀ p j, ‖α p j‖ ≤ 1)
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Nat.Primes ↦ (∏ j, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹)
        ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ ((Nat.primesLE ⌊x⌋₊).subtype Nat.Prime : Finset Nat.Primes), ∑ j, α p j) *
        (Real.log x : ℂ) / x)
      atTop (𝓝 c) := by
  -- the character values, extended by `0` off the primes
  let a (n : ℕ) : ℂ := if h : n.Prime then ∑ j, α ⟨n, h⟩ j else 0
  have hlog (p : ℕ) (hp : p.Prime) :
      LSeries.logMul (logCoeff α) p = (Real.log p : ℂ) * a p := by
    simpa [a, hp] using logMul_logCoeff_prime α ⟨p, hp⟩
  have h := tendsto_sum_primesLE_mul_log_div_of_tendsto_sum_primesLE_log_mul_div
    (C := Fintype.card ι) (a := a) (fun p hp ↦ by simpa [a, hp] using norm_sum_pow_le hα ⟨p, hp⟩ 1)
    ((tendsto_sum_primesLE_div_of_tendsto_sum_Icc_div (norm_logMul_logCoeff_le hα)
      (tendsto_sum_Icc_logMul_logCoeff_div hα hM hM0 hprod)).congr fun x ↦ by
        rw [sum_congr rfl fun p hp ↦ hlog p (Nat.prime_of_mem_primesLE hp)])
  refine h.congr fun x ↦ ?_
  rw [← sum_subtype_of_mem _ fun p hp ↦ Nat.prime_of_mem_primesLE hp]
  exact congrArg (· * (Real.log x : ℂ) / x) (sum_congr rfl fun p _ ↦ by simp [a, p.property])

end TauCeti
