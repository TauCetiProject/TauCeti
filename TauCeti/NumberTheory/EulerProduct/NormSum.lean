/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal
import TauCeti.Analysis.SpecificLimits.WeightedGeometric
import TauCeti.NumberTheory.LSeries.WienerIkehara.Smoothed

/-!
# Character sums from Euler products over a family with integer norms

Let `N i` be positive integers indexed by a type `I` (for instance the norms `q_v` of the places
`v ∉ S` of a number field), and suppose that the scalar Euler product

`L₀(s) = ∏ᵢ (1 - N i ^ (-s))⁻¹`

equals `(s - 1)⁻¹ M₀(s)` on `Re s > 1`, with `M₀` holomorphic and nonvanishing at every point of
the closed half-plane `Re s ≥ 1`. Fix for every `i` finitely many complex numbers `α i j`,
`j ∈ ι`, of modulus at most `1`: the eigenvalues of `ρ(x_i)` for a unitary representation `ρ` of
a compact group and classes `x_i`, so that `∑ j, α i j = χ_ρ(x_i)`. If

`L(s) = ∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹ = (s - 1) ^ (-c) M(s)`

on `Re s > 1`, with `c ∈ ℤ` and `M` holomorphic and nonvanishing on `Re s ≥ 1`, then

`∑_{N i ≤ x} ∑ j, α i j = c x / log x + o(x / log x)`.

This is Kedlaya's Theorem 24.2, the analytic half of Serre's equidistribution criterion: with
`c = 0` for every nontrivial irreducible `ρ`, it makes the averages of the nontrivial characters
over the `x_i` tend to zero. For the trivial character (`L = L₀`, `c = 1`) it counts the `i` with
`N i ≤ x`. The bound `N i ≥ 2`, the convergence of `∑ᵢ N i ^ (-σ)` for `σ > 1`, and hence the
finiteness of each set `{i | N i ≤ x}`, all follow from the hypothesis on the scalar product.

## Proof

* Indexing `N i ^ (k + 1)` by the pairs `(i, k)`, the logarithm of `L(s)` is the Dirichlet series
  whose coefficient at `n` is the sum over `N i ^ (k + 1) = n` of
  `(∑ j, α i j ^ (k + 1)) / (k + 1)`, and `-L'(s) / L(s)` the one with the sums of
  `log (N i) · ∑ j, α i j ^ (k + 1)`.
* That series is `c / (s - 1) - M'(s) / M(s)`. Its coefficients are dominated by `#ι` times those
  of `-L₀'/L₀ = 1 / (s - 1) - M₀'/M₀`, so the Wiener–Ikehara theorem under a majorant,
  `TauCeti.LSeries.wienerIkehara_of_norm_le`, gives partial sums `c x + o(x)`.
* By Rankin's trick, the pairs `(i, k)` with `k ≥ 1` and `N i ^ (k + 1) ≤ x` contribute
  `O(x ^ (3 / 4))`, so `∑_{N i ≤ x} log (N i) ∑ j, α i j = c x + o(x)`.
* The trivial character gives `∑_{N i ≤ x} log (N i) ≤ 2 x` for large `x`. Splitting at
  `N i = x ^ (1 - δ)` then shows `∑_{N i ≤ x} log (x / N i) = o(x)`, which replaces `log (N i)` by
  `log x`.

## Main results

* `TauCeti.tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub`: under the hypotheses above,
  `(∑_{N i ≤ x} ∑ j, α i j) · log x / x → c`.
* `TauCeti.tendsto_ncard_mul_log_div_of_hasProd_inv_one_sub`: `#{i | N i ≤ x} · log x / x → 1`.
* `TauCeti.exists_analyticOnNhd_hasProd_inv_prod_one_sub`: under the scalar hypothesis alone,
  the Euler product `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` is analytic and nonvanishing on `Re s > 1`,
  so only its behaviour on the line `Re s = 1` is a genuine hypothesis.

## Implementation notes

The identification of the Euler product with the exponential of a Dirichlet series
(`hasProd_exp_LSeries`) follows Mathlib's `DirichletCharacter.eulerProduct_log_eq_LSeries`: the
Taylor series of `-log (1 - z)` at each local root, regrouped over the indices and exponentiated.
Here each factor has the `#ι` local roots `α i j N i ^ (-s)` in place of a single character value,
and the norms `N i` are arbitrary integers rather than the primes.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, §24.2.
* J.-P. Serre, *Abelian `l`-adic representations and elliptic curves*, Chapter I, Appendix.
-/

public section

open Filter Finset Complex
open scoped Topology

namespace TauCeti

variable {I : Type*} {N : I → ℕ}

/-- If the scalar Euler product `∏ᵢ (1 - N i ^ (-σ))⁻¹` converges at a real `σ > 0`, then
`∑ᵢ N i ^ (-σ)` converges. -/
private lemma summable_rpow_neg_of_hasProd (hN : ∀ i, 2 ≤ N i) {σ : ℝ} (hσ : 0 < σ) {P : ℂ}
    (h : HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-(σ : ℂ)))⁻¹) P) :
    Summable fun i ↦ (N i : ℝ) ^ (-σ) := by
  set r : I → ℝ := fun i ↦ (N i : ℝ) ^ (-σ)
  have hr0 (i : I) : 0 ≤ r i := by positivity
  have hr1 (i : I) : r i < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hN i)) (by linarith)
  set u : I → ℝ := fun i ↦ (1 - r i)⁻¹
  have hu (i : I) : 1 ≤ u i := (one_le_inv₀ (sub_pos.2 (hr1 i))).2 (by linarith [hr0 i])
  have hcast (i : I) : ((u i : ℝ) : ℂ) = (1 - (N i : ℂ) ^ (-(σ : ℂ)))⁻¹ := by
    simp [u, r, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  -- the partial products of the real factors `u i` converge to `P.re`
  have hP : HasProd u P.re := by
    refine ((Complex.continuous_re.tendsto P).comp h).congr fun s ↦ ?_
    simp [← hcast, ← Complex.ofReal_prod]
  have hP1 : 1 ≤ P.re := ge_of_tendsto' hP fun s ↦ Finset.one_le_prod₀ fun i _ ↦ hu i
  -- so the logarithms `log u i = -log (1 - r i) ≥ r i` are summable
  have hlog : HasSum (fun i ↦ Real.log (u i)) (Real.log P.re) := by
    refine ((Real.continuousAt_log (by linarith)).tendsto.comp hP).congr fun s ↦ ?_
    simp [Real.log_prod (fun i _ ↦ (by linarith [hu i] : u i ≠ 0))]
  refine Summable.of_nonneg_of_le hr0 (fun i ↦ ?_) hlog.summable
  have := Real.log_le_sub_one_of_pos (sub_pos.2 (hr1 i))
  simp only [u, Real.log_inv]
  linarith

/-- Only finitely many members of the family have norm at most `n`. -/
private lemma finite_setOf_le (hN : ∀ i, 2 ≤ N i)
    (hsum : Summable fun i ↦ (N i : ℝ) ^ (-2 : ℝ)) (n : ℕ) : {i | N i ≤ n}.Finite := by
  have h := hsum.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ (-2 : ℝ)))
  refine (Filter.eventually_cofinite.mp h).subset fun i (hi : N i ≤ n) ↦ ?_
  have := hN i
  exact not_lt.2 (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < N i))
    (by exact_mod_cast (by omega : N i ≤ n + 1)) (by norm_num))

/-- Only finitely many prime-power-like indices `(i, k)` have `N i ^ (k + 1) ≤ n`. -/
private lemma finite_setOf_pow_le (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    (n : ℕ) : {p : I × ℕ | N p.1 ^ (p.2 + 1) ≤ n}.Finite := by
  refine ((hfin n).prod (Set.finite_Iic n)).subset ?_
  rintro ⟨i, k⟩ (h : N i ^ (k + 1) ≤ n)
  have h1 : N i ≤ N i ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero _
  have h2 : 2 ^ (k + 1) ≤ N i ^ (k + 1) := Nat.pow_le_pow_left (hN i) _
  have h3 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iic]
  omega

/-- The coefficient at `n` of the Dirichlet series `∑_{(i, k)} b (i, k) (N i ^ (k + 1)) ^ (-s)`:
the sum of `b` over the indices `(i, k)` with `N i ^ (k + 1) = n`. -/
private noncomputable def fiberSum {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (N : I → ℕ) (b : I × ℕ → R) (n : ℕ) : R :=
  ∑' p : (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {n}, b p

private lemma preimage_zero_eq_empty (hN : ∀ i, 2 ≤ N i) :
    (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {0} = ∅ := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  exact pow_ne_zero _ (by have := hN p.1; omega)

/-- A double series `∑_{(i, k)} b (i, k) (N i ^ (-s)) ^ (k + 1)` is the Dirichlet series of the
fibre sums `fiberSum N b`. -/
private lemma LSeriesHasSum_fiberSum (hN : ∀ i, 2 ≤ N i) {b : I × ℕ → ℂ} {s L : ℂ}
    (h : HasSum (fun p : I × ℕ ↦ b p * ((N p.1 : ℂ) ^ (-s)) ^ (p.2 + 1)) L) :
    LSeriesHasSum (fiberSum N b) s L := by
  refine (h.tsum_fiberwise (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1))).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, preimage_zero_eq_empty hN, tsum_empty]
  · rw [LSeries.term_of_ne_zero hn, fiberSum, ← tsum_div_const]
    refine tsum_congr fun ⟨p, hp⟩ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
    rw [natCast_cpow_neg_pow, hp, div_eq_mul_inv]

variable {ι : Type*} [Fintype ι] {α : I → ι → ℂ}

/-- The coefficients of the logarithm of the Euler product `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹`:
`(∑ j, α i j ^ (k + 1)) / (k + 1)` at `(i, k)`, the index of `N i ^ (k + 1)`. -/
private noncomputable def logCoeff (α : I → ι → ℂ) (p : I × ℕ) : ℂ :=
  (∑ j, α p.1 j ^ (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)

/-- The coefficients of the negative logarithmic derivative of the Euler product:
`log (N i) · ∑ j, α i j ^ (k + 1)` at `(i, k)`. -/
private noncomputable def logDerivCoeff (N : I → ℕ) (α : I → ι → ℂ) (p : I × ℕ) : ℂ :=
  (Real.log (N p.1) : ℂ) * ∑ j, α p.1 j ^ (p.2 + 1)

private lemma norm_sum_pow_le (hα : ∀ i j, ‖α i j‖ ≤ 1) (i : I) (k : ℕ) :
    ‖∑ j, α i j ^ k‖ ≤ Fintype.card ι := by
  calc ‖∑ j, α i j ^ k‖ ≤ ∑ j, ‖α i j ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hα i j)
    _ = Fintype.card ι := by simp

private lemma norm_logCoeff_le (hα : ∀ i j, ‖α i j‖ ≤ 1) (p : I × ℕ) :
    ‖logCoeff α p‖ ≤ Fintype.card ι := by
  rw [logCoeff, norm_div, Complex.norm_natCast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
  exact (norm_sum_pow_le hα p.1 _).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast p.2.succ_pos))

/-- On `Re s > 1` the double series of the logarithm of the Euler product converges absolutely. -/
private lemma summable_logCoeff_mul (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : I × ℕ ↦ logCoeff α p * ((N p.1 : ℂ) ^ (-s)) ^ (p.2 + 1) := by
  have hnorm (i : I) : ‖(N i : ℂ) ^ (-s)‖ = (N i : ℝ) ^ (-s.re) := by
    rw [norm_natCast_cpow_of_pos (by have := hN i; omega), neg_re]
  have hle (i : I) : ‖(N i : ℂ) ^ (-s)‖ ≤ 1 - 1 / 2 :=
    (hnorm i).trans_le
      ((Real.rpow_neg_le_half (by exact_mod_cast hN i) hs.le).trans_eq (by norm_num))
  refine Summable.of_norm_bounded (summable_mul_norm_pow_succ (w := fun _ ↦ (Fintype.card ι : ℝ))
    (r := fun i ↦ (N i : ℂ) ^ (-s)) ⟨1 / 2, one_half_pos, .of_forall fun i _ ↦ hle i⟩
    (by simpa only [hnorm] using (hsum _ hs).mul_left (Fintype.card ι : ℝ))
    fun i _ ↦ (hle i).trans_lt (by norm_num)) fun p ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_logCoeff_le hα p) (by positivity)

private lemma LSeriesHasSum_fiberSum_logCoeff (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fiberSum N (logCoeff α)) s
      (∑' p : I × ℕ, logCoeff α p * ((N p.1 : ℂ) ^ (-s)) ^ (p.2 + 1)) :=
  LSeriesHasSum_fiberSum hN (summable_logCoeff_mul hN hsum hα hs).hasSum

private lemma abscissaOfAbsConv_fiberSum_logCoeff_le (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) (hα : ∀ i j, ‖α i j‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (fiberSum N (logCoeff α)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    (LSeriesHasSum_fiberSum_logCoeff hN hsum hα (s := y) (by simpa using hy)).LSeriesSummable

/-- On `Re s > 1` the Euler product is the exponential of the Dirichlet series of the fibre sums
of `logCoeff α`. -/
private lemma hasProd_exp_LSeries (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹)
      (exp (LSeries (fiberSum N (logCoeff α)) s)) := by
  have hz (i : I) (j : ι) : ‖α i j * (N i : ℂ) ^ (-s)‖ < 1 := by
    have hN0 : 0 < N i := by have := hN i; omega
    rw [norm_mul, norm_natCast_cpow_of_pos hN0, neg_re]
    calc ‖α i j‖ * (N i : ℝ) ^ (-s.re) ≤ 1 * (1 / 2) :=
          mul_le_mul (hα i j) (Real.rpow_neg_le_half (by exact_mod_cast hN i) hs.le) (by positivity)
            zero_le_one
      _ < 1 := by norm_num
  have hF := LSeriesHasSum_fiberSum_logCoeff hN hsum hα hs
  rw [hF.LSeries_eq]
  -- at each `i`, the sum over `k` is the sum of the logarithms of the local factors
  have hfib (i : I) : HasSum (fun k : ℕ ↦ logCoeff α (i, k) * ((N i : ℂ) ^ (-s)) ^ (k + 1))
      (∑ j, -log (1 - α i j * (N i : ℂ) ^ (-s))) := by
    refine (hasSum_sum fun j _ ↦ hasSum_taylorSeries_neg_log' (hz i j)).congr_fun fun k ↦ ?_
    rw [logCoeff, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    push_cast
    ring
  refine (((summable_logCoeff_mul hN hsum hα hs).hasSum.prod_fiberwise hfib).cexp).congr_fun
    fun i ↦ ?_
  rw [Function.comp_apply, Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hne : 1 - α i j * (N i : ℂ) ^ (-s) ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ ?_
    have := hz i j
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  rw [Complex.exp_neg, Complex.exp_log hne]

private lemma logMul_fiberSum_logCoeff :
    LSeries.logMul (fiberSum N (logCoeff α)) = fiberSum N (logDerivCoeff N α) := by
  ext n
  rw [LSeries.logMul, fiberSum, fiberSum, ← tsum_mul_left]
  refine tsum_congr fun ⟨⟨i, k⟩, hp⟩ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
  subst hp
  have : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [logCoeff, logDerivCoeff, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow]
  push_cast
  field_simp

/-- If the Euler product is `(s - 1) ^ (-c) M(s)` on `Re s > 1`, then the Dirichlet series of the
fibre sums of `logDerivCoeff N α`, less the polar part `c / (s - 1)`, is `-M'(s) / M(s)`. -/
private lemma LSeries_fiberSum_logDerivCoeff_sub_eq (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) ((s - 1) ^ (-c) * M s))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fiberSum N (logDerivCoeff N α)) s - c / (s - 1) = -deriv M s / M s := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by simp [sub_eq_zero.mp h] at hs
  have heq : (fun z ↦ exp (LSeries (fiberSum N (logCoeff α)) z)) =ᶠ[𝓝 s]
      fun z ↦ (z - 1) ^ (-c) * M z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact (hasProd_exp_LSeries hN hsum hα hz).unique (hprod z hz)
  have h1 := ((LSeries_hasDerivAt ((abscissaOfAbsConv_fiberSum_logCoeff_le hN hsum hα).trans_lt
    (by exact_mod_cast hs))).cexp).congr_of_eventuallyEq heq.symm
  have h2 := (((hasDerivAt_zpow (-c) (s - 1) (.inl hs1)).comp s
    ((hasDerivAt_id s).sub_const 1)).mul (hM s hs.le).differentiableAt.hasDerivAt)
  have hd := h2.unique h1
  have he : exp (LSeries (fiberSum N (logCoeff α)) s) = (s - 1) ^ (-c) * M s := heq.self_of_nhds
  simp only [Function.comp_apply, id_eq, mul_one, logMul_fiberSum_logCoeff] at hd
  rw [he] at hd
  have hw : (s - 1) ^ (-c) ≠ 0 := zpow_ne_zero _ hs1
  have hM' := hM0 s hs.le
  rw [zpow_sub_one₀ hs1] at hd
  push_cast at hd
  have hd' : -(c : ℂ) * (s - 1)⁻¹ * M s + deriv M s =
      M s * -LSeries (fiberSum N (logDerivCoeff N α)) s := by
    apply mul_left_cancel₀ hw
    linear_combination hd
  rw [eq_div_iff hM']
  linear_combination hd'

private lemma finite_preimage_singleton (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    (n : ℕ) : ((fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {n}).Finite :=
  (finite_setOf_pow_le hN hfin n).subset fun p (hp : N p.1 ^ (p.2 + 1) = n) ↦ hp.le

private lemma norm_logDerivCoeff_le (hN : ∀ i, 2 ≤ N i) (hα : ∀ i j, ‖α i j‖ ≤ 1) (p : I × ℕ) :
    ‖logDerivCoeff N α p‖ ≤ Fintype.card ι * Real.log (N p.1) := by
  have hlog : 0 ≤ Real.log (N p.1) :=
    Real.log_nonneg (by exact_mod_cast (by have := hN p.1; omega : 1 ≤ N p.1))
  rw [logDerivCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_sum_pow_le hα _ _) hlog

/-- The fibre sums of `logDerivCoeff N α` are dominated by `#ι` times those of `log (N i)`. -/
private lemma norm_fiberSum_logDerivCoeff_le (hN : ∀ i, 2 ≤ N i)
    (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite) (hα : ∀ i j, ‖α i j‖ ≤ 1) (n : ℕ) :
    ‖fiberSum N (logDerivCoeff N α) n‖ ≤
      Fintype.card ι * fiberSum N (fun p ↦ Real.log (N p.1)) n := by
  have := (finite_preimage_singleton hN hfin n).to_subtype
  rw [fiberSum, fiberSum, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (Summable.of_finite)).trans
    (Summable.of_finite.tsum_le_tsum (fun p ↦ norm_logDerivCoeff_le hN hα p) Summable.of_finite)

/-- The Wiener–Ikehara step: the coefficients `log (N i) · ∑ j, α i j ^ (k + 1)` of `-L'/L` at
`N i ^ (k + 1)` have partial sums `c x + o(x)`. The majorant is `#ι` times the coefficients of
`-L₀'/L₀` for the scalar Euler product `L₀`. -/
private lemma tendsto_sum_Icc_fiberSum_logDerivCoeff_div (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {M₀ : ℂ → ℂ} (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s)
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, fiberSum N (logDerivCoeff N α) n) / x) atTop
      (𝓝 (c : ℂ)) := by
  have hfin := finite_setOf_le hN (hsum 2 one_lt_two)
  set d : ℝ := (Fintype.card ι : ℝ)
  -- the scalar Euler product is the case `ι = Unit`, `α = 1`, `c = 1`
  let α₁ : I → Unit → ℂ := fun _ _ ↦ 1
  have hα₁ : ∀ i j, ‖α₁ i j‖ ≤ 1 := by simp [α₁]
  have hprod₁ (s : ℂ) (hs : 1 < s.re) :
      HasProd (fun i ↦ (∏ j, (1 - α₁ i j * (N i : ℂ) ^ (-s)))⁻¹) ((s - 1) ^ (-(1 : ℤ)) * M₀ s) := by
    simpa [α₁] using hprod₀ s hs
  set Λ₁ : ℕ → ℝ := fiberSum N (fun p ↦ Real.log (N p.1)) with hΛ₁
  have hcast : (fun n ↦ (Λ₁ n : ℂ)) = LSeries.logMul (fiberSum N (logCoeff α₁)) := by
    ext n
    rw [logMul_fiberSum_logCoeff, hΛ₁, fiberSum, fiberSum, Complex.ofReal_tsum]
    simp [logDerivCoeff, α₁]
  have hg : (fun n ↦ ((d * Λ₁ n : ℝ) : ℂ)) =
      (d : ℂ) • LSeries.logMul (fiberSum N (logCoeff α₁)) := by
    rw [← hcast]
    ext n
    simp
  refine LSeries.wienerIkehara_of_norm_le (g := fun n ↦ d * Λ₁ n)
    (H := fun s ↦ d * (-deriv M₀ s / M₀ s)) (B := d) (G := fun s ↦ -deriv M s / M s)
    (fun n _ ↦ norm_fiberSum_logDerivCoeff_le hN hfin hα n) (fun σ hσ ↦ ?_) ?_ (fun s hs ↦ ?_) ?_
    (fun s hs ↦ (LSeries_fiberSum_logDerivCoeff_sub_eq hN hsum hα hM hM0 hprod hs).symm)
  · rw [hg]
    exact (LSeriesSummable_logMul_of_lt_re
      ((abscissaOfAbsConv_fiberSum_logCoeff_le hN hsum hα₁).trans_lt (by exact_mod_cast hσ))).smul _
  · exact continuousOn_const.mul fun s hs ↦ (((hM₀ s hs).deriv.continuousAt.neg).div
      (hM₀ s hs).continuousAt (hM₀0 s hs)).continuousWithinAt
  · have h := LSeries_fiberSum_logDerivCoeff_sub_eq hN hsum hα₁ hM₀ hM₀0 hprod₁ hs
    rw [← logMul_fiberSum_logCoeff] at h
    rw [hg, LSeries_smul, ← h]
    push_cast
    ring
  · exact fun s hs ↦ (((hM s hs).deriv.continuousAt.neg).div (hM s hs).continuousAt
      (hM0 s hs)).continuousWithinAt

/-- The partial sums of the fibre sums are the finite sums over the indices `(i, k)` with
`N i ^ (k + 1) ≤ X`. -/
private lemma sum_Icc_fiberSum (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    (b : I × ℕ → ℂ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, fiberSum N b n = ∑ p ∈ (finite_setOf_pow_le hN hfin X).toFinset, b p := by
  have hfib (n : ℕ) (hn : n ∈ Icc 1 X) : fiberSum N b n =
      ∑ p ∈ (finite_setOf_pow_le hN hfin X).toFinset with N p.1 ^ (p.2 + 1) = n, b p := by
    have hset : (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {n} =
        ↑({p ∈ (finite_setOf_pow_le hN hfin X).toFinset | N p.1 ^ (p.2 + 1) = n}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, coe_filter, Set.Finite.mem_toFinset]
      have := (mem_Icc.1 hn).2
      exact ⟨fun h ↦ ⟨h.le.trans this, h⟩, fun h ↦ h.2⟩
    rw [fiberSum, hset, Finset.tsum_subtype']
  rw [sum_congr rfl hfib]
  refine sum_fiberwise_of_maps_to (fun p hp ↦ ?_) b
  rw [Set.Finite.mem_toFinset] at hp
  exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by have := hN p.1; omega)), hp⟩

/-- Splitting off the indices `(i, 0)`, which are the members `N i ≤ X` themselves. -/
private lemma sum_toFinset_pow_le (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    (b : I × ℕ → ℂ) (X : ℕ) :
    ∑ p ∈ (finite_setOf_pow_le hN hfin X).toFinset, b p =
      ∑ i ∈ (hfin X).toFinset, b (i, 0) +
        ∑ p ∈ (finite_setOf_pow_le hN hfin X).toFinset with p.2 ≠ 0, b p := by
  rw [← sum_filter_add_sum_filter_not _ (fun p : I × ℕ ↦ p.2 = 0)]
  congr 1
  refine sum_nbij' Prod.fst (fun i ↦ (i, 0)) (fun p hp ↦ ?_) (fun i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun i _ ↦ rfl) (fun p hp ↦ ?_)
  · simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
    simpa [hp.2] using hp.1
  · simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    simpa using hi
  · simp only [mem_filter] at hp
    exact Prod.ext rfl hp.2.symm
  · simp only [mem_filter] at hp
    rw [← hp.2]

/-- The majorant of Rankin's trick for the proper powers: `log (N i) N i ^ (-3 (k + 1) / 4)` at
`(i, k)` with `k ≠ 0`, and `0` at `(i, 0)`. -/
private noncomputable def rankinTerm (N : I → ℕ) (p : I × ℕ) : ℝ :=
  if p.2 = 0 then 0 else Real.log (N p.1) * ((N p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (p.2 + 1)

private lemma rankinTerm_nonneg (hN : ∀ i, 2 ≤ N i) (p : I × ℕ) : 0 ≤ rankinTerm N p := by
  have : (0 : ℝ) ≤ Real.log (N p.1) :=
    Real.log_nonneg (by exact_mod_cast (by have := hN p.1; omega : 1 ≤ N p.1))
  unfold rankinTerm
  split_ifs
  · exact le_rfl
  · positivity

/-- Rankin's majorant is summable: with `t = N i ^ (-3 / 8)`, its terms are at most
`log (N i) t ^ 2 · t ^ (k + 1)`, and `∑ᵢ log (N i) t ^ 3 = ∑ᵢ log (N i) N i ^ (-9 / 8)`
converges. -/
private lemma summable_rankinTerm (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ)) : Summable (rankinTerm N) := by
  set t : I → ℝ := fun i ↦ (N i : ℝ) ^ (-(3 / 8 : ℝ))
  have hN1 (i : I) : (1 : ℝ) < N i := by exact_mod_cast (by have := hN i; omega : 1 < N i)
  have ht0 (i : I) : 0 ≤ t i := by positivity
  have htq (i : I) : t i ≤ 2 ^ (-(3 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hN i) (by norm_num)
  have hq : (2 : ℝ) ^ (-(3 / 8 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hlog0 (i : I) : 0 ≤ Real.log (N i) := Real.log_nonneg (hN1 i).le
  have ht (i : I) (m : ℕ) : t i ^ m = (N i : ℝ) ^ (-(3 / 8 : ℝ) * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hw : Summable fun i ↦ Real.log (N i) * t i ^ 2 * t i := by
    refine ((hsum (17 / 16) (by norm_num)).mul_left 16).of_nonneg_of_le
      (fun i ↦ by have := hlog0 i; have := ht0 i; positivity) fun i ↦ ?_
    have hlog := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ N i)
      (by norm_num : (0 : ℝ) < 1 / 16)
    rw [mul_assoc, ← pow_succ, ht]
    calc Real.log (N i) * (N i : ℝ) ^ (-(3 / 8 : ℝ) * ((2 + 1 : ℕ) : ℝ))
        ≤ (N i : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) * (N i : ℝ) ^ (-(3 / 8 : ℝ) * ((2 + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = 16 * (N i : ℝ) ^ (-(17 / 16 : ℝ)) := by
          rw [div_div_eq_mul_div, div_one, mul_comm _ (16 : ℝ), mul_assoc,
            ← Real.rpow_add (by linarith [hN1 i])]
          norm_num
  have hnorm (i : I) : ‖t i‖ = t i := Real.norm_of_nonneg (ht0 i)
  have hgeom := summable_mul_norm_pow_succ (w := fun i ↦ Real.log (N i) * t i ^ 2) (r := t)
    ⟨1 - 2 ^ (-(3 / 8 : ℝ)), sub_pos.2 hq, .of_forall fun i _ ↦ by
      rw [hnorm, sub_sub_cancel]; exact htq i⟩ (by simpa only [hnorm] using hw)
    fun i _ ↦ by rw [hnorm]; exact (htq i).trans_lt hq
  simp only [hnorm] at hgeom
  refine hgeom.of_nonneg_of_le (rankinTerm_nonneg hN) fun p ↦ ?_
  unfold rankinTerm
  split_ifs with hk
  · have := hlog0 p.1; have := ht0 p.1; positivity
  · -- `(t ^ 2) ^ (k + 1) = t ^ 2 * t ^ (2 k) ≤ t ^ 2 * t ^ (k + 1)` for `k ≥ 1`
    have h2 : (N p.1 : ℝ) ^ (-(3 / 4 : ℝ)) = t p.1 ^ 2 := by
      rw [ht]
      norm_num
    rw [h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hlog0 p.1)
    rw [← pow_mul, show 2 * (p.2 + 1) = 2 + 2 * p.2 by ring, pow_add]
    have := ht0 p.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (ht0 _) ((htq _).trans hq.le)
      (by omega)) (by positivity)

/-- Rankin's trick: if `N i ^ (k + 1) ≤ x`, then `1 ≤ x ^ (3 / 4) (N i ^ (-3 / 4)) ^ (k + 1)`. -/
private lemma one_le_rpow_mul_rpow_neg_pow (hN : ∀ i, 2 ≤ N i) {x : ℝ} {p : I × ℕ}
    (hpx : ((N p.1 ^ (p.2 + 1) : ℕ) : ℝ) ≤ x) :
    1 ≤ x ^ (3 / 4 : ℝ) * ((N p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (p.2 + 1) := by
  have hpos : (0 : ℝ) < ((N p.1 ^ (p.2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by have := hN p.1; omega) _
  have : ((N p.1 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (p.2 + 1) =
      (((N p.1 ^ (p.2 + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul
      (by positivity), Nat.cast_pow, Real.rpow_natCast, Real.rpow_neg (by positivity)]
  rw [this, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact Real.rpow_le_rpow hpos.le hpx (by norm_num)

/-- **Removing the proper powers.** If `‖b (i, k)‖ ≤ C log (N i)`, the indices `(i, k)` with
`k ≠ 0` and `N i ^ (k + 1) ≤ x` contribute `O(x ^ (3 / 4))`: by Rankin's trick each such term is at
most `C x ^ (3 / 4) log (N i) N i ^ (-3 (k + 1) / 4)`, and these are summable. -/
private lemma tendsto_sum_filter_ne_zero_div (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ))
    (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite) {b : I × ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p, ‖b p‖ ≤ C * Real.log (N p.1)) :
    Tendsto (fun x : ℝ ↦
      (∑ p ∈ (finite_setOf_pow_le hN hfin ⌊x⌋₊).toFinset with p.2 ≠ 0, b p) / x) atTop (𝓝 0) := by
  set T := ∑' p, rankinTerm N p
  have hbound : ∀ᶠ x : ℝ in atTop, ‖(∑ p ∈ (finite_setOf_pow_le hN hfin ⌊x⌋₊).toFinset with
      p.2 ≠ 0, b p) / x‖ ≤ C * T * x ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ (finite_setOf_pow_le hN hfin ⌊x⌋₊).toFinset with p.2 ≠ 0, ‖b p‖
        ≤ ∑ p ∈ (finite_setOf_pow_le hN hfin ⌊x⌋₊).toFinset with p.2 ≠ 0,
            C * (x ^ (3 / 4 : ℝ) * rankinTerm N p) := by
          refine sum_le_sum fun p hp ↦ (hb p).trans ?_
          simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
          have hlog : 0 ≤ Real.log (N p.1) :=
            Real.log_nonneg (by exact_mod_cast (by have := hN p.1; omega : 1 ≤ N p.1))
          simp only [rankinTerm, hp.2, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [mul_left_comm]
          exact le_mul_of_one_le_right hlog
            (one_le_rpow_mul_rpow_neg_pow hN ((Nat.le_floor_iff hx.le).1 hp.1))
      _ ≤ C * x ^ (3 / 4 : ℝ) * T := by
          rw [← mul_sum, ← mul_sum, mul_assoc]
          gcongr
          exact (summable_rankinTerm hN hsum).sum_le_tsum _ fun p _ ↦ rankinTerm_nonneg hN p
      _ = C * T * x ^ (-(1 / 4 : ℝ)) * x := by
          rw [mul_assoc (C * _), ← Real.rpow_add_one hx.ne']
          norm_num
          ring
  refine squeeze_zero_norm' hbound ?_
  simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (C * T)

/-- The pointwise bound behind `tendsto_sum_log_div_div`: for `x ≥ 1`, `y ≥ 2` and
`0 < δ ≤ 1 / 2`, `log (x / y) ≤ 2 δ log y`, plus `(log x / log 2) log y` when `y ≤ x ^ (1 - δ)`. -/
private lemma log_div_le {x y δ : ℝ} (hx : 1 ≤ x) (hy : 2 ≤ y) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    Real.log (x / y) ≤ 2 * δ * Real.log y +
      if y ≤ x ^ (1 - δ) then Real.log x / Real.log 2 * Real.log y else 0 := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy
  rw [Real.log_div hx0.ne' (by linarith)]
  split_ifs with h
  · -- `log x - log y ≤ log x ≤ (log x / log 2) log y`
    have : Real.log x ≤ Real.log x / Real.log 2 * Real.log y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogy hlogx
    nlinarith
  · -- `(1 - δ) log x < log y`, so `log x - log y < δ log x ≤ 2 δ log y`
    have : (1 - δ) * Real.log x < Real.log y := by
      rw [← Real.log_rpow hx0]
      exact Real.log_lt_log (by positivity) (not_le.1 h)
    have h4 : Real.log x < 2 * Real.log y := by
      nlinarith [mul_le_mul_of_nonneg_right hδ2 hlogx]
    nlinarith [mul_lt_mul_of_pos_left h4 hδ0]

private lemma mem_toFinset_le_iff (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite) {x : ℝ} (hx : 0 ≤ x)
    {i : I} : i ∈ (hfin ⌊x⌋₊).toFinset ↔ (N i : ℝ) ≤ x := by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_floor_iff hx]

private lemma one_le_div_of_mem_toFinset (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    {x : ℝ} (hx : 0 ≤ x) {i : I} (hi : i ∈ (hfin ⌊x⌋₊).toFinset) : 1 ≤ x / N i := by
  rw [le_div_iff₀ (by exact_mod_cast (by have := hN i; omega : 0 < N i)), one_mul]
  exact (mem_toFinset_le_iff hfin hx).1 hi

/-- Summing `log_div_le`: `∑_{N i ≤ x} log (x / N i)` is at most
`2 δ ∑_{N i ≤ x} log (N i) + (log x / log 2) ∑_{N i ≤ x ^ (1 - δ)} log (N i)`. -/
private lemma sum_log_div_le (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    {x δ : ℝ} (hx : 1 ≤ x) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (x / N i) ≤
      2 * δ * ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (N i) + Real.log x / Real.log 2 *
        ∑ i ∈ (hfin ⌊x ^ (1 - δ)⌋₊).toFinset, Real.log (N i) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN (i : I) : 0 ≤ Real.log (N i) :=
    hlog2.le.trans (Real.log_le_log two_pos (by exact_mod_cast hN i))
  refine (sum_le_sum fun i _ ↦ log_div_le hx (by exact_mod_cast hN i) hδ0 hδ2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, ← mul_sum]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ ?_) fun i _ _ ↦ hlogN i) (div_nonneg (Real.log_nonneg hx) hlog2.le)) _
  rw [mem_filter] at hi
  exact (mem_toFinset_le_iff hfin (by positivity)).2 hi.2

/-- **Replacing `log (N i)` by `log x`.** If `∑_{N i ≤ x} log (N i) ≤ C x` for large `x`, then
`∑_{N i ≤ x} log (x / N i) = o(x)`. For `0 < δ ≤ 1 / 2`, the members with `N i > x ^ (1 - δ)`
contribute at most `2 δ ∑_{N i ≤ x} log (N i) ≤ 2 δ C x`, and the others at most
`(log x / log 2) ∑_{N i ≤ x ^ (1 - δ)} log (N i) = O(x ^ (1 - δ) log x)`. -/
private lemma tendsto_sum_log_div_div (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    {C : ℝ} (hθ : ∀ᶠ x : ℝ in atTop, ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (N i) ≤ C * x) :
    Tendsto (fun x : ℝ ↦ (∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (x / N i)) / x) atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ x : ℝ in atTop,
      0 ≤ (∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (x / N i)) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_nonneg (sum_nonneg fun i hi ↦
      Real.log_nonneg (one_le_div_of_mem_toFinset hN hfin hx.le hi)) hx.le
  refine tendsto_order.2 ⟨fun a ha ↦ hnonneg.mono fun x hx ↦ ha.trans_le hx, fun ε hε ↦ ?_⟩
  set δ : ℝ := min (1 / 2) (ε / (4 * (|C| + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδC : 2 * δ * C < ε / 2 := by
    have h1 : δ * (4 * (|C| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [le_abs_self C, abs_nonneg C]
  -- the members with `N i ≤ x ^ (1 - δ)` contribute `o(x)`
  have hsmall : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2 * (C * x ^ (1 - δ)) / x) atTop
      (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop hδ0).tendsto_div_nhds_zero).const_mul (C / Real.log 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp
  have hδ1 : 0 < 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * (|C| + 1)))]
  filter_upwards [hθ, (tendsto_rpow_atTop hδ1).eventually hθ,
    hsmall.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 1] with x h1 h2 h3 hx
  have hlog : 0 ≤ Real.log x / Real.log 2 :=
    div_nonneg (Real.log_nonneg hx) (Real.log_pos one_lt_two).le
  calc (∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (x / N i)) / x
      ≤ (2 * δ * (C * x) + Real.log x / Real.log 2 * (C * x ^ (1 - δ))) / x := by
        gcongr
        exact (sum_log_div_le hN hfin hx hδ0 (min_le_left _ _)).trans (by gcongr)
    _ = 2 * δ * C + Real.log x / Real.log 2 * (C * x ^ (1 - δ)) / x := by
        field_simp
    _ < ε / 2 + ε / 2 := add_lt_add hδC h3
    _ = ε := add_halves ε

/-- For bounded `a`, the sums `log x · ∑_{N i ≤ x} a i` and `∑_{N i ≤ x} log (N i) a i` differ by
`o(x)`, so an asymptotic `A x + o(x)` for the second gives one for the first. -/
private lemma tendsto_sum_mul_log_div (hN : ∀ i, 2 ≤ N i) (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite)
    {C : ℝ} (hθ : ∀ᶠ x : ℝ in atTop, ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (N i) ≤ C * x)
    {a : I → ℂ} {D : ℝ} (ha : ∀ i, ‖a i‖ ≤ D) {A : ℂ}
    (h : Tendsto (fun x : ℝ ↦ (∑ i ∈ (hfin ⌊x⌋₊).toFinset, (Real.log (N i) : ℂ) * a i) / x)
      atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ i ∈ (hfin ⌊x⌋₊).toFinset, a i) * (Real.log x : ℂ) / x) atTop
      (𝓝 A) := by
  have hlog : Tendsto (fun x : ℝ ↦ ((∑ i ∈ (hfin ⌊x⌋₊).toFinset, a i) * (Real.log x : ℂ) -
      ∑ i ∈ (hfin ⌊x⌋₊).toFinset, (Real.log (N i) : ℂ) * a i) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (mul_zero D ▸ (tendsto_sum_log_div_div hN hfin hθ).const_mul D)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hNx {i : I} (hi : i ∈ (hfin ⌊x⌋₊).toFinset) : 1 ≤ x / N i :=
      one_le_div_of_mem_toFinset hN hfin hx.le hi
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, ← mul_div_assoc]
    gcongr
    calc ‖(∑ i ∈ (hfin ⌊x⌋₊).toFinset, a i) * (Real.log x : ℂ) -
          ∑ i ∈ (hfin ⌊x⌋₊).toFinset, (Real.log (N i) : ℂ) * a i‖
        = ‖∑ i ∈ (hfin ⌊x⌋₊).toFinset, a i * (Real.log (x / N i) : ℂ)‖ := by
          rw [sum_mul, ← sum_sub_distrib]
          congr 1
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Real.log_div hx.ne' (by exact_mod_cast (by have := hN i; omega : N i ≠ 0))]
          push_cast
          ring
      _ ≤ ∑ i ∈ (hfin ⌊x⌋₊).toFinset, D * Real.log (x / N i) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (hNx hi))]
          exact mul_le_mul_of_nonneg_right (ha i) (Real.log_nonneg (hNx hi))
      _ = D * ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (x / N i) := (mul_sum _ _ _).symm
  refine (add_zero A ▸ h.add hlog).congr fun x ↦ ?_
  rw [← add_div, add_sub_cancel]

/-- The partial sums `∑_{N i ≤ x} log (N i) ∑ j, α i j` are `c x + o(x)`. -/
private lemma tendsto_sum_log_mul_sum_div (hN : ∀ i, 2 ≤ N i)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun i ↦ (N i : ℝ) ^ (-σ))
    (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite) (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {M₀ : ℂ → ℂ} (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s)
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun x : ℝ ↦
      (∑ i ∈ (hfin ⌊x⌋₊).toFinset, (Real.log (N i) : ℂ) * ∑ j, α i j) / x) atTop (𝓝 (c : ℂ)) := by
  have h := tendsto_sum_Icc_fiberSum_logDerivCoeff_div hN hsum hα hM₀ hM₀0 hprod₀ hM hM0 hprod
  have hrest := tendsto_sum_filter_ne_zero_div hN hsum hfin (Nat.cast_nonneg (Fintype.card ι))
    (norm_logDerivCoeff_le hN hα)
  refine (sub_zero (c : ℂ) ▸ h.sub hrest).congr fun x ↦ ?_
  rw [sum_Icc_fiberSum hN hfin, sum_toFinset_pow_le hN hfin, ← sub_div, add_sub_cancel_right]
  simp [logDerivCoeff]

/-- A member with `N i = 1` would make the scalar Euler product vanish, so `N i ≠ 0` and the
scalar product hypothesis give `N i ≥ 2`. -/
private lemma two_le_of_hasProd (hN : ∀ i, N i ≠ 0) {M₀ : ℂ → ℂ}
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s)) (i : I) : 2 ≤ N i := by
  by_contra h
  have h1 : N i = 1 := by have := hN i; omega
  have h0 := (hprod₀ 2 (by norm_num)).unique (hasProd_zero_of_exists_eq_zero ⟨i, by simp [h1]⟩)
  norm_num at h0
  exact hM₀0 2 (by norm_num) h0

/-- Over `x ≥ 0`, the members with `N i ≤ x` are those of `(hfin ⌊x⌋₊).toFinset`. -/
private lemma finsum_le_eq_sum (hfin : ∀ n : ℕ, {i | N i ≤ n}.Finite) {x : ℝ} (hx : 0 ≤ x)
    (f : I → ℂ) : ∑ᶠ (i) (_ : (N i : ℝ) ≤ x), f i = ∑ i ∈ (hfin ⌊x⌋₊).toFinset, f i := by
  rw [← finsum_mem_coe_finset]
  refine finsum_congr fun i ↦ ?_
  rw [Finset.mem_coe, mem_toFinset_le_iff hfin hx]

/-- **Character sums from Euler products over a family with integer norms** (Kedlaya,
Theorem 24.2). Let `N i` be positive integers indexed by `i : I`, and suppose that the scalar Euler
product `∏ᵢ (1 - N i ^ (-s))⁻¹` equals `(s - 1)⁻¹ M₀(s)` on `Re s > 1`, with `M₀` holomorphic and
nonvanishing at every point of the closed half-plane `Re s ≥ 1` (this forces `N i ≥ 2`). Let
`α i j`, `j ∈ ι`, be complex numbers of modulus at most `1`, and suppose that
`∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` equals `(s - 1) ^ (-c) M(s)` on `Re s > 1`, where `c ∈ ℤ` and `M`
is holomorphic and nonvanishing on `Re s ≥ 1`. Then
`∑_{N i ≤ x} ∑ j, α i j = c x / log x + o(x / log x)`. -/
theorem tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub (hN : ∀ i, N i ≠ 0)
    (hα : ∀ i j, ‖α i j‖ ≤ 1)
    {M₀ : ℂ → ℂ} (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s)
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s))
    {M : ℂ → ℂ} {c : ℤ}
    (hM : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M s) (hM0 : ∀ s : ℂ, 1 ≤ s.re → M s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) ((s - 1) ^ (-c) * M s)) :
    Tendsto (fun x : ℝ ↦
      (∑ᶠ (i) (_ : (N i : ℝ) ≤ x), ∑ j, α i j) * (Real.log x : ℂ) / x) atTop (𝓝 c) := by
  replace hN := two_le_of_hasProd hN hM₀0 hprod₀
  have hsum (σ : ℝ) (hσ : 1 < σ) : Summable fun i ↦ (N i : ℝ) ^ (-σ) :=
    summable_rpow_neg_of_hasProd hN (by linarith) (hprod₀ σ (by simpa using hσ))
  have hfin := finite_setOf_le hN (hsum 2 one_lt_two)
  -- the Chebyshev bound `∑_{N i ≤ x} log (N i) ≤ 2 x`, from the trivial character
  let α₁ : I → Unit → ℂ := fun _ _ ↦ 1
  have hθ' := tendsto_sum_log_mul_sum_div hN hsum hfin (α := α₁) (by simp [α₁]) hM₀ hM₀0 hprod₀
    hM₀ hM₀0 (c := 1) fun s hs ↦ by simpa [α₁] using hprod₀ s hs
  have hθ : ∀ᶠ x : ℝ in atTop, ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (N i) ≤ 2 * x := by
    filter_upwards [hθ'.norm.eventually (gt_mem_nhds (by norm_num : ‖((1 : ℤ) : ℂ)‖ < 2)),
      eventually_gt_atTop 0] with x h hx
    have hnn : 0 ≤ ∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (N i) := sum_nonneg fun i _ ↦
      Real.log_nonneg (by exact_mod_cast (by have := hN i; omega : 1 ≤ N i))
    have heq : (∑ i ∈ (hfin ⌊x⌋₊).toFinset, (Real.log (N i) : ℂ) * ∑ j, α₁ i j) / x =
        (((∑ i ∈ (hfin ⌊x⌋₊).toFinset, Real.log (N i)) / x : ℝ) : ℂ) := by
      simp [α₁]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnn hx.le), div_lt_iff₀ hx] at h
    exact h.le
  refine (tendsto_sum_mul_log_div hN hfin hθ (fun i ↦ by simpa using norm_sum_pow_le hα i 1)
    (tendsto_sum_log_mul_sum_div hN hsum hfin hα hM₀ hM₀0 hprod₀ hM hM0 hprod)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [finsum_le_eq_sum hfin hx]

/-- **The Euler product on `Re s > 1`.** Suppose the scalar Euler product `∏ᵢ (1 - N i ^ (-s))⁻¹`
over positive integers `N i` equals `(s - 1)⁻¹ M₀(s)` on `Re s > 1`, with `M₀` nonvanishing on
`Re s ≥ 1`. For complex numbers `α i j` of modulus at most `1`, the Euler product
`∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` then converges on `Re s > 1` to a function analytic and
nonvanishing there, namely the exponential of an absolutely convergent Dirichlet series. -/
theorem exists_analyticOnNhd_hasProd_inv_prod_one_sub (hN : ∀ i, N i ≠ 0)
    (hα : ∀ i j, ‖α i j‖ ≤ 1) {M₀ : ℂ → ℂ} (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s)) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P {s | 1 < s.re} ∧ (∀ s, P s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹) (P s) := by
  replace hN := two_le_of_hasProd hN hM₀0 hprod₀
  have hsum (σ : ℝ) (hσ : 1 < σ) : Summable fun i ↦ (N i : ℝ) ^ (-σ) :=
    summable_rpow_neg_of_hasProd hN (by linarith) (hprod₀ σ (by simpa using hσ))
  refine ⟨fun s ↦ exp (LSeries (fiberSum N (logCoeff α)) s), fun s hs ↦ ?_,
    fun _ ↦ exp_ne_zero _, fun s hs ↦ hasProd_exp_LSeries hN hsum hα hs⟩
  refine (LSeries_analyticOnNhd _ s ?_).cexp
  exact (abscissaOfAbsConv_fiberSum_logCoeff_le hN hsum hα).trans_lt (by exact_mod_cast hs)

/-- **Counting from the scalar Euler product.** If the Euler product `∏ᵢ (1 - N i ^ (-s))⁻¹` over
positive integers `N i` equals `(s - 1)⁻¹ M₀(s)` on `Re s > 1`, with `M₀` holomorphic and
nonvanishing on `Re s ≥ 1`, then the number of `i` with `N i ≤ x` is `x / log x + o(x / log x)`. -/
theorem tendsto_ncard_mul_log_div_of_hasProd_inv_one_sub (hN : ∀ i, N i ≠ 0)
    {M₀ : ℂ → ℂ} (hM₀ : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ M₀ s)
    (hM₀0 : ∀ s : ℂ, 1 ≤ s.re → M₀ s ≠ 0)
    (hprod₀ : ∀ s : ℂ, 1 < s.re →
      HasProd (fun i ↦ (1 - (N i : ℂ) ^ (-s))⁻¹) ((s - 1)⁻¹ * M₀ s)) :
    Tendsto (fun x : ℝ ↦ ({i | (N i : ℝ) ≤ x}.ncard : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have hN2 := two_le_of_hasProd hN hM₀0 hprod₀
  have hfin := finite_setOf_le hN2
    (summable_rpow_neg_of_hasProd hN2 two_pos (hprod₀ 2 (by norm_num)))
  have h := tendsto_finsum_mul_log_div_of_hasProd_inv_prod_one_sub hN
    (α := fun _ (_ : Unit) ↦ (1 : ℂ)) (by simp) hM₀ hM₀0 hprod₀ hM₀ hM₀0 (c := 1)
    fun s hs ↦ by simpa using hprod₀ s hs
  have h' := (Complex.continuous_re.tendsto _).comp h
  rw [Int.cast_one, Complex.one_re] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hset : {i | (N i : ℝ) ≤ x} = ↑(hfin ⌊x⌋₊).toFinset := by
    ext i
    exact (Finset.mem_coe.trans (mem_toFinset_le_iff hfin hx)).symm
  rw [Function.comp_apply, finsum_le_eq_sum hfin hx, hset, Set.ncard_coe_finset]
  simp [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div]

end TauCeti
