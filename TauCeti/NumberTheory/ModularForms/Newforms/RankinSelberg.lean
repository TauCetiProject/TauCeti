/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.EulerProduct.RankinSelberg
public import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Newforms.Eigensequence
import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg

/-!
# The self-pair Rankin–Selberg Euler product and prime moments of a newform

Let `g` be a newform of level `N`, weight `k`, and nebentypus `χ`, and write
`λ(n) = a_n(g) / n^{(k - 1) / 2}` for its unitarily normalized Fourier coefficients
(`TauCeti.unitaryEigenvalue`). The sequence `λ` is a normalized Hecke eigensequence with second
Euler coefficients `g.dirichletLift`
(`HeckeRing.GL2.Newform.isHeckeEigensequence_unitaryEigenvalue`).

By the cuspidal mean-square bound (`CuspForm.summable_norm_sq_qExpansion_coeff_div_rpow`), the
Rankin–Selberg Dirichlet series `∑ₙ |λ(n)|² n⁻ˢ` converges absolutely and is holomorphic on
`Re s > 1`, is `O((s - 1)⁻¹)` as `s → 1⁺`, and by the Rankin–Selberg unfolding formula
(`CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im`,
`CuspForm.setIntegral_norm_sq_mul_im_eq_tsum`), `(s - 1) ∑ₙ |λ(n)|² n⁻ˢ` has a strictly positive
limit as `s → 1⁺` proportional to the Petersson norm `⟪g, g⟫`.

The two-sequence Rankin–Selberg identity
(`TauCeti.IsHeckeEigensequence.LSeries_norm_sq_eulerProduct_hasProd`) factors
`ζ(2 s) ∑ₙ |λ(n)|² n⁻ˢ` on `Re s > 1` into a finite bad-prime correction
`g.rankinSelbergBadFactor s` and the good-prime self-pair Euler product over `q ∤ N`. By Li's
bad-prime classification, `|λ(d)|² ≤ 1` for every divisor `d ∣ N`, so `g.rankinSelbergBadFactor`
is holomorphic and nonvanishing on `Re s > 0`, with real values `≥ 1` on real `s > 0`. At every
prime `q ∤ N`, convergence of the local series forces `|α_q|² q^{-Re s} < 1` and
`|β_q|² q^{-Re s} < 1` for the unitarily normalized Satake parameters `α_q, β_q`. Taking the real
logarithm of the good-prime Euler product on real `s > 1` and discarding higher prime powers gives
the prime second-moment bound `∑_{q ∤ N} |λ(q)|² q⁻ˢ ≤ log (1 / (s - 1)) + C` near `s = 1⁺` in
every weight, specializing at `k = 1` to the weight-one prime-moment theorem of Deligne and Serre.

## Main definitions

* `HeckeRing.GL2.Newform.rankinSelbergLocalFactor`: the self-pair quartic Euler factor of `g` at
  a prime `p`, evaluated in the unitary normalization.
* `HeckeRing.GL2.Newform.rankinSelbergBadFactor`: the finite bad-prime correction
  `∏_{p ∣ N} ((1 - p^{-2 s})(1 - |λ(p)|² p⁻ˢ))⁻¹`.

## Main results

* `HeckeRing.GL2.Newform.weight_pos` and
  `HeckeRing.GL2.Newform.isHeckeEigensequence_unitaryEigenvalue`: positivity of the weight and the
  unitarily normalized Hecke eigensequence structure.
* `HeckeRing.GL2.Newform.LSeriesSummable_norm_sq_unitaryEigenvalue` and
  `HeckeRing.GL2.Newform.differentiableOn_LSeries_norm_sq_unitaryEigenvalue`: convergence and
  holomorphy of `∑ₙ |λ(n)|² n⁻ˢ` on `Re s > 1`.
* `HeckeRing.GL2.Newform.tendsto_sub_one_mul_tsum_norm_sq_unitaryEigenvalue`: positive residue
  limit of `(s - 1) ∑ₙ |λ(n)|² n⁻ˢ` as `s → 1⁺`.
* `HeckeRing.GL2.Newform.norm_sq_unitaryEigenvalue_le_one_of_dvd`,
  `HeckeRing.GL2.Newform.differentiableOn_rankinSelbergBadFactor`, and
  `HeckeRing.GL2.Newform.rankinSelbergBadFactor_ne_zero`: bad-prime bound, holomorphy, and
  nonvanishing of the bad-prime factor on `Re s > 0`.
* `HeckeRing.GL2.Newform.hasProd_inv_rankinSelbergLocalFactor` and
  `HeckeRing.GL2.Newform.hasSum_log_inv_rankinSelbergLocalFactor`: the good-prime self-pair Euler
  product on `Re s > 1` and its real logarithm on `s > 1`.
* `HeckeRing.GL2.Newform.exists_tsum_norm_sq_unitaryEigenvalue_prime_le_log_add` and
  `HeckeRing.GL2.EigenformAwayFromLevel.weightOne_primeMoment`: convergence and
  `log (1 / (s - 1)) + C` upper bound for the good-prime second moment in all weights and weight 1.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) **7** (1974),
  507–530, §5.2.
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. **212** (1975), 285–315, Theorem 3.
-/

public section

noncomputable section

open Filter Asymptotics Topology UpperHalfPlane TauCeti
open scoped ComplexConjugate

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Every newform has strictly positive weight (since cusp forms of nonpositive weight vanish). -/
theorem weight_pos (g : Newform N k) : 0 < k := by
  by_contra hk
  have h0 := congrArg (PowerSeries.coeff 1)
    (CuspForm.qExpansion_eq_zero_of_weight_nonpos (h := 1) (not_lt.mp hk) g.toCuspForm)
  simp [g.isNorm] at h0

/-- **Unitary normalization preserves the Hecke eigensequence structure.** The unitarily
normalized Fourier coefficients `λ(n) = a_n(g) / n^{(k - 1) / 2}` of a newform `g` form a
normalized Hecke eigensequence with second Euler coefficients `g.dirichletLift`. -/
theorem isHeckeEigensequence_unitaryEigenvalue (g : Newform N k) :
    IsHeckeEigensequence (fun ℓ ↦ g.dirichletLift ℓ)
      (fun n ↦ unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)) := by
  have ha := g.isHeckeEigensequence_qExpansion_coeff
  refine ⟨by simp [g.isNorm], fun ℓ hℓ n ↦ ?_⟩
  have hrec := ha.apply_prime_mul hℓ n
  rw [unitaryEigenvalue_def k (ℓ * n), hrec, sub_div]
  have hmul : (qExpansion 1 g.toCuspForm).coeff ℓ * (qExpansion 1 g.toCuspForm).coeff n /
      ((((ℓ * n : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
      unitaryEigenvalue k ℓ ((qExpansion 1 g.toCuspForm).coeff ℓ) *
        unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n) := by
    rw [← unitaryEigenvalue_mul, unitaryEigenvalue_def]
  rw [hmul]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m hℓ.pos, unitaryEigenvalue_def]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [g.qExpansion_coeff_zero, unitaryEigenvalue_def]
    have hpow : ((((ℓ * (ℓ * m) : ℕ) : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) =
        (ℓ : ℂ) ^ (k - 1) * (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) := by
      have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      have hsq : ((ℓ : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ 2 = (ℓ : ℝ) ^ ((k - 1 : ℤ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0]
        congr 1; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_mul, Real.mul_rpow hℓ0 (by positivity),
        Real.mul_rpow hℓ0 (Nat.cast_nonneg m), ← mul_assoc, ← sq, hsq, Real.rpow_intCast,
        Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast]
    rw [hpow]
    simp only [unitaryEigenvalue_def]
    have hℓpow : (ℓ : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    have hmpow : (((m : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) _).ne'
    field_simp [hℓpow, hmpow]
    ring
  · simp

/-! ### Convergence, holomorphy, and real residue of `∑ |λ(n)|² n⁻ˢ` -/

/-- Rewriting the `n`-th term of the unitarily normalized Rankin–Selberg series as
`‖a_n(g)‖² / n^{k + s - 1}`. -/
private theorem norm_sq_unitaryEigenvalue_div_rpow_eq (g : Newform N k) (s : ℝ) (n : ℕ) :
    ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 / (n : ℝ) ^ s =
      ‖(qExpansion 1 g.toCuspForm).coeff n‖ ^ 2 / (n : ℝ) ^ ((k : ℝ) + s - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [g.qExpansion_coeff_zero, unitaryEigenvalue_def]
  · rw [norm_unitaryEigenvalue_sq, div_div,
      ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    congr 2; ring

/-- For real `s > 1`, the unitarily normalized Rankin–Selberg series `∑ₙ |λ(n)|² / nˢ`
converges. -/
theorem summable_norm_sq_unitaryEigenvalue_div_rpow (g : Newform N k) {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦
      ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 / (n : ℝ) ^ s := by
  simp_rw [norm_sq_unitaryEigenvalue_div_rpow_eq g s]
  exact CuspForm.summable_norm_sq_qExpansion_coeff_div_rpow g.toCuspForm one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) hs

/-- On `Re s > 1`, the Rankin–Selberg `L`-series `LSeries (|λ(n)|²) s` converges absolutely. -/
theorem LSeriesSummable_norm_sq_unitaryEigenvalue (g : Newform N k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable
      (fun n ↦ ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ))
      s := by
  rw [LSeriesSummable, ← summable_norm_iff]
  refine (g.summable_norm_sq_unitaryEigenvalue_div_rpow hs).congr fun n ↦ ?_
  rw [TauCeti.LSeries.norm_term_eq_div_rpow _ (by linarith : s.re ≠ 0), Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- On `Re s > 1`, the Rankin–Selberg Dirichlet series `LSeries (|λ(n)|²)` is holomorphic. -/
theorem differentiableOn_LSeries_norm_sq_unitaryEigenvalue (g : Newform N k) :
    DifferentiableOn ℂ
      (LSeries fun n ↦
        ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ))
      {s : ℂ | 1 < s.re} := by
  have habs : LSeries.abscissaOfAbsConv
      (fun n ↦
        ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ)) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      g.LSeriesSummable_norm_sq_unitaryEigenvalue (by simpa using hy)
  exact (LSeries_differentiableOn _).mono fun s hs ↦ habs.trans_lt (by exact_mod_cast hs)

/-- At real `s`, the complex Rankin–Selberg `L`-series equals the real sum cast to `ℂ`. -/
theorem LSeries_norm_sq_unitaryEigenvalue_ofReal (g : Newform N k) (s : ℝ) :
    LSeries (fun n ↦ ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ))
        (s : ℂ) =
      ((∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 /
        (n : ℝ) ^ s : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero, g.qExpansion_coeff_zero, unitaryEigenvalue_def]
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]

/-- As `s → 1⁺`, the real Rankin–Selberg series `∑ₙ |λ(n)|² / nˢ` is `O((s - 1)⁻¹)`. -/
theorem tsum_norm_sq_unitaryEigenvalue_div_rpow_isBigO (g : Newform N k) :
    (fun s : ℝ ↦
      ∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 / (n : ℝ) ^ s)
      =O[𝓝[>] 1] fun s ↦ (s - 1)⁻¹ := by
  refine (CuspForm.tsum_norm_sq_qExpansion_coeff_div_rpow_isBigO g.toCuspForm one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s _
  exact tsum_congr fun n ↦ (norm_sq_unitaryEigenvalue_div_rpow_eq g s n).symm

/-- **Real Rankin–Selberg residue limit of a newform.** As `s → 1⁺`,
`(s - 1) ∑ₙ |λ(n)|² / nˢ` converges to a strictly positive multiple of `⟪g, g⟫`. -/
theorem tendsto_sub_one_mul_tsum_norm_sq_unitaryEigenvalue (g : Newform N k) :
    Tendsto
      (fun s : ℝ ↦ (s - 1) *
        ∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 / (n : ℝ) ^ s)
      (𝓝[>] 1)
      (𝓝 ((4 * Real.pi) ^ (k : ℝ) / Real.Gamma (k : ℝ) *
        (3 / (Real.pi * ((CongruenceSubgroup.Gamma1 N).withCenter.index : ℝ)) *
          (CuspForm.peterssonInnerCosets g.toCuspForm g.toCuspForm).re))) := by
  have hk : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr g.weight_pos
  have hstrip := CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im g.mem_charSpace
  have hscale :
      Tendsto (fun s : ℝ ↦ (4 * Real.pi) ^ ((k : ℝ) + s - 1) / Real.Gamma ((k : ℝ) + s - 1))
        (𝓝[>] 1) (𝓝 ((4 * Real.pi) ^ (k : ℝ) / Real.Gamma (k : ℝ))) := by
    have hcont_lin : ContinuousAt (fun s : ℝ ↦ (k : ℝ) + s - 1) 1 := by fun_prop
    have hval : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
    have hnum : Tendsto (fun s : ℝ ↦ (4 * Real.pi) ^ ((k : ℝ) + s - 1)) (𝓝[>] 1)
        (𝓝 ((4 * Real.pi) ^ (k : ℝ))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (4 * Real.pi) ^ ((k : ℝ) + s - 1)) 1 :=
        (ContinuousAt.rpow continuousAt_const continuousAt_id
          (Or.inl (by positivity : (4 * Real.pi : ℝ) ≠ 0))).comp hcont_lin
      simpa only [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun s : ℝ ↦ Real.Gamma ((k : ℝ) + s - 1)) (𝓝[>] 1)
        (𝓝 (Real.Gamma (k : ℝ))) := by
      have hc : ContinuousAt (fun s : ℝ ↦ Real.Gamma ((k : ℝ) + s - 1)) 1 :=
        (Real.differentiableAt_Gamma fun m hm ↦ by linarith [hval]).continuousAt.comp hcont_lin
      simpa only [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hnum.div hden (Real.Gamma_pos_of_pos hk).ne'
  refine (hscale.mul hstrip).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hks : 0 < (k : ℝ) + s - 1 := by linarith
  rw [CuspForm.setIntegral_norm_sq_mul_im_eq_tsum g.toCuspForm hks]
  have hG : Real.Gamma ((k : ℝ) + s - 1) ≠ 0 := (Real.Gamma_pos_of_pos hks).ne'
  have hP : (4 * Real.pi) ^ ((k : ℝ) + s - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  simp_rw [norm_sq_unitaryEigenvalue_div_rpow_eq g s]
  field_simp

/-- The real residue limit of `(s - 1) ∑ₙ |λ(n)|² / nˢ` as `s → 1⁺` is strictly positive. -/
theorem exists_pos_tendsto_sub_one_mul_tsum_norm_sq_unitaryEigenvalue (g : Newform N k) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto
        (fun s : ℝ ↦ (s - 1) *
          ∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 / (n : ℝ) ^ s)
        (𝓝[>] 1) (𝓝 L) := by
  have hk : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr g.weight_pos
  have hpet_ne : CuspForm.peterssonInnerCosets g.toCuspForm g.toCuspForm ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero _).mp g.ne_zero
  have hpet_pos : 0 < (CuspForm.peterssonInnerCosets g.toCuspForm g.toCuspForm).re := by
    refine lt_of_le_of_ne (CuspForm.peterssonInnerCosets_self_re_nonneg g.toCuspForm) fun h0 ↦
      hpet_ne (Complex.ext h0.symm (CuspForm.peterssonInnerCosets_self_im g.toCuspForm))
  have hidx : (0 : ℝ) < ((CongruenceSubgroup.Gamma1 N).withCenter.index : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.index_ne_zero)
  refine ⟨_, mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hk))
    (mul_pos (div_pos three_pos (mul_pos Real.pi_pos hidx)) hpet_pos),
    g.tendsto_sub_one_mul_tsum_norm_sq_unitaryEigenvalue⟩

/-! ### Bad-prime bound and bad-prime Euler correction -/

/-- Prime case of the unitary bad-prime bound, from Li's classification. -/
private theorem norm_sq_unitaryEigenvalue_prime_le_one_of_dvd (g : Newform N k) {p : ℕ}
    (hp : p.Prime) (hpN : p ∣ N) :
    ‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 ≤ 1 := by
  rw [norm_unitaryEigenvalue_sq]
  by_cases h0 : (qExpansion 1 g.toCuspForm).coeff p = 0
  · simp [h0]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((k : ℝ) - 1) := Real.rpow_pos_of_pos hp_pos _
    rw [div_le_one hpow_pos]
    by_cases hχ : g.dirichletLift.FactorsThrough (N / p)
    · have hc :=
        (DirichletCharacter.factorsThrough_div_iff_factorization_conductor_lt hp hpN _).mp hχ
      have hv := (g.qExpansion_coeff_prime_ne_zero_iff hp hpN).mp h0
      have hsq := g.qExpansion_coeff_prime_sq_of_factorization_eq_one hp (by omega) (by omega)
      have hunit : ‖primeToPart p g.dirichletLift p‖ = 1 := by
        rw [primeToPart_apply_prime hp]
        exact DirichletCharacter.unit_norm_eq_one _ _
      have hnorm : ‖(qExpansion 1 g.toCuspForm).coeff p‖ ^ 2 = (p : ℝ) ^ (k - 2) := by
        simpa only [norm_pow, norm_mul, hunit, one_mul, norm_zpow, Complex.norm_natCast] using
          congrArg norm hsq
      rw [hnorm, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
        (by push_cast; linarith)
    · rw [g.sq_norm_qExpansion_coeff_prime_of_not_factorsThrough hp hpN hχ, ← Real.rpow_intCast]
      push_cast; exact le_rfl

/-- **Unitary bad-divisor bound.** By Li's classification of bad-prime eigenvalues and complete
multiplicativity along primes dividing `N`, `|λ(d)|² ≤ 1` for every divisor `d ∣ N` in every
weight `k`. -/
theorem norm_sq_unitaryEigenvalue_le_one_of_dvd (g : Newform N k) {d : ℕ} (hdN : d ∣ N) :
    ‖unitaryEigenvalue k d ((qExpansion 1 g.toCuspForm).coeff d)‖ ^ 2 ≤ 1 := by
  induction d using induction_on_primes with
  | zero => exact (NeZero.ne N (zero_dvd_iff.mp hdN)).elim
  | one => simp [g.isNorm]
  | prime_mul p m hp ih =>
    have hpN : p ∣ N := (dvd_mul_right p m).trans hdN
    have hmN : m ∣ N := (dvd_mul_left m p).trans hdN
    have hχ0 : g.dirichletLift p = 0 :=
      g.dirichletLift_apply_eq_zero p (hp.coprime_iff_not_dvd.not.mpr (not_not.mpr hpN))
    rw [g.isHeckeEigensequence_unitaryEigenvalue.apply_prime_mul_of_eq_zero hp hχ0 m,
      norm_mul, mul_pow]
    calc ‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 *
          ‖unitaryEigenvalue k m ((qExpansion 1 g.toCuspForm).coeff m)‖ ^ 2
        ≤ 1 * 1 := mul_le_mul (g.norm_sq_unitaryEigenvalue_prime_le_one_of_dvd hp hpN)
          (ih hmN) (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- The finite bad-prime correction factor of the self-pair Rankin–Selberg Euler product:
`∏_{p ∣ N} ((1 - p^{-2 s})(1 - |λ(p)|² p⁻ˢ))⁻¹`. -/
def rankinSelbergBadFactor (g : Newform N k) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors,
    ((1 - (p : ℂ) ^ (-2 * s)) *
      (1 - ((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) *
        (p : ℂ) ^ (-s)))⁻¹

/-- The defining finite product of `rankinSelbergBadFactor`. -/
theorem rankinSelbergBadFactor_def (g : Newform N k) (s : ℂ) :
    g.rankinSelbergBadFactor s =
      ∏ p ∈ N.primeFactors,
        ((1 - (p : ℂ) ^ (-2 * s)) *
          (1 - ((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) *
            (p : ℂ) ^ (-s)))⁻¹ := (rfl)

/-- Each bad-prime denominator factor does not vanish on `Re s > 0`. -/
private theorem badFactor_term_ne_zero (g : Newform N k) {p : ℕ} (hp : p ∈ N.primeFactors)
    {s : ℂ} (hs : 0 < s.re) :
    (1 - (p : ℂ) ^ (-2 * s)) *
      (1 - ((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) *
        (p : ℂ) ^ (-s)) ≠ 0 := by
  obtain ⟨hpr, hpN, -⟩ := Nat.mem_primeFactors.mp hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
  have h1 : ‖(p : ℂ) ^ (-2 * s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hpr.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by simp; linarith)
  have h2 : ‖((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) *
      (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.neg_re]
    calc ‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (g.norm_sq_unitaryEigenvalue_le_one_of_dvd hpN)
            (by positivity)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := fun z hz h0 ↦ by
    have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith
  exact mul_ne_zero (hne _ h1) (hne _ h2)

/-- **Nonvanishing of the bad-prime factor on `Re s > 0`.** -/
theorem rankinSelbergBadFactor_ne_zero (g : Newform N k) {s : ℂ} (hs : 0 < s.re) :
    g.rankinSelbergBadFactor s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp ↦ inv_ne_zero (g.badFactor_term_ne_zero hp hs)

/-- **Holomorphy of the bad-prime factor on `Re s > 0`.** -/
theorem differentiableOn_rankinSelbergBadFactor (g : Newform N k) :
    DifferentiableOn ℂ g.rankinSelbergBadFactor {s : ℂ | 0 < s.re} := by
  let term (p : ℕ) (s : ℂ) : ℂ := ((1 - (p : ℂ) ^ (-2 * s)) *
    (1 - ((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) *
      (p : ℂ) ^ (-s)))⁻¹
  have hfactor (p : ℕ) (hp : p ∈ N.primeFactors) :
      DifferentiableOn ℂ (term p) {s : ℂ | 0 < s.re} := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
    refine DifferentiableOn.inv ?_ fun s hs ↦ g.badFactor_term_ne_zero hp hs
    refine ((differentiableOn_const (1 : ℂ)).sub ?_).mul
      ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const _).mul ?_))
    · exact (Differentiable.const_cpow
        (differentiable_id.const_mul (-2)) (Or.inl hp0)).differentiableOn
    · exact (Differentiable.const_cpow differentiable_neg (Or.inl hp0)).differentiableOn
  have hprod : ∀ F : Finset ℕ, F ⊆ N.primeFactors →
      DifferentiableOn ℂ (fun s : ℂ ↦ ∏ p ∈ F, term p s) {s : ℂ | 0 < s.re} := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp [differentiableOn_const]
    | insert a F ha ih =>
      intro hsub
      have heq : (fun s : ℂ ↦ ∏ p ∈ insert a F, term p s) =
          fun s : ℂ ↦ term a s * ∏ p ∈ F, term p s := funext fun s ↦ Finset.prod_insert ha
      rw [heq]
      exact (hfactor a (hsub (Finset.mem_insert_self a F))).mul
        (ih ((Finset.subset_insert a F).trans hsub))
  rw [show g.rankinSelbergBadFactor = fun s : ℂ ↦ ∏ p ∈ N.primeFactors, term p s from
    funext g.rankinSelbergBadFactor_def]
  exact hprod N.primeFactors (Finset.Subset.refl _)

/-- At real `s > 0`, the bad-prime factor is a real number `≥ 1`. -/
theorem rankinSelbergBadFactor_ofReal_ge_one (g : Newform N k) {s : ℝ} (hs : 0 < s) :
    ((g.rankinSelbergBadFactor (s : ℂ)).re : ℂ) = g.rankinSelbergBadFactor (s : ℂ) ∧
      1 ≤ (g.rankinSelbergBadFactor (s : ℂ)).re := by
  let term (p : ℕ) : ℝ := ((1 - (p : ℝ) ^ (-(2 * s))) *
    (1 - ‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 * (p : ℝ) ^ (-s)))⁻¹
  have heq : g.rankinSelbergBadFactor (s : ℂ) = ((∏ p ∈ N.primeFactors, term p : ℝ) : ℂ) := by
    rw [rankinSelbergBadFactor_def, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    simp only [term, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hp0, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      neg_mul]
  rw [heq, Complex.ofReal_re]
  refine ⟨rfl, Finset.one_le_prod₀ fun p hp ↦ ?_⟩
  obtain ⟨hpr, hpN, -⟩ := Nat.mem_primeFactors.mp hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
  set c := ‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 * (p : ℝ) ^ (-s)
  have h1 : (p : ℝ) ^ (-(2 * s)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h2 : c < 1 :=
    (mul_le_mul_of_nonneg_right (g.norm_sq_unitaryEigenvalue_le_one_of_dvd hpN)
      (by positivity)).trans_lt (by simpa using Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hnn1 : 0 ≤ (p : ℝ) ^ (-(2 * s)) := by positivity
  have hnn2 : 0 ≤ c := by positivity
  have hle1 : (1 - (p : ℝ) ^ (-(2 * s))) * (1 - c) ≤ 1 := by
    calc (1 - (p : ℝ) ^ (-(2 * s))) * (1 - c)
        ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  exact (one_le_inv₀ (mul_pos (by linarith) (by linarith))).mpr hle1

/-! ### Self-pair local factor and good-prime Euler product -/

/-- The **self-pair local Rankin–Selberg Euler factor** of a newform `g` at `p`, in the unitary
normalization. For any unordered pair `{α, β}` of unitarily normalized Satake parameters of `g` at
`p ≠ 0`, it equals `TauCeti.rankinSelbergEulerFactor α β (conj α) (conj β) x`
(`rankinSelbergLocalFactor_eq`). -/
def rankinSelbergLocalFactor (g : Newform N k) (p : ℕ) (x : ℂ) : ℂ :=
  let α := (g.exists_satakeParameters_eq_pair p).choose
  let β := (g.exists_satakeParameters_eq_pair p).choose_spec.choose
  TauCeti.rankinSelbergEulerFactor (unitaryEigenvalue k p α) (unitaryEigenvalue k p β)
    (conj (unitaryEigenvalue k p α)) (conj (unitaryEigenvalue k p β)) x

/-- The local Rankin–Selberg factor agrees with `TauCeti.rankinSelbergEulerFactor` for any choice
of unitarily normalized Satake parameters at `p ≠ 0`. -/
theorem rankinSelbergLocalFactor_eq (g : Newform N k) {p : ℕ} (hp : p ≠ 0) {α β : ℂ}
    (hsum : α + β = unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p))
    (hprod : α * β = g.dirichletLift p) (x : ℂ) :
    g.rankinSelbergLocalFactor p x =
      TauCeti.rankinSelbergEulerFactor α β (conj α) (conj β) x := by
  let α₀ := (g.exists_satakeParameters_eq_pair p).choose
  let β₀ := (g.exists_satakeParameters_eq_pair p).choose_spec.choose
  have hpair : g.satakeParameters p = {α₀, β₀} :=
    (g.exists_satakeParameters_eq_pair p).choose_spec.choose_spec
  have hs₀ : unitaryEigenvalue k p α₀ + unitaryEigenvalue k p β₀ =
      unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p) := by
    have := g.sum_map_unitaryEigenvalue_satakeParameters p
    simpa [hpair] using this
  have hp₀ : unitaryEigenvalue k p α₀ * unitaryEigenvalue k p β₀ = g.dirichletLift p := by
    have := g.prod_map_unitaryEigenvalue_satakeParameters hp
    simpa [hpair] using this
  exact rankinSelbergEulerFactor_eq_of_add_eq_of_mul_eq (hs₀.trans hsum.symm) (hp₀.trans hprod.symm)
    (by rw [← map_add (starRingEnd ℂ), ← map_add (starRingEnd ℂ), hs₀, hsum])
    (by rw [← map_mul (starRingEnd ℂ), ← map_mul (starRingEnd ℂ), hp₀, hprod]) x

/-- At a nonzero integer not coprime to `N`, the local Rankin–Selberg factor reduces to
`1 - |λ(p)|² x`. -/
theorem rankinSelbergLocalFactor_of_not_coprime (g : Newform N k) {p : ℕ} (hp : p ≠ 0)
    (hpN : ¬ Nat.Coprime p N) (x : ℂ) :
    g.rankinSelbergLocalFactor p x =
      1 - ((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) * x := by
  have hχ0 : g.dirichletLift p = 0 := g.dirichletLift_apply_eq_zero p hpN
  rw [g.rankinSelbergLocalFactor_eq hp
      (by simp : unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p) + 0 = _)
      (by simp [hχ0]), map_zero, rankinSelbergEulerFactor_zero_zero,
    Complex.mul_conj', Complex.ofReal_pow]

/-- **Spectral radius bound for unitarily normalized Satake parameters.** For every prime `p` and
`Re s > 1`, every unitarily normalized Satake parameter `α` of `g` at `p` satisfies
`‖α‖² p^{-Re s} < 1`. -/
theorem norm_sq_unitarySatake_mul_rpow_lt_one (g : Newform N k) {p : ℕ} (hp : p.Prime)
    {α : ℂ} (hα : α ∈ (g.satakeParameters p).map (unitaryEigenvalue k p)) {s : ℂ}
    (hs : 1 < s.re) :
    ‖α‖ ^ 2 * (p : ℝ) ^ (-s.re) < 1 := by
  obtain ⟨α₀, β₀, hpair⟩ := g.exists_satakeParameters_eq_pair p
  have hs₀ : unitaryEigenvalue k p α₀ + unitaryEigenvalue k p β₀ =
      unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p) := by
    simpa [hpair] using g.sum_map_unitaryEigenvalue_satakeParameters p
  have hp₀ : unitaryEigenvalue k p α₀ * unitaryEigenvalue k p β₀ = g.dirichletLift p := by
    simpa [hpair] using g.prod_map_unitaryEigenvalue_satakeParameters hp.ne_zero
  have hsum := (g.LSeriesSummable_norm_sq_unitaryEigenvalue hs).norm.comp_injective
    (Nat.pow_right_injective hp.two_le)
  simp only [Function.comp_def, LSeries.term_pow _ hp.ne_zero] at hsum
  have hrad :=
    g.isHeckeEigensequence_unitaryEigenvalue.norm_sq_mul_norm_lt_one_of_summable_norm_sq_prime_pow
      hp hs₀ hp₀ hsum
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re] at hrad
  rw [hpair, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.mem_cons, Multiset.mem_singleton] at hα
  rcases hα with rfl | rfl
  · exact hrad.1
  · exact hrad.2

/-- The full-prime Euler product of `ζ(2 s) · LSeries (|λ(n)|²) s` on `Re s > 1`. -/
private theorem hasProd_mul_LSeries_norm_sq_unitaryEigenvalue (g : Newform N k) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes ↦
        (1 - (p : ℂ) ^ (-2 * s))⁻¹ *
          ((1 - ((‖g.dirichletLift p‖ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ (-2 * s)) /
            g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-s))))
      (riemannZeta (2 * s) *
        LSeries (fun n ↦
          ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ)) s) := by
  let α : ℕ → ℂ := fun p ↦ unitaryEigenvalue k p (g.exists_satakeParameters_eq_pair p).choose
  let β : ℕ → ℂ := fun p ↦
    unitaryEigenvalue k p (g.exists_satakeParameters_eq_pair p).choose_spec.choose
  have hαβ : ∀ p : ℕ, p.Prime →
      α p + β p = unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p) ∧
        α p * β p = g.dirichletLift p := fun p hp ↦ by
    have hpair := (g.exists_satakeParameters_eq_pair p).choose_spec.choose_spec
    have hs' := g.sum_map_unitaryEigenvalue_satakeParameters p
    have hp' := g.prod_map_unitaryEigenvalue_satakeParameters hp.ne_zero
    rw [hpair] at hs' hp'
    exact ⟨by simpa [α, β] using hs', by simpa [α, β] using hp'⟩
  have hL := g.isHeckeEigensequence_unitaryEigenvalue.LSeries_norm_sq_eulerProduct_hasProd
    hαβ (g.LSeriesSummable_norm_sq_unitaryEigenvalue hs)
  have hζ := riemannZeta_eulerProduct_hasProd (s := 2 * s) (by simp; linarith)
  convert hζ.mul hL using 1
  funext p
  rw [show (-(2 * s) : ℂ) = -2 * s by ring,
    g.rankinSelbergLocalFactor_eq p.prop.ne_zero (hαβ p p.prop).1 (hαβ p p.prop).2]

/-- On the bad primes `p ∣ N`, the Euler factors of `ζ(2 s) · LSeries (|λ(n)|²) s` are nonzero and
their product equals `g.rankinSelbergBadFactor s`. -/
private theorem prod_badPrimes_rankinSelbergFactor (g : Newform N k) {s : ℂ} (hs : 0 < s.re) :
    let S : Finset Nat.Primes :=
      N.primeFactors.preimage (fun p : Nat.Primes ↦ (p : ℕ)) Subtype.val_injective.injOn
    let f : Nat.Primes → ℂ := fun p ↦
      (1 - (p : ℂ) ^ (-2 * s))⁻¹ *
        ((1 - ((‖g.dirichletLift p‖ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ (-2 * s)) /
          g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-s)))
    (∀ p ∈ S, f p ≠ 0) ∧ ∏ p ∈ S, f p = g.rankinSelbergBadFactor s := by
  intro S f
  have hbad (p : Nat.Primes) (hp : p ∈ S) :
      f p = ((1 - (p : ℂ) ^ (-2 * s)) *
        (1 - ((‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 : ℝ) : ℂ) *
          (p : ℂ) ^ (-s)))⁻¹ := by
    have hncop : ¬ Nat.Coprime p.val N := p.prop.coprime_iff_not_dvd.not.mpr
      (not_not.mpr (Nat.mem_primeFactors.mp (Finset.mem_preimage.mp hp)).2.1)
    simp only [f, g.dirichletLift_apply_eq_zero p hncop, norm_zero, zero_pow two_ne_zero,
      Complex.ofReal_zero, zero_mul, sub_zero, one_div,
      g.rankinSelbergLocalFactor_of_not_coprime p.prop.ne_zero hncop, mul_inv]
  refine ⟨fun p hp ↦ by
      rw [hbad p hp]
      exact inv_ne_zero (g.badFactor_term_ne_zero (Finset.mem_preimage.mp hp) hs), ?_⟩
  rw [Finset.prod_congr rfl hbad, rankinSelbergBadFactor_def]
  refine Finset.prod_preimage (fun p : Nat.Primes ↦ (p : ℕ)) N.primeFactors
    Subtype.val_injective.injOn
    (fun q : ℕ ↦ ((1 - (q : ℂ) ^ (-2 * s)) *
      (1 - ((‖unitaryEigenvalue k q ((qExpansion 1 g.toCuspForm).coeff q)‖ ^ 2 : ℝ) : ℂ) *
        (q : ℂ) ^ (-s)))⁻¹) fun q hq hrange ↦
    (hrange ⟨⟨q, (Nat.mem_primeFactors.mp hq).1⟩, rfl⟩).elim

/-- **The good-prime self-pair Rankin–Selberg Euler product of a newform.** For every `s : ℂ` with
`1 < s.re`, `∏_{q ∤ N} (g.rankinSelbergLocalFactor q (q⁻ˢ))⁻¹` converges to
`ζ(2 s) · LSeries (|λ(n)|²) s / g.rankinSelbergBadFactor s`. -/
theorem hasProd_inv_rankinSelbergLocalFactor (g : Newform N k) {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        (g.rankinSelbergLocalFactor q.val ((q.val : ℂ) ^ (-s)))⁻¹)
      (riemannZeta (2 * s) *
          LSeries (fun n ↦
            ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ)) s /
        g.rankinSelbergBadFactor s) := by
  classical
  let S : Finset Nat.Primes :=
    N.primeFactors.preimage (fun p : Nat.Primes ↦ (p : ℕ)) Subtype.val_injective.injOn
  let f : Nat.Primes → ℂ := fun p ↦
    (1 - (p : ℂ) ^ (-2 * s))⁻¹ *
      ((1 - ((‖g.dirichletLift p‖ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ (-2 * s)) /
        g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-s)))
  have hgood (p : Nat.Primes) (hpN : Nat.Coprime p.val N) :
      f p = (g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-s)))⁻¹ := by
    have hχ1 : ‖g.dirichletLift p‖ = 1 := by
      rw [← g.prod_map_unitaryEigenvalue_satakeParameters p.prop.ne_zero]
      exact g.norm_prod_map_unitaryEigenvalue_satakeParameters_eq_one p.prop.ne_zero hpN
    have hne : 1 - (p : ℂ) ^ (-2 * s) ≠ 0 := fun h0 ↦ by
      have hlt : ‖(p : ℂ) ^ (-2 * s)‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
        exact Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast p.prop.one_lt) (by simp; linarith)
      have : ‖(p : ℂ) ^ (-2 * s)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    simp only [f, hχ1, one_pow, Complex.ofReal_one, one_mul, div_eq_mul_inv,
      inv_mul_cancel_left₀ hne]
  obtain ⟨hbad_ne, hprodS⟩ := g.prod_badPrimes_rankinSelbergFactor (by linarith : 0 < s.re)
  have hcongr := (g.hasProd_mul_LSeries_norm_sq_unitaryEigenvalue hs).congr_cofinite₀ (s := S)
    (g := Set.mulIndicator {p : Nat.Primes | Nat.Coprime p.val N} f) hbad_ne fun p hp ↦ by
      have hcop : Nat.Coprime p.val N := p.prop.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp (Finset.mem_preimage.mpr (Nat.mem_primeFactors.mpr ⟨p.prop, hdvd, NeZero.ne N⟩))
      exact (Set.mulIndicator_of_mem (s := {p : Nat.Primes | Nat.Coprime p.val N}) hcop f).symm
  have hgS : ∏ p ∈ S, Set.mulIndicator {p : Nat.Primes | Nat.Coprime p.val N} f p = 1 :=
    Finset.prod_eq_one fun p hp ↦ Set.mulIndicator_of_notMem (p.prop.coprime_iff_not_dvd.not.mpr
      (not_not.mpr (Nat.mem_primeFactors.mp (Finset.mem_preimage.mp hp)).2.1)) f
  rw [hgS, hprodS, one_div, ← div_eq_mul_inv] at hcongr
  let e : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ≃ {p : Nat.Primes // Nat.Coprime p.val N} :=
    ⟨fun q ↦ ⟨⟨q.val, q.property.1⟩, q.property.2⟩, fun p ↦ ⟨p.val.val, p.val.prop, p.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ((e.hasProd_iff).mpr (hasProd_subtype_iff_mulIndicator.mpr hcongr)).congr_fun fun q ↦
    (hgood ⟨q.val, q.property.1⟩ q.property.2).symm

/-! ### Real logarithm of the good-prime Euler product and prime second moments -/

/-- At a prime `p` and real `s > 1`, the reciprocal local Rankin–Selberg factor is a positive real
number whose logarithm bounds `|λ(p)|² p⁻ˢ` from above. -/
theorem norm_sq_unitaryEigenvalue_mul_rpow_le_log_inv_rankinSelbergLocalFactor (g : Newform N k)
    {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    (g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-(s : ℂ))))⁻¹ =
      ((((g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-(s : ℂ)))).re)⁻¹ : ℝ) : ℂ) ∧
    0 < ((g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-(s : ℂ)))).re)⁻¹ ∧
    ‖unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p)‖ ^ 2 * (p : ℝ) ^ (-s) ≤
      Real.log ((g.rankinSelbergLocalFactor p ((p : ℂ) ^ (-(s : ℂ)))).re)⁻¹ := by
  obtain ⟨α₀, β₀, hpair⟩ := g.exists_satakeParameters_eq_pair p
  let α := unitaryEigenvalue k p α₀
  let β := unitaryEigenvalue k p β₀
  have hs₀ : α + β = unitaryEigenvalue k p ((qExpansion 1 g.toCuspForm).coeff p) := by
    simpa [α, β, hpair] using g.sum_map_unitaryEigenvalue_satakeParameters p
  have hp₀ : α * β = g.dirichletLift p := by
    simpa [α, β, hpair] using g.prod_map_unitaryEigenvalue_satakeParameters hp.ne_zero
  have hα : ‖α‖ ^ 2 * (p : ℝ) ^ (-s) < 1 := by
    simpa using g.norm_sq_unitarySatake_mul_rpow_lt_one hp
      (by rw [hpair]; simp [α]) (s := (s : ℂ)) (by simpa using hs)
  have hβ : ‖β‖ ^ 2 * (p : ℝ) ^ (-s) < 1 := by
    simpa using g.norm_sq_unitarySatake_mul_rpow_lt_one hp
      (by rw [hpair]; simp [β]) (s := (s : ℂ)) (by simpa using hs)
  have hqpow : (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [g.rankinSelbergLocalFactor_eq hp.ne_zero hs₀ hp₀, hqpow]
  refine ⟨?_, inv_pos.mpr (rankinSelbergEulerFactor_conj_re_pos (by positivity) hα hβ), ?_⟩
  · rw [rankinSelbergEulerFactor_conj_ofReal, Complex.ofReal_re, Complex.ofReal_inv]
  · rw [← hs₀]
    exact norm_sq_add_mul_le_log_inv_rankinSelbergEulerFactor (by positivity) hα hβ

/-- **Real logarithm of the good-prime self-pair Euler product.** For every real `s > 1`, the
real good-prime quotient `Q(s) = Re (ζ(2 s) · ∑ |λ(n)|² n⁻ˢ / g.rankinSelbergBadFactor s)` is
strictly positive and its logarithm equals the convergent sum over `q ∤ N` of the local Euler
logarithms. -/
theorem hasSum_log_inv_rankinSelbergLocalFactor (g : Newform N k) {s : ℝ} (hs : 1 < s) :
    let Q := (riemannZeta (2 * (s : ℂ)) *
        LSeries (fun n ↦
          ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ)) (s : ℂ) /
      g.rankinSelbergBadFactor (s : ℂ)).re
    0 < Q ∧
      HasSum (fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        Real.log ((g.rankinSelbergLocalFactor q.val ((q.val : ℂ) ^ (-(s : ℂ)))).re)⁻¹)
        (Real.log Q) := by
  intro Q
  have hP := g.hasProd_inv_rankinSelbergLocalFactor (s := (s : ℂ)) (by simpa using hs)
  have hloc (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) :=
    g.norm_sq_unitaryEigenvalue_mul_rpow_le_log_inv_rankinSelbergLocalFactor q.property.1 hs
  have hR : HasProd
      (fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        ((g.rankinSelbergLocalFactor q.val ((q.val : ℂ) ^ (-(s : ℂ)))).re)⁻¹) Q := by
    have h := (Complex.continuous_re.tendsto _).comp hP
    refine h.congr fun F ↦ ?_
    simp only [Function.comp_apply, fun q ↦ (hloc q).1, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hge1 (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) :
      1 ≤ ((g.rankinSelbergLocalFactor q.val ((q.val : ℂ) ^ (-(s : ℂ)))).re)⁻¹ :=
    (Real.log_nonneg_iff (hloc q).2.1).mp (le_trans (by positivity) (hloc q).2.2)
  have hQpos : 0 < Q := zero_lt_one.trans_le (ge_of_tendsto hR
    (Filter.eventually_atTop.mpr ⟨∅, fun F _ ↦ Finset.one_le_prod₀ fun q _ ↦ hge1 q⟩))
  refine ⟨hQpos, ((Real.continuousAt_log hQpos.ne').tendsto.comp hR).congr fun F ↦ ?_⟩
  exact Real.log_prod fun q _ ↦ (hloc q).2.1.ne'

/-- **Logarithmic upper bound on the good-prime second moment at real `s > 1`.** For every newform
`g` and real `s > 1`, the good-prime second-moment series converges and is bounded by
`log (Re ζ(2 s) · ∑ₙ |λ(n)|² / nˢ)`. -/
theorem summable_and_tsum_norm_sq_unitaryEigenvalue_prime_le (g : Newform N k) {s : ℝ}
    (hs : 1 < s) :
    Summable (fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        ‖unitaryEigenvalue k q.val ((qExpansion 1 g.toCuspForm).coeff q.val)‖ ^ 2 *
          (q.val : ℝ) ^ (-s)) ∧
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
          ‖unitaryEigenvalue k q.val ((qExpansion 1 g.toCuspForm).coeff q.val)‖ ^ 2 *
            (q.val : ℝ) ^ (-s)) ≤
        Real.log ((riemannZeta (2 * (s : ℂ))).re *
          ∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 /
            (n : ℝ) ^ s) := by
  obtain ⟨hQpos, hlogSum⟩ := g.hasSum_log_inv_rankinSelbergLocalFactor hs
  have hle_pt (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) :=
    (g.norm_sq_unitaryEigenvalue_mul_rpow_le_log_inv_rankinSelbergLocalFactor q.property.1 hs).2.2
  have hsumm : Summable (fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
      ‖unitaryEigenvalue k q.val ((qExpansion 1 g.toCuspForm).coeff q.val)‖ ^ 2 *
        (q.val : ℝ) ^ (-s)) :=
    hlogSum.summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_pt
  have hζR : ((riemannZeta (2 * (s : ℂ))).re : ℂ) = riemannZeta (2 * (s : ℂ)) := by
    simpa [Complex.ofReal_mul] using ofReal_riemannZeta_ofReal_re (2 * s)
  have hζpos : 0 < (riemannZeta (2 * (s : ℂ))).re :=
    riemannZeta_re_pos_of_two_le_re (by simp; linarith)
  obtain ⟨hBR, hBge1⟩ := g.rankinSelbergBadFactor_ofReal_ge_one (zero_lt_one.trans hs)
  have hQle : (riemannZeta (2 * (s : ℂ)) *
        LSeries (fun n ↦
          ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ)) (s : ℂ) /
      g.rankinSelbergBadFactor (s : ℂ)).re ≤
      (riemannZeta (2 * (s : ℂ))).re *
        ∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 /
          (n : ℝ) ^ s := by
    have hQof : riemannZeta (2 * (s : ℂ)) *
        LSeries (fun n ↦
          ((‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 : ℝ) : ℂ)) (s : ℂ) /
        g.rankinSelbergBadFactor (s : ℂ) =
        (((riemannZeta (2 * (s : ℂ))).re *
          (∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 /
            (n : ℝ) ^ s) /
          (g.rankinSelbergBadFactor (s : ℂ)).re : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, hζR, hBR,
        g.LSeries_norm_sq_unitaryEigenvalue_ofReal s]
    rw [hQof, Complex.ofReal_re]
    exact div_le_self (mul_nonneg hζpos.le (tsum_nonneg fun _ ↦ by positivity)) hBge1
  refine ⟨hsumm, (hsumm.tsum_le_tsum hle_pt hlogSum.summable).trans ?_⟩
  rw [hlogSum.tsum_eq]
  exact Real.log_le_log hQpos hQle

/-- **All-weight prime second-moment bound for a newform.** For every newform `g` of any weight `k`,
the good-prime second-moment series converges for `s > 1` and satisfies
`∑_{q ∤ N} |λ(q)|² q⁻ˢ ≤ log (1 / (s - 1)) + C` near `s = 1⁺`. -/
theorem exists_tsum_norm_sq_unitaryEigenvalue_prime_le_log_add (g : Newform N k) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 1 < s → s < 1 + δ →
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
          ‖unitaryEigenvalue k q.val ((qExpansion 1 g.toCuspForm).coeff q.val)‖ ^ 2 *
            (q.val : ℝ) ^ (-s)) ≤
        Real.log (1 / (s - 1)) + C := by
  let S : ℝ → ℝ := fun s ↦
    ∑' n : ℕ, ‖unitaryEigenvalue k n ((qExpansion 1 g.toCuspForm).coeff n)‖ ^ 2 / (n : ℝ) ^ s
  obtain ⟨K, hKpos, hK⟩ := g.tsum_norm_sq_unitaryEigenvalue_div_rpow_isBigO.exists_pos
  have hζcont : ContinuousAt (fun s : ℝ ↦ (riemannZeta (2 * (s : ℂ))).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := riemannZeta) (f := fun s : ℝ ↦ (2 : ℂ) * (s : ℂ))
        (by
          simpa only [Complex.ofReal_one, mul_one] using
            (differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).continuousAt)
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))
  have hζev : ∀ᶠ s : ℝ in 𝓝[>] 1, (riemannZeta (2 * (s : ℂ))).re ≤ (riemannZeta 2).re + 1 :=
    hζcont.continuousWithinAt.eventually (ge_mem_nhds (by simp))
  have hζ2pos : 0 < (riemannZeta 2).re + 1 :=
    add_pos (riemannZeta_re_pos_of_two_le_re (by simp)) one_pos
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
          ‖unitaryEigenvalue k q.val ((qExpansion 1 g.toCuspForm).coeff q.val)‖ ^ 2 *
            (q.val : ℝ) ^ (-s)) ≤
        Real.log (1 / (s - 1)) + Real.log (((riemannZeta 2).re + 1) * K) := by
    filter_upwards [hK.bound, hζev, self_mem_nhdsWithin] with s hsK hsζ (hs : 1 < s)
    have htsum_le : S s ≤ K * (s - 1)⁻¹ := (le_abs_self _).trans <| by
      simpa [S, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sub_pos.mpr hs).le] using hsK
    have hSpos : 0 < S s :=
      (by simp [g.isNorm] :
        0 < ‖unitaryEigenvalue k 1 ((qExpansion 1 g.toCuspForm).coeff 1)‖ ^ 2 /
          ((1 : ℕ) : ℝ) ^ s).trans_le
        ((g.summable_norm_sq_unitaryEigenvalue_div_rpow hs).le_tsum 1 fun _ _ ↦ by positivity)
    have hle : (riemannZeta (2 * (s : ℂ))).re * S s ≤
        (((riemannZeta 2).re + 1) * K) * (1 / (s - 1)) := by
      rw [one_div, mul_assoc]
      exact mul_le_mul hsζ htsum_le hSpos.le hζ2pos.le
    refine (g.summable_and_tsum_norm_sq_unitaryEigenvalue_prime_le hs).2.trans ?_
    refine (Real.log_le_log (mul_pos (riemannZeta_re_pos_of_two_le_re (by simp; linarith)) hSpos)
      hle).trans_eq ?_
    rw [Real.log_mul (mul_pos hζ2pos hKpos).ne' (one_div_pos.mpr (sub_pos.mpr hs)).ne', add_comm]
  obtain ⟨b, hb, hIoo⟩ := (nhdsGT_basis (1 : ℝ)).eventually_iff.mp hev
  exact ⟨Real.log (((riemannZeta 2).re + 1) * K), b - 1, sub_pos.mpr hb, fun s hs1 hs2 ↦
    hIoo ⟨hs1, by linarith⟩⟩

end HeckeRing.GL2.Newform

namespace HeckeRing.GL2.EigenformAwayFromLevel

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **All-weight prime second-moment bound for a good Hecke eigenform.** For any
`f : EigenformAwayFromLevel N k`, the good-prime second moment of its unitarily normalized
eigenvalues converges for every `s > 1` and is bounded by `log (1 / (s - 1)) + C` near `1⁺`. -/
theorem summable_and_exists_tsum_norm_sq_unitaryEigenvalue_prime_le_log_add
    (f : EigenformAwayFromLevel N k) :
    let b := fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
      ‖unitaryEigenvalue k q.val (f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2)‖ ^ 2
    (∀ s : ℝ, 1 < s → Summable fun q ↦ b q * (q.val : ℝ) ^ (-s)) ∧
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 1 < s → s < 1 + δ →
      (∑' q, b q * (q.val : ℝ) ^ (-s)) ≤ Real.log (1 / (s - 1)) + C := by
  let g := f.primitiveAssociate
  let ι : {q : ℕ // q.Prime ∧ Nat.Coprime q N} → {q : ℕ // q.Prime ∧ Nat.Coprime q f.conductor} :=
    fun q ↦ ⟨q.val, q.property.1, q.property.2.coprime_dvd_right f.conductor_dvd⟩
  have hι : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q f.conductor} ↦ q.val) h)
  have hval (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) :
      ‖unitaryEigenvalue k q.val (f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2)‖ ^ 2 =
        ‖unitaryEigenvalue k (ι q).val ((qExpansion 1 g.toCuspForm).coeff (ι q).val)‖ ^ 2 := by
    have hq := f.qExpansion_coeff_primitiveAssociate (⟨q.val, q.property.1.pos⟩ : ℕ+) q.property.2
    exact congrArg (fun z : ℂ ↦ ‖unitaryEigenvalue k q.val z‖ ^ 2) hq.symm
  have hsum (s : ℝ) (hs : 1 < s) :
      Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
        ‖unitaryEigenvalue k q.val (f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2)‖ ^ 2 *
          (q.val : ℝ) ^ (-s) := by
    simp_rw [hval]
    exact (g.summable_and_tsum_norm_sq_unitaryEigenvalue_prime_le hs).1.comp_injective hι
  refine ⟨hsum, ?_⟩
  obtain ⟨C, δ, hδ, hC⟩ := g.exists_tsum_norm_sq_unitaryEigenvalue_prime_le_log_add
  refine ⟨C, δ, hδ, fun s hs1 hs2 ↦ ?_⟩
  have hle : (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
      ‖unitaryEigenvalue k q.val (f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2)‖ ^ 2 *
        (q.val : ℝ) ^ (-s)) ≤
      ∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q f.conductor},
        ‖unitaryEigenvalue k q.val ((qExpansion 1 g.toCuspForm).coeff q.val)‖ ^ 2 *
          (q.val : ℝ) ^ (-s) := by
    have hsum' := (g.summable_and_tsum_norm_sq_unitaryEigenvalue_prime_le hs1).1
    simp_rw [hval]
    exact (hsum'.comp_injective hι).tsum_le_tsum_of_inj ι hι
      (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum'
  exact hle.trans (hC s hs1 hs2)

/-- **The weight-one prime second-moment theorem** (Deligne–Serre, §5.2). A weight-one cusp
eigensystem has a convergent good-prime second moment for every real `s > 1`, bounded by
`log (1 / (s - 1))` plus a constant near `1`. -/
theorem weightOne_primeMoment (f : EigenformAwayFromLevel N 1) :
    let b := fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
      ‖f.eigenvalue ⟨q.val, q.property.1.pos⟩ q.property.2‖ ^ 2
    (∀ s : ℝ, 1 < s →
      Summable (fun q ↦ b q * (q.val : ℝ) ^ (-s))) ∧
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 1 < s → s < 1 + δ →
      (∑' q, b q * (q.val : ℝ) ^ (-s)) ≤ Real.log (1 / (s - 1)) + C := by
  have hu (q : ℕ) (a : ℂ) : unitaryEigenvalue 1 q a = a := by
    simp [unitaryEigenvalue_def]
  simpa only [hu] using f.summable_and_exists_tsum_norm_sq_unitaryEigenvalue_prime_le_log_add

end HeckeRing.GL2.EigenformAwayFromLevel
