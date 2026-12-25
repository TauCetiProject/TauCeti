/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Kernel
public import TauCeti.NumberTheory.LSeries.ComplexHurwitz.Series
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Analytic continuation and Bernoulli values of the complex Hurwitz zeta function

On the convergence half-plane `1 < re s` and `0 < re c`, the complex-parameter Hurwitz series
`TauCeti.complexHurwitzSeries s c = ∑_{n ≥ 0} exp (-s log (n + c))` admits the Gamma-integral
representation `Γ(s)⁻¹ ∫₀^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt`
(`TauCeti.complexHurwitzSeries_eq_integral`). Splitting the integral at `t = 1` and subtracting
the first `M + 1` Taylor terms of the Hurwitz kernel `F_c(t) = t e^{-ct} / (1 - e^{-t})` at
`t = 0` (`TauCeti.hurwitzKernelRemainder`) gives
`ζ_H(s, c) = Γ(s)⁻¹ (∫₀¹ t ^ (s - 2) R_{M + 1}(c, t) dt`
`  + ∫₁^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt + ∑_{k = 0}^M b_k(c) / (s + k - 1))`,
where `b_k(c) = (-1) ^ k B_k(c) / k!` (`TauCeti.hasSum_hurwitzKernel`).

The upper integral over `(1, ∞)` is jointly analytic on all of `ℂ × {0 < re c}`, and the
subtracted lower integral over `(0, 1]` is jointly analytic on `{1 - N < re s} × ℂ`. Multiplying
each finite term `b_{m + 1}(c) / (s + m)` by `Γ(s)⁻¹ = (s)_m (s + m) Γ(s + m + 1)⁻¹` cancels the
apparent poles at `s = 0, -1, …, -(M - 1)` into the entire expression
`b_{m + 1}(c) (s)_m Γ(s + m + 1)⁻¹`, while multiplying the `k = 0` term
`b_0(c) / (s - 1) = 1 / (s - 1)` by `s - 1` yields the pole-cleared function
`TauCeti.complexHurwitzZetaCleared s c` with value `1` at `s = 1`. Successive subtraction orders
agree identically on their overlapping half-planes and glue to canonical joint continuations on
`ℂ × {0 < re c}` (pole-cleared) and `{s ≠ 1} × {0 < re c}` (`TauCeti.complexHurwitzZeta`).

At every nonpositive integer `s = -m`, `Γ(-m)⁻¹ = 0` annihilates both integrals and every term
except `k = m + 1`, where `(s)_m = (-1) ^ m m!` and `Γ(1)⁻¹ = 1` yield the Bernoulli polynomial
value `ζ_H(-m, c) = -B_{m + 1}(c) / (m + 1)`.

## Main definitions

* `TauCeti.hurwitzLowerIntegral N s c`: the subtracted lower integral
  `∫ t in Ioc 0 1, t ^ (s - 2) * hurwitzKernelRemainder N c t`.
* `TauCeti.hurwitzUpperIntegral s c`: the upper tail integral
  `∫ t in Ioi 1, t ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t)))`.
* `TauCeti.complexHurwitzZetaCleared s c`: the jointly analytic continuation of
  `(s - 1) ζ_H(s, c)` to `ℂ × {0 < re c}`, taking the value `1` at `s = 1`.
* `TauCeti.complexHurwitzZeta s c`: the jointly analytic continuation of `ζ_H(s, c)` to
  `{s ≠ 1} × {0 < re c}`.

## Main results

* `TauCeti.hurwitzLowerIntegral_succ`: subtracting one more Taylor term shifts
  `hurwitzLowerIntegral N` by `-(-1) ^ N B_N(c) / (N! (s + N - 1))`.
* `TauCeti.analyticOnNhd_hurwitzLowerIntegral`: joint analyticity of `hurwitzLowerIntegral N` on
  `{1 - N < re s} × ℂ`.
* `TauCeti.analyticOnNhd_hurwitzUpperIntegral`: joint analyticity of `hurwitzUpperIntegral` on
  `ℂ × {0 < re c}`.
* `TauCeti.analyticOnNhd_complexHurwitzZetaCleared`, `TauCeti.analyticOnNhd_complexHurwitzZeta`:
  joint analyticity of the pole-cleared and meromorphic continuations.
* `TauCeti.complexHurwitzZetaCleared_eq`: the `M`-step subtracted representation for every `M`
  with `-M < re s`.
* `TauCeti.complexHurwitzZeta_eq_series`: agreement with `TauCeti.complexHurwitzSeries` on
  `1 < re s` and `0 < re c`.
* `TauCeti.complexHurwitzZetaCleared_one_left`, `TauCeti.sub_one_mul_complexHurwitzZeta`,
  `TauCeti.tendsto_sub_one_mul_complexHurwitzZeta`: simple pole of residue `1` at `s = 1`.
* `TauCeti.eq_complexHurwitzZetaCleared_of_differentiable`,
  `TauCeti.eq_complexHurwitzZeta_of_differentiableOn`: uniqueness of the continuations.
* `TauCeti.complexHurwitzZeta_add_natCast`, `TauCeti.complexHurwitzZeta_add_one`: shift relations
  off `s = 1`.
* `TauCeti.complexHurwitzZeta_ofReal`, `TauCeti.complexHurwitzZeta_one`,
  `TauCeti.complexHurwitzZeta_one_half`: comparisons with Mathlib's `HurwitzZeta.hurwitzZeta`
  and `riemannZeta` off `s = 1`.
* `TauCeti.complexHurwitzZeta_neg_natCast`, `TauCeti.complexHurwitzZeta_zero_left`: Bernoulli
  polynomial values `ζ_H(-m, c) = -B_{m + 1}(c) / (m + 1)` and `ζ_H(0, c) = 1 / 2 - c`.

## References

* A. Hurwitz, *Einige Eigenschaften der Dirichlet'schen Functionen
  `F(s) = ∑ (D/n) ⋅ 1/n^s`, die bei der Bestimmung der Classenanzahlen binärer quadratischer
  Formen auftreten*, Z. Math. Phys. **27** (1882), 86–101.
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function II. Analytic continuation*, Forum Math.
  24 (2012), 49–84, §9 (singular stratum `z = 1`).
* [NIST DLMF, §25.11](https://dlmf.nist.gov/25.11), equations (25.11.13)–(25.11.14) and
  (25.11.25).
-/

public section

open Complex Polynomial Filter MeasureTheory Metric Set Topology
open scoped Nat

namespace TauCeti

/-! ### The subtracted lower integral -/

/-- Turn a compact-subset majorant on `U` into integrability on `S` at a point `p ∈ U`. -/
private theorem integrableOn_of_compact_majorant {F : ℂ × ℂ → ℝ → ℂ} {U : Set (ℂ × ℂ)}
    {S : Set ℝ} (hS : MeasurableSet S)
    (hmaj : ∀ {K : Set (ℂ × ℂ)}, IsCompact K → K ⊆ U →
      ∃ g : ℝ → ℝ, IntegrableOn g S ∧ ∀ p ∈ K, ∀ t ∈ S, ‖F p t‖ ≤ g t)
    {p : ℂ × ℂ} (hp : p ∈ U) (hmeas : AEStronglyMeasurable (F p) (volume.restrict S)) :
    IntegrableOn (F p) S := by
  obtain ⟨g, hg, hle⟩ := hmaj isCompact_singleton (Set.singleton_subset_iff.2 hp)
  refine hg.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  exact hle p rfl t ht

/-- Convert a compact-subset majorant on an open parameter set `U` into the local domination
hypothesis of `TauCeti.analyticOnNhd_integral_of_dominated`. -/
private theorem exists_local_domination_of_compact {F : ℂ × ℂ → ℝ → ℂ} {U : Set (ℂ × ℂ)}
    {S : Set ℝ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hmaj : ∀ {K : Set (ℂ × ℂ)}, IsCompact K → K ⊆ U →
      ∃ g : ℝ → ℝ, IntegrableOn g S ∧ ∀ p ∈ K, ∀ t ∈ S, ‖F p t‖ ≤ g t) :
    ∀ p₀ ∈ U, ∃ V ∈ 𝓝 p₀, ∃ g : ℝ → ℝ, Integrable g (volume.restrict S) ∧
      ∀ᵐ t ∂volume.restrict S, ∀ p ∈ V, ‖F p t‖ ≤ g t := by
  intro p₀ hp₀
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp₀)
  obtain ⟨g, hg, hle⟩ := hmaj (isCompact_closedBall p₀ r) hsub
  refine ⟨closedBall p₀ r, closedBall_mem_nhds p₀ hr, g, hg, ?_⟩
  filter_upwards [ae_restrict_mem hS] with t ht p hp
  exact hle p hp t ht

/-- The `k`-th Taylor coefficient `(-1) ^ k B_k(c) / k!` of the Hurwitz kernel at `t = 0`. -/
private noncomputable def hurwitzTaylorCoeff (k : ℕ) (c : ℂ) : ℂ :=
  (-1) ^ k * aeval c (Polynomial.bernoulli k) / (k ! : ℂ)

private theorem differentiable_hurwitzTaylorCoeff (k : ℕ) :
    Differentiable ℂ (hurwitzTaylorCoeff k) := by
  intro c
  unfold hurwitzTaylorCoeff
  exact ((Polynomial.hasDerivAt_aeval _ c).differentiableAt.const_mul _).div_const _

/-- For every `N` and `t`, `c ↦ hurwitzKernelRemainder N c t` is entire. -/
private theorem differentiable_hurwitzKernelRemainder_left (N : ℕ) (t : ℂ) :
    Differentiable ℂ (fun c ↦ hurwitzKernelRemainder N c t) := by
  cases N with
  | zero =>
    simp only [hurwitzKernelRemainder_zero]
    exact fun c ↦ (hasDerivAt_hurwitzKernel_left c t).differentiableAt
  | succ N =>
    exact fun c ↦ (hasDerivAt_hurwitzKernelRemainder_left N c t).differentiableAt

/-- The subtracted lower integral `∫₀¹ t ^ (s - 2) R_N(c, t) dt` of the Hurwitz kernel remainder
after `N` Taylor terms. It converges absolutely and is jointly analytic on
`{p : ℂ × ℂ | (1 : ℝ) - N < p.1.re}` (`TauCeti.analyticOnNhd_hurwitzLowerIntegral`). -/
noncomputable def hurwitzLowerIntegral (N : ℕ) (s c : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder N c t

/-- Unfolding formula for `TauCeti.hurwitzLowerIntegral`. -/
theorem hurwitzLowerIntegral_def (N : ℕ) (s c : ℂ) :
    hurwitzLowerIntegral N s c =
      ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder N c t :=
  (rfl)

/-- On any compact subset `K` of `{p : ℂ × ℂ | (1 : ℝ) - N < p.1.re}`, the integrand of
`TauCeti.hurwitzLowerIntegral N` has a single integrable real majorant on `(0, 1]`. -/
private theorem exists_integrableOn_Ioc_norm_hurwitzLowerIntegrand_le (N : ℕ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKs : K ⊆ {p : ℂ × ℂ | (1 : ℝ) - N < p.1.re}) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 1) ∧
      ∀ p ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖(t : ℂ) ^ (p.1 - 2) * hurwitzKernelRemainder N p.2 t‖ ≤ g t := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, integrableOn_zero, by simp⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne (continuous_re.comp continuous_fst).continuousOn
  obtain ⟨C, hC⟩ := exists_norm_hurwitzKernelRemainder_le (hK.image continuous_snd) N
    (r := 1) (by linarith [Real.pi_gt_three])
  have hp₀re : (1 : ℝ) - N < p₀.1.re := hKs hp₀
  have hexp : -1 < p₀.1.re - 2 + N := by linarith
  refine ⟨fun t : ℝ ↦ C * t ^ (p₀.1.re - 2 + N),
    ((intervalIntegral.intervalIntegrable_rpow' hexp).1.const_mul C),
    fun p hp t ht ↦ ?_⟩
  have hpmin : p₀.1.re ≤ p.1.re := hmin hp
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hrem : ‖hurwitzKernelRemainder N p.2 t‖ ≤ C * t ^ N := by
    simpa [norm_real, Real.norm_of_nonneg ht.1.le] using hC p.2 ⟨p, hp, rfl⟩ t ht1
  have hrpow : t ^ (p.1.re - 2) ≤ t ^ (p₀.1.re - 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, re_ofNat]
  calc t ^ (p.1.re - 2) * ‖hurwitzKernelRemainder N p.2 t‖
      ≤ t ^ (p₀.1.re - 2) * (C * t ^ N) :=
        mul_le_mul hrpow hrem (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)
    _ = C * (t ^ (p₀.1.re - 2) * t ^ (N : ℝ)) := by rw [Real.rpow_natCast]; ring
    _ = C * t ^ (p₀.1.re - 2 + N) := by rw [Real.rpow_add ht.1]

/-- For fixed `c`, `t ↦ hurwitzKernelRemainder N c t` is continuous on `(0, 1]`. -/
private theorem continuousOn_hurwitzKernelRemainder_ofReal (N : ℕ) (c : ℂ) :
    ContinuousOn (fun t : ℝ ↦ hurwitzKernelRemainder N c t) (Ioc 0 1) := by
  simp_rw [hurwitzKernelRemainder_def]
  refine ContinuousOn.sub ?_ (by fun_prop)
  intro t ht
  have hlt : ‖(t : ℂ)‖ < 2 * Real.pi := by
    rw [norm_real, Real.norm_of_nonneg ht.1.le]
    linarith [ht.2, Real.pi_gt_three]
  exact ((analyticAt_hurwitzKernel_right c hlt).continuousAt.comp
    continuous_ofReal.continuousAt).continuousWithinAt

/-- For `1 - N < re s`, the integrand `t ↦ t ^ (s - 2) * hurwitzKernelRemainder N c t` is
integrable on `(0, 1]`. -/
theorem integrableOn_hurwitzLowerIntegrand {N : ℕ} {s : ℂ} (hs : (1 : ℝ) - N < s.re) (c : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder N c t) (Ioc 0 1) :=
  integrableOn_of_compact_majorant measurableSet_Ioc
    (fun hK hKs ↦ exists_integrableOn_Ioc_norm_hurwitzLowerIntegrand_le N hK hKs)
    (p := (s, c)) hs
    (((Measurable.aestronglyMeasurable (by fun_prop)).restrict).mul
      ((continuousOn_hurwitzKernelRemainder_ofReal N c).aestronglyMeasurable measurableSet_Ioc))

/-- Joint analyticity of the subtracted lower integral `TauCeti.hurwitzLowerIntegral N` on
`{p : ℂ × ℂ | (1 : ℝ) - N < p.1.re}`. -/
theorem analyticOnNhd_hurwitzLowerIntegral (N : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ hurwitzLowerIntegral N p.1 p.2)
      {p : ℂ × ℂ | (1 : ℝ) - N < p.1.re} := by
  simp_rw [hurwitzLowerIntegral_def]
  have hopen : IsOpen {p : ℂ × ℂ | (1 : ℝ) - N < p.1.re} :=
    isOpen_lt continuous_const (continuous_re.comp continuous_fst)
  refine analyticOnNhd_integral_of_dominated hopen
    (fun p hp ↦ (integrableOn_hurwitzLowerIntegrand hp p.2).aestronglyMeasurable)
    (exists_local_domination_of_compact hopen measurableSet_Ioc
      (fun hK hKs ↦ exists_integrableOn_Ioc_norm_hurwitzLowerIntegrand_le N hK hKs)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht p _
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
  have hpow : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (t : ℂ) ^ (q.1 - 2)) p :=
    (differentiableAt_fst.sub_const 2).const_cpow (Or.inl ht0)
  have hrem : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ hurwitzKernelRemainder N q.2 t) p :=
    (differentiable_hurwitzKernelRemainder_left N t p.2).comp p differentiableAt_snd
  exact (hpow.mul hrem).differentiableWithinAt

/-! ### The upper tail integral -/

/-- The upper tail integral `∫₁^∞ t ^ (s - 1) e^{-ct} / (1 - e^{-t}) dt` of the Hurwitz
representation. It converges absolutely and is jointly analytic on `{p : ℂ × ℂ | 0 < p.2.re}`
for all complex `s` (`TauCeti.analyticOnNhd_hurwitzUpperIntegral`). -/
noncomputable def hurwitzUpperIntegral (s c : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t)))

/-- Unfolding formula for `TauCeti.hurwitzUpperIntegral`. -/
theorem hurwitzUpperIntegral_def (s c : ℂ) :
    hurwitzUpperIntegral s c =
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t))) :=
  (rfl)

/-- On any compact subset `K` of `{p : ℂ × ℂ | 0 < p.2.re}`, the integrand of
`TauCeti.hurwitzUpperIntegral` has a single integrable real majorant on `(1, ∞)`. -/
private theorem exists_integrableOn_Ioi_norm_hurwitzUpperIntegrand_le
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKc : K ⊆ {p : ℂ × ℂ | 0 < p.2.re}) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 1) ∧
      ∀ p ∈ K, ∀ t ∈ Ioi (1 : ℝ),
        ‖(t : ℂ) ^ (p.1 - 1) * (exp (-(p.2 * t)) / (1 - exp (-t)))‖ ≤ g t := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, integrableOn_zero, by simp⟩
  obtain ⟨p₁, _, hmax⟩ := hK.exists_isMaxOn hne (continuous_re.comp continuous_fst).continuousOn
  obtain ⟨p₂, hp₂, hmin⟩ := hK.exists_isMinOn hne (continuous_re.comp continuous_snd).continuousOn
  have hη : 0 < p₂.2.re := hKc hp₂
  have hδ : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hint : IntegrableOn
      (fun t : ℝ ↦ (1 - Real.exp (-1))⁻¹ * ‖(t : ℂ) ^ (p₁.1 - 1) * exp (-((p₂.2.re : ℂ) * t))‖)
      (Ioi 1) :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi_of_pos (p₁.1 - 1) (z := (p₂.2.re : ℂ))
      (by simpa using hη) one_pos).norm.const_mul _
  refine ⟨_, hint, fun p hp t (ht : 1 < t) ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hpmax : p.1.re ≤ p₁.1.re := hmax hp
  have hpmin : p₂.2.re ≤ p.2.re := hmin hp
  have hden : 1 - Real.exp (-1) ≤ ‖(1 : ℂ) - exp (-(t : ℂ))‖ := by
    have hpos : 0 ≤ 1 - Real.exp (-t) := by
      linarith [Real.exp_lt_one_iff.2 (by linarith : -t < 0)]
    have hcast : (1 : ℂ) - exp (-(t : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
      rw [ofReal_sub, ofReal_one, ofReal_exp, ofReal_neg]
    rw [hcast, norm_real, Real.norm_of_nonneg hpos]
    linarith [Real.exp_le_exp.2 (neg_le_neg ht.le)]
  have hpow : ‖(t : ℂ) ^ (p.1 - 1)‖ ≤ ‖(t : ℂ) ^ (p₁.1 - 1)‖ := by
    simp only [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
    exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
  have hexp : ‖exp (-(p.2 * t))‖ ≤ ‖exp (-((p₂.2.re : ℂ) * t))‖ := by
    simp only [norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc ‖(t : ℂ) ^ (p.1 - 1) * (exp (-(p.2 * t)) / (1 - exp (-(t : ℂ))))‖
      = ‖(1 : ℂ) - exp (-(t : ℂ))‖⁻¹ * (‖(t : ℂ) ^ (p.1 - 1)‖ * ‖exp (-(p.2 * t))‖) := by
        simp only [norm_mul, norm_div]
        ring
    _ ≤ (1 - Real.exp (-1))⁻¹ * (‖(t : ℂ) ^ (p₁.1 - 1)‖ * ‖exp (-((p₂.2.re : ℂ) * t))‖) := by
        gcongr
    _ = (1 - Real.exp (-1))⁻¹ * ‖(t : ℂ) ^ (p₁.1 - 1) * exp (-((p₂.2.re : ℂ) * t))‖ := by
        rw [norm_mul]

/-- For `0 < re c` and every `s : ℂ`, the integrand of `TauCeti.hurwitzUpperIntegral` is
integrable on `(1, ∞)`. -/
theorem integrableOn_hurwitzUpperIntegrand (s : ℂ) {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t)))) (Ioi 1) :=
  integrableOn_of_compact_majorant measurableSet_Ioi
    (fun hK hKc ↦ exists_integrableOn_Ioi_norm_hurwitzUpperIntegrand_le hK hKc)
    (p := (s, c)) hc (Measurable.aestronglyMeasurable (by fun_prop))

/-- Joint analyticity of the upper tail integral `TauCeti.hurwitzUpperIntegral` on
`{p : ℂ × ℂ | 0 < p.2.re}`. -/
theorem analyticOnNhd_hurwitzUpperIntegral :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ hurwitzUpperIntegral p.1 p.2)
      {p : ℂ × ℂ | 0 < p.2.re} := by
  simp_rw [hurwitzUpperIntegral_def]
  have hopen : IsOpen {p : ℂ × ℂ | 0 < p.2.re} :=
    isOpen_lt continuous_const (continuous_re.comp continuous_snd)
  refine analyticOnNhd_integral_of_dominated hopen
    (fun p hp ↦ (integrableOn_hurwitzUpperIntegrand p.1 hp).aestronglyMeasurable)
    (exists_local_domination_of_compact hopen measurableSet_Ioi
      (fun hK hKc ↦ exists_integrableOn_Ioi_norm_hurwitzUpperIntegrand_le hK hKc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) p _
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans ht).ne'
  have hpow : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ (t : ℂ) ^ (q.1 - 1)) p :=
    (differentiableAt_fst.sub_const 1).const_cpow (Or.inl ht0)
  have hexp : DifferentiableAt ℂ
      (fun q : ℂ × ℂ ↦ exp (-(q.2 * t)) / (1 - exp (-(t : ℂ)))) p := by
    fun_prop
  exact (hpow.mul hexp).differentiableWithinAt

/-! ### Finite-order subtracted continuations and gluing -/

/-- A natural number `M` with `-M < re s`. -/
private noncomputable def reSubIndex (s : ℂ) : ℕ := ⌊-s.re⌋₊ + 1

private theorem neg_reSubIndex_lt_re (s : ℂ) : -(reSubIndex s : ℝ) < s.re := by
  have h := Nat.lt_floor_add_one (-s.re)
  simp only [reSubIndex, Nat.cast_add, Nat.cast_one]
  linarith

/-- The pole-cleared `M`-step subtracted continuation on `-M < re s` and `0 < re c`:
`R_M(s, c) = Γ(s)⁻¹ + (s - 1) (Γ(s)⁻¹ (I_0(M + 1, s, c) + I_∞(s, c))`
`  + ∑_{m < M} b_{m + 1}(c) (s)_m Γ(s + m + 1)⁻¹)`.
Multiplying the `m`-th pole term `b_{m + 1}(c) / (s + m)` by `Γ(s)⁻¹ = (s)_m (s + m) Γ(s + m + 1)⁻¹`
removes the apparent pole at `s = -m`, while multiplying the `k = 0` term `1 / (s - 1)` by
`s - 1` fills the residue at `s = 1` with `1`. -/
private noncomputable def hurwitzClearedApprox (M : ℕ) (s c : ℂ) : ℂ :=
  (Gamma s)⁻¹ + (s - 1) * (
    (Gamma s)⁻¹ * (hurwitzLowerIntegral (M + 1) s c + hurwitzUpperIntegral s c) +
    ∑ m ∈ Finset.range M,
      hurwitzTaylorCoeff (m + 1) c *
        ((ascPochhammer ℂ m).eval s * (Gamma (s + (m + 1 : ℕ)))⁻¹))

private theorem hurwitzClearedApprox_one (M : ℕ) (c : ℂ) :
    hurwitzClearedApprox M 1 c = 1 := by
  simp [hurwitzClearedApprox, Gamma_one]

private theorem analyticOnNhd_hurwitzClearedApprox (M : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ hurwitzClearedApprox M p.1 p.2)
      {p : ℂ × ℂ | -(M : ℝ) < p.1.re ∧ 0 < p.2.re} := by
  simp_rw [hurwitzClearedApprox]
  intro p hp
  have hG : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (Gamma q.1)⁻¹) p :=
    (differentiable_one_div_Gamma.analyticAt p.1).comp analyticAt_fst
  have hlow : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ hurwitzLowerIntegral (M + 1) q.1 q.2) p :=
    analyticOnNhd_hurwitzLowerIntegral (M + 1) p (Set.mem_ofPred_eq.mpr (by
      push_cast
      linarith [hp.1]))
  have hup : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ hurwitzUpperIntegral q.1 q.2) p :=
    analyticOnNhd_hurwitzUpperIntegral p hp.2
  have hsum : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ ∑ m ∈ Finset.range M,
      hurwitzTaylorCoeff (m + 1) q.2 *
        ((ascPochhammer ℂ m).eval q.1 * (Gamma (q.1 + (m + 1 : ℕ)))⁻¹)) p := by
    refine Finset.analyticAt_fun_sum _ fun m _ ↦ AnalyticAt.mul ?_ (AnalyticAt.mul ?_ ?_)
    · exact ((differentiable_hurwitzTaylorCoeff (m + 1)).analyticAt p.2).comp analyticAt_snd
    · exact ((Polynomial.differentiable (ascPochhammer ℂ m)).analyticAt p.1).comp analyticAt_fst
    · exact (differentiable_one_div_Gamma.analyticAt _).comp (analyticAt_fst.add analyticAt_const)
  exact hG.add ((analyticAt_fst.sub analyticAt_const).mul ((hG.mul (hlow.add hup)).add hsum))

/-- Subtracting one more Taylor term from `TauCeti.hurwitzLowerIntegral` shifts it by
`-(-1) ^ N B_N(c) / (N! (s + N - 1))` whenever `1 - N < re s`. -/
theorem hurwitzLowerIntegral_succ (N : ℕ) {s : ℂ} (hs : (1 : ℝ) - N < s.re) (c : ℂ) :
    hurwitzLowerIntegral (N + 1) s c =
      hurwitzLowerIntegral N s c -
        ((-1) ^ N * aeval c (Polynomial.bernoulli N) / (N ! : ℂ)) / (s + N - 1) := by
  have hre : 0 < (s - 1 + N).re := by
    simp only [add_re, sub_re, one_re, natCast_re]; linarith
  have hexp : s - 1 - 1 = s - 2 := by ring
  have hlow : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder N c t) (Ioc 0 1) :=
    integrableOn_hurwitzLowerIntegrand hs c
  have hterm : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * ((t : ℂ) ^ N * hurwitzTaylorCoeff N c)) (Ioc 0 1) := by
    have h := integrableOn_Ioc_cpow_smul_cpow_smul (z := s - 1) (w := (N : ℂ)) hre
      (hurwitzTaylorCoeff N c)
    simp only [hexp, smul_eq_mul, cpow_natCast] at h
    exact h
  have hval : ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * ((t : ℂ) ^ N * hurwitzTaylorCoeff N c) =
      hurwitzTaylorCoeff N c / (s + N - 1) := by
    have h := integral_Ioc_cpow_smul_cpow_smul (z := s - 1) (w := (N : ℂ)) hre
      (hurwitzTaylorCoeff N c)
    simp only [hexp, smul_eq_mul, cpow_natCast] at h
    rw [h, inv_mul_eq_div]
    congr 1
    ring
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder (N + 1) c t)
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder N c t -
        (t : ℂ) ^ (s - 2) * ((t : ℂ) ^ N * hurwitzTaylorCoeff N c)) (Ioc 0 1) := fun t _ ↦ by
    dsimp only
    rw [hurwitzKernelRemainder_succ, mul_sub]
    simp only [hurwitzTaylorCoeff]
    ring
  rw [hurwitzLowerIntegral_def, setIntegral_congr_fun measurableSet_Ioc hcongr,
    integral_sub hlow hterm, hurwitzLowerIntegral_def, hval, hurwitzTaylorCoeff]

/-- Increasing the subtraction order by one leaves `hurwitzClearedApprox` unchanged on
`-M < re s`, for every complex parameter `c`. -/
private theorem hurwitzClearedApprox_succ {M : ℕ} {s : ℂ} (hM : -(M : ℝ) < s.re) (c : ℂ) :
    hurwitzClearedApprox (M + 1) s c = hurwitzClearedApprox M s c := by
  have hs : (1 : ℝ) - (M + 1 : ℕ) < s.re := by push_cast; linarith
  have hsm : s + M ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, natCast_re, zero_re] at this; linarith
  have hΓ := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add s (M + 1)
  rw [ascPochhammer_succ_eval] at hΓ
  have hcancel : (Gamma s)⁻¹ * (hurwitzTaylorCoeff (M + 1) c / (s + (M + 1 : ℕ) - 1)) =
      hurwitzTaylorCoeff (M + 1) c *
        ((ascPochhammer ℂ M).eval s * (Gamma (s + (M + 1 : ℕ)))⁻¹) := by
    have hden : s + (M + 1 : ℕ) - 1 = s + M := by push_cast; ring
    rw [hden, hΓ]
    field_simp [hsm]
  rw [hurwitzClearedApprox, hurwitzClearedApprox, hurwitzLowerIntegral_succ (M + 1) hs c,
    Finset.sum_range_succ]
  simp only [hurwitzTaylorCoeff] at hcancel ⊢
  linear_combination -(s - 1) * hcancel

/-- Any two subtraction orders agree on their common half-plane `max (-M) (-N) < re s`, for every
complex parameter `c`. -/
private theorem hurwitzClearedApprox_eq_of_lt {M N : ℕ} {s : ℂ}
    (hM : -(M : ℝ) < s.re) (hN : -(N : ℝ) < s.re) (c : ℂ) :
    hurwitzClearedApprox M s c = hurwitzClearedApprox N s c := by
  have hle : ∀ {A B : ℕ}, A ≤ B → -(A : ℝ) < s.re →
      hurwitzClearedApprox B s c = hurwitzClearedApprox A s c := by
    intro A B hAB hA
    induction B, hAB using Nat.le_induction with
    | base => rfl
    | succ k hAk ih =>
      have hk : -(k : ℝ) < s.re :=
        lt_of_le_of_lt (neg_le_neg (Nat.cast_le.2 hAk)) hA
      rw [hurwitzClearedApprox_succ hk c, ih]
  rcases le_total M N with h | h
  · exact (hle h hM).symm
  · exact hle h hN

/-- On `1 < re s` and `0 < re c`, the `0`-step pole-cleared approximation equals
`(s - 1) * complexHurwitzSeries s c`. -/
private theorem hurwitzClearedApprox_zero_eq_mul_series {s c : ℂ} (hs : 1 < s.re)
    (hc : 0 < c.re) :
    hurwitzClearedApprox 0 s c = (s - 1) * complexHurwitzSeries s c := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have hlow0_eq : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * hurwitzKernelRemainder 0 c t)
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t)))) (Ioc 0 1) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have hpow : (t : ℂ) ^ (s - 2) * (t : ℂ) = (t : ℂ) ^ (s - 1) := by
      calc (t : ℂ) ^ (s - 2) * (t : ℂ) = (t : ℂ) ^ (s - 2) * (t : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
        _ = (t : ℂ) ^ (s - 1) := by rw [← cpow_add _ _ ht0]; congr 1; ring
    dsimp only
    rw [hurwitzKernelRemainder_zero, hurwitzKernel_of_ne_zero c ht0, ← mul_assoc, hpow]
  have hker_int : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t)))) (Ioc 0 1) :=
    (integrableOn_hurwitzLowerIntegrand (N := 0) (by simpa using hs) c).congr_fun hlow0_eq
      measurableSet_Ioc
  have hsplit : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (exp (-(c * t)) / (1 - exp (-t))) =
      hurwitzLowerIntegral 0 s c + hurwitzUpperIntegral s c := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hker_int
        (integrableOn_hurwitzUpperIntegrand s hc),
      ← setIntegral_congr_fun measurableSet_Ioc hlow0_eq,
      hurwitzLowerIntegral_def, hurwitzUpperIntegral_def]
  rw [hurwitzClearedApprox, hurwitzLowerIntegral_succ 0 (by simpa using hs) c,
    complexHurwitzSeries_eq_integral hs hc, hsplit]
  simp only [pow_zero, Polynomial.bernoulli_zero, map_one, one_mul, Nat.factorial_zero,
    Nat.cast_one, div_one, Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty]
  field_simp [hs1]
  ring

/-! ### The canonical continuations `complexHurwitzZetaCleared` and `complexHurwitzZeta` -/

/-- The pole-cleared analytic continuation of `(s - 1) ζ_H(s, c)` to `ℂ × {0 < re c}`, taking the
removable value `1` at `s = 1` (`TauCeti.complexHurwitzZetaCleared_one_left`). -/
noncomputable def complexHurwitzZetaCleared (s c : ℂ) : ℂ :=
  hurwitzClearedApprox (reSubIndex s) s c

/-- The analytic continuation of the complex-parameter Hurwitz zeta function `ζ_H(s, c)` to
`{s ≠ 1} × {0 < re c}`, defined from its pole-cleared continuation as
`complexHurwitzZetaCleared s c / (s - 1)`. -/
noncomputable def complexHurwitzZeta (s c : ℂ) : ℂ :=
  complexHurwitzZetaCleared s c / (s - 1)

/-- Unfolding formula for `TauCeti.complexHurwitzZeta`. -/
theorem complexHurwitzZeta_def (s c : ℂ) :
    complexHurwitzZeta s c = complexHurwitzZetaCleared s c / (s - 1) :=
  (rfl)

/-- At `s = 1` the pole-cleared Hurwitz zeta function takes the value `1`, reflecting the simple
pole of residue `1`. -/
@[simp]
theorem complexHurwitzZetaCleared_one_left (c : ℂ) : complexHurwitzZetaCleared 1 c = 1 := by
  rw [complexHurwitzZetaCleared, hurwitzClearedApprox_one]

/-- Away from `s = 1`, `(s - 1) ζ_H(s, c)` equals the pole-cleared continuation. -/
theorem sub_one_mul_complexHurwitzZeta {s : ℂ} (hs : s ≠ 1) (c : ℂ) :
    (s - 1) * complexHurwitzZeta s c = complexHurwitzZetaCleared s c := by
  rw [complexHurwitzZeta_def, mul_div_cancel₀ _ (sub_ne_zero.2 hs)]

/-- For every `M` with `-M < re s`, the pole-cleared continuation is given by the `M`-step
subtracted integral representation. -/
theorem complexHurwitzZetaCleared_eq {M : ℕ} {s : ℂ} (hM : -(M : ℝ) < s.re) (c : ℂ) :
    complexHurwitzZetaCleared s c =
      (Gamma s)⁻¹ + (s - 1) * (
        (Gamma s)⁻¹ * (hurwitzLowerIntegral (M + 1) s c + hurwitzUpperIntegral s c) +
        ∑ m ∈ Finset.range M,
          (-1) ^ (m + 1) * aeval c (Polynomial.bernoulli (m + 1)) / ((m + 1)! : ℂ) *
            ((ascPochhammer ℂ m).eval s * (Gamma (s + (m + 1 : ℕ)))⁻¹)) := by
  rw [complexHurwitzZetaCleared, hurwitzClearedApprox_eq_of_lt (neg_reSubIndex_lt_re s) hM c,
    hurwitzClearedApprox]
  simp only [hurwitzTaylorCoeff]

/-- Joint analyticity of `TauCeti.complexHurwitzZetaCleared` on `ℂ × {0 < re c}`. -/
theorem analyticOnNhd_complexHurwitzZetaCleared :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZetaCleared p.1 p.2)
      {p : ℂ × ℂ | 0 < p.2.re} := by
  intro p₀ hp₀
  set M := reSubIndex p₀.1
  have hopen : IsOpen {p : ℂ × ℂ | -(M : ℝ) < p.1.re ∧ 0 < p.2.re} :=
    (isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
  have hp₀M : p₀ ∈ {p : ℂ × ℂ | -(M : ℝ) < p.1.re ∧ 0 < p.2.re} :=
    ⟨neg_reSubIndex_lt_re p₀.1, hp₀⟩
  refine (analyticOnNhd_hurwitzClearedApprox M p₀ hp₀M).congr ?_
  filter_upwards [hopen.mem_nhds hp₀M] with p hp
  rw [complexHurwitzZetaCleared]
  exact (hurwitzClearedApprox_eq_of_lt (neg_reSubIndex_lt_re p.1) hp.1 p.2).symm

/-- Joint differentiability of `TauCeti.complexHurwitzZetaCleared` on `ℂ × {0 < re c}`. -/
theorem differentiableOn_complexHurwitzZetaCleared :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZetaCleared p.1 p.2)
      {p : ℂ × ℂ | 0 < p.2.re} :=
  analyticOnNhd_complexHurwitzZetaCleared.differentiableOn

/-- For fixed `c` with `0 < re c`, `s ↦ complexHurwitzZetaCleared s c` is entire. -/
theorem differentiable_complexHurwitzZetaCleared_left {c : ℂ} (hc : 0 < c.re) :
    Differentiable ℂ (fun s ↦ complexHurwitzZetaCleared s c) := fun s ↦
  ((analyticOnNhd_complexHurwitzZetaCleared (s, c) hc).comp₂
    analyticAt_id analyticAt_const).differentiableAt

/-- Joint analyticity of `TauCeti.complexHurwitzZeta` on `{s ≠ 1} × {0 < re c}`. -/
theorem analyticOnNhd_complexHurwitzZeta :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZeta p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 1 ∧ 0 < p.2.re} := by
  simp_rw [complexHurwitzZeta_def]
  exact fun p hp ↦
    (analyticOnNhd_complexHurwitzZetaCleared p hp.2).div (analyticAt_fst.sub analyticAt_const)
      (sub_ne_zero.2 hp.1)

/-- Joint differentiability of `TauCeti.complexHurwitzZeta` on `{s ≠ 1} × {0 < re c}`. -/
theorem differentiableOn_complexHurwitzZeta :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ complexHurwitzZeta p.1 p.2)
      {p : ℂ × ℂ | p.1 ≠ 1 ∧ 0 < p.2.re} :=
  analyticOnNhd_complexHurwitzZeta.differentiableOn

/-- For fixed `c` with `0 < re c`, `s ↦ complexHurwitzZeta s c` is differentiable away from
`s = 1`. -/
theorem differentiableAt_complexHurwitzZeta_left {s c : ℂ} (hs : s ≠ 1) (hc : 0 < c.re) :
    DifferentiableAt ℂ (fun z ↦ complexHurwitzZeta z c) s :=
  ((analyticOnNhd_complexHurwitzZeta (s, c) ⟨hs, hc⟩).comp₂
    analyticAt_id analyticAt_const).differentiableAt

/-- On the convergence half-plane `1 < re s` and `0 < re c`, the continuation agrees with
`TauCeti.complexHurwitzSeries`. -/
theorem complexHurwitzZeta_eq_series {s c : ℂ} (hs : 1 < s.re) (hc : 0 < c.re) :
    complexHurwitzZeta s c = complexHurwitzSeries s c := by
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [sub_re, one_re, zero_re] at this; linarith
  have h0 : -(0 : ℕ) < s.re := by simp; linarith
  rw [complexHurwitzZeta_def, complexHurwitzZetaCleared,
    hurwitzClearedApprox_eq_of_lt (neg_reSubIndex_lt_re s) h0 c,
    hurwitzClearedApprox_zero_eq_mul_series hs hc, mul_div_cancel_left₀ _ hs1]

/-- For every `c` with `0 < re c`, `ζ_H(s, c)` has a simple pole of residue `1` at `s = 1`. -/
theorem tendsto_sub_one_mul_complexHurwitzZeta {c : ℂ} (hc : 0 < c.re) :
    Tendsto (fun s ↦ (s - 1) * complexHurwitzZeta s c) (𝓝[≠] 1) (𝓝 1) := by
  have hlim : Tendsto (fun s ↦ complexHurwitzZetaCleared s c) (𝓝[≠] 1) (𝓝 1) := by
    have h := (differentiable_complexHurwitzZetaCleared_left hc 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    rwa [complexHurwitzZetaCleared_one_left] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (sub_one_mul_complexHurwitzZeta hs c).symm

/-! ### Uniqueness, shift relations and comparisons -/

/-- Uniqueness in `s`: for fixed `c` with `0 < re c`, any function holomorphic on `{1}ᶜ` that
agrees with `complexHurwitzSeries · c` on `1 < re s` equals `complexHurwitzZeta · c` on `{1}ᶜ`. -/
theorem eq_complexHurwitzZeta_of_differentiableOn {f : ℂ → ℂ} {c : ℂ} (hc : 0 < c.re)
    (hf : DifferentiableOn ℂ f {1}ᶜ)
    (hagree : ∀ s : ℂ, 1 < s.re → f s = complexHurwitzSeries s c) {s : ℂ} (hs : s ≠ 1) :
    f s = complexHurwitzZeta s c := by
  refine (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_complexHurwitzZeta_left hz hc).differentiableWithinAt)
      isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := 2) (by norm_num) ?_ hs
  have h2re : (1 : ℝ) < (2 : ℂ).re := by norm_num
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2re] with z hz
  rw [hagree z hz, complexHurwitzZeta_eq_series hz hc]

/-- Uniqueness of the pole-cleared continuation: for fixed `c` with `0 < re c`, any entire
function agreeing with `(s - 1) * complexHurwitzSeries s c` on `1 < re s` equals
`complexHurwitzZetaCleared · c`. -/
theorem eq_complexHurwitzZetaCleared_of_differentiable {f : ℂ → ℂ} {c : ℂ} (hc : 0 < c.re)
    (hf : Differentiable ℂ f)
    (hagree : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * complexHurwitzSeries s c) (s : ℂ) :
    f s = complexHurwitzZetaCleared s c := by
  refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_complexHurwitzZetaCleared_left hc).differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (z₀ := 2) trivial ?_ trivial
  have h2re : (1 : ℝ) < (2 : ℂ).re := by norm_num
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h2re] with z hz
  have hz1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz
  rw [hagree z hz, ← complexHurwitzZeta_eq_series hz hc, sub_one_mul_complexHurwitzZeta hz1 c]

/-- Shifting the parameter by `k : ℕ` off `s = 1`:
`ζ_H(s, c + k) = ζ_H(s, c) - ∑_{j < k} exp (-s log (j + c))`. -/
theorem complexHurwitzZeta_add_natCast {s c : ℂ} (hs : s ≠ 1) (hc : 0 < c.re) (k : ℕ) :
    complexHurwitzZeta s (c + k) =
      complexHurwitzZeta s c - ∑ j ∈ Finset.range k, exp (-s * log (j + c)) := by
  have hck : 0 < (c + k).re := by
    simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ complexHurwitzZeta z (c + k) + ∑ j ∈ Finset.range k, exp (-z * log (j + c)))
      {1}ᶜ := fun z hz ↦
    ((differentiableAt_complexHurwitzZeta_left hz hck).add
      (DifferentiableAt.fun_sum fun j _ ↦ by fun_prop)).differentiableWithinAt
  have heq := eq_complexHurwitzZeta_of_differentiableOn hc hdiff (fun z hz ↦ by
    rw [complexHurwitzZeta_eq_series hz hck, complexHurwitzSeries_add_natCast c hz k,
      sub_add_cancel]) hs
  exact eq_sub_of_add_eq heq

/-- The shift relation `ζ_H(s, c + 1) = ζ_H(s, c) - c ^ (-s)` off `s = 1` for `0 < re c`. -/
theorem complexHurwitzZeta_add_one {s c : ℂ} (hs : s ≠ 1) (hc : 0 < c.re) :
    complexHurwitzZeta s (c + 1) = complexHurwitzZeta s c - c ^ (-s) := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have h := complexHurwitzZeta_add_natCast hs hc 1
  simp only [Nat.cast_one, Finset.sum_range_one, Nat.cast_zero, zero_add] at h
  rw [h, cpow_def_of_ne_zero hc0, mul_comm (log c) (-s)]

/-- For real `0 < a ≤ 1` and `s ≠ 1`, the complex Hurwitz continuation agrees with Mathlib's
circle-valued `HurwitzZeta.hurwitzZeta a s`. -/
theorem complexHurwitzZeta_ofReal {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {s : ℂ} (hs : s ≠ 1) :
    complexHurwitzZeta s a = HurwitzZeta.hurwitzZeta a s := by
  symm
  refine eq_complexHurwitzZeta_of_differentiableOn (by simpa using ha)
    (fun z hz ↦ (HurwitzZeta.differentiableAt_hurwitzZeta _ hz).differentiableWithinAt)
    (fun z hz ↦ (complexHurwitzSeries_ofReal ha ha' hz).symm) hs

/-- At `c = 1` the complex Hurwitz continuation agrees with `riemannZeta` away from `s = 1`. -/
theorem complexHurwitzZeta_one {s : ℂ} (hs : s ≠ 1) :
    complexHurwitzZeta s 1 = riemannZeta s := by
  symm
  refine eq_complexHurwitzZeta_of_differentiableOn (c := 1) (by norm_num)
    (fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt)
    (fun z hz ↦ (complexHurwitzSeries_one hz).symm) hs

/-- At `c = 1 / 2` the complex Hurwitz continuation is `(2 ^ s - 1) ζ(s)` away from `s = 1`. -/
theorem complexHurwitzZeta_one_half {s : ℂ} (hs : s ≠ 1) :
    complexHurwitzZeta s (1 / 2) = (2 ^ s - 1) * riemannZeta s := by
  symm
  refine eq_complexHurwitzZeta_of_differentiableOn (c := 1 / 2) (by norm_num)
    (fun z hz ↦ (((differentiableAt_id.const_cpow (Or.inl two_ne_zero)).sub_const 1).mul
      (differentiableAt_riemannZeta hz)).differentiableWithinAt)
    (fun z hz ↦ (complexHurwitzSeries_one_half hz).symm) hs

/-! ### Bernoulli values at nonpositive integers -/

/-- At every nonpositive integer `-m`, the complex Hurwitz zeta function evaluates to the
Bernoulli polynomial value `ζ_H(-m, c) = -B_{m + 1}(c) / (m + 1)`. -/
theorem complexHurwitzZeta_neg_natCast (m : ℕ) (c : ℂ) :
    complexHurwitzZeta (-(m : ℂ)) c = -aeval c (Polynomial.bernoulli (m + 1)) / (m + 1) := by
  have hne : -(m : ℂ) - 1 ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp only [sub_re, neg_re, natCast_re, one_re, zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hidx : reSubIndex (-(m : ℂ)) = m + 1 := by simp [reSubIndex]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) (hkm : k ≠ m) :
      hurwitzTaylorCoeff (k + 1) c *
        ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (Gamma (-(m : ℂ) + (k + 1 : ℕ)))⁻¹) = 0 := by
    have hklt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkm
    have harg : -(m : ℂ) + (k + 1 : ℕ) = -((m - (k + 1) : ℕ) : ℂ) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hklt)]
      push_cast
      ring
    rw [harg, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, mul_zero]
  have hzeta : complexHurwitzZeta (-(m : ℂ)) c =
      hurwitzTaylorCoeff (m + 1) c *
        ((ascPochhammer ℂ m).eval (-(m : ℂ)) * (Gamma (-(m : ℂ) + (m + 1 : ℕ)))⁻¹) := by
    rw [complexHurwitzZeta_def, complexHurwitzZetaCleared, hidx, hurwitzClearedApprox,
      Gamma_neg_nat_eq_zero]
    simp only [inv_zero, zero_mul, zero_add, mul_div_cancel_left₀ _ hne]
    exact Finset.sum_eq_single m hterm (by simp)
  have hpoch : (ascPochhammer ℂ m).eval (-(m : ℂ)) = (-1) ^ m * (m ! : ℂ) := by
    rw [ascPochhammer_eval_neg_natCast, Nat.choose_self]
    simp
  have hgam : Gamma (-(m : ℂ) + (m + 1 : ℕ)) = 1 := by
    rw [show -(m : ℂ) + (m + 1 : ℕ) = 1 by push_cast; ring, Gamma_one]
  have hcoeff : (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ m * (m ! : ℂ)) / ((m + 1)! : ℂ) =
      -1 / (m + 1) := by
    have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m = -1 := by
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hm_fac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ m * (m ! : ℂ)) / (((m : ℂ) + 1) * (m ! : ℂ))
        = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m) * (m ! : ℂ) / (((m : ℂ) + 1) * (m ! : ℂ)) := by ring
      _ = -1 * (m ! : ℂ) / (((m : ℂ) + 1) * (m ! : ℂ)) := by rw [hsign]
      _ = -1 / (m + 1) := by field_simp [hm_fac]
  rw [hzeta, hpoch, hgam, inv_one, mul_one, hurwitzTaylorCoeff]
  calc (-1 : ℂ) ^ (m + 1) * aeval c (Polynomial.bernoulli (m + 1)) / ((m + 1)! : ℂ) *
          ((-1 : ℂ) ^ m * (m ! : ℂ))
      = ((-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ m * (m ! : ℂ)) / ((m + 1)! : ℂ)) *
          aeval c (Polynomial.bernoulli (m + 1)) := by ring
    _ = -1 / (m + 1) * aeval c (Polynomial.bernoulli (m + 1)) := by rw [hcoeff]
    _ = -aeval c (Polynomial.bernoulli (m + 1)) / (m + 1) := by ring

/-- At `s = 0`, `ζ_H(0, c) = 1 / 2 - c`. -/
@[simp]
theorem complexHurwitzZeta_zero_left (c : ℂ) : complexHurwitzZeta 0 c = 1 / 2 - c := by
  have h := complexHurwitzZeta_neg_natCast 0 c
  simp only [Nat.cast_zero, neg_zero, zero_add, Polynomial.bernoulli_one, div_one, map_sub,
    aeval_X, aeval_C, map_inv₀, map_ofNat] at h
  rw [h]
  ring

end TauCeti
