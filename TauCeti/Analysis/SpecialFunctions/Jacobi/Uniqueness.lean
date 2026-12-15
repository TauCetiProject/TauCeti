/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall.Uniqueness

/-!
# Uniqueness of the Jacobi function

The Jacobi equation `L u = -(λ² + ρ²) u` on `t > 0`, with
`L u = u'' + ((2α + 1) coth t + (2β + 1) tanh t) u'` and `ρ = α + β + 1`, has a regular singular
point at `t = 0` with indicial exponents `0` and `-2α`. The Jacobi function `φ_λ^{(α,β)}` is the
solution of exponent `0`, with `φ_λ(0) = 1`; a second solution behaves like `t^{-2α}`, or like
`log t` when `α = 0`. For `Re α ≥ 0` that second solution has no limit at `0`, so a solution that
is continuous at `0` is a multiple of `φ_λ` (`Complex.eq_mul_jacobiFunction_of_jacobiOperator`),
and it is `φ_λ` itself when its value at `0` is `1` (`Complex.eq_jacobiFunction_of_jacobiOperator`).
This is how the radial eigenfunctions of the Laplace–Beltrami operator of a rank-one symmetric space
that are regular at the origin are identified with Jacobi functions.

## Main results

* `Complex.eq_mul_jacobiFunction_of_jacobiOperator`: for `Re α ≥ 0`, a solution of the Jacobi
  equation on `(0, ∞)` that is continuous at `0` within `[0, ∞)` is `u(0) φ_λ` on `[0, ∞)`.
* `Complex.eq_jacobiFunction_of_jacobiOperator`: such a solution with `u(0) = 1` is `φ_λ`.

## Implementation notes

The proof uses no local series solutions at `0`. With the weight
`D(t) = sinh^{2α+1} t cosh^{2β+1} t`, Abel's identity makes the Wronskian `D (w φ' - w' φ)` of
two solutions a constant `C`. If `w` tends to `0` at `0`, then near `0`, where `φ ≠ 0`, the
quotient `w/φ` tends to `0` and has derivative `-C/(D φ²) = -C t^{-2α-1}(1 + o(1))`. For a fixed
`q ∈ (0, 1)`, an antiderivative of `t^{-2α-1}` increases by `κ t^{-2α}` over `[q t, t]`, with
`κ ≠ 0`, so the increment of `w/φ` over `[q t, t]` has norm at least about `|C| |κ| t^{-2 Re α}`,
which is at least about `|C| |κ|` when `Re α ≥ 0`. Since the increment tends to `0`, `C = 0`.
Then `w/φ` is constant near `0`, hence `0`, and `w` vanishes together with its derivative at a
point of `(0, ∞)`, so `w ≡ 0` by uniqueness for linear differential systems
(`IsOpen.eqOn_of_hasDerivAt_clm_apply`).

## References

* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*, in
  *Special Functions: Group Theoretical Aspects and Applications*, Reidel, 1984, §2.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §11.4.1.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1.
-/

public section

open Filter Set Topology

namespace Complex

/-- The first-order coefficient `(2α + 1) coth s + (2β + 1) tanh s` of the Jacobi operator. -/
private noncomputable def jacobiCoeff (α β : ℂ) (s : ℝ) : ℂ :=
  (2 * α + 1) * Real.coth s + (2 * β + 1) * Real.tanh s

/-- The weight `sinh^{2α+1} s cosh^{2β+1} s` of Abel's identity for the Jacobi equation, written
as an exponential so that it has no zeros. -/
private noncomputable def jacobiWronskianWeight (α β : ℂ) (s : ℝ) : ℂ :=
  exp ((2 * α + 1) * Real.log (Real.sinh s) + (2 * β + 1) * Real.log (Real.cosh s))

private theorem continuousOn_jacobiCoeff (α β : ℂ) : ContinuousOn (jacobiCoeff α β) (Ioi 0) := by
  have hcoth : ContinuousOn Real.coth (Ioi 0) :=
    (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn fun s hs =>
      (Real.sinh_pos_iff.mpr hs).ne').congr fun s _ => Real.coth_eq_cosh_div_sinh s
  have htanh : Continuous Real.tanh := by
    simp only [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun s => (Real.cosh_pos s).ne'
  unfold jacobiCoeff
  fun_prop (disch := assumption)

/-- The weight `D` satisfies `D' = D · ((2α + 1) coth s + (2β + 1) tanh s)` on `s > 0`. -/
private theorem hasDerivAt_jacobiWronskianWeight (α β : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (jacobiWronskianWeight α β)
      (jacobiWronskianWeight α β s * jacobiCoeff α β s) s := by
  have h1 := ((Real.hasDerivAt_sinh s).log (Real.sinh_pos_iff.mpr hs).ne').ofReal_comp
  have h2 := ((Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne').ofReal_comp
  unfold jacobiWronskianWeight jacobiCoeff
  convert ((h1.const_mul (2 * α + 1)).add (h2.const_mul (2 * β + 1))).cexp using 1
  rw [Real.coth_eq_cosh_div_sinh, Real.tanh_eq_sinh_div_cosh]
  push_cast [Pi.add_apply]
  ring

/-- **Abel's identity** for the Jacobi equation: the Wronskian `D (w v' - w' v)` of two solutions
`w`, `v` of `f'' = μ f - ((2α + 1) coth s + (2β + 1) tanh s) f'` has derivative `0` at `s > 0`. -/
private theorem hasDerivAt_jacobiWronskian {α β μ : ℂ} {w w' v v' : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hw : HasDerivAt w (w' s) s) (hw' : HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    (hv : HasDerivAt v (v' s) s) (hv' : HasDerivAt v' (μ * v s - jacobiCoeff α β s * v' s) s) :
    HasDerivAt (fun s => jacobiWronskianWeight α β s * (w s * v' s - w' s * v s)) 0 s := by
  convert (hasDerivAt_jacobiWronskianWeight α β hs).mul ((hw.mul hv').sub (hw'.mul hv)) using 1
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- Near `0`, `D(s) s^{-(2α+1)} → 1`, since `sinh s / s → 1` and `cosh s → 1`. -/
private theorem tendsto_jacobiWronskianWeight_mul_cpow (α β : ℂ) :
    Tendsto (fun s : ℝ => jacobiWronskianWeight α β s * (s : ℂ) ^ (-(2 * α + 1))) (𝓝[>] 0)
      (𝓝 1) := by
  -- `sinh s / s → 1`, the slope of `sinh` at `0`.
  have hsinh : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)).mono_left
      (nhdsWithin_mono _ fun s (hs : s ∈ Ioi (0 : ℝ)) => (ne_of_gt hs : s ≠ 0))
    rw [Real.cosh_zero] at h
    refine h.congr fun s => ?_
    rw [slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
  have hlog : Tendsto (fun s : ℝ => (2 * α + 1) * (Real.log (Real.sinh s / s) : ℂ) +
      (2 * β + 1) * (Real.log (Real.cosh s) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hsinh).ofReal
    have hcosh : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) :=
      (Real.continuous_cosh.tendsto' 0 1 Real.cosh_zero).mono_left nhdsWithin_le_nhds
    have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp hcosh).ofReal
    simpa using (h1.const_mul (2 * α + 1)).add (h2.const_mul (2 * β + 1))
  have h := (continuous_exp.tendsto 0).comp hlog
  rw [exp_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
  have hsinh0 := Real.sinh_pos_iff.mpr hs
  simp only [Function.comp_apply, jacobiWronskianWeight]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hs.ne'),
    ← ofReal_log hs.le, ← exp_add, Real.log_div hsinh0.ne' hs.ne']
  congr 1
  push_cast
  ring

/-- An antiderivative `P` of `s^{-(a+1)}` on `s > 0` whose increment over `[q t, t]` has norm
`k t^{-Re a}`, for some `q ∈ (0, 1)` and `k > 0`. -/
private theorem exists_hasDerivAt_cpow_norm_sub (a : ℂ) :
    ∃ P : ℝ → ℂ, ∃ q k : ℝ, 0 < q ∧ q < 1 ∧ 0 < k ∧
      (∀ s : ℝ, 0 < s → HasDerivAt P ((s : ℂ) ^ (-(a + 1))) s) ∧
      ∀ t : ℝ, 0 < t → ‖P t - P (q * t)‖ = k * t ^ (-a.re) := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- For `a = 0` the antiderivative is `log s`, with increment `-log q`.
    refine ⟨fun s => (Real.log s : ℂ), Real.exp (-1), 1, Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (by norm_num), one_pos, fun s hs => ?_, fun t ht => ?_⟩
    · simpa [cpow_neg_one] using (Real.hasDerivAt_log hs.ne').ofReal_comp
    · dsimp only
      rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp]
      simp
  · -- Otherwise it is `s^{-a}/(-a)`, and `q = e^{-θ}` with `θ ‖a‖ < 1` gives `q^{-a} ≠ 1`.
    set θ : ℝ := (‖a‖ + 1)⁻¹
    have hθ : 0 < θ := by positivity
    have hq : ((Real.exp (-θ) : ℝ) : ℂ) ^ (-a) = exp (θ * a) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← ofReal_log
        (Real.exp_pos _).le, Real.log_exp]
      push_cast
      ring_nf
    have hne : 1 - exp (θ * a) ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, Complex.exp_eq_one_iff]
      rintro ⟨n, hn⟩
      have hnorm : θ * ‖a‖ = |(n : ℝ)| * (2 * Real.pi) := by
        simpa [norm_mul, abs_of_pos hθ, abs_of_pos Real.pi_pos] using congrArg norm hn
      have hlt : θ * ‖a‖ < 1 := by
        rw [← div_eq_inv_mul, div_lt_one (by positivity)]
        linarith
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Int.cast_zero, zero_mul, mul_eq_zero, ofReal_eq_zero] at hn
        exact hn.elim hθ.ne' ha
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.two_le_pi]
    refine ⟨fun s => (s : ℂ) ^ (-a) / (-a), Real.exp (-θ), ‖1 - exp (θ * a)‖ / ‖a‖,
      Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ), by positivity,
      fun s hs => ?_, fun t ht => ?_⟩
    · have h := hasDerivAt_ofReal_cpow_const' hs.ne' (r := -(a + 1))
        (by rwa [Ne, neg_inj, add_eq_right])
      rwa [show -(a + 1) + 1 = -a by ring] at h
    · dsimp only
      rw [ofReal_mul, ofReal_mul_cpow (Real.exp_pos _).le, hq, ← sub_div,
        ← one_sub_mul, ← mul_comm, norm_div, norm_mul, norm_neg,
        norm_cpow_eq_rpow_re_of_pos ht, neg_re]
      ring

/-- The increment estimate behind `eq_zero_of_hasDerivAt_cpow_mul`: if on `[q t, t] ⊆ (0, 1]` the
derivative of `H` is `C s^{-(a+1)} g(s)` with `‖g(s) - 1‖ ≤ (k/2) q^{Re a + 1}`, and `P` is an
antiderivative of `s^{-(a+1)}` with increment of norm `k t^{-Re a}` over `[q t, t]`, then
`‖C‖ k / 2 ≤ ‖H t - H (q t)‖` when `Re a ≥ 0`. -/
private theorem norm_mul_le_norm_sub_of_hasDerivAt {a C : ℂ} (ha : 0 ≤ a.re) {H g P : ℝ → ℂ}
    {q k t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk : 0 < k) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hP : ∀ s ∈ Icc (q * t) t, HasDerivAt P ((s : ℂ) ^ (-(a + 1))) s)
    (hPk : ‖P t - P (q * t)‖ = k * t ^ (-a.re))
    (hH : ∀ s ∈ Icc (q * t) t, HasDerivAt H (C * (s : ℂ) ^ (-(a + 1)) * g s) s)
    (hg : ∀ s ∈ Icc (q * t) t, ‖g s - 1‖ ≤ k / 2 * q ^ (a.re + 1)) :
    ‖C‖ * (k / 2) ≤ ‖H t - H (q * t)‖ := by
  have hqt : 0 < q * t := mul_pos hq0 ht0
  have hqtt : q * t ≤ t := by nlinarith
  -- `E = H - C P` has derivative `C s^{-(a+1)} (g s - 1)`, small against `s^{-(a+1)}`.
  have hE : ∀ s ∈ Icc (q * t) t, HasDerivWithinAt (fun s => H s - C * P s)
      (C * (s : ℂ) ^ (-(a + 1)) * (g s - 1)) (Icc (q * t) t) s := fun s hs => by
    convert ((hH s hs).sub ((hP s hs).const_mul C)).hasDerivWithinAt using 1
    ring
  have hE' : ∀ s ∈ Ico (q * t) t, ‖C * (s : ℂ) ^ (-(a + 1)) * (g s - 1)‖ ≤
      ‖C‖ * (q * t) ^ (-a.re - 1) * (k / 2 * q ^ (a.re + 1)) := by
    intro s hs
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (hqt.trans_le hs.1),
      show (-(a + 1)).re = -a.re - 1 by simp; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hqt hs.1 (by linarith)) (norm_nonneg _))
      (hg s (Ico_subset_Icc_self hs)) (norm_nonneg _) (by positivity)
  have hinc := norm_image_sub_le_of_norm_deriv_le_segment' hE hE' t ⟨hqtt, le_rfl⟩
  have hpow : (q * t) ^ (-a.re - 1) * (k / 2 * q ^ (a.re + 1)) * (t - q * t) =
      k / 2 * (1 - q) * t ^ (-a.re) := by
    rw [Real.mul_rpow hq0.le ht0.le, Real.rpow_sub_one ht0.ne', Real.rpow_sub_one hq0.ne',
      Real.rpow_add_one hq0.ne', Real.rpow_neg hq0.le]
    have : q ^ a.re ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    field_simp
  have hone : 1 ≤ t ^ (-a.re) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  -- `C (P t - P (q t))` is the difference of the increments of `H` and of `E`.
  have key : ‖C‖ * k * t ^ (-a.re) ≤
      ‖H t - H (q * t)‖ + ‖C‖ * (k / 2 * (1 - q) * t ^ (-a.re)) := by
    calc ‖C‖ * k * t ^ (-a.re) = ‖C * (P t - P (q * t))‖ := by rw [norm_mul, hPk]; ring
      _ = ‖(H t - H (q * t)) - ((H t - C * P t) - (H (q * t) - C * P (q * t)))‖ := by
        congr 1; ring
      _ ≤ ‖H t - H (q * t)‖ + ‖(H t - C * P t) - (H (q * t) - C * P (q * t))‖ :=
        norm_sub_le _ _
      _ ≤ ‖H t - H (q * t)‖ + ‖C‖ * (k / 2 * (1 - q) * t ^ (-a.re)) := by
        rw [← hpow, ← mul_assoc, ← mul_assoc]
        gcongr
  nlinarith [mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ ‖C‖ * (k / 2)),
    mul_nonneg (mul_nonneg (norm_nonneg C) hk.le) (mul_nonneg hq0.le (zero_le_one.trans hone))]

/-- If `H' = C s^{-(a+1)} g(s)` on `(0, δ)` with `g(s) → 1` as `s → 0+` and `Re a ≥ 0`, and `H`
has a limit at `0+`, then `C = 0`. Otherwise the increments `H t - H (q t)` would stay of size
about `|C| k t^{-Re a} ≥ |C| k` for a fixed `q ∈ (0, 1)` and some `k > 0`. -/
private theorem eq_zero_of_hasDerivAt_cpow_mul {a C L : ℂ} (ha : 0 ≤ a.re) {H g : ℝ → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hH : ∀ s ∈ Ioo 0 δ, HasDerivAt H (C * (s : ℂ) ^ (-(a + 1)) * g s) s)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 1)) (hHL : Tendsto H (𝓝[>] 0) (𝓝 L)) : C = 0 := by
  obtain ⟨P, q, k, hq0, hq1, hk, hP, hPk⟩ := exists_hasDerivAt_cpow_norm_sub a
  obtain ⟨δ', hδ', hgδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hg)).2 (k / 2 * q ^ (a.re + 1))
      (by positivity))
  have hδ' : 0 < δ' := hδ'
  -- For `t ∈ (0, min (min δ δ') 1)`, `‖C‖ k / 2 ≤ ‖H t - H (q t)‖`.
  have hbound : ∀ t ∈ Ioo 0 (min (min δ δ') 1), ‖C‖ * (k / 2) ≤ ‖H t - H (q * t)‖ := by
    rintro t ⟨ht0, htδ⟩
    simp only [lt_min_iff] at htδ
    have hmem : ∀ s ∈ Icc (q * t) t, 0 < s := fun s hs => (mul_pos hq0 ht0).trans_le hs.1
    exact norm_mul_le_norm_sub_of_hasDerivAt ha hq0 hq1 hk ht0 htδ.2.le
      (fun s hs => hP s (hmem s hs)) (hPk t ht0)
      (fun s hs => hH s ⟨hmem s hs, hs.2.trans_lt htδ.1.1⟩)
      (fun s hs => (hgδ ⟨hmem s hs, hs.2.trans_lt htδ.1.2⟩).le)
  -- But `H t - H (q t) → L - L = 0`.
  have hqlim : Tendsto (fun t : ℝ => q * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero q)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => mul_pos hq0 ht)
  have hlim : Tendsto (fun t => ‖H t - H (q * t)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hHL.sub (hHL.comp hqlim)).norm
  have h := ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT (lt_min (lt_min hδ hδ') one_pos)) hbound)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg C])

/-- The Jacobi equation as a first-order linear system for `(u, u')`. -/
private noncomputable def jacobiSystem (α β μ : ℂ) (s : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (μ • ContinuousLinearMap.fst ℝ ℂ ℂ) +
    jacobiCoeff α β s • (0 : ℂ × ℂ →L[ℝ] ℂ).prod (-ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- A solution of `w'' = μ w - ((2α + 1) coth s + (2β + 1) tanh s) w'` on `(0, ∞)` that vanishes
together with its derivative at one point of `(0, ∞)` vanishes on `(0, ∞)`. -/
private theorem eq_zero_of_eq_zero_of_eq_zero {α β μ : ℂ} {w w' : ℝ → ℂ}
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w (w' s) s)
    (hw' : ∀ s : ℝ, 0 < s → HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (h₀ : w s₀ = 0) (h₀' : w' s₀ = 0) {s : ℝ} (hs : 0 < s) :
    w s = 0 := by
  have hA : ContinuousOn (jacobiSystem α β μ) (Ioi 0) :=
    continuousOn_const.add ((continuousOn_jacobiCoeff α β).smul continuousOn_const)
  have hsys : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => (w s, w' s))
      (jacobiSystem α β μ s (w s, w' s)) s := by
    intro s hs
    refine ((hw s hs).prodMk (hw' s hs)).congr_deriv ?_
    ext
    · simp [jacobiSystem]
    · simp [jacobiSystem]
      ring
  have hzero : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun _ => (0 : ℂ × ℂ))
      (jacobiSystem α β μ s 0) s := fun s _ => by
    rw [map_zero]
    exact hasDerivAt_const _ _
  have h := isOpen_Ioi.eqOn_of_hasDerivAt_clm_apply isPreconnected_Ioi hA hsys hzero hs₀
    (by simp [h₀, h₀']) hs
  exact congrArg Prod.fst h

/-- The quotient `w / v` has derivative `-W / (D v²)`, where `W = D (w v' - w' v)`. -/
private theorem hasDerivAt_div_of_jacobiWronskian {α β : ℂ} {w w' v v' : ℝ → ℂ} {s : ℝ}
    (hw : HasDerivAt w (w' s) s) (hv : HasDerivAt v (v' s) s) (hvs : v s ≠ 0) :
    HasDerivAt (fun s => w s / v s)
      (-(jacobiWronskianWeight α β s * (w s * v' s - w' s * v s)) /
        (jacobiWronskianWeight α β s * v s ^ 2)) s := by
  convert hw.div hv hvs using 1
  have hD : jacobiWronskianWeight α β s ≠ 0 := exp_ne_zero _
  field_simp
  ring

/-- For `Re α ≥ 0`, let `w` and `v` solve `f'' = μ f - ((2α + 1) coth s + (2β + 1) tanh s) f'` on
`(0, ∞)`, with `w → 0` and `v → 1` at `0+`. Then their Wronskian `D (w v' - w' v)` vanishes. -/
private theorem jacobiWronskian_eq_zero {α β μ : ℂ} (hα : 0 ≤ α.re) {w w' v v' : ℝ → ℂ}
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w (w' s) s)
    (hw' : ∀ s : ℝ, 0 < s → HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    (hv : ∀ s : ℝ, 0 < s → HasDerivAt v (v' s) s)
    (hv' : ∀ s : ℝ, 0 < s → HasDerivAt v' (μ * v s - jacobiCoeff α β s * v' s) s)
    (hw0 : Tendsto w (𝓝[>] 0) (𝓝 0)) (hv0 : Tendsto v (𝓝[>] 0) (𝓝 1)) {s : ℝ} (hs : 0 < s) :
    jacobiWronskianWeight α β s * (w s * v' s - w' s * v s) = 0 := by
  -- Abel's identity: the Wronskian is a constant `C` on `(0, ∞)`.
  have hW := fun s (hs : 0 < s) =>
    hasDerivAt_jacobiWronskian hs (hw s hs) (hw' s hs) (hv s hs) (hv' s hs)
  set C := jacobiWronskianWeight α β 1 * (w 1 * v' 1 - w' 1 * v 1)
  have hWC : ∀ s : ℝ, 0 < s →
      jacobiWronskianWeight α β s * (w s * v' s - w' s * v s) = C := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hW s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hW s hs).deriv) hs (mem_Ioi.mpr one_pos)
  rw [hWC s hs]
  -- Near `0`, `w / v` tends to `0` and has derivative `-C / (D v²) = -C s^{-(2α+1)} (1 + o(1))`.
  obtain ⟨δ, hδ, hvδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hv0.eventually_ne one_ne_zero)
  have hH0 : Tendsto (fun s => w s / v s) (𝓝[>] 0) (𝓝 0) := by
    rw [← zero_div (1 : ℂ)]
    exact hw0.div hv0 one_ne_zero
  have hg := ((tendsto_jacobiWronskianWeight_mul_cpow α β).mul (hv0.pow 2)).inv₀ (by simp)
  rw [one_pow, mul_one, inv_one] at hg
  refine neg_eq_zero.mp (eq_zero_of_hasDerivAt_cpow_mul (a := 2 * α) (by simpa using hα) hδ
    (fun s hs => ?_) hg hH0)
  have hs0 : (s : ℂ) ^ (-(2 * α + 1)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    simp [hs.1.ne']
  have hD : jacobiWronskianWeight α β s ≠ 0 := exp_ne_zero _
  have hvs : v s ≠ 0 := hvδ hs
  convert hasDerivAt_div_of_jacobiWronskian (α := α) (β := β) (hw s hs.1) (hv s hs.1) hvs using 1
  rw [hWC s hs.1]
  field_simp

/-- The core of the uniqueness theorem. For `Re α ≥ 0`, let `w` and `v` solve
`f'' = μ f - ((2α + 1) coth s + (2β + 1) tanh s) f'` on `(0, ∞)`, with `w → 0` and `v → 1` at
`0+`. Then `w` vanishes on `(0, ∞)`. -/
private theorem eq_zero_of_tendsto_nhdsGT {α β μ : ℂ} (hα : 0 ≤ α.re) {w w' v v' : ℝ → ℂ}
    (hw : ∀ s : ℝ, 0 < s → HasDerivAt w (w' s) s)
    (hw' : ∀ s : ℝ, 0 < s → HasDerivAt w' (μ * w s - jacobiCoeff α β s * w' s) s)
    (hv : ∀ s : ℝ, 0 < s → HasDerivAt v (v' s) s)
    (hv' : ∀ s : ℝ, 0 < s → HasDerivAt v' (μ * v s - jacobiCoeff α β s * v' s) s)
    (hw0 : Tendsto w (𝓝[>] 0) (𝓝 0)) (hv0 : Tendsto v (𝓝[>] 0) (𝓝 1)) {s : ℝ} (hs : 0 < s) :
    w s = 0 := by
  have hW := fun s (hs : 0 < s) => jacobiWronskian_eq_zero hα hw hw' hv hv' hw0 hv0 hs
  -- Near `0`, `v ≠ 0` and `w / v` has derivative `0`, so it is constant, with limit `0`.
  obtain ⟨δ, hδ, hvδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hv0.eventually_ne one_ne_zero)
  have hδ : 0 < δ := hδ
  have hH : ∀ s ∈ Ioo 0 δ, HasDerivAt (fun s => w s / v s) 0 s := fun s hs => by
    simpa [hW s hs.1] using
      hasDerivAt_div_of_jacobiWronskian (α := α) (β := β) (hw s hs.1) (hv s hs.1) (hvδ hs)
  have hmid : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hconst : ∀ s ∈ Ioo 0 δ, w s / v s = w (δ / 2) / v (δ / 2) := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hH s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hH s hs).deriv) hs hmid
  have hH0 : Tendsto (fun s => w s / v s) (𝓝[>] 0) (𝓝 0) := by
    rw [← zero_div (1 : ℂ)]
    exact hw0.div hv0 one_ne_zero
  have hwv : w (δ / 2) / v (δ / 2) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun s hs =>
      (hconst s hs).symm)) hH0
  -- So `w` vanishes at `δ / 2`, and so does `w'`, since the Wronskian vanishes there.
  have hw₀ : w (δ / 2) = 0 := (div_eq_zero_iff.mp hwv).resolve_right (hvδ hmid)
  have hw₀' : w' (δ / 2) = 0 := by
    have h := hW (δ / 2) hmid.1
    rw [hw₀, zero_mul, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero, mul_eq_zero] at h
    exact (h.resolve_left (exp_ne_zero _)).resolve_right (hvδ hmid)
  exact eq_zero_of_eq_zero_of_eq_zero hw hw' hmid.1 hw₀ hw₀' hs

/-- A twice differentiable solution of the Jacobi equation at `s` has second derivative
`μ u - ((2α + 1) coth s + (2β + 1) tanh s) u'` there. -/
private theorem hasDerivAt_deriv_of_jacobiOperator {α β μ : ℂ} {u : ℝ → ℂ} {s : ℝ}
    (hu : DifferentiableAt ℝ (deriv u) s) (heq : jacobiOperator α β u s = μ * u s) :
    HasDerivAt (deriv u) (μ * u s - jacobiCoeff α β s * deriv u s) s := by
  convert hu.hasDerivAt using 1
  rw [jacobiOperator_def] at heq
  rw [jacobiCoeff]
  linear_combination -heq

/-- **Uniqueness of the Jacobi function**, scaled form: for `Re α ≥ 0`, a solution `u` of the Jacobi
equation `L u = -(λ² + ρ²) u` on `(0, ∞)`, twice differentiable there and continuous at `0`
within `[0, ∞)`, is `u(0) φ_λ` on `[0, ∞)`. -/
theorem eq_mul_jacobiFunction_of_jacobiOperator (α β lam : ℂ) (hα : 0 ≤ α.re) {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Ioi 0)) (hu' : DifferentiableOn ℝ (deriv u) (Ioi 0))
    (hc : ContinuousWithinAt u (Ici 0) 0)
    (heq : ∀ t > 0, jacobiOperator α β u t = -(lam ^ 2 + (α + β + 1) ^ 2) * u t) :
    ∀ t ≥ 0, u t = u 0 * jacobiFunction α β lam t := by
  set φ := jacobiFunction α β lam
  have hα1 : ∀ k : ℕ, α + 1 ≠ -k := fun k hk => by
    have h := congrArg re hk
    simp only [add_re, one_re, neg_re, natCast_re] at h
    linarith [k.cast_nonneg (α := ℝ)]
  have hφ : ContDiff ℝ 2 φ := contDiff_jacobiFunction α β lam
  have hφd : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hφd' : Differentiable ℝ (deriv φ) :=
    (hφ.iterate_deriv' 1 1).differentiable one_ne_zero
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    rw [← jacobiFunction_zero α β lam hα1]
    exact hφd.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  -- `w = u - u(0) φ` solves the equation and tends to `0` at `0`.
  have hw : ∀ s : ℝ, 0 < s → u s - u 0 * φ s = 0 := fun s hs =>
    eq_zero_of_tendsto_nhdsGT hα (w := fun s => u s - u 0 * φ s)
    (w' := fun s => deriv u s - u 0 * deriv φ s)
    (fun s hs => (hu.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt.sub
      ((hφd s).hasDerivAt.const_mul _))
    (fun s hs => by
      convert (hasDerivAt_deriv_of_jacobiOperator (hu'.differentiableAt (Ioi_mem_nhds hs))
        (heq s hs)).sub ((hasDerivAt_deriv_of_jacobiOperator (hφd' s)
          (jacobiOperator_jacobiFunction α β lam hs.ne')).const_mul (u 0)) using 1
      ring)
    (fun s _ => (hφd s).hasDerivAt)
    (fun s hs => hasDerivAt_deriv_of_jacobiOperator (hφd' s)
      (jacobiOperator_jacobiFunction α β lam hs.ne'))
    (by simpa using hu0.sub (hφ0.const_mul (u 0))) hφ0 hs
  intro t ht
  rcases ht.lt_or_eq with ht | rfl
  · exact sub_eq_zero.mp (hw t ht)
  · rw [show φ 0 = 1 from jacobiFunction_zero α β lam hα1, mul_one]

/-- **Uniqueness of the Jacobi function**: for `Re α ≥ 0`, a solution `u` of the Jacobi equation
`L u = -(λ² + ρ²) u` on `(0, ∞)`, twice differentiable there, continuous at `0` within `[0, ∞)`
and with `u(0) = 1`, is the Jacobi function `φ_λ` on `[0, ∞)`. -/
theorem eq_jacobiFunction_of_jacobiOperator (α β lam : ℂ) (hα : 0 ≤ α.re) {u : ℝ → ℂ}
    (hu : DifferentiableOn ℝ u (Ioi 0)) (hu' : DifferentiableOn ℝ (deriv u) (Ioi 0))
    (hc : ContinuousWithinAt u (Ici 0) 0) (h0 : u 0 = 1)
    (heq : ∀ t > 0, jacobiOperator α β u t = -(lam ^ 2 + (α + β + 1) ^ 2) * u t) :
    ∀ t ≥ 0, u t = jacobiFunction α β lam t := fun t ht => by
  simpa [h0] using eq_mul_jacobiFunction_of_jacobiOperator α β lam hα hu hu' hc heq t ht

end Complex
