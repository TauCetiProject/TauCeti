/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Koenigs linearization

Let `g` be a holomorphic germ at `0` in `ℂ` with `g 0 = 0` and multiplier `λ = g'(0)`. When
`λ ≠ 0` and `‖λ‖ ≠ 1`, Koenigs' theorem says that `g` is conjugate near `0` to its linear part
`w ↦ λ w`: there is a local coordinate `φ`, holomorphic at `0` with `φ 0 = 0` and `φ'(0) = 1`,
such that `φ (g z) = λ * φ z` for all `z` near `0`. Such a coordinate is unique: every function
`ψ` differentiable at `0` with `ψ (g z) = λ * ψ z` near `0` is `ψ'(0) * φ` near `0`, so two
local coordinates linearizing `g` differ by a nonzero constant factor.

These coordinates are the local normal form of a holomorphic map at an attracting or repelling
fixed point; they are what the global theory of attracting basins of rational maps and the
count of their critical points start from.

## Main results

* `TauCeti.exists_koenigs_coordinate`: Koenigs' linearization theorem, for `λ ≠ 0`, `‖λ‖ ≠ 1`.
* `TauCeti.eventuallyEq_deriv_mul_of_comp_eq_mul`: uniqueness of the linearizing coordinate,
  up to the constant factor `ψ'(0)`.
* `TauCeti.eventuallyEq_deriv_mul_of_comp_eq_mul_of_norm_lt_one`: the same uniqueness at an
  attracting fixed point, for `g` only assumed to have a derivative at `0`.
* `TauCeti.exists_mem_nhds_tendstoUniformlyOn_iterate_div_pow`: for `0 < ‖λ‖ < 1`, the
  normalized coordinate is the uniform limit of `g^[n] z / λ ^ n` on a neighbourhood of `0`;
  again `g` need only have a derivative at `0`.

## Proof

For `0 < ‖λ‖ < 1` choose `c` with `‖λ‖ < c` and `c ^ 2 < ‖λ‖`. On a small ball `‖g z‖ ≤ c ‖z‖`
and `‖g z - λ z‖ ≤ C ‖z‖ ^ 2`, so the ball is mapped into itself, `‖g^[n] z‖ ≤ c ^ n ‖z‖`, and
the consecutive differences of `φₙ z = g^[n] z / λ ^ n` are bounded by a multiple of
`(c ^ 2 / ‖λ‖) ^ n`. Hence `φₙ` converges uniformly on the ball; the limit is holomorphic, its
derivative at `0` is the limit of `φₙ'(0) = 1`, and `φₙ (g z) = λ φₙ₊₁ z` passes to the limit.
Uniqueness and the limit formula need only differentiability at `0`. With `wₙ = g^[n] z`,
which tends to `0`, every solution of `ψ (g z) = λ ψ z` satisfies
`λ ^ n * ψ z = wₙ * dslope ψ 0 wₙ`. Comparing this identity for `φ` and `ψ` gives
`φ z * dslope ψ 0 wₙ = ψ z * dslope φ 0 wₙ`, whose limit is `φ z * ψ'(0) = ψ z`; dividing it
by `dslope φ 0 wₙ → 1` gives `g^[n] z / λ ^ n → φ z`, uniformly because `‖wₙ‖ ≤ c ^ n ‖z‖`.
The case `‖λ‖ > 1` reduces to the attracting case for the local inverse of `g`, whose
multiplier is `λ⁻¹`.

## References

* J. Milnor, *Dynamics in One Complex Variable: Introductory Lectures*, Stony Brook IMS preprint
  1990/5, arXiv:math/9201272, §6: Theorem 6.1, Remark 6.2 and Corollary 6.4.
* G. Koenigs, *Recherches sur les intégrales de certaines équations fonctionnelles*, Ann. Sci.
  École Norm. Sup. (3) 1 (1884), 3–41.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {g : ℂ → ℂ}

/-- Orbits near an attracting fixed point shrink geometrically: if `g 0 = 0` and
`‖g'(0)‖ < c ≤ 1`, every neighbourhood of `0` contains a ball that `g` maps into itself and on
which `‖g^[n] z‖ ≤ c ^ n * ‖z‖`. -/
private lemma exists_ball_mapsTo_norm_iterate_le (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 = 0)
    {c : ℝ} (hc : ‖deriv g 0‖ < c) (hc1 : c ≤ 1) {s : Set ℂ} (hs : s ∈ 𝓝 0) :
    ∃ r > 0, ball (0 : ℂ) r ⊆ s ∧ MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ n : ℕ, ‖g^[n] z‖ ≤ c ^ n * ‖z‖ := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc.le
  -- `g z = z * D z` for the difference quotient `D = dslope g 0`, continuous at `0`
  have hgD : ∀ z, g z = z * dslope g 0 z := fun z => by
    simpa [hg0] using (sub_smul_dslope g 0 z).symm
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ s ∧ ‖dslope g 0 z‖ < c :=
    (eventually_mem_set.2 hs).and <| (continuousAt_dslope_same.2 hg).norm.eventually
      (gt_mem_nhds (by simpa [dslope_same] using hc))
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1 hev
  have hlin : ∀ z ∈ ball (0 : ℂ) r, ‖g z‖ ≤ c * ‖z‖ := fun z hz => by
    rw [hgD, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hball z hz).2.le (norm_nonneg z)
  have hmaps : MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖g z‖ ≤ c * ‖z‖ := hlin z (mem_ball_zero_iff.2 hz)
      _ ≤ 1 * ‖z‖ := by gcongr
      _ < r := by rwa [one_mul]
  refine ⟨r, hr, fun z hz => (hball z hz).1, hmaps, fun z hz n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc ‖g (g^[n] z)‖ ≤ c * ‖g^[n] z‖ := hlin _ (hmaps.iterate n hz)
      _ ≤ c * (c ^ n * ‖z‖) := by gcongr
      _ = c * c ^ n * ‖z‖ := by ring

/-- A solution of `ψ (g z) = λ * ψ z` vanishes at the fixed point `0` when `λ ≠ 1`. -/
private lemma apply_zero_eq_zero {ψ : ℂ → ℂ} {a : ℂ} (hg0 : g 0 = 0) (ha : a ≠ 1)
    (hψ : ψ (g 0) = a * ψ 0) : ψ 0 = 0 := by
  rw [hg0] at hψ
  have : (1 - a) * ψ 0 = 0 := by rw [sub_mul, one_mul, ← hψ, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm ha))

/-- Along an orbit in an invariant ball, a solution of `ψ (g z) = λ * ψ z` with `ψ 0 = 0`
satisfies `λ ^ n * ψ z = g^[n] z * dslope ψ 0 (g^[n] z)`. -/
private lemma pow_mul_eq_iterate_mul_dslope {a : ℂ} {r : ℝ}
    (hmaps : MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r)) {ψ : ℂ → ℂ} (hψ0 : ψ 0 = 0)
    (hψg : ∀ z ∈ ball (0 : ℂ) r, ψ (g z) = a * ψ z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r)
    (n : ℕ) : a ^ n * ψ z = g^[n] z * dslope ψ 0 (g^[n] z) := by
  have hpow : ψ (g^[n] z) = a ^ n * ψ z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hψg _ (hmaps.iterate n hz), ih, pow_succ']
      ring
  have h := sub_smul_dslope ψ 0 (g^[n] z)
  rw [hψ0, sub_zero, sub_zero, smul_eq_mul, hpow] at h
  exact h.symm

/-- The estimates behind the existence proof in the attracting case: inside any neighbourhood
`s` of `0` there is a ball, mapped into itself by `g`, on which `g` is differentiable,
`g z - λ z` is quadratically small, and orbits shrink at a geometric rate `c` with
`c ^ 2 < ‖λ‖`. -/
private lemma exists_ball_of_norm_deriv_lt_one (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) (h1 : ‖deriv g 0‖ < 1) {s : Set ℂ} (hs : s ∈ 𝓝 0) :
    ∃ r > 0, ∃ c C : ℝ, ball (0 : ℂ) r ⊆ s ∧ 0 ≤ c ∧ c ^ 2 < ‖deriv g 0‖ ∧ 0 ≤ C ∧
      MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r) ∧
      (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ g z) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖g z - deriv g 0 * z‖ ≤ C * ‖z‖ ^ 2) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ n : ℕ, ‖g^[n] z‖ ≤ c ^ n * ‖z‖ := by
  set a := deriv g 0 with ha
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 h0
  obtain ⟨c, hac, hcs⟩ : ∃ c, ‖a‖ < c ∧ c < √‖a‖ :=
    exists_between <| (Real.lt_sqrt ha0.le).2 (by nlinarith)
  have hc0 : 0 ≤ c := ha0.le.trans hac.le
  have hc2 : c ^ 2 < ‖a‖ := (Real.lt_sqrt hc0).1 hcs
  -- `g z - λ z = z * (D z - D 0)` with `D = dslope g 0` analytic, so `‖D z - D 0‖ ≤ C ‖z‖`
  have hDan : AnalyticAt ℂ (dslope g 0) 0 := hg.dslope 0
  obtain ⟨C, hC, hCO⟩ := hDan.differentiableAt.hasDerivAt.isBigO_sub.exists_nonneg
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ s ∧ DifferentiableAt ℂ g z ∧
      ‖dslope g 0 z - dslope g 0 0‖ ≤ C * ‖z - 0‖ :=
    (eventually_mem_set.2 hs).and <|
      (hg.eventually_analyticAt.mono fun z hz => hz.differentiableAt).and hCO.bound
  obtain ⟨r, hr, hrs, hmaps, hiter⟩ :=
    exists_ball_mapsTo_norm_iterate_le hg.differentiableAt hg0 hac (by nlinarith) hev
  refine ⟨r, hr, c, C, fun z hz => (hrs hz).1, hc0, hc2, hC, hmaps,
    fun z hz => (hrs hz).2.1, fun z hz => ?_, hiter⟩
  calc ‖g z - a * z‖ = ‖z‖ * ‖dslope g 0 z - dslope g 0 0‖ := by
        have hgz : g z = z * dslope g 0 z := by simpa [hg0] using (sub_smul_dslope g 0 z).symm
        rw [hgz, dslope_same, ← ha, ← norm_mul]
        ring_nf
    _ ≤ ‖z‖ * (C * ‖z‖) := by gcongr; simpa using (hrs hz).2.2
    _ = C * ‖z‖ ^ 2 := by ring

/-- Under the estimates of `exists_ball_of_norm_deriv_lt_one`, the functions `g^[n] z / λ ^ n`
converge uniformly on the ball. -/
private lemma exists_tendstoUniformlyOn_iterate_div_pow {a : ℂ} (ha : a ≠ 0) {r c C : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ^ 2 < ‖a‖) (hC : 0 ≤ C)
    (hmaps : MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r))
    (hquad : ∀ z ∈ ball (0 : ℂ) r, ‖g z - a * z‖ ≤ C * ‖z‖ ^ 2)
    (hiter : ∀ z ∈ ball (0 : ℂ) r, ∀ n : ℕ, ‖g^[n] z‖ ≤ c ^ n * ‖z‖) :
    ∃ φ : ℂ → ℂ, TendstoUniformlyOn (fun n z => g^[n] z / a ^ n) φ atTop (ball (0 : ℂ) r) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  set F : ℕ → ℂ → ℂ := fun n z => g^[n] z / a ^ n with hF
  set q := c ^ 2 / ‖a‖ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one ha0).2 hc2
  have hdiff : ∀ n z, F (n + 1) z - F n z = (g (g^[n] z) - a * g^[n] z) / a ^ (n + 1) := by
    intro n z
    simp only [hF, Function.iterate_succ_apply']
    field_simp
    ring
  have hbound : ∀ n, ∀ z ∈ ball (0 : ℂ) r,
      ‖F (n + 1) z - F n z‖ ≤ C * r ^ 2 / ‖a‖ * q ^ n := by
    intro n z hz
    have hz' : ‖z‖ < r := mem_ball_zero_iff.1 hz
    rw [hdiff, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    calc ‖g (g^[n] z) - a * g^[n] z‖ ≤ C * ‖g^[n] z‖ ^ 2 := hquad _ (hmaps.iterate n hz)
      _ ≤ C * (c ^ n * r) ^ 2 := by
          gcongr
          exact (hiter z hz n).trans (by gcongr)
      _ = C * r ^ 2 / ‖a‖ * q ^ n * ‖a‖ ^ (n + 1) := by
          rw [hq, div_pow]
          field_simp
          ring
  have hT := tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (C * r ^ 2 / ‖a‖))
    (f := fun n z => F (n + 1) z - F n z) hbound
  -- the partial sums telescope to `F N z - z`
  have hpartial : ∀ N z, F N z = (∑ n ∈ Finset.range N, (F (n + 1) z - F n z)) + z := by
    intro N z
    rw [Finset.sum_range_sub (fun n => F n z)]
    simp [hF]
  refine ⟨fun z => (∑' n, (F (n + 1) z - F n z)) + z, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
  intro ε hε
  filter_upwards [hT ε hε] with N hN z hz
  rw [hpartial N z, dist_add_right]
  exact hN z hz

/-- Existence in the attracting case: the uniform limit of `g^[n] z / λ ^ n` on a small ball is
holomorphic there, vanishes at `0` with derivative `1`, and conjugates `g` to `w ↦ λ w`. -/
private lemma exists_koenigs_coordinate_of_norm_lt_one (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) (h1 : ‖deriv g 0‖ < 1) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, φ (g z) = deriv g 0 * φ z := by
  set a := deriv g 0
  obtain ⟨r, hr, c, C, -, hc0, hc2, hC, hmaps, hgd, hquad, hiter⟩ :=
    exists_ball_of_norm_deriv_lt_one hg hg0 h0 h1 univ_mem
  obtain ⟨φ, hT⟩ := exists_tendstoUniformlyOn_iterate_div_pow h0 hc0 hc2 hC hmaps hquad hiter
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hdF : ∀ n, DifferentiableOn ℂ (fun z => g^[n] z / a ^ n) (ball (0 : ℂ) r) := by
    intro n z hz
    refine (DifferentiableAt.div_const ?_ _).differentiableWithinAt
    induction n generalizing z with
    | zero => exact differentiableAt_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact (hgd _ (hmaps.iterate n hz)).comp z (ih z hz)
  have hloc := hT.tendstoLocallyUniformlyOn
  have hderiv : ∀ n : ℕ, deriv (fun z => g^[n] z / a ^ n) 0 = 1 := by
    intro n
    have h := ((HasDerivAt.iterate (hf := hg.differentiableAt.hasDerivAt) (hx := hg0)
      (n := n)).div_const (a ^ n)).deriv
    rwa [div_self (pow_ne_zero n h0)] at h
  refine ⟨φ, (hloc.differentiableOn (Eventually.of_forall hdF) isOpen_ball).analyticAt
    (ball_mem_nhds 0 hr), ?_, ?_, eventually_nhds_iff_ball.2 ⟨r, hr, fun z hz => ?_⟩⟩
  · exact tendsto_nhds_unique (hT.tendsto_at h0r) (by simp [Function.iterate_fixed hg0])
  · refine tendsto_nhds_unique
      ((hloc.deriv (Eventually.of_forall hdF) isOpen_ball).tendsto_at h0r) ?_
    simp only [Function.comp_def, hderiv, tendsto_const_nhds]
  · -- `g^[n] (g z) / λ ^ n = λ * (g^[n + 1] z / λ ^ (n + 1))`
    refine tendsto_nhds_unique (hT.tendsto_at (hmaps hz)) <|
      (((hT.tendsto_at hz).comp (tendsto_add_atTop_nat 1)).const_mul a).congr fun n => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    rw [pow_succ']
    field_simp

/-- **Uniqueness of the Koenigs coordinate at an attracting fixed point.** Let `g` fix `0`
with multiplier `λ = g'(0)`, `0 < ‖λ‖ < 1` (no holomorphy of `g` is needed), and let `φ` with
`φ'(0) = 1` satisfy `φ (g z) = λ * φ z` near `0`. Every function `ψ` differentiable at `0` with
`ψ (g z) = λ * ψ z` near `0` agrees with `ψ'(0) * φ` near `0`. -/
theorem eventuallyEq_deriv_mul_of_comp_eq_mul_of_norm_lt_one (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) (h1 : ‖deriv g 0‖ < 1) {φ ψ : ℂ → ℂ}
    (hφ : deriv φ 0 = 1) (hφg : ∀ᶠ z in 𝓝 0, φ (g z) = deriv g 0 * φ z)
    (hψ : DifferentiableAt ℂ ψ 0) (hψg : ∀ᶠ z in 𝓝 0, ψ (g z) = deriv g 0 * ψ z) :
    ψ =ᶠ[𝓝 0] fun z => deriv ψ 0 * φ z := by
  have hg : DifferentiableAt ℂ g 0 := differentiableAt_of_deriv_ne_zero h0
  set a := deriv g 0
  have ha1 : a ≠ 1 := fun h => by simp [h] at h1
  have hφd : DifferentiableAt ℂ φ 0 := differentiableAt_of_deriv_ne_zero (by simp [hφ])
  have hφ0 := apply_zero_eq_zero hg0 ha1 hφg.self_of_nhds
  have hψ0 := apply_zero_eq_zero hg0 ha1 hψg.self_of_nhds
  obtain ⟨c, hac, hc1⟩ := exists_between h1
  obtain ⟨r, hr, hrs, hmaps, hiter⟩ :=
    exists_ball_mapsTo_norm_iterate_le hg hg0 hac hc1.le (hφg.and hψg)
  refine eventually_nhds_iff_ball.2 ⟨r, hr, fun z hz => ?_⟩
  -- with `wₙ = g^[n] z → 0`: `φ z * dslope ψ 0 wₙ = ψ z * dslope φ 0 wₙ` for every `n`
  have hto0 : Tendsto (fun n => g^[n] z) atTop (𝓝 0) :=
    squeeze_zero_norm (hiter z hz) <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        ((norm_nonneg _).trans hac.le) hc1).mul_const ‖z‖
  have hlim : ∀ {χ : ℂ → ℂ}, DifferentiableAt ℂ χ 0 →
      Tendsto (fun n => dslope χ 0 (g^[n] z)) atTop (𝓝 (deriv χ 0)) := fun hχ => by
    rw [← dslope_same]
    exact (continuousAt_dslope_same.2 hχ).tendsto.comp hto0
  have heq : ∀ n : ℕ, φ z * dslope ψ 0 (g^[n] z) = ψ z * dslope φ 0 (g^[n] z) := fun n => by
    have hφn := pow_mul_eq_iterate_mul_dslope hmaps hφ0 (fun w hw => (hrs hw).1) hz n
    have hψn := pow_mul_eq_iterate_mul_dslope hmaps hψ0 (fun w hw => (hrs hw).2) hz n
    refine mul_left_cancel₀ (pow_ne_zero n h0) ?_
    rw [← mul_assoc, hφn, ← mul_assoc, hψn]
    ring
  have h := tendsto_nhds_unique ((tendsto_const_nhds (x := φ z)).mul (hlim hψ))
    (((tendsto_const_nhds (x := ψ z)).mul (hlim hφd)).congr fun n => (heq n).symm)
  rw [hφ, mul_one] at h
  rw [← h, mul_comm]

/-- The pointwise estimate behind the uniform convergence of `g^[n] z / λ ^ n`: on an invariant
ball where `φ (g z) = λ * φ z` and `‖dslope φ 0 w - 1‖ < 1 / 2`, the distance from `φ z` to
`g^[n] z / λ ^ n` is at most `3 r ‖dslope φ 0 (g^[n] z) - 1‖`. -/
private lemma norm_sub_iterate_div_pow_le {a : ℂ} (ha : a ≠ 0) {r : ℝ}
    (hmaps : MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r)) {φ : ℂ → ℂ} (hφ0 : φ 0 = 0)
    (hφg : ∀ z ∈ ball (0 : ℂ) r, φ (g z) = a * φ z)
    (hnear : ∀ w ∈ ball (0 : ℂ) r, ‖dslope φ 0 w - 1‖ < 1 / 2) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) (n : ℕ) :
    ‖φ z - g^[n] z / a ^ n‖ ≤ 3 * r * ‖dslope φ 0 (g^[n] z) - 1‖ := by
  set D := dslope φ 0
  -- `g^[n] z / λ ^ n * D wₙ = φ z`, `‖D wₙ‖ ≥ 1 / 2`, and `‖φ z‖ = ‖z‖ ‖D z‖ ≤ 3 r / 2`
  have hid : g^[n] z / a ^ n * D (g^[n] z) = φ z := by
    rw [div_mul_eq_mul_div, ← pow_mul_eq_iterate_mul_dslope hmaps hφ0 hφg hz,
      mul_div_cancel_left₀ _ (pow_ne_zero n ha)]
  have hDw : 1 / 2 ≤ ‖D (g^[n] z)‖ := by
    have := hnear _ (hmaps.iterate n hz)
    have h := norm_sub_norm_le (1 : ℂ) (1 - D (g^[n] z))
    rw [norm_sub_rev] at this
    simp only [norm_one, sub_sub_cancel] at h
    linarith
  have hφz : ‖φ z‖ ≤ 3 / 2 * r := by
    have h := sub_smul_dslope φ 0 z
    rw [hφ0, sub_zero, sub_zero, smul_eq_mul] at h
    have hDz : ‖D z‖ ≤ 3 / 2 := by
      have := hnear z hz
      have h' := norm_le_norm_add_norm_sub' (D z) 1
      rw [norm_one] at h'
      linarith
    have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz).le
    rw [← h, norm_mul]
    calc ‖z‖ * ‖D z‖ ≤ r * (3 / 2) := mul_le_mul hzr hDz (norm_nonneg _) ((norm_nonneg z).trans hzr)
      _ = 3 / 2 * r := by ring
  have hFn : ‖g^[n] z / a ^ n‖ ≤ 3 * r := by
    have h : ‖g^[n] z / a ^ n‖ * ‖D (g^[n] z)‖ = ‖φ z‖ := by rw [← norm_mul, hid]
    nlinarith [norm_nonneg (g^[n] z / a ^ n)]
  calc ‖φ z - g^[n] z / a ^ n‖ = ‖g^[n] z / a ^ n‖ * ‖D (g^[n] z) - 1‖ := by
        rw [← norm_mul, mul_sub, mul_one, hid]
    _ ≤ 3 * r * ‖D (g^[n] z) - 1‖ := by gcongr

/-- **The Koenigs coordinate as a limit.** Let `g` fix `0` with multiplier `λ = g'(0)`,
`0 < ‖λ‖ < 1` (no holomorphy of `g` is needed). A function `φ` with `φ'(0) = 1` and
`φ (g z) = λ * φ z` near `0` is the uniform limit of `g^[n] z / λ ^ n` on a neighbourhood
of `0`. -/
theorem exists_mem_nhds_tendstoUniformlyOn_iterate_div_pow (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) (h1 : ‖deriv g 0‖ < 1) {φ : ℂ → ℂ}
    (hφ : deriv φ 0 = 1) (hφg : ∀ᶠ z in 𝓝 0, φ (g z) = deriv g 0 * φ z) :
    ∃ U ∈ 𝓝 (0 : ℂ), TendstoUniformlyOn (fun n z => g^[n] z / deriv g 0 ^ n) φ atTop U := by
  have hg : DifferentiableAt ℂ g 0 := differentiableAt_of_deriv_ne_zero h0
  have hφd : DifferentiableAt ℂ φ 0 := differentiableAt_of_deriv_ne_zero (by simp [hφ])
  have hφ0 := apply_zero_eq_zero hg0 (fun h => by simp [h] at h1) hφg.self_of_nhds
  -- `D = dslope φ 0` is continuous at `0` with `D 0 = 1`; work where `‖D w - 1‖ < 1 / 2`
  have hDc : ContinuousAt (dslope φ 0) 0 := continuousAt_dslope_same.2 hφd
  have hD0 : dslope φ 0 0 = 1 := by rw [dslope_same, hφ]
  obtain ⟨c, hac, hc1⟩ := exists_between h1
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hac.le
  obtain ⟨r, hr, hrs, hmaps, hiter⟩ := exists_ball_mapsTo_norm_iterate_le hg hg0 hac hc1.le
    (hφg.and (hDc.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))))
  have hnear : ∀ w ∈ ball (0 : ℂ) r, ‖dslope φ 0 w - 1‖ < 1 / 2 := fun w hw => by
    simpa [dist_eq_norm, hD0, hφ] using (hrs hw).2
  refine ⟨ball (0 : ℂ) r, ball_mem_nhds 0 hr, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hDδ⟩ := Metric.continuousAt_iff.1 hDc (ε / (3 * r)) (by positivity)
  -- eventually every orbit point `g^[n] z`, `z` in the ball, lies within `δ` of `0`
  have hsmall : ∀ᶠ n in atTop, c ^ n * r < δ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const r
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hsmall] with n hn z hz
  have hwδ : ‖dslope φ 0 (g^[n] z) - 1‖ < ε / (3 * r) := by
    have h := hDδ (x := g^[n] z) (by
      rw [dist_zero_right]
      exact ((hiter z hz n).trans (by gcongr; exact (mem_ball_zero_iff.1 hz).le)).trans_lt hn)
    rwa [dist_eq_norm, hD0] at h
  rw [dist_eq_norm]
  calc ‖φ z - g^[n] z / deriv g 0 ^ n‖ ≤ 3 * r * ‖dslope φ 0 (g^[n] z) - 1‖ :=
        norm_sub_iterate_div_pow_le h0 hmaps hφ0 (fun w hw => (hrs hw).1) hnear hz n
    _ < 3 * r * (ε / (3 * r)) := by gcongr
    _ = ε := by field_simp

/-- The analytic local inverse of an analytic germ fixing `0` with nonzero derivative. -/
private lemma exists_analyticAt_eventually_leftInverse (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = (deriv g 0)⁻¹ ∧
      (∀ᶠ z in 𝓝 0, h (g z) = z) ∧ ∀ᶠ w in 𝓝 0, g (h w) = w := by
  have hs := hg.hasStrictDerivAt
  refine ⟨hs.localInverse g _ 0 h0, ?_, ?_, ?_, hs.eventually_left_inverse h0, ?_⟩
  · simpa [hg0] using hg.analyticAt_localInverse h0
  · simpa [hg0] using HasStrictFDerivAt.localInverse_apply_image (hs.hasStrictFDerivAt_equiv h0)
  · simpa [hg0] using (hs.to_localInverse h0).hasDerivAt.deriv
  · simpa [hg0] using hs.eventually_right_inverse h0

/-- Transport of the functional equation through a local left inverse: if `h (g z) = z` near
`0`, `g` tends to `0` at `0`, and `φ (h w) = b * φ w` near `0`, then `φ (g z) = b⁻¹ * φ z`
near `0`. -/
private lemma eventually_comp_eq_inv_mul {h φ : ℂ → ℂ} {b : ℂ} (hb : b ≠ 0)
    (hgt : Tendsto g (𝓝 0) (𝓝 0)) (hhg : ∀ᶠ z in 𝓝 0, h (g z) = z)
    (hφ : ∀ᶠ w in 𝓝 0, φ (h w) = b * φ w) : ∀ᶠ z in 𝓝 0, φ (g z) = b⁻¹ * φ z := by
  filter_upwards [hhg, hgt.eventually hφ] with z h1 h2
  rw [h1] at h2
  rw [h2]
  field_simp

/-- The repelling case reduces to the attracting one: an analytic germ `g` fixing `0` with
multiplier `λ`, `‖λ‖ > 1`, has an analytic local inverse `h` fixing `0` with multiplier
`λ⁻¹`, and `φ (g z) = λ * φ z` near `0` if and only if `φ (h w) = λ⁻¹ * φ w` near `0`. -/
private lemma exists_inverse_of_one_lt_norm (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (h1 : 1 < ‖deriv g 0‖) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = (deriv g 0)⁻¹ ∧
      deriv h 0 ≠ 0 ∧ ‖deriv h 0‖ < 1 ∧ ∀ φ : ℂ → ℂ,
        (∀ᶠ z in 𝓝 0, φ (g z) = deriv g 0 * φ z) ↔ ∀ᶠ w in 𝓝 0, φ (h w) = deriv h 0 * φ w := by
  have h0 : deriv g 0 ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
  obtain ⟨h, hh, hh0, hh', hhg, hgh⟩ := exists_analyticAt_eventually_leftInverse hg hg0 h0
  refine ⟨h, hh, hh0, hh', by simpa [hh'] using h0, ?_, fun φ => ⟨fun hφ => ?_, fun hφ => ?_⟩⟩
  · rw [hh', norm_inv]
    exact inv_lt_one_of_one_lt₀ h1
  · have hht : Tendsto h (𝓝 0) (𝓝 0) := by simpa [hh0] using hh.continuousAt.tendsto
    simpa [hh'] using eventually_comp_eq_inv_mul h0 hht hgh hφ
  · have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
    simpa [hh'] using eventually_comp_eq_inv_mul (inv_ne_zero h0) hgt hhg (by simpa [hh'] using hφ)

/-- **Koenigs' linearization theorem.** A holomorphic germ `g` fixing `0` whose multiplier
`λ = g'(0)` satisfies `λ ≠ 0` and `‖λ‖ ≠ 1` is conjugate near `0` to its linear part: there is a
coordinate `φ`, holomorphic at `0` with `φ 0 = 0` and `φ'(0) = 1`, such that
`φ (g z) = λ * φ z` for all `z` near `0`. -/
theorem exists_koenigs_coordinate (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) (h1 : ‖deriv g 0‖ ≠ 1) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, φ (g z) = deriv g 0 * φ z := by
  rcases h1.lt_or_gt with h1 | h1
  · exact exists_koenigs_coordinate_of_norm_lt_one hg hg0 h0 h1
  · obtain ⟨h, hh, hh0, -, hh0', hh1, hiff⟩ := exists_inverse_of_one_lt_norm hg hg0 h1
    obtain ⟨φ, hφ, hφ0, hφ', hφh⟩ := exists_koenigs_coordinate_of_norm_lt_one hh hh0 hh0' hh1
    exact ⟨φ, hφ, hφ0, hφ', (hiff φ).2 hφh⟩

/-- **Uniqueness of the Koenigs coordinate.** Let `g` be a holomorphic germ fixing `0` with
multiplier `λ = g'(0)`, `λ ≠ 0`, `‖λ‖ ≠ 1`, and let `φ` with `φ'(0) = 1` satisfy
`φ (g z) = λ * φ z` near `0`. Every function `ψ` differentiable at `0` with
`ψ (g z) = λ * ψ z` near `0` agrees with `ψ'(0) * φ` near `0`. In particular two local
coordinates conjugating `g` to `w ↦ λ w` differ by a nonzero constant factor. -/
theorem eventuallyEq_deriv_mul_of_comp_eq_mul (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (h0 : deriv g 0 ≠ 0) (h1 : ‖deriv g 0‖ ≠ 1) {φ ψ : ℂ → ℂ} (hφ : deriv φ 0 = 1)
    (hφg : ∀ᶠ z in 𝓝 0, φ (g z) = deriv g 0 * φ z) (hψ : DifferentiableAt ℂ ψ 0)
    (hψg : ∀ᶠ z in 𝓝 0, ψ (g z) = deriv g 0 * ψ z) :
    ψ =ᶠ[𝓝 0] fun z => deriv ψ 0 * φ z := by
  rcases h1.lt_or_gt with h1 | h1
  · exact eventuallyEq_deriv_mul_of_comp_eq_mul_of_norm_lt_one hg0 h0 h1 hφ hφg hψ hψg
  · obtain ⟨h, -, hh0, -, hh0', hh1, hiff⟩ := exists_inverse_of_one_lt_norm hg hg0 h1
    exact eventuallyEq_deriv_mul_of_comp_eq_mul_of_norm_lt_one hh0 hh0' hh1 hφ ((hiff φ).1 hφg)
      hψ ((hiff ψ).1 hψg)

end TauCeti
