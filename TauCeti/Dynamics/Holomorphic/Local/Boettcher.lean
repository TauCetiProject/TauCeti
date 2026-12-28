/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Dynamics.FixedPoints.Attracting

/-!
# Böttcher coordinates

Let `g` be a holomorphic germ at `0` in `ℂ` with a superattracting fixed point at `0`:
`g z = a zⁿ + a_{n+1} z^{n+1} + ⋯` with `n ≥ 2` and `a ≠ 0`. Böttcher's theorem says that `g` is
conjugate near `0` to `w ↦ wⁿ`: there is a local coordinate `φ`, holomorphic at `0` with
`φ 0 = 0` and `φ'(0) ≠ 0`, such that `φ (g z) = (φ z) ^ n` for all `z` near `0`. The derivative
`φ'(0)` can be prescribed to be any `c` with `c ^ (n - 1) = a`, and the coordinate is unique up
to such a choice: two local coordinates conjugating `g` to `w ↦ wⁿ` differ by a constant factor
`ζ` with `ζ ^ (n - 1) = 1`.

These coordinates are the local normal form of a holomorphic map at a superattracting fixed
point, the counterpart of the Koenigs coordinate of `TauCeti.Dynamics.Holomorphic.Local.Koenigs`
at an attracting or repelling fixed point.

## Main results

* `TauCeti.exists_boettcher_coordinate_of_eventually_eq_pow_mul`: for `g z = zⁿ u z` near `0`,
  with `u` holomorphic at `0` and `n ≥ 2`, and any `c` with `c ^ (n - 1) = u 0`, a coordinate `φ`
  with `φ'(0) = c` and `φ (g z) = (φ z) ^ n` near `0`.
* `TauCeti.exists_boettcher_coordinate`: Böttcher's theorem for a holomorphic germ vanishing to
  order `n ≥ 2` at `0`.
* `TauCeti.exists_pow_eq_one_and_eventuallyEq_const_mul_of_comp_eq_pow`: uniqueness of the
  Böttcher coordinate up to an `(n - 1)`-st root of unity, for `g` only assumed differentiable at
  `0`.

## Proof

Write `g z = zⁿ u z` with `a = u 0 ≠ 0`, and `L z = log (u z / a)`, holomorphic near `0` with
`L 0 = 0`. On a small ball mapped into itself by `g` the functions `L (g^[k] z) / n ^ (k + 1)` are
holomorphic and bounded by `1 / n ^ (k + 1)`, so their sum `S` is holomorphic. Since
`S (g z) = n S z - L z`, the function `φ z = c z exp (S z)` satisfies
`φ (g z) = c a zⁿ exp (n S z) = (φ z) ^ n` when `c ^ (n - 1) = a`, and `φ'(0) = c exp (S 0) = c`.
This is `c z` times the convergent product `∏ₖ (u (g^[k] z) / a) ^ (1 / n ^ (k + 1))` of the
classical proof, with the branches of the roots fixed by the principal logarithm.

For uniqueness, let `φ` and `ψ` be two coordinates and `q = dslope ψ 0 / dslope φ 0`, holomorphic
at `0` with `ψ = q φ` near `0` and `q 0 = ψ'(0) / φ'(0) ≠ 0`. The functional equations give
`q (g z) = (q z) ^ n` near `0`, hence `q 0 ^ (n - 1) = 1` and `q (g^[k] z) = q z ^ (n ^ k)`.
As `g^[k] z → 0`, the right side tends to `q 0`, of norm `1`, which forces `‖q z‖ ≤ 1`. So `‖q‖`
has a local maximum at `0`, and `q` is constant near `0` by the maximum modulus principle.

## References

* J. Milnor, *Dynamics in One Complex Variable: Introductory Lectures*, Stony Brook IMS preprint
  1990/5, arXiv:math/9201272, §6: Theorem 6.7.
* L. E. Böttcher, *The principal laws of convergence of iterates and their application to
  analysis* (Russian), Izv. Kazan. Fiz.-Mat. Obshch. 14 (1904), 155–234.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {g : ℂ → ℂ} {n : ℕ}

/-- The series behind the Böttcher coordinate satisfies the functional equation
`S (g z) = n S z - L z`, where `S z = ∑ₖ L (g^[k] z) / n ^ (k + 1)`. -/
private lemma tsum_iterate_comp_div_pow {L : ℂ → ℂ} (hn : n ≠ 0) {z : ℂ}
    (hs : Summable fun k : ℕ => L (g^[k] z) / (n : ℂ) ^ (k + 1)) :
    ∑' k : ℕ, L (g^[k] (g z)) / (n : ℂ) ^ (k + 1) =
      n * ∑' k : ℕ, L (g^[k] z) / (n : ℂ) ^ (k + 1) - L z := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hshift : ∑' k : ℕ, L (g^[k + 1] z) / (n : ℂ) ^ (k + 1 + 1) =
      (∑' k : ℕ, L (g^[k] (g z)) / (n : ℂ) ^ (k + 1)) / n := by
    rw [← tsum_div_const]
    congr 1
    ext k
    rw [Function.iterate_succ_apply, pow_succ, div_div]
  rw [hs.tsum_eq_zero_add, hshift, Function.iterate_zero_apply, zero_add, pow_one]
  field_simp
  ring

/-- The estimates behind the existence proof: on a small ball around `0`, mapped into itself by
`g`, the map `g` is differentiable and equal to `zⁿ u z`, and `L z = log (u z / u 0)` is
differentiable and bounded by `1`. -/
private lemma exists_ball_of_eventually_eq_pow_mul {u : ℂ → ℂ} (hn : 2 ≤ n)
    (hu : AnalyticAt ℂ u 0) (ha : u 0 ≠ 0) (hgu : ∀ᶠ z in 𝓝 0, g z = z ^ n * u z) :
    ∃ r > 0, MapsTo g (ball (0 : ℂ) r) (ball (0 : ℂ) r) ∧ ∀ z ∈ ball (0 : ℂ) r,
      DifferentiableAt ℂ g z ∧ g z = z ^ n * u z ∧ u z ≠ 0 ∧
        DifferentiableAt ℂ (fun w => Complex.log (u w / u 0)) z ∧
        ‖Complex.log (u z / u 0)‖ < 1 := by
  have hg : AnalyticAt ℂ g 0 := ((analyticAt_id.pow n).mul hu).congr (hgu.mono fun z hz => hz.symm)
  have hg0 : g 0 = 0 := by simpa [zero_pow (by omega : n ≠ 0)] using hgu.self_of_nhds
  -- `g'(0) = 0` because `g` vanishes to order `n ≥ 2`
  have hg' : deriv g 0 = 0 := by
    have h := ((hasDerivAt_pow n (0 : ℂ)).mul hu.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      hgu
    rw [h.deriv]
    simp [zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0)]
  have hL : AnalyticAt ℂ (fun w => Complex.log (u w / u 0)) 0 :=
    (hu.div_const : AnalyticAt ℂ (fun w => u w / u 0) 0).clog
      (by simp [div_self ha])
  have hL0 : Complex.log (u 0 / u 0) = 0 := by simp [div_self ha]
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g z ∧ g z = z ^ n * u z ∧ u z ≠ 0 ∧
      DifferentiableAt ℂ (fun w => Complex.log (u w / u 0)) z ∧
      ‖Complex.log (u z / u 0)‖ < 1 := by
    refine (hg.eventually_analyticAt.mono fun z hz => hz.differentiableAt).and <| hgu.and <|
      (hu.continuousAt.eventually_ne ha).and <|
        (hL.eventually_analyticAt.mono fun z hz => hz.differentiableAt).and ?_
    exact hL.continuousAt.norm.eventually (gt_mem_nhds (a := 1) (by simp [hL0]))
  obtain ⟨r, hr, hrs, hmaps, -⟩ := exists_ball_mapsTo_norm_iterate_le hg0 hg.differentiableAt
    (c := 1) (by simp [hg']) le_rfl hev
  exact ⟨r, hr, hmaps, fun z hz => hrs hz⟩

/-- The series `S z = ∑ₖ L (g^[k] z) / n ^ (k + 1)`, with `L z = log (u z / u 0)`, is
holomorphic on a small ball around `0`, vanishes at `0`, and satisfies
`S (g z) = n S z - L z` there. -/
private lemma exists_ball_differentiableOn_tsum {u : ℂ → ℂ} (hn : 2 ≤ n)
    (hu : AnalyticAt ℂ u 0) (ha : u 0 ≠ 0) (hgu : ∀ᶠ z in 𝓝 0, g z = z ^ n * u z) :
    ∃ S : ℂ → ℂ, ∃ r > 0, DifferentiableOn ℂ S (ball (0 : ℂ) r) ∧ S 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) r, g z = z ^ n * u z ∧ u z ≠ 0 ∧
        S (g z) = n * S z - Complex.log (u z / u 0) := by
  set L : ℂ → ℂ := fun w => Complex.log (u w / u 0) with hL
  obtain ⟨r, hr, hmaps, hball⟩ := exists_ball_of_eventually_eq_pow_mul hn hu ha hgu
  -- the terms `L (g^[k] z) / n ^ (k + 1)` are bounded by `1 / n ^ (k + 1)` on the ball
  set F : ℕ → ℂ → ℂ := fun k z => L (g^[k] z) / (n : ℂ) ^ (k + 1) with hF
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hsum : Summable fun k : ℕ => ((n : ℝ) ^ (k + 1))⁻¹ := by
    have := (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hn1)).mul_right
      ((n : ℝ)⁻¹)
    simpa only [pow_succ, mul_inv, inv_pow] using this
  have hFle : ∀ k, ∀ z ∈ ball (0 : ℂ) r, ‖F k z‖ ≤ ((n : ℝ) ^ (k + 1))⁻¹ := by
    intro k z hz
    rw [hF, norm_div, norm_pow, Complex.norm_natCast, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (hball _ (hmaps.iterate k hz)).2.2.2.2.le
  have hLd : DifferentiableOn ℂ L (ball (0 : ℂ) r) := fun z hz =>
    (hball z hz).2.2.2.1.differentiableWithinAt
  have hFd : ∀ k, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) := fun k =>
    (hLd.comp (DifferentiableOn.iterate (fun z hz => (hball z hz).1.differentiableWithinAt)
      hmaps k) (hmaps.iterate k)).div_const _
  have hg0 : g 0 = 0 := by simpa [zero_pow (by omega : n ≠ 0)] using hgu.self_of_nhds
  refine ⟨fun z => ∑' k, F k z, r, hr,
    Complex.differentiableOn_tsum_of_summable_norm hsum hFd isOpen_ball hFle,
    by simp [hF, hL, Function.iterate_fixed hg0, div_self ha], fun z hz =>
      ⟨(hball z hz).2.1, (hball z hz).2.2.1, tsum_iterate_comp_div_pow (by omega)
        (hsum.of_norm_bounded fun k => hFle k z hz)⟩⟩

/-- **Böttcher coordinates with prescribed derivative.** Let `g z = zⁿ u z` near `0`, with
`n ≥ 2` and `u` holomorphic at `0`. For every `c` with `c ^ (n - 1) = u 0` there is a function
`φ`, holomorphic at `0` with `φ 0 = 0` and `φ'(0) = c`, such that `φ (g z) = (φ z) ^ n` for all
`z` near `0`. When `u 0 ≠ 0`, so that `c ≠ 0`, `φ` is a local coordinate conjugating `g` to
`w ↦ wⁿ`. -/
theorem exists_boettcher_coordinate_of_eventually_eq_pow_mul {u : ℂ → ℂ} (hn : 2 ≤ n)
    (hu : AnalyticAt ℂ u 0) (hgu : ∀ᶠ z in 𝓝 0, g z = z ^ n * u z) {c : ℂ}
    (hc : c ^ (n - 1) = u 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = c ∧
      ∀ᶠ z in 𝓝 0, φ (g z) = φ z ^ n := by
  have hn0 : n ≠ 0 := by omega
  by_cases ha : u 0 = 0
  · -- the degenerate case `c = 0`: the zero function
    have hc0 : c = 0 := pow_eq_zero_iff (by omega) |>.1 (hc.trans ha)
    exact ⟨fun _ => 0, analyticAt_const, rfl, by simp [hc0],
      Eventually.of_forall fun z => by simp [zero_pow hn0]⟩
  obtain ⟨S, r, hr, hSd, hS0, hball⟩ := exists_ball_differentiableOn_tsum hn hu ha hgu
  have hball0 : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  -- `φ z = c z exp (S z)`
  refine ⟨fun z => c * z * Complex.exp (S z), ?_, by simp, ?_,
    Filter.mem_of_superset hball0 fun z hz => ?_⟩
  · exact (((differentiableOn_const c).mul differentiableOn_id).mul hSd.cexp).analyticAt hball0
  · have h : HasDerivAt (fun z => c * z * Complex.exp (S z))
        (c * 1 * Complex.exp (S 0) + c * 0 * (Complex.exp (S 0) * deriv S 0)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul c).mul ((hSd.differentiableAt hball0).hasDerivAt.cexp)
    rw [h.deriv, hS0]
    simp
  · -- `S (g z) = n S z - L z`, `exp (L z) = u z / u 0` and `c ^ n = c u 0`
    obtain ⟨hgz, huz, hSg⟩ := hball z hz
    have hcn : c ^ n = c * u 0 := by
      rw [← hc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hexpL : Complex.exp (Complex.log (u z / u 0)) = u z / u 0 :=
      Complex.exp_log (div_ne_zero huz ha)
    simp only [mem_ofPred_eq]
    rw [hSg, Complex.exp_sub, hexpL, Complex.exp_natCast_mul, hgz, mul_pow, mul_pow, hcn]
    field_simp

/-- **Böttcher's theorem.** A germ `g` vanishing to order `n ≥ 2` at `0` (so holomorphic there),
that is `g z = a zⁿ + a_{n+1} z^{n+1} + ⋯` with `a ≠ 0`, is conjugate near `0` to `w ↦ wⁿ`:
there is a coordinate `φ`, holomorphic at `0` with `φ 0 = 0` and `φ'(0) ≠ 0`, such that
`φ (g z) = (φ z) ^ n` for all `z` near `0`. -/
theorem exists_boettcher_coordinate (hn : 2 ≤ n) (hord : analyticOrderAt g 0 = n) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, φ (g z) = φ z ^ n := by
  -- a function that is not analytic at `0` has order `0` there
  have hg : AnalyticAt ℂ g 0 := by
    by_contra hg
    rw [analyticOrderAt_of_not_analyticAt hg] at hord
    exact (by omega : n ≠ 0) (by exact_mod_cast hord.symm)
  obtain ⟨u, hu, hu0, hgu⟩ := hg.analyticOrderAt_eq_natCast.1 hord
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) (by omega : 0 < n - 1)
  obtain ⟨φ, hφ, hφ0, hφ', hφg⟩ := exists_boettcher_coordinate_of_eventually_eq_pow_mul hn hu
    (hgu.mono fun z hz => by simpa using hz) hc
  refine ⟨φ, hφ, hφ0, ?_, hφg⟩
  rintro h
  rw [hφ'] at h
  exact hu0 (hc ▸ by simp [h, zero_pow (by omega : n - 1 ≠ 0)])

/-- Differentiating `φ (g z) = (φ z) ^ n` at the fixed point `0` of `g` gives
`φ'(0) g'(0) = n φ(0) ^ (n - 1) φ'(0)`. -/
private lemma deriv_mul_deriv_eq_of_comp_eq_pow (hg0 : g 0 = 0) (hg : DifferentiableAt ℂ g 0)
    {φ : ℂ → ℂ} (hφ : DifferentiableAt ℂ φ 0) (hφg : ∀ᶠ z in 𝓝 0, φ (g z) = φ z ^ n) :
    deriv φ 0 * deriv g 0 = n * φ 0 ^ (n - 1) * deriv φ 0 := by
  have hφg0 : HasDerivAt φ (deriv φ 0) (g 0) := by
    rw [hg0]
    exact hφ.hasDerivAt
  exact (hφg0.comp 0 hg.hasDerivAt).unique ((hφ.hasDerivAt.pow n).congr_of_eventuallyEq hφg)

/-- The quotient of two solutions of `φ (g z) = (φ z) ^ n`: if `φ` and `ψ` are holomorphic at
`0`, vanish there with nonzero derivative, and both satisfy the functional equation, then
`ψ = q φ` near `0` for a function `q`, holomorphic at `0` with `q 0 ≠ 0`, satisfying
`q (g z) = (q z) ^ n` near `0`. -/
private lemma exists_analyticAt_eventually_eq_mul_of_comp_eq_pow (hg0 : g 0 = 0)
    (hg : ContinuousAt g 0) {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    (hφ' : deriv φ 0 ≠ 0) (hφg : ∀ᶠ z in 𝓝 0, φ (g z) = φ z ^ n) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = 0) (hψ' : deriv ψ 0 ≠ 0) (hψg : ∀ᶠ z in 𝓝 0, ψ (g z) = ψ z ^ n) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 ≠ 0 ∧ (∀ᶠ z in 𝓝 0, ψ z = q z * φ z) ∧
      ∀ᶠ z in 𝓝 0, q (g z) = q z ^ n := by
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.tendsto
  -- `q = dslope ψ 0 / dslope φ 0`
  set q : ℂ → ℂ := fun z => dslope ψ 0 z / dslope φ 0 z with hq
  have hDφ : ∀ᶠ z in 𝓝 0, dslope φ 0 z ≠ 0 :=
    (hφ.dslope 0).continuousAt.eventually_ne (by rwa [dslope_same])
  have hqan : AnalyticAt ℂ q 0 := (hψ.dslope 0).div (hφ.dslope 0) (by rwa [dslope_same])
  have hφz : ∀ z, φ z = z * dslope φ 0 z := fun z => by
    simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero hφ0 z).symm
  have hψq : ∀ᶠ z in 𝓝 0, ψ z = q z * φ z := hDφ.mono fun z hz => by
    have hψz : ψ z = z * dslope ψ 0 z := by
      simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero hψ0 z).symm
    rw [hq, hφz z, hψz]
    field_simp
  -- the functional equation of `q`, first off `0`, where `φ z ≠ 0`, then at `0` by continuity
  have hqg' : (fun z => q (g z)) =ᶠ[𝓝[≠] 0] fun z => q z ^ n := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hDφ.and <| hψq.and <| hφg.and <|
      hψg.and <| hgt.eventually hψq), self_mem_nhdsWithin]
      with z ⟨hD, hψz, hφgz, hψgz, hψgq⟩ hz0
    have hφne : φ z ^ n ≠ 0 := pow_ne_zero n (by rw [hφz z]; exact mul_ne_zero hz0 hD)
    apply mul_right_cancel₀ hφne
    rw [← hφgz, ← hψgq, hψgz, hψz, mul_pow, hφgz]
  refine ⟨q, hqan, by simp [hq, dslope_same, hφ', hψ'], hψq, ?_⟩
  exact ((hqan.continuousAt.comp_of_eq hg hg0).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hqan.continuousAt.pow n)).1 hqg'

/-- If `q` is continuous at an attracting fixed point `0` of `g` and `q (g z) = (q z) ^ n` near
`0` for some `n ≥ 2`, then `‖q z‖ ≤ 1` near `0`: otherwise `‖q (g^[k] z)‖ = ‖q z‖ ^ (n ^ k)`
would tend to infinity instead of to `‖q 0‖`. -/
private lemma eventually_norm_le_one_of_comp_eq_pow (hn : 2 ≤ n) (hg0 : g 0 = 0)
    (hg : DifferentiableAt ℂ g 0) (hg' : ‖deriv g 0‖ < 1) {q : ℂ → ℂ} (hq : ContinuousAt q 0)
    (hqg : ∀ᶠ z in 𝓝 0, q (g z) = q z ^ n) : ∀ᶠ z in 𝓝 0, ‖q z‖ ≤ 1 := by
  obtain ⟨c, hgc, hc1⟩ := exists_between hg'
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hgc.le
  obtain ⟨r, hr, hrs, hmaps, hiter⟩ :=
    exists_ball_mapsTo_norm_iterate_le hg0 hg hgc hc1.le hqg
  refine Filter.mem_of_superset (ball_mem_nhds 0 hr) fun z hz => ?_
  rw [mem_ofPred_eq]
  have hpow : ∀ k : ℕ, q (g^[k] z) = q z ^ (n ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hrs (hmaps.iterate k hz), ih, ← pow_mul, pow_succ]
  have horb : Tendsto (fun k => g^[k] z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => hiter z hz k) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖z‖
  have hlim : Tendsto (fun k : ℕ => ‖q z‖ ^ (n ^ k)) atTop (𝓝 ‖q 0‖) := by
    simpa only [Function.comp_def, hpow, norm_pow] using (hq.tendsto.comp horb).norm
  by_contra! h
  exact not_tendsto_nhds_of_tendsto_atTop ((tendsto_pow_atTop_atTop_of_one_lt h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < n))) _ hlim

/-- **Uniqueness of the Böttcher coordinate.** Let `g` fix `0` and be differentiable at `0`, let
`n ≥ 2`, and let `φ` be holomorphic at `0` with `φ 0 = 0`, `φ'(0) ≠ 0` and
`φ (g z) = (φ z) ^ n` for all `z` near `0`. Every `ψ` holomorphic at `0` with `ψ'(0) ≠ 0` and
`ψ (g z) = (ψ z) ^ n` near `0` is `ζ φ` near `0` for a constant `ζ` with `ζ ^ (n - 1) = 1`. In
particular two Böttcher coordinates of `g` differ by an `(n - 1)`-st root of unity. -/
theorem exists_pow_eq_one_and_eventuallyEq_const_mul_of_comp_eq_pow (hn : 2 ≤ n)
    (hg0 : g 0 = 0) (hg : DifferentiableAt ℂ g 0) {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = 0) (hφ' : deriv φ 0 ≠ 0) (hφg : ∀ᶠ z in 𝓝 0, φ (g z) = φ z ^ n)
    (hψ : AnalyticAt ℂ ψ 0) (hψ' : deriv ψ 0 ≠ 0) (hψg : ∀ᶠ z in 𝓝 0, ψ (g z) = ψ z ^ n) :
    ∃ ζ : ℂ, ζ ^ (n - 1) = 1 ∧ ψ =ᶠ[𝓝 0] fun z => ζ * φ z := by
  -- differentiating the functional equations at `0`: `g'(0) = 0`, and then `ψ 0 = 0`
  have hg'0 : deriv g 0 = 0 := by
    have h := deriv_mul_deriv_eq_of_comp_eq_pow hg0 hg hφ.differentiableAt hφg
    rw [hφ0, zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hφ'
  have hψ0 : ψ 0 = 0 := by
    have h := deriv_mul_deriv_eq_of_comp_eq_pow hg0 hg hψ.differentiableAt hψg
    rw [hg'0, mul_zero, eq_comm] at h
    simp only [mul_eq_zero, Nat.cast_eq_zero, pow_eq_zero_iff', hψ', or_false] at h
    exact (h.resolve_left (by omega)).1
  obtain ⟨q, hqan, hq0, hψq, hqg⟩ := exists_analyticAt_eventually_eq_mul_of_comp_eq_pow hg0
    hg.continuousAt hφ hφ0 hφ' hφg hψ hψ0 hψ' hψg
  -- at `0` the functional equation reads `q 0 = q 0 ^ n`, so `q 0 ^ (n - 1) = 1`
  have hq1 : q 0 ^ (n - 1) = 1 := by
    have h := hqg.self_of_nhds
    rw [hg0, ← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ] at h
    exact (mul_eq_right₀ hq0).1 h.symm
  have hqn : ‖q 0‖ = 1 := (pow_eq_one_iff_of_nonneg (n := n - 1) (norm_nonneg _) (by omega)).1
    (by rw [← norm_pow, hq1, norm_one])
  have hg' : ‖deriv g 0‖ < 1 := by simp [hg'0]
  -- `‖q‖` has a local maximum at `0`, so `q` is constant near `0`
  have hconst : ∀ᶠ z in 𝓝 0, q z = q 0 :=
    Complex.eventually_eq_of_isLocalMax_norm
      (hqan.eventually_analyticAt.mono fun z hz => hz.differentiableAt)
      ((eventually_norm_le_one_of_comp_eq_pow hn hg0 hg hg' hqan.continuousAt hqg).mono
        fun z hz => by rwa [Function.comp_apply, Function.comp_apply, hqn])
  exact ⟨q 0, hq1, (hψq.and hconst).mono fun z ⟨h1, h2⟩ => by rw [h1, h2]⟩

end TauCeti
