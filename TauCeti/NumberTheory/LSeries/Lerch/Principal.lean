/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.NumberTheory.LSeries.Lerch.Differential
public import TauCeti.NumberTheory.LSeries.Lerch.Integral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# The principal branch of the Lerch transcendent

The Lerch series `TauCeti.lerchSeries z s c = ∑ zⁿ exp (-s log (n + c))` converges for every `s` on
`‖z‖ < 1`, and on `‖z‖ = 1` absolutely only for `1 < re s`. The principal integral
`TauCeti.lerchIntegral (s, z, c)` extends it across `z ∈ ℂ \ [1, ∞)` only for `0 < re s` and
`0 < re c`. This file removes both restrictions on the principal sheet.

* In `s`, the lowering relation `(z ∂_z + c) Φ(z, s, c) = Φ(z, s - 1, c)` expresses `Φ` at `s`
  through `Φ` at `s + M`; choosing `M` with `0 < re (s + M)` and applying the operator
  `TauCeti.shiftedEulerOp c` `M` times to the principal integral continues `Φ` to every `s`.
* In `c`, separating the first `N` terms,
  `Φ(z, s, c) = ∑_{j < N} zʲ exp (-s log (j + c)) + z ^ N Φ(z, s, c + N)`, continues `Φ` from
  `0 < re c` to every `c ∈ Complex.slitPlane`, with the principal logarithms of the `j + c`.

The result `TauCeti.lerchPrincipal` is jointly analytic in `(s, z, c)` on
`TauCeti.lerchPrincipalDomain = {p | 1 - p.2.1 ∈ Complex.slitPlane ∧ p.2.2 ∈ Complex.slitPlane}`.
Its value does not depend on the choice of `M` and `N`, because every such choice is analytic in
`z` on the connected cut plane and agrees with the series on the unit disc. The same identity
theorem argument transports the shift, lowering and raising relations, the Lerch partial
differential equation and the rational values at `s = -m` from the disc to the whole domain.

## Main declarations

* `TauCeti.lerchPrincipal`, `TauCeti.lerchPrincipalDomain`: the principal branch and its domain.
* `TauCeti.lerchPrincipal_eq_sum_range_add_pow_mul_iterate`: the construction formula, valid for
  every admissible number of lowering steps and shifts.
* `TauCeti.analyticOnNhd_lerchPrincipal`: joint analyticity on `lerchPrincipalDomain`.
* `TauCeti.lerchPrincipal_eq_lerchSeries`, `TauCeti.lerchPrincipal_eq_lerchIntegral`: agreement
  with the series on `‖z‖ < 1` and with the integral on `0 < re s`, `0 < re c`;
  `TauCeti.lerchPrincipal_eq_lerchSeries_of_norm_le_one`: agreement with the series on the closed
  disc off `[1, ∞)` for `1 < re s`.
* `TauCeti.eqOn_lerchPrincipal`: uniqueness among functions analytic on `lerchPrincipalDomain`
  that agree with the series on `lerchSeriesDomain`.
* `TauCeti.lerchPrincipal_eq_exp_add_mul_add_one_right`,
  `TauCeti.mul_deriv_lerchPrincipal_middle_add_mul`, `TauCeti.hasDerivAt_lerchPrincipal_right`,
  `TauCeti.mul_deriv_deriv_lerchPrincipal_right_add_mul`: the shift, lowering and raising
  relations and the Lerch partial differential equation for every `s`.
* `TauCeti.lerchPrincipal_neg_nat_left_eq_div`: `Φ(z, -m, c)` is the rational function
  `(shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1)` on the whole domain.
* `TauCeti.lerchZetaPrincipal`: the principal Lerch zeta function
  `L(s, a, c) = Φ(e^{2πia}, s, c)`, jointly analytic when `e^{2πia} ∉ [1, ∞)` and
  `c ∈ Complex.slitPlane` (`TauCeti.analyticAt_lerchZetaPrincipal`), and equal to the Lerch series
  `TauCeti.lerchZeta s a c` when `0 < im a` (`TauCeti.lerchZetaPrincipal_eq_lerchZeta_of_im_pos`)
  and on the real axis off the integers when `1 < re s`
  (`TauCeti.lerchZetaPrincipal_eq_lerchZeta`).

## References

* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function II. Analytic continuation*, Forum Math.
  24 (2012), 49–84, Lemma 4.4 and Theorem 4.5, (4.28)–(4.34) (finite shifts in `c`), and
  Theorem 5.1 (continuation in `s`).
* J. C. Lagarias and W.-C. W. Li, *The Lerch zeta function III. Polylogarithms and special values*,
  Res. Math. Sci. 3 (2016), Theorem 2.3 (2.3) (lowering relation) and Theorem 5.1 (5.2)–(5.5)
  (values at nonpositive integers).
-/

public section

open Filter Function Metric Set Topology

namespace TauCeti

/-! ### Auxiliary constructions -/

/-- A natural number `n` with `0 < re (x + n)`. -/
private noncomputable def reIndex (x : ℂ) : ℕ := ⌊-x.re⌋₊ + 1

private theorem re_add_reIndex_pos (x : ℂ) : 0 < (x + reIndex x).re := by
  have h := Nat.lt_floor_add_one (-x.re)
  simp only [reIndex, Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
    Complex.one_re]
  linarith

/-! ### Lowering the principal integral in `s` -/

/-- The `M`-fold lowering `(z ∂_z + c)^M` of the principal integral at `s + M`. -/
private noncomputable def lowered (M : ℕ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (shiftedEulerOp p.2.2)^[M] (fun w => lerchIntegral (p.1 + M, w, p.2.2)) p.2.1

private theorem analyticAt_lowered {M : ℕ} {s z c : ℂ} (hs : 0 < (s + M).re)
    (hz : 1 - z ∈ Complex.slitPlane) (hc : 0 < c.re) : AnalyticAt ℂ (lowered M) (s, z, c) := by
  let φ : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun p => (p.1 + M, p.2)
  have hφ : AnalyticOnNhd ℂ φ univ := fun p _ =>
    (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  exact analyticOnNhd_iterate_shiftedEulerOp (isOpen_lerchIntegralDomain.preimage (by fun_prop))
    (F := fun p => lerchIntegral (p.1 + M, p.2.1, p.2.2))
    (fun p hp => (analyticOnNhd_lerchIntegral (φ p) hp).comp (hφ p trivial)) M (s, z, c)
    (mem_lerchIntegralDomain.mpr ⟨hs, hz, hc⟩)

private theorem lowered_eq_lerchSeries {M : ℕ} {s z c : ℂ} (hs : 0 < (s + M).re)
    (hz : ‖z‖ < 1) (hc : 0 < c.re) : lowered M (s, z, c) = lerchSeries z s c := by
  have hloc : (fun w => lerchIntegral (s + M, w, c)) =ᶠ[𝓝 z] fun w => lerchSeries w (s + M) c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact lerchIntegral_eq_lerchSeries hs (mem_ball_zero_iff.mp hw) hc
  dsimp only [lowered]
  rw [(hloc.iterate_shiftedEulerOp c M).eq_of_nhds]
  exact iterate_shiftedEulerOp_lerchSeries M hz s
    (natCast_add_ne_zero_of_mem_slitPlane (Complex.mem_slitPlane_iff.mpr (Or.inl hc)))

/-- The continuation of the principal integral to every `s`, on `0 < re c`. -/
private noncomputable def lerchLowered (p : ℂ × ℂ × ℂ) : ℂ :=
  lowered (reIndex p.1) p

/-- The lowerings by any admissible number `M` of steps agree. -/
private theorem lowered_eq_lerchLowered {M : ℕ} {s z c : ℂ} (hs : 0 < (s + M).re)
    (hz : 1 - z ∈ Complex.slitPlane) (hc : 0 < c.re) :
    lowered M (s, z, c) = lerchLowered (s, z, c) :=
  Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball (f := fun w => lowered M (s, w, c))
    (g := fun w => lowered (reIndex s) (s, w, c))
    (fun w hw => (analyticAt_lowered hs hw hc).curry_right.curry_left)
    (fun w hw => (analyticAt_lowered (re_add_reIndex_pos s) hw hc).curry_right.curry_left)
    (fun w hw => by
      simp only [mem_ball_zero_iff] at hw ⊢
      rw [lowered_eq_lerchSeries hs hw hc, lowered_eq_lerchSeries (re_add_reIndex_pos s) hw hc])
    hz

private theorem analyticAt_lerchLowered {s z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : 0 < c.re) : AnalyticAt ℂ lerchLowered (s, z, c) := by
  set M := reIndex s
  have hmem : (s + M, z, c) ∈ lerchIntegralDomain :=
    mem_lerchIntegralDomain.mpr ⟨re_add_reIndex_pos s, hz, hc⟩
  refine (analyticAt_lowered (re_add_reIndex_pos s) hz hc).congr ?_
  filter_upwards [(isOpen_lerchIntegralDomain.preimage
    (by fun_prop : Continuous fun p : ℂ × ℂ × ℂ => (p.1 + M, p.2))).mem_nhds hmem] with p hp
  obtain ⟨hs, hz, hc⟩ := mem_lerchIntegralDomain.mp hp
  exact lowered_eq_lerchLowered hs hz hc

private theorem lerchLowered_eq_lerchSeries {s z c : ℂ} (hz : ‖z‖ < 1) (hc : 0 < c.re) :
    lerchLowered (s, z, c) = lerchSeries z s c :=
  lowered_eq_lerchSeries (re_add_reIndex_pos s) hz hc

/-! ### The principal branch -/

/-- The domain `{p | 1 - p.2.1 ∈ Complex.slitPlane ∧ p.2.2 ∈ Complex.slitPlane}` of the principal
branch of the Lerch transcendent in coordinates `(s, z, c)`: every `s`, the cut plane
`z ∈ ℂ \ [1, ∞)` and the slit plane `c ∈ ℂ \ (-∞, 0]`. -/
def lerchPrincipalDomain : Set (ℂ × ℂ × ℂ) :=
  {p : ℂ × ℂ × ℂ | 1 - p.2.1 ∈ Complex.slitPlane ∧ p.2.2 ∈ Complex.slitPlane}

/-- Defining set expression for `lerchPrincipalDomain`. -/
theorem lerchPrincipalDomain_def :
    lerchPrincipalDomain =
      {p : ℂ × ℂ × ℂ | 1 - p.2.1 ∈ Complex.slitPlane ∧ p.2.2 ∈ Complex.slitPlane} := by
  rfl

/-- Membership characterization for `lerchPrincipalDomain`. -/
@[simp]
theorem mem_lerchPrincipalDomain {p : ℂ × ℂ × ℂ} :
    p ∈ lerchPrincipalDomain ↔ 1 - p.2.1 ∈ Complex.slitPlane ∧ p.2.2 ∈ Complex.slitPlane := by
  rfl

/-- `lerchPrincipalDomain` is open. -/
theorem isOpen_lerchPrincipalDomain : IsOpen lerchPrincipalDomain := by
  rw [lerchPrincipalDomain_def]
  exact (Complex.isOpen_setOf_one_sub_mem_slitPlane.preimage
    (continuous_fst.comp continuous_snd)).inter
      (Complex.isOpen_slitPlane.preimage (continuous_snd.comp continuous_snd))

/-- The principal branch `Φ(z, s, c)` of the Lerch transcendent in coordinates
`p = (s, z, c) : ℂ × ℂ × ℂ`, on `lerchPrincipalDomain`. With `N` and `M` natural numbers such that
`0 < re (c + N)` and `0 < re (s + M)`, it is
`∑_{j < N} zʲ exp (-s log (j + c)) + z ^ N (z ∂_z + c + N)^M lerchIntegral (s + M, z, c + N)`;
see `lerchPrincipal_eq_sum_range_add_pow_mul_iterate`. It agrees with `lerchSeries z s c` on
`‖z‖ < 1` and with `lerchIntegral (s, z, c)` on `0 < re s`, `0 < re c`. Outside
`lerchPrincipalDomain` its value is not meaningful. -/
noncomputable def lerchPrincipal (p : ℂ × ℂ × ℂ) : ℂ :=
  (∑ j ∈ Finset.range (reIndex p.2.2),
      p.2.1 ^ j * Complex.exp (-p.1 * Complex.log (j + p.2.2))) +
    p.2.1 ^ reIndex p.2.2 * lerchLowered (p.1, p.2.1, p.2.2 + reIndex p.2.2)

/-- The shifted form of `lerchPrincipal` with an arbitrary admissible number `N` of shifts. -/
private noncomputable def shifted (N : ℕ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (∑ j ∈ Finset.range N, p.2.1 ^ j * Complex.exp (-p.1 * Complex.log (j + p.2.2))) +
    p.2.1 ^ N * lerchLowered (p.1, p.2.1, p.2.2 + N)

/-- `lerchPrincipal` is `shifted` with the default number `reIndex c` of shifts. -/
private theorem lerchPrincipal_eq_shifted (p : ℂ × ℂ × ℂ) :
    lerchPrincipal p = shifted (reIndex p.2.2) p := by
  rfl

private theorem analyticAt_shifted {N : ℕ} {s z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : c ∈ Complex.slitPlane) (hcN : 0 < (c + N).re) : AnalyticAt ℂ (shifted N) (s, z, c) := by
  have hL : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => lerchLowered (p.1, p.2.1, p.2.2 + N)) (s, z, c) :=
    AnalyticAt.comp (x := (s, z, c)) (analyticAt_lerchLowered hz hcN) (analyticAt_fst.prod
        ((analyticAt_fst.comp analyticAt_snd).prod
          ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)))
  refine (Finset.analyticAt_fun_sum _ fun j _ => ((analyticAt_fst.comp analyticAt_snd).pow j).mul
    (analyticAt_fst.neg.mul ((analyticAt_const.add (analyticAt_snd.comp analyticAt_snd)).clog
      ?_)).cexp).add (((analyticAt_fst.comp analyticAt_snd).pow N).mul hL)
  exact forall_natCast_add_mem_slitPlane_iff.mpr hc j

private theorem shifted_eq_lerchSeries {N : ℕ} {s z c : ℂ} (hz : ‖z‖ < 1)
    (hcN : 0 < (c + N).re) : shifted N (s, z, c) = lerchSeries z s c := by
  dsimp only [shifted]
  rw [lerchLowered_eq_lerchSeries hz hcN]
  exact (lerchSeries_eq_sum_range_add_pow_mul_add_natCast_right
    (summable_lerchSeries_term hz s c) N).symm

private theorem shifted_eq_lerchPrincipal {N : ℕ} {s z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : c ∈ Complex.slitPlane) (hcN : 0 < (c + N).re) :
    shifted N (s, z, c) = lerchPrincipal (s, z, c) := by
  rw [lerchPrincipal_eq_shifted]
  exact Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => shifted N (s, w, c)) (g := fun w => shifted (reIndex c) (s, w, c))
    (fun w hw => (analyticAt_shifted hw hc hcN).curry_right.curry_left)
    (fun w hw => (analyticAt_shifted hw hc (re_add_reIndex_pos c)).curry_right.curry_left)
    (fun w hw => by
      simp only [mem_ball_zero_iff] at hw ⊢
      rw [shifted_eq_lerchSeries hw hcN, shifted_eq_lerchSeries hw (re_add_reIndex_pos c)]) hz

/-- Construction formula for `lerchPrincipal`: for any `N, M : ℕ` with `0 < re (c + N)` and
`0 < re (s + M)`, `Φ(z, s, c)` is the sum of the first `N` terms of the Lerch series and
`z ^ N` times the `M`-fold lowering `(z ∂_z + c + N)^M` of the principal integral at
`(s + M, z, c + N)`. -/
theorem lerchPrincipal_eq_sum_range_add_pow_mul_iterate {s z c : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) {N M : ℕ}
    (hcN : 0 < (c + N).re) (hsM : 0 < (s + M).re) :
    lerchPrincipal (s, z, c) =
      (∑ j ∈ Finset.range N, z ^ j * Complex.exp (-s * Complex.log (j + c))) +
        z ^ N * (shiftedEulerOp (c + N))^[M]
          (fun w => lerchIntegral (s + M, w, c + N)) z := by
  rw [← shifted_eq_lerchPrincipal hz hc hcN]
  dsimp only [shifted]
  rw [← lowered_eq_lerchLowered hsM hz hcN]
  dsimp only [lowered]

/-- For `0 < re c` and any `M : ℕ` with `0 < re (s + M)`, `Φ(z, s, c)` is the `M`-fold lowering
`(z ∂_z + c)^M` of the principal integral at `(s + M, z, c)`. -/
theorem lerchPrincipal_eq_iterate {s z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane) (hc : 0 < c.re)
    {M : ℕ} (hsM : 0 < (s + M).re) :
    lerchPrincipal (s, z, c) =
      (shiftedEulerOp c)^[M] (fun w => lerchIntegral (s + M, w, c)) z := by
  simpa using lerchPrincipal_eq_sum_range_add_pow_mul_iterate hz
    (Complex.mem_slitPlane_iff.mpr (Or.inl hc)) (N := 0) (by simpa using hc) hsM

/-- `lerchPrincipal` is jointly analytic in `(s, z, c)` on `lerchPrincipalDomain`. -/
theorem analyticOnNhd_lerchPrincipal : AnalyticOnNhd ℂ lerchPrincipal lerchPrincipalDomain := by
  rintro ⟨s₀, z₀, c₀⟩ hp₀
  obtain ⟨hz₀, hc₀⟩ := mem_lerchPrincipalDomain.mp hp₀
  set N := reIndex c₀
  have hN : IsOpen {p : ℂ × ℂ × ℂ | 0 < (p.2.2 + N).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_snd.comp continuous_snd).add continuous_const))
  refine (analyticAt_shifted hz₀ hc₀ (re_add_reIndex_pos c₀)).congr ?_
  filter_upwards [isOpen_lerchPrincipalDomain.mem_nhds hp₀,
    hN.mem_nhds (re_add_reIndex_pos c₀)] with p hp hpN
  exact shifted_eq_lerchPrincipal (mem_lerchPrincipalDomain.mp hp).1
    (mem_lerchPrincipalDomain.mp hp).2 hpN

/-- `lerchPrincipal` is jointly complex differentiable on `lerchPrincipalDomain`. -/
theorem differentiableOn_lerchPrincipal :
    DifferentiableOn ℂ lerchPrincipal lerchPrincipalDomain :=
  analyticOnNhd_lerchPrincipal.differentiableOn

/-- For `c ∈ Complex.slitPlane`, `z ↦ lerchPrincipal (s, z, c)` is analytic on the cut plane
`{w : ℂ | 1 - w ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_lerchPrincipal_middle (s : ℂ) {c : ℂ} (hc : c ∈ Complex.slitPlane) :
    AnalyticOnNhd ℂ (fun w => lerchPrincipal (s, w, c)) {w | 1 - w ∈ Complex.slitPlane} :=
  fun w hw => (analyticOnNhd_lerchPrincipal (s, w, c) (mem_lerchPrincipalDomain.mpr ⟨hw, hc⟩)
    ).curry_right.curry_left

/-- On the open unit disc, `lerchPrincipal (s, z, c)` is the Lerch series `lerchSeries z s c`, for
every `s` and `c`. -/
theorem lerchPrincipal_eq_lerchSeries (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (c : ℂ) :
    lerchPrincipal (s, z, c) = lerchSeries z s c := by
  rw [lerchPrincipal_eq_shifted]
  exact shifted_eq_lerchSeries hz (re_add_reIndex_pos c)

/-- On the closed unit disc off the cut `[1, ∞)`, for `1 < re s` (where the Lerch series still
converges), `lerchPrincipal (s, z, c)` is the Lerch series `lerchSeries z s c`, for every `c`. -/
theorem lerchPrincipal_eq_lerchSeries_of_norm_le_one {s z c : ℂ} (hs : 1 < s.re) (hz : ‖z‖ ≤ 1)
    (hz' : 1 - z ∈ Complex.slitPlane) : lerchPrincipal (s, z, c) = lerchSeries z s c := by
  -- `w ↦ lerchPrincipal (s, w, c)` is continuous at `z`: a polynomial plus `w ^ N` times the
  -- lowered integral, which is analytic at `z`
  have hL : ContinuousAt (fun w => lerchLowered (s, w, c + reIndex c)) z :=
    ContinuousAt.comp (g := lerchLowered)
      (analyticAt_lerchLowered hz' (re_add_reIndex_pos c)).continuousAt (by fun_prop)
  have hP : ContinuousAt (fun w => lerchPrincipal (s, w, c)) z := by
    simp only [lerchPrincipal]
    exact (continuous_finsetSum _ fun j _ =>
      (continuous_pow j).mul continuous_const).continuousAt.add
        ((continuous_pow _).continuousAt.mul hL)
  -- both sides are continuous at `z` within the open disc, where they agree
  have hcl : z ∈ closure (ball (0 : ℂ) 1) := by
    rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine tendsto_nhds_unique_of_eventuallyEq (hP.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousOn_lerchSeries_left hs c z (mem_closedBall_zero_iff.mpr hz)).tendsto.mono_left
      (nhdsWithin_mono _ ball_subset_closedBall)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact lerchPrincipal_eq_lerchSeries s (mem_ball_zero_iff.mp hw) c

/-- On `0 < re s`, `1 - z ∈ Complex.slitPlane`, `0 < re c`, `lerchPrincipal` is the principal
integral `lerchIntegral`. -/
theorem lerchPrincipal_eq_lerchIntegral {s z c : ℂ} (hs : 0 < s.re)
    (hz : 1 - z ∈ Complex.slitPlane) (hc : 0 < c.re) :
    lerchPrincipal (s, z, c) = lerchIntegral (s, z, c) := by
  simpa using lerchPrincipal_eq_iterate hz hc (M := 0) (by simpa using hs)

/-- `lerchPrincipal` is the only function analytic on `lerchPrincipalDomain` that agrees with the
Lerch series on `lerchSeriesDomain`. -/
theorem eqOn_lerchPrincipal {F : ℂ × ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F lerchPrincipalDomain)
    (hFs : ∀ p ∈ lerchSeriesDomain, F p = lerchSeries p.2.1 p.1 p.2.2) :
    EqOn F lerchPrincipal lerchPrincipalDomain := by
  rintro ⟨s, z, c⟩ hp
  obtain ⟨hz, hc⟩ := mem_lerchPrincipalDomain.mp hp
  exact Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball (f := fun w => F (s, w, c))
    (g := fun w => lerchPrincipal (s, w, c))
    (fun w hw => (hF (s, w, c) (mem_lerchPrincipalDomain.mpr ⟨hw, hc⟩)).curry_right.curry_left)
    (analyticOnNhd_lerchPrincipal_middle s hc)
    (fun w hw => by
      simp only [mem_ball_zero_iff] at hw ⊢
      rw [hFs (s, w, c) (mem_lerchSeriesDomain.mpr ⟨hw, hc⟩),
        lerchPrincipal_eq_lerchSeries s hw c]) hz

/-! ### Values and relations on the whole domain -/

/-- At `z = 0`, `lerchPrincipal (s, 0, c) = exp (-s * log c)`. -/
@[simp]
theorem lerchPrincipal_zero_middle (s c : ℂ) :
    lerchPrincipal (s, 0, c) = Complex.exp (-s * Complex.log c) := by
  rw [lerchPrincipal_eq_lerchSeries s (by simp) c, lerchSeries_zero_left]

/-- `N`-step shift identity in `c` for `lerchPrincipal`, peeling off the first `N` terms, on all of
`lerchPrincipalDomain`. -/
theorem lerchPrincipal_eq_sum_range_add_pow_mul_add_natCast_right {s z c : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) (N : ℕ) :
    lerchPrincipal (s, z, c) =
      (∑ j ∈ Finset.range N, z ^ j * Complex.exp (-s * Complex.log (j + c))) +
        z ^ N * lerchPrincipal (s, z, c + N) := by
  have hcN : c + N ∈ Complex.slitPlane := by
    simpa [add_comm] using forall_natCast_add_mem_slitPlane_iff.mpr hc N
  refine Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => lerchPrincipal (s, w, c))
    (g := fun w => (∑ j ∈ Finset.range N, w ^ j * Complex.exp (-s * Complex.log (j + c))) +
      w ^ N * lerchPrincipal (s, w, c + N))
    (analyticOnNhd_lerchPrincipal_middle s hc)
    (fun w hw => (Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_id.pow j).mul
      analyticAt_const).add ((analyticAt_id.pow N).mul
        (analyticOnNhd_lerchPrincipal_middle s hcN w hw))) (fun w hw => ?_) hz
  simp only [mem_ball_zero_iff] at hw ⊢
  rw [lerchPrincipal_eq_lerchSeries s hw c, lerchPrincipal_eq_lerchSeries s hw (c + N)]
  exact lerchSeries_eq_sum_range_add_pow_mul_add_natCast_right (summable_lerchSeries_term hw s c) N

/-- Shift identity `Φ(z, s, c) = exp (-s * log c) + z * Φ(z, s, c + 1)` for `lerchPrincipal` on all
of `lerchPrincipalDomain`. -/
theorem lerchPrincipal_eq_exp_add_mul_add_one_right {s z c : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) :
    lerchPrincipal (s, z, c) =
      Complex.exp (-s * Complex.log c) + z * lerchPrincipal (s, z, c + 1) := by
  simpa using lerchPrincipal_eq_sum_range_add_pow_mul_add_natCast_right (s := s) hz hc 1

/-- Lowering relation `(z ∂_z + c) Φ(z, s, c) = Φ(z, s - 1, c)` for `lerchPrincipal`, for every `s`
and every `(z, c)` with `1 - z ∈ Complex.slitPlane` and `c ∈ Complex.slitPlane`. -/
theorem mul_deriv_lerchPrincipal_middle_add_mul (s : ℂ) {z c : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) :
    z * deriv (fun w => lerchPrincipal (s, w, c)) z + c * lerchPrincipal (s, z, c) =
      lerchPrincipal (s - 1, z, c) := by
  have hF := analyticOnNhd_lerchPrincipal_middle s hc
  refine Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => w * deriv (fun u => lerchPrincipal (s, u, c)) w + c * lerchPrincipal (s, w, c))
    (g := fun w => lerchPrincipal (s - 1, w, c))
    (fun w hw => (analyticAt_id.mul (hF w hw).deriv).add (analyticAt_const.mul (hF w hw)))
    (analyticOnNhd_lerchPrincipal_middle (s - 1) hc) (fun w hw => ?_) hz
  simp only [mem_ball_zero_iff] at hw ⊢
  have hloc : (fun u => lerchPrincipal (s, u, c)) =ᶠ[𝓝 w] fun u => lerchSeries u s c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)] with u hu
    exact lerchPrincipal_eq_lerchSeries s (mem_ball_zero_iff.mp hu) c
  rw [hloc.deriv_eq, hloc.eq_of_nhds, lerchPrincipal_eq_lerchSeries (s - 1) hw c]
  exact mul_deriv_lerchSeries_left_add_mul hw s (natCast_add_ne_zero_of_mem_slitPlane hc)

/-- Raising relation `∂_c Φ(z, s, c) = -s * Φ(z, s + 1, c)` for `lerchPrincipal`, for every `s` and
every `(z, c)` with `1 - z ∈ Complex.slitPlane` and `c ∈ Complex.slitPlane`. -/
theorem hasDerivAt_lerchPrincipal_right (s : ℂ) {z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : c ∈ Complex.slitPlane) :
    HasDerivAt (fun u => lerchPrincipal (s, z, u)) (-s * lerchPrincipal (s + 1, z, c)) c := by
  let L : (ℂ × ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (0, 0, 1)
  have hd : ∀ w, 1 - w ∈ Complex.slitPlane →
      HasDerivAt (fun u => lerchPrincipal (s, w, u)) (L (fderiv ℂ lerchPrincipal (s, w, c))) c :=
    fun w hw => by
      have hline : HasDerivAt (fun u : ℂ => ((s, w, u) : ℂ × ℂ × ℂ)) (0, 0, 1) c :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
      exact (analyticOnNhd_lerchPrincipal (s, w, c) (mem_lerchPrincipalDomain.mpr ⟨hw, hc⟩)
        ).differentiableAt.hasFDerivAt.comp_hasDerivAt c hline
  refine (hd z hz).congr_deriv (Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => L (fderiv ℂ lerchPrincipal (s, w, c)))
    (g := fun w => -s * lerchPrincipal (s + 1, w, c))
    (fun w hw => L.analyticAt _ |>.comp
      ((analyticOnNhd_lerchPrincipal.fderiv (s, w, c)
        (mem_lerchPrincipalDomain.mpr ⟨hw, hc⟩)).curry_right.curry_left))
    (fun w hw => analyticAt_const.mul (analyticOnNhd_lerchPrincipal_middle (s + 1) hc w hw))
    (fun w hw => ?_) hz)
  simp only [mem_ball_zero_iff] at hw ⊢
  have hloc : (fun u => lerchPrincipal (s, w, u)) =ᶠ[𝓝 c] fun u => lerchSeries w s u :=
    Eventually.of_forall fun u => lerchPrincipal_eq_lerchSeries s hw u
  rw [← (hd w (Complex.one_sub_mem_slitPlane_of_norm_lt_one hw)).deriv, hloc.deriv_eq,
    deriv_lerchSeries_right hw s hc, lerchPrincipal_eq_lerchSeries (s + 1) hw c]

/-- Derivative form of the raising relation `∂_c Φ(z, s, c) = -s * Φ(z, s + 1, c)` for
`lerchPrincipal`. -/
theorem deriv_lerchPrincipal_right (s : ℂ) {z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : c ∈ Complex.slitPlane) :
    deriv (fun u => lerchPrincipal (s, z, u)) c = -s * lerchPrincipal (s + 1, z, c) :=
  (hasDerivAt_lerchPrincipal_right s hz hc).deriv

/-- The Lerch partial differential equation `(z ∂_z + c) ∂_c Φ(z, s, c) = -s * Φ(z, s, c)` for
`lerchPrincipal`, for every `s` and every `(z, c)` with `1 - z ∈ Complex.slitPlane` and
`c ∈ Complex.slitPlane`. -/
theorem mul_deriv_deriv_lerchPrincipal_right_add_mul (s : ℂ) {z c : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) (hc : c ∈ Complex.slitPlane) :
    z * deriv (fun w => deriv (fun u => lerchPrincipal (s, w, u)) c) z +
        c * deriv (fun u => lerchPrincipal (s, z, u)) c =
      -s * lerchPrincipal (s, z, c) := by
  have hloc : (fun w => deriv (fun u => lerchPrincipal (s, w, u)) c) =ᶠ[𝓝 z]
      fun w => -s * lerchPrincipal (s + 1, w, c) := by
    filter_upwards [Complex.isOpen_setOf_one_sub_mem_slitPlane.mem_nhds hz] with w hw
    exact deriv_lerchPrincipal_right s hw hc
  rw [hloc.deriv_eq, deriv_const_mul _
    (analyticOnNhd_lerchPrincipal_middle (s + 1) hc z hz).differentiableAt,
    deriv_lerchPrincipal_right s hz hc]
  have hlow := mul_deriv_lerchPrincipal_middle_add_mul (s + 1) hz hc
  rw [add_sub_cancel_right] at hlow
  linear_combination -s * hlow

/-- At the nonpositive integers `s = -m`, `lerchPrincipal (-m, z, c)` is the rational function
`(shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1)` on all of `lerchPrincipalDomain`. -/
theorem lerchPrincipal_neg_nat_left_eq_div (m : ℕ) {z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : c ∈ Complex.slitPlane) :
    lerchPrincipal (-(m : ℂ), z, c) =
      (shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1) := by
  refine Complex.eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => lerchPrincipal (-(m : ℂ), w, c))
    (g := fun w => (shiftedEulerianPolynomial c m).eval w / (1 - w) ^ (m + 1))
    (analyticOnNhd_lerchPrincipal_middle _ hc) (fun w hw => ?_) (fun w hw => ?_) hz
  · exact (analyticOnNhd_shiftedEulerianPolynomial_div m (w, c)
      (sub_ne_zero.mp (Complex.slitPlane_ne_zero hw)).symm).comp
        (f := fun u : ℂ => (u, c)) (analyticAt_id.prod analyticAt_const)
  · simp only [mem_ball_zero_iff] at hw ⊢
    rw [lerchPrincipal_eq_lerchSeries _ hw c]
    exact lerchSeries_neg_nat_middle_eq_div m hw (natCast_add_ne_zero_of_mem_slitPlane hc)

/-- At `s = 0`, `lerchPrincipal (0, z, c) = (1 - z)⁻¹` on all of `lerchPrincipalDomain`. -/
theorem lerchPrincipal_zero_left {z c : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hc : c ∈ Complex.slitPlane) : lerchPrincipal (0, z, c) = (1 - z)⁻¹ := by
  simpa [shiftedEulerianPolynomial_zero] using lerchPrincipal_neg_nat_left_eq_div 0 hz hc

/-! ### The principal Lerch zeta function -/

section LerchZetaPrincipal

open Complex Real

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- The principal Lerch zeta function `L(s, a, c) = Φ(e^{2πia}, s, c)`: the principal branch
`lerchPrincipal` of the Lerch transcendent at `z = e^{2πia}`. It is jointly analytic when
`e^{2πia} ∉ [1, ∞)` and `c ∈ Complex.slitPlane` (`analyticAt_lerchZetaPrincipal`), and equals the
Lerch series `lerchZeta s a c` when `0 < im a`, and on the real axis off the integers when
`1 < re s`, for every `c`. -/
noncomputable def lerchZetaPrincipal (s a c : ℂ) : ℂ :=
  lerchPrincipal (s, cexp (2 * π * I * a), c)

/-- The definition of `lerchZetaPrincipal` through `lerchPrincipal`. -/
theorem lerchZetaPrincipal_def (s a c : ℂ) :
    lerchZetaPrincipal s a c = lerchPrincipal (s, cexp (2 * π * I * a), c) := (rfl)

/-- The principal Lerch zeta function is jointly analytic in `(s, a, c)` when `0 < im a` or `re a`
is not an integer (that is, when `e^{2πia} ∉ [1, ∞)`), and `c ∈ Complex.slitPlane`. -/
theorem analyticAt_lerchZetaPrincipal {s a c : ℂ} (ha : 0 < a.im ∨ ∀ m : ℤ, a.re ≠ m)
    (hc : c ∈ slitPlane) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => lerchZetaPrincipal p.1 p.2.1 p.2.2) (s, a, c) := by
  have hφ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (p.1, cexp (2 * π * I * p.2.1), p.2.2))
      (s, a, c) := by fun_prop
  exact (analyticOnNhd_lerchPrincipal _ (mem_lerchPrincipalDomain.mpr
    ⟨one_sub_exp_two_pi_mul_I_mul_mem_slitPlane_iff.mpr ha, hc⟩)).comp_of_eq hφ rfl

/-- On the upper half-plane `0 < im a` the principal Lerch zeta function is the Lerch series. -/
theorem lerchZetaPrincipal_eq_lerchZeta_of_im_pos (s : ℂ) {a : ℂ} (ha : 0 < a.im) (c : ℂ) :
    lerchZetaPrincipal s a c = lerchZeta s a c := by
  rw [lerchZetaPrincipal_def, lerchZeta_def]
  exact lerchPrincipal_eq_lerchSeries s
    (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.mpr ha) c

/-- For `1 < re s` the principal Lerch zeta function is the Lerch series on the closed upper
half-plane `0 ≤ im a` away from the integers, for every `c`. -/
theorem lerchZetaPrincipal_eq_lerchZeta {s a : ℂ} (hs : 1 < s.re) (ha : 0 ≤ a.im)
    (ha' : ∀ m : ℤ, a ≠ m) (c : ℂ) : lerchZetaPrincipal s a c = lerchZeta s a c := by
  rcases ha.lt_or_eq with ha | ha
  · exact lerchZetaPrincipal_eq_lerchZeta_of_im_pos s ha c
  -- on the real axis `e^{2πia}` is a point of the unit circle other than `1`
  have hre (m : ℤ) : a.re ≠ m := fun h => ha' m (Complex.ext (by simpa using h) (by simp [← ha]))
  rw [lerchZetaPrincipal_def, lerchZeta_def]
  exact lerchPrincipal_eq_lerchSeries_of_norm_le_one hs
    ((TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_le_iff (t := 0)).mpr ha.le |>.trans_eq (by simp))
    (one_sub_exp_two_pi_mul_I_mul_mem_slitPlane_iff.mpr (Or.inr hre))

end LerchZetaPrincipal

end TauCeti
