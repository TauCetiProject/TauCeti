/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.FractionalIntegral
import TauCeti.Analysis.FractionalCalculus.Deriv
import TauCeti.Analysis.FractionalCalculus.RiemannLiouville.Continuity
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The Riemann–Liouville fractional derivative

The Riemann–Liouville derivative of real order `α` with base point `0` is `D^α f = D^m I^(m - α) f`
with `m = ⌊α⌋₊ + 1`, where `I^μ` is the Riemann–Liouville fractional integral
`TauCeti.fractionalIntegral` and `D^m` is the iterated derivative. The order `m - α` of the
integral is always positive, also when `α` is an integer, so that the junk value `I^0 = 0` never
enters. The definition is meant for `α ≥ 0`; for `α < 0` it reads `D^1 I^(1 - α) f`.

## Main definitions

* `TauCeti.riemannLiouvilleDeriv`: the derivative `D^α f` at a point.

## Main results

* `TauCeti.riemannLiouvilleDeriv_of_lt_one`: for `α < 1`, `D^α f = (I^(1 - α) f)'`.
* `TauCeti.riemannLiouvilleDeriv_of_neg`: for `α < 0` and `f` integrable on `(0, T]`,
  `D^α f(x) = I^(-α) f(x)` wherever the latter is continuous in `(0, T)`.
  `TauCeti.riemannLiouvilleDeriv_of_neg_of_continuousOn` gives this at every `x > 0` for `f`
  continuous on `[0, ∞)`.
* `TauCeti.riemannLiouvilleDeriv_of_not_completeSpace`: in an incomplete space `D^α f = 0`.
* `TauCeti.riemannLiouvilleDeriv_congr`, `Filter.EventuallyEq.riemannLiouvilleDeriv_eq`: at
  `x ∈ (0, T)`, `D^α f` depends only on the values of `f` on `(0, T)`, and only on their class
  almost everywhere on `(0, T]`.
* `TauCeti.riemannLiouvilleDeriv_const_smul`: `D^α` commutes with scalar multiplication.
* `TauCeti.riemannLiouvilleDeriv_sub`: `D^α` respects differences, where the two fractional
  integrals are smooth enough; `TauCeti.riemannLiouvilleDeriv_sub_of_contDiffOn` is the case of
  functions of class `C^m` on `[0, ∞)` and `α ≤ m`.
* `TauCeti.riemannLiouvilleDeriv_natCast_of_eventually_continuousAt`,
  `TauCeti.riemannLiouvilleDeriv_natCast`: at integer order `n` the operator is the iterated
  derivative, wherever `f` is continuous near the point and integrable from `0` to it; in
  particular at every `x > 0` for `f` continuous on `[0, ∞)`. No differentiability of `f` is
  assumed: both sides are the same `iteratedDeriv`, whatever its value is.
* `TauCeti.riemannLiouvilleDeriv_rpow`: the power rule
  `D^α t^β = Γ(β + 1) / Γ(β + 1 - α) x^(β - α)` for `β > -1` and `x > 0`, with `1 / Γ = 0` at the
  poles of `Γ`; `TauCeti.riemannLiouvilleDeriv_rpow_smul_const` is the rule for `t^β • c`.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, 2010, Definition 2.2 and Lemma 2.11 (p. 27), Example 2.4 (p. 28).
* R. Gorenflo, A. A. Kilbas, F. Mainardi, S. V. Rogosin, *Mittag-Leffler Functions, Related Topics
  and Applications*, Springer, 2014, (E.3.9), p. 335.
* The proof of the power rule is modelled on the one for complex order in B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), `SFIT/FractionalIntegral/RiemannLiouville.lean`
  (`riemannLiouvilleDeriv_sub_cpow`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Riemann–Liouville derivative of order `α` with base point `0`,
`D^α f = D^m I^(m - α) f` with `m = ⌊α⌋₊ + 1`. It is meant for `α ≥ 0` and evaluated at points
`x > 0`. -/
noncomputable def riemannLiouvilleDeriv (α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  iteratedDeriv (⌊α⌋₊ + 1) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) f) x

/-- The defining formula of `TauCeti.riemannLiouvilleDeriv`. -/
theorem riemannLiouvilleDeriv_def (α : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α f x =
      iteratedDeriv (⌊α⌋₊ + 1) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) f) x :=
  (rfl)

/-- In an incomplete space every Riemann–Liouville derivative is `0`. -/
theorem riemannLiouvilleDeriv_of_not_completeSpace (hE : ¬CompleteSpace E) (α : ℝ)
    (f : ℝ → E) : riemannLiouvilleDeriv α f = 0 :=
  funext fun _ ↦ by
    simp [riemannLiouvilleDeriv_def, fractionalIntegral_of_not_completeSpace hE]

/-- Below order `1` the Riemann–Liouville derivative is the derivative of `I^(1 - α) f`. -/
theorem riemannLiouvilleDeriv_of_lt_one {α : ℝ} (hα : α < 1) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α f x = deriv (fractionalIntegral (1 - α) f) x := by
  rw [riemannLiouvilleDeriv_def, Nat.floor_eq_zero.2 hα, zero_add, Nat.cast_one, iteratedDeriv_one]

/-- At `x ∈ (0, T)` the Riemann–Liouville derivative depends only on the values of the function
almost everywhere on `(0, T]`. -/
theorem _root_.Filter.EventuallyEq.riemannLiouvilleDeriv_eq {α T x : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioc 0 T)] g) (hx : x ∈ Ioo 0 T) :
    riemannLiouvilleDeriv α f x = riemannLiouvilleDeriv α g x := by
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  refine EqOn.iteratedDeriv_of_isOpen (fun y hy ↦ ?_) isOpen_Ioo _ hx
  exact fractionalIntegral_congr_ae hy.1.le
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy.2.le) h)

/-- At `x ∈ (0, T)` the Riemann–Liouville derivative depends only on the values of the function on
`(0, T)`. -/
theorem riemannLiouvilleDeriv_congr {α T x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo 0 T))
    (hx : x ∈ Ioo 0 T) : riemannLiouvilleDeriv α f x = riemannLiouvilleDeriv α g x :=
  EventuallyEq.riemannLiouvilleDeriv_eq
    ((ae_restrict_Ioc_mem_Ioo 0 T).mono fun _ hy ↦ h hy) hx

/-- The Riemann–Liouville derivative commutes with scalar multiplication. -/
theorem riemannLiouvilleDeriv_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] (α : ℝ) (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α (fun t ↦ c • f t) x = c • riemannLiouvilleDeriv α f x := by
  -- `c • ·` is additive and continuous, hence `ℝ`-linear
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  simp only [riemannLiouvilleDeriv_def, funext (fractionalIntegral_smul _ c f),
    iteratedDeriv_fun_const_smul_field]

/-- The Riemann–Liouville derivative of a difference, at a point near which the two fractional
integrals converge and where they are of class `C^(⌊α⌋₊ + 1)`. -/
theorem riemannLiouvilleDeriv_sub {α x : ℝ} {f g : ℝ → E}
    (hf : ∀ᶠ y in 𝓝 x, IntervalIntegrable
      (fun t ↦ (y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) • f t) volume 0 y)
    (hg : ∀ᶠ y in 𝓝 x, IntervalIntegrable
      (fun t ↦ (y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) • g t) volume 0 y)
    (hf' : ContDiffAt ℝ (⌊α⌋₊ + 1 : ℕ) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) f) x)
    (hg' : ContDiffAt ℝ (⌊α⌋₊ + 1 : ℕ) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) g) x) :
    riemannLiouvilleDeriv α (fun t ↦ f t - g t) x =
      riemannLiouvilleDeriv α f x - riemannLiouvilleDeriv α g x := by
  have h : fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) (fun t ↦ f t - g t) =ᶠ[𝓝 x]
      fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) f -
        fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) g := by
    filter_upwards [hf, hg] with y hfy hgy
    exact fractionalIntegral_sub hfy hgy
  simp only [riemannLiouvilleDeriv_def]
  rw [h.iteratedDeriv_eq, iteratedDeriv_sub hf' hg']

/-- At integer order `n` the Riemann–Liouville derivative is the iterated derivative at every
point `x` near which `f` is continuous, if `f` is integrable between `0` and `x`. -/
theorem riemannLiouvilleDeriv_natCast_of_eventually_continuousAt [CompleteSpace E] (n : ℕ)
    {f : ℝ → E} {x : ℝ} (hf : IntervalIntegrable f volume 0 x)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    riemannLiouvilleDeriv n f x = iteratedDeriv n f x := by
  -- by the fundamental theorem of calculus, `I^1 f` has the derivative `f` near `x`
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hc
  have hderiv : deriv (fractionalIntegral 1 f) =ᶠ[𝓝 x] f := by
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have hxy : IntervalIntegrable f volume x y :=
      ContinuousOn.intervalIntegrable fun z hz ↦ (hball z
        ((convex_ball x ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hy
          hz)).continuousWithinAt
    rw [funext (fractionalIntegral_one f)]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.trans hxy)
      (ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball hball y hy) (hball y hy)).deriv
  rw [riemannLiouvilleDeriv_def, Nat.floor_natCast, Nat.cast_add_one, add_sub_cancel_left,
    iteratedDeriv_succ', hderiv.iteratedDeriv_eq]

/-- At integer order `n` the Riemann–Liouville derivative of a function continuous on `[0, ∞)` is
its iterated derivative at every `x > 0`. No differentiability is assumed. -/
theorem riemannLiouvilleDeriv_natCast [CompleteSpace E] (n : ℕ) {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv n f x = iteratedDeriv n f x := by
  refine riemannLiouvilleDeriv_natCast_of_eventually_continuousAt n ?_ ?_
  · exact (hf.mono (uIcc_of_le hx.le ▸ Icc_subset_Ici_self)).intervalIntegrable
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hf.continuousAt (Ici_mem_nhds hy)

/-- At negative order the Riemann–Liouville derivative of an integrable function equals the
fractional integral at each interior point of continuity of that integral. -/
theorem riemannLiouvilleDeriv_of_neg {α T x : ℝ} (hα : α < 0) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T)) (hx : x ∈ Ioo 0 T)
    (hc : ContinuousAt (fractionalIntegral (-α) f) x) :
    riemannLiouvilleDeriv α f x = fractionalIntegral (-α) f x := by
  rw [riemannLiouvilleDeriv_of_lt_one (hα.trans zero_lt_one), sub_eq_neg_add]
  exact (hasStrictDerivAt_fractionalIntegral_add_one (neg_pos.2 hα) hf hx hc).hasDerivAt.deriv

/-- For a function continuous on `[0, ∞)`, the negative-order identity holds at every `x > 0`. -/
theorem riemannLiouvilleDeriv_of_neg_of_continuousOn {α : ℝ} (hα : α < 0) {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv α f x = fractionalIntegral (-α) f x := by
  have h : ContinuousOn f (Icc 0 (x + 1)) := hf.mono Icc_subset_Ici_self
  exact riemannLiouvilleDeriv_of_neg hα (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ⟨hx, lt_add_one x⟩ ((continuousOn_fractionalIntegral (neg_pos.2 hα).le h).continuousAt
      (Icc_mem_nhds hx (lt_add_one x)))

/-- The Riemann–Liouville derivative of order `α ≤ m` respects differences of functions of class
`C^m` on `[0, ∞)`, at every `x > 0`. -/
theorem riemannLiouvilleDeriv_sub_of_contDiffOn {α : ℝ} {m : ℕ} (hα : α ≤ m)
    {f g : ℝ → E} (hf : ContDiffOn ℝ m f (Ici 0))
    (hg : ContDiffOn ℝ m g (Ici 0)) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv α (fun t ↦ f t - g t) x =
      riemannLiouvilleDeriv α f x - riemannLiouvilleDeriv α g x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [riemannLiouvilleDeriv_of_not_completeSpace hE]
  rcases hα.eq_or_lt with rfl | hα
  · rw [riemannLiouvilleDeriv_natCast _ hf.continuousOn hx,
      riemannLiouvilleDeriv_natCast _ hg.continuousOn hx,
      riemannLiouvilleDeriv_natCast _ (hf.continuousOn.fun_sub hg.continuousOn) hx,
      iteratedDeriv_fun_sub (hf.contDiffAt (Ici_mem_nhds hx)) (hg.contDiffAt (Ici_mem_nhds hx))]
  have hμ : 0 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α := by
    rw [Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  obtain _ | n := m
  · have ha : α < 0 := by simpa using hα
    rw [riemannLiouvilleDeriv_of_neg_of_continuousOn ha
        (hf.continuousOn.fun_sub hg.continuousOn) hx,
      riemannLiouvilleDeriv_of_neg_of_continuousOn ha hf.continuousOn hx,
      riemannLiouvilleDeriv_of_neg_of_continuousOn ha hg.continuousOn hx]
    have hk := intervalIntegrable_sub_rpow (by linarith : -1 < -α - 1) 0 x
    have hs : uIcc 0 x ⊆ Ici 0 := uIcc_of_le hx.le ▸ Icc_subset_Ici_self
    exact fractionalIntegral_sub (hk.smul_continuousOn (hf.continuousOn.mono hs))
      (hk.smul_continuousOn (hg.continuousOn.mono hs))
  have hfloor : ⌊α⌋₊ + 1 ≤ n + 1 := (Nat.floor_lt' n.succ_ne_zero).2 hα
  have hint {h : ℝ → E} (hh : ContDiffOn ℝ (n + 1 : ℕ) h (Ici 0)) :
      ∀ᶠ y in 𝓝 x, IntervalIntegrable
        (fun t ↦ (y - t) ^ (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α - 1) • h t) volume 0 y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    refine (intervalIntegrable_sub_rpow (by linarith) 0 y).smul_continuousOn
      (hh.continuousOn.mono ?_)
    rw [uIcc_of_le (le_of_lt hy)]
    exact Icc_subset_Ici_self
  have hdiff {h : ℝ → E} (hh : ContDiffOn ℝ (n + 1 : ℕ) h (Ici 0)) :
      ContDiffAt ℝ (⌊α⌋₊ + 1 : ℕ) (fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) h) x :=
    (contDiffOn_fractionalIntegral (n := (⌊α⌋₊ + 1 : ℕ)) hμ.le
      (hh.of_le (mod_cast hfloor))).contDiffAt (Ioi_mem_nhds hx)
  exact riemannLiouvilleDeriv_sub (hint hf) (hint hg) (hdiff hf) (hdiff hg)

/-- **Power rule** for the Riemann–Liouville derivative:
`D^α t^β = Γ(β + 1) / Γ(β + 1 - α) x^(β - α)` for `β > -1` and `x > 0`. The reciprocal Gamma
function is `0` at the poles of `Γ`, so the derivative vanishes when `β + 1 - α` is a nonpositive
integer. -/
theorem riemannLiouvilleDeriv_rpow {α β : ℝ} (hβ : -1 < β) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv α (fun t : ℝ ↦ t ^ β) x =
      Real.Gamma (β + 1) * (Real.Gamma (β + 1 - α))⁻¹ * x ^ (β - α) := by
  set m : ℕ := ⌊α⌋₊ + 1 with hm
  have hμ : 0 < (m : ℝ) - α := by
    rw [hm, Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  have hI : EqOn (fractionalIntegral ((m : ℝ) - α) fun t ↦ t ^ β)
      (fun y ↦ Real.Gamma (β + 1) / Real.Gamma (β + (m - α) + 1) * y ^ (β + (m - α))) (Ioi 0) :=
    fun y hy ↦ fractionalIntegral_rpow hμ hβ hy
  -- the falling factorial from the `m` derivatives shifts the reciprocal Gamma function
  have hΓ := Real.inv_Gamma_sub_natCast (β + (m - α) + 1) m
  rw [add_sub_cancel_right, show β + (m - α) + 1 - m = β + 1 - α by ring] at hΓ
  rw [riemannLiouvilleDeriv_def, hI.iteratedDeriv_of_isOpen isOpen_Ioi m hx,
    iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, hΓ,
    show β + (m - α) - m = β - α by ring]
  ring

/-- The power rule for `t^β` times a constant vector:
`D^α (t^β • c) = (Γ(β + 1) / Γ(β + 1 - α) x^(β - α)) • c` for `β > -1` and `x > 0`. -/
theorem riemannLiouvilleDeriv_rpow_smul_const [CompleteSpace E] {α β : ℝ} (hβ : -1 < β) {x : ℝ}
    (hx : 0 < x) (c : E) :
    riemannLiouvilleDeriv α (fun t : ℝ ↦ t ^ β • c) x =
      (Real.Gamma (β + 1) * (Real.Gamma (β + 1 - α))⁻¹ * x ^ (β - α)) • c := by
  have hμ : 0 < ((⌊α⌋₊ + 1 : ℕ) : ℝ) - α := by
    rw [Nat.cast_add_one]
    exact sub_pos.2 (Nat.lt_floor_add_one α)
  have hI : fractionalIntegral (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) (fun t : ℝ ↦ t ^ β) =ᶠ[𝓝 x] fun y ↦
      Real.Gamma (β + 1) / Real.Gamma (β + (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α) + 1) *
        y ^ (β + (((⌊α⌋₊ + 1 : ℕ) : ℝ) - α)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact fractionalIntegral_rpow hμ hβ hy
  rw [← riemannLiouvilleDeriv_rpow hβ hx, riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
    funext (fractionalIntegral_smul_const _ (fun t : ℝ ↦ t ^ β) c)]
  exact iteratedDeriv_smul_const
    ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).congr_of_eventuallyEq hI) c

end TauCeti
