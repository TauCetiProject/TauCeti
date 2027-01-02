/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Holomorphic branches of `log` and of `n`-th roots on a simply connected domain

Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` produces a **continuous** branch of `log ∘ g`
on a simply connected open set. The Riemann-mapping argument needs a **holomorphic** one. This file
supplies that upgrade for the logarithm, consuming Mathlib's branch rather than rebuilding it, and
then obtains the `n`-th root from it directly as `exp (L / n)`. The same local argument shows that
the branch is real `Cⁿ` wherever `g` is, which gives smooth phases of nonvanishing smooth maps;
near a point, a real `Cⁿ` map from any real normed space with nonzero value there has a `Cⁿ`
local phase (`TauCeti.exists_eventually_contDiffAt_eq_norm_mul_exp_ofReal_mul_I`).

Note that the root branch is *not* an upgrade of Mathlib's `Complex.exists_continuousOn_pow_eq`,
which this file does not use: once the logarithm branch is holomorphic, `exp (L / n)` is holomorphic
by composition and satisfies `(exp (L / n)) ^ n = exp L = g` outright, so routing through a separate
continuous root branch would add a second continuity-to-holomorphy argument for no gain.

The upgrade is local and purely formal. Near a point `z₀`, the continuous branch `L` agrees with
`logBranch w₀ ∘ g` where `w₀ = L z₀`, the branch of the logarithm based at `w₀`: that composite is
holomorphic (the argument sits near `1`, inside the slit plane, where `Complex.log` is), and it
agrees with `L` because continuity of `L` confines `L z - w₀` to the strip `|im| < π` on which that
branch inverts `Complex.exp`. So no new analysis is involved — only the observation that a
continuous logarithm of a holomorphic nonvanishing function is automatically holomorphic.

## Attribution

The mathematics here is an upgrade of prior Mathlib work, not a first proof. The logarithm and
zero-free root branches rest on two efforts of Yury Kudryashov's; the germ statement rests in
addition on Mathlib's order-of-vanishing formalization.

*The branch itself* is Mathlib's: `Complex.exists_continuousOn_eqOn_exp_comp` in
`Mathlib.Analysis.Complex.BranchLogRoot` (© Yury Kudryashov) supplies the continuous logarithm
branch on a simply connected domain, which this file consumes rather than rebuilds. What
`TauCeti.exists_differentiableOn_eqOn_exp_comp` and `TauCeti.exists_differentiableOn_pow_eq` add to
it is the continuity-to-holomorphy upgrade. The `n`-th root is *not* obtained from Mathlib's
continuous root API (`Complex.exists_continuousOn_pow_eq` is never used here): it is derived as
`exp (L / n)` from the upgraded holomorphic logarithm branch `L`.

*The order of vanishing* is Mathlib's too: `Mathlib.Analysis.Analytic.Order` (© Vincent Beffara;
authors Vincent Beffara and Stefan Kebekus) formalizes `analyticOrderAt` and the factorization
theory around it, on which `TauCeti.exists_eventuallyEq_pow_iff_dvd` rests throughout.
`AnalyticAt.analyticOrderAt_eq_natCast` supplies the factorization of a germ of finite order,
`analyticOrderAt_eq_top` identifies the germ of order `⊤` as the one vanishing near `z₀`, and
`analyticOrderAt_pow` gives the converse direction outright. What is added here is only the
assembly of those with the root branch above.

*The consumer* is the Riemann mapping construction in `Mathlib.Analysis.Complex.RiemannMapping`
(© Yury Kudryashov), whose `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero` performs the same
square-root step that the sibling file `DiscInjection.lean` re-derives on top of this API; see its
docstring for why that lemma cannot be named by an importer.

## Roots of a germ that vanishes

The root branch needs `g` to be zero-free, so on its own it says nothing about a germ that
vanishes. Locally that gap closes by factoring the zero out: `A z = (z - z₀) ^ m • g z` with
`g z₀ ≠ 0`, so an `n`-th root of the germ exists exactly when `n` divides its order of vanishing
(`TauCeti.exists_eventuallyEq_pow_iff_dvd`), namely `(z - z₀) ^ (m / n)` times the branch above
applied to `g`. This weakens the zero-free hypothesis — the case of order `0` — to the
divisibility condition, and the converse direction shows the condition is sharp. The germ that
vanishes identically near `z₀`, of order `⊤`, is its own `n`-th root.

## Main statements

* `Complex.logBranch` — the public logarithm branch based at a prescribed exponential lift,
  with analyticity on the rotated slit plane and a normalized inverse on the centred strip.
  `Complex.logBranch_zero` recovers the principal logarithm, `Complex.logBranch_log_eventuallyEq`
  identifies the branch based at `log z` with it near any slit-plane point `z`,
  `Complex.logBranch_log_eq_log_of_im_nonneg` and `Complex.logBranch_log_eq_log_add_of_im_neg`
  compare the two at a point of the negative real axis, where the principal logarithm jumps, and
  `Complex.continuousAt_logBranch_prod` gives joint continuity on the rotated slit plane.
  `Complex.eventuallyEq_logBranch_comp` identifies any continuous branch of `log ∘ g` with
  `logBranch (L z₀) ∘ g` near `z₀`.

* `TauCeti.exists_differentiableOn_eqOn_exp_comp` — a holomorphic branch of `log ∘ g`.
* `IsSimplyConnected.exists_continuousOn_differentiableOn_eqOn_exp_comp` — on a simply connected,
  locally path connected set that need not be open, a branch of `log ∘ g` continuous on the set
  and holomorphic in its interior; `Convex.exists_continuousOn_differentiableOn_eqOn_exp_comp` is
  its convex case.
* `TauCeti.exists_contDiffOn_eqOn_exp_comp` — a real `Cⁿ` branch of `log ∘ g` for real `Cⁿ` `g`.
* `TauCeti.exists_contDiff_eq_exp_ofReal_mul_I` — a real `Cⁿ` phase of a unimodular real `Cⁿ` map
  on the plane.
* `TauCeti.exists_differentiableOn_pow_eq` — a holomorphic branch of `ⁿ√g`.
* `TauCeti.exists_eventuallyEq_pow_iff_dvd` — a holomorphic germ has a holomorphic `n`-th root iff
  `n` divides its order of vanishing.
* `TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp` — the derivative of a branch of the logarithm is the
  logarithmic derivative, and so does not depend on which branch was chosen.
* `ContinuousOn.eqOn_of_eqOn_exp_comp` — on a preconnected set, a continuous lift along
  `Complex.exp` is determined by its value at one point.
* `AnalyticOnNhd.exists_eqOn_exp_comp_ball` — a function analytic and zero-free on an open disc
  `ball c R` admits an analytic logarithm on `ball c R` with prescribed value at the centre.
* `AnalyticOnNhd.exists_eqOn_exp_comp_closedBall` — a function analytic and zero-free near a closed
  disc `closedBall c R` admits an analytic logarithm near `closedBall c R` with prescribed value at
  the centre.
* `TauCeti.exists_differentiableOn_eqOn_exp_comp_le_re` — a holomorphic logarithm on an open
  half-plane `a < re s` extends to an open neighbourhood of the closed half-plane `a ≤ re s` when
  the function is holomorphic and zero-free there.

## Extending a logarithm across a vertical line

The last statement is the local patching used to continue the logarithm of a Dirichlet `L`-function
from its half-plane of absolute convergence across the line `re s = 1`. No branch on a simply
connected neighbourhood of the whole closed half-plane is needed. Each point of the boundary line
`re s = a` is the centre of a disc on which the function is zero-free; on that disc it has a branch
of the logarithm, normalized to agree with the given logarithm on the right half of the disc. Each
such disc is its own mirror image in the line, so the intersection of two overlapping ones meets the
open half-plane, where both branches agree with the given logarithm; being convex, the intersection
is connected, so the branches agree on all of it and glue.
-/

public section

namespace Complex

/-- The logarithm branch based at `a`, taking the value `a` at `exp a`. -/
noncomputable def logBranch (a v : ℂ) : ℂ := a + log (v / exp a)

/-- The pointwise formula for the based logarithm branch. -/
theorem logBranch_def (a v : ℂ) : logBranch a v = a + log (v / exp a) := (rfl)

/-- The branch based at zero is the principal logarithm. -/
@[simp] theorem logBranch_zero : logBranch 0 = log := by
  funext v
  simp [logBranch_def]

/-- The based logarithm is jointly continuous where the rotated argument is in the slit plane. -/
theorem continuousAt_logBranch_prod {a v : ℂ} (h : v / exp a ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ ↦ logBranch p.1 p.2) (a, v) := by
  have hquot : ContinuousAt (fun p : ℂ × ℂ ↦ p.2 / exp p.1) (a, v) :=
    (continuous_snd.div (continuous_exp.comp continuous_fst) fun p ↦ exp_ne_zero p.1).continuousAt
  exact continuous_fst.continuousAt.add (hquot.clog h)

/-- The based branch is analytic wherever its rotated argument misses the branch cut. -/
theorem analyticAt_logBranch {a v : ℂ} (h : v / exp a ∈ slitPlane) :
    AnalyticAt ℂ (logBranch a) v :=
  analyticAt_const.add (analyticAt_id.div_const.clog h)

/-- The based branch is differentiable wherever its rotated argument misses the branch cut. -/
theorem differentiableAt_logBranch {a v : ℂ} (h : v / exp a ∈ slitPlane) :
    DifferentiableAt ℂ (logBranch a) v := (analyticAt_logBranch h).differentiableAt

/-- A based branch exponentiates to its nonzero argument. -/
theorem exp_logBranch (a : ℂ) {v : ℂ} (hv : v ≠ 0) : exp (logBranch a v) = v := by
  rw [logBranch_def, exp_add, exp_log (div_ne_zero hv (exp_ne_zero a)),
    mul_div_cancel₀ _ (exp_ne_zero a)]

/-- The based branch takes its prescribed value at its base point. -/
@[simp] theorem logBranch_exp_self (a : ℂ) : logBranch a (exp a) = a := by
  simp [logBranch_def, exp_ne_zero]

/-- The based branch inverts the exponential on the strip centred at its prescribed value. -/
theorem logBranch_exp {a w : ℂ} (h₁ : -Real.pi < (w - a).im) (h₂ : (w - a).im ≤ Real.pi) :
    logBranch a (exp w) = w := by
  rw [logBranch_def, ← exp_sub, log_exp h₁ h₂]
  ring

/-- Translating the centre by any real number leaves the based branch unchanged off zero. -/
theorem logBranch_ofReal_add (x : ℝ) (a : ℂ) {v : ℂ} (hv : v ≠ 0) :
    logBranch ((x : ℂ) + a) v = logBranch a v := by
  have hx : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
  have hrel : v / exp a = (Real.exp x : ℂ) * (v / exp ((x : ℂ) + a)) := by
    rw [exp_add, ← ofReal_exp]
    field_simp [hx, exp_ne_zero a]
  rw [logBranch_def, logBranch_def, hrel, log_ofReal_mul (Real.exp_pos x)
    (div_ne_zero hv (exp_ne_zero _)), Real.log_exp]
  ring

/-- Near a point where a branch `L` of `log ∘ g` is continuous, `L` coincides with the branch of
the logarithm based at `L z₀`, composed with `g`: continuity confines `L z - L z₀` to the strip on
which that branch inverts `Complex.exp`. Only continuity at `z₀` and the germ of `exp ∘ L` there
are used. -/
theorem eventuallyEq_logBranch_comp {X : Type*} [TopologicalSpace X] {L g : X → ℂ} {z₀ : X}
    (hL : ContinuousAt L z₀) (hEq : Complex.exp ∘ L =ᶠ[nhds z₀] g) :
    L =ᶠ[nhds z₀] logBranch (L z₀) ∘ g := by
  set w₀ : ℂ := L z₀ with hw₀
  -- Continuity confines `L z - w₀` to the strip where the branch based at `w₀` inverts `exp`.
  have hstrip : ∀ᶠ z in nhds z₀, |(L z - w₀).im| < Real.pi := by
    have hcont : ContinuousAt (fun z => |(L z - w₀).im|) z₀ :=
      (continuous_abs.comp Complex.continuous_im).continuousAt.comp
        (hL.sub continuousAt_const)
    exact hcont (Iio_mem_nhds (by simp [hw₀, Real.pi_pos]))
  filter_upwards [hstrip, hEq] with z hz hgz
  simp only [Function.comp_apply] at hgz ⊢
  rw [← hgz]
  exact (logBranch_exp (abs_lt.mp hz).1 (abs_lt.mp hz).2.le).symm

/-- Near a slit-plane point `z`, the branch based at `log z` is the principal logarithm. -/
theorem logBranch_log_eventuallyEq {z : ℂ} (h : z ∈ slitPlane) :
    logBranch (log z) =ᶠ[nhds z] log :=
  (eventuallyEq_logBranch_comp (g := id) (continuousAt_clog h)
    ((isOpen_slitPlane.eventually_mem h).mono fun _ hw ↦ exp_log (slitPlane_ne_zero hw))).symm

/-- Near a point `x` of the negative real axis, the branch based at `log x` is the principal
logarithm on the closed upper half-plane: the principal argument of a point with nonnegative
imaginary part stays within `π` of the argument `π` of `x`. -/
theorem logBranch_log_eq_log_of_im_nonneg {x q : ℂ} (hx : x.re < 0) (hx' : x.im = 0)
    (hq : q.re < 0) (hq' : 0 ≤ q.im) : logBranch (log x) q = log q := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hxarg : arg x = Real.pi := arg_eq_pi_iff.mpr ⟨hx, hx'⟩
  have harg : 0 < arg q := lt_of_le_of_ne (arg_nonneg_iff.mpr hq') fun h ↦
    (arg_eq_zero_iff.mp h.symm).1.not_gt hq
  have h := logBranch_exp (a := log x) (w := log q)
    (by simp only [sub_im, log_im, hxarg]; linarith)
    (by simp only [sub_im, log_im, hxarg]; linarith [arg_le_pi q])
  rwa [exp_log hq0] at h

/-- Near a point `x` of the negative real axis, the branch based at `log x` exceeds the principal
logarithm by `2πi` on the open lower half-plane, where the principal argument has jumped across
the cut. -/
theorem logBranch_log_eq_log_add_of_im_neg {x q : ℂ} (hx : x.re < 0) (hx' : x.im = 0)
    (hq : q.im < 0) : logBranch (log x) q = log q + 2 * Real.pi * I := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hxarg : arg x = Real.pi := arg_eq_pi_iff.mpr ⟨hx, hx'⟩
  have harg : arg q < 0 := arg_neg_iff.mpr hq
  have him : (log q + 2 * Real.pi * I - log x).im = arg q + Real.pi := by
    have h2 : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp
    rw [sub_im, add_im, h2, log_im, log_im, hxarg]
    ring
  have h := logBranch_exp (a := log x) (w := log q + 2 * Real.pi * I)
    (by rw [him]; linarith [neg_pi_lt_arg q]) (by rw [him]; linarith)
  rwa [exp_add, exp_log hq0, exp_two_pi_mul_I, mul_one] at h

/-- Changing the prescribed logarithm by an integral period translates the whole branch. -/
theorem logBranch_add_int_mul_two_pi_mul_I (a v : ℂ) (n : ℤ) :
    logBranch (a + n * (2 * Real.pi * I)) v = logBranch a v + n * (2 * Real.pi * I) := by
  rw [logBranch_def, exp_add, exp_int_mul_two_pi_mul_I, mul_one, logBranch_def]
  ring

end Complex

namespace TauCeti

open Complex Set

/-- The value of `g` at `z₀`, translated by the branch based at `L z₀`, is `1`, which lies in the
slit plane. -/
private theorem div_exp_mem_slitPlane {X : Type*} {U : Set X} {L g : X → ℂ}
    (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : X} (hz₀ : z₀ ∈ U) :
    g z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
  rw [← hEq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- **The local upgrade.** A continuous branch `L` of `log ∘ g` on an open subset of a complex
normed space is complex differentiable wherever `g` is, because near any point it coincides with an
honest local branch of `log` composed with `g`. -/
theorem differentiableAt_of_continuousOn_exp_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) {L g : E → ℂ} (hL : ContinuousOn L U)
    (hEq : EqOn (Complex.exp ∘ L) g U) (hg : DifferentiableOn ℂ g U) {z₀ : E} (hz₀ : z₀ ∈ U) :
    DifferentiableAt ℂ L z₀ :=
  ((differentiableAt_logBranch (div_exp_mem_slitPlane hEq hz₀)).comp z₀
    ((hg z₀ hz₀).differentiableAt (hU.mem_nhds hz₀))).congr_of_eventuallyEq
    (eventuallyEq_logBranch_comp (hL.continuousAt (hU.mem_nhds hz₀))
      (hEq.eventuallyEq_of_mem (hU.mem_nhds hz₀)))

/-- **A holomorphic branch of `log ∘ g` on a simply connected domain.** If `g` is holomorphic and
nowhere zero on a simply connected open `U ⊆ ℂ`, there is a holomorphic `f` on `U` with
`exp ∘ f = g`. Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` supplies the branch; only its
holomorphy is added here. -/
theorem exists_differentiableOn_eqOn_exp_comp {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hU₀ : 0 ∉ g '' U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (Complex.exp ∘ f) g U := by
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z hz => ?_, hLeq⟩
  exact ((differentiableAt_of_continuousOn_exp_comp hUo hLc hLeq hg hz).differentiableWithinAt)

/-- **A branch of `log ∘ g` on a simply connected set, holomorphic in its interior.** If `S ⊆ ℂ`
is simply connected and locally path connected in the subspace topology, and `g` is continuous and
nowhere zero on `S` and holomorphic in its interior, there is `f`, continuous on `S` and holomorphic
in its interior, with `exp ∘ f = g` on `S`. The set need not be open: closed annular sectors and
closed vertical strips are examples. -/
theorem _root_.IsSimplyConnected.exists_continuousOn_differentiableOn_eqOn_exp_comp {S : Set ℂ}
    (hSc : IsSimplyConnected S) [LocallyPathConnectedSpace S] {g : ℂ → ℂ}
    (hgc : ContinuousOn g S) (hgd : DifferentiableOn ℂ g (interior S)) (hS₀ : 0 ∉ g '' S) :
    ∃ f : ℂ → ℂ, ContinuousOn f S ∧ DifferentiableOn ℂ f (interior S) ∧
      EqOn (Complex.exp ∘ f) g S := by
  obtain ⟨f, hfc, hf⟩ := hasContinuousLogOn_iff.1
    (hSc.hasContinuousLogOn hgc fun z hz h ↦ hS₀ ⟨z, hz, h⟩)
  have hfeq : EqOn (Complex.exp ∘ f) g S := hf
  exact ⟨f, hfc, fun z hz ↦ (differentiableAt_of_continuousOn_exp_comp isOpen_interior
    (hfc.mono interior_subset) (hfeq.mono interior_subset) hgd hz).differentiableWithinAt, hfeq⟩

/-- **A branch of `log ∘ g` on a convex set, holomorphic in its interior.** If `g` is continuous
and nowhere zero on a convex set `S ⊆ ℂ` and holomorphic in its interior, there is `f`, continuous
on `S` and holomorphic in its interior, with `exp ∘ f = g` on `S`. This is the case of
`IsSimplyConnected.exists_continuousOn_differentiableOn_eqOn_exp_comp` in which convexity supplies
both simple connectivity and local path connectivity. -/
theorem _root_.Convex.exists_continuousOn_differentiableOn_eqOn_exp_comp {S : Set ℂ}
    (hS : Convex ℝ S) {g : ℂ → ℂ} (hgc : ContinuousOn g S)
    (hgd : DifferentiableOn ℂ g (interior S)) (hS₀ : 0 ∉ g '' S) :
    ∃ f : ℂ → ℂ, ContinuousOn f S ∧ DifferentiableOn ℂ f (interior S) ∧
      EqOn (Complex.exp ∘ f) g S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, continuousOn_empty _, by simp, by simp⟩
  have := hS.locallyPathConnectedSpace
  exact (hS.isSimplyConnected hne).exists_continuousOn_differentiableOn_eqOn_exp_comp hgc hgd hS₀

/-- **A real-smooth branch of `log ∘ g` on a simply connected domain.** If `g` is real `Cⁿ` and
nowhere zero on a simply connected open set `U` of a real normed space, there is a real `Cⁿ`
function `f` on `U` with `exp ∘ f = g`. Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp`
supplies the branch; only its smoothness is added here. -/
theorem exists_contDiffOn_eqOn_exp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hUc : IsSimplyConnected U) (hUo : IsOpen U) {n : WithTop ℕ∞} {g : E → ℂ}
    (hg : ContDiffOn ℝ n g U) (hU₀ : 0 ∉ g '' U) :
    ∃ f : E → ℂ, ContDiffOn ℝ n f U ∧ EqOn (Complex.exp ∘ f) g U := by
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z hz => ?_, hLeq⟩
  have hbranch : ContDiffAt ℂ n (logBranch (L z)) (g z) :=
    (analyticAt_logBranch (div_exp_mem_slitPlane hLeq hz)).contDiffAt
  exact (((hbranch.restrict_scalars ℝ).comp z ((hg z hz).contDiffAt (hUo.mem_nhds hz)))
    |>.congr_of_eventuallyEq (eventuallyEq_logBranch_comp (hLc.continuousAt (hUo.mem_nhds hz))
      (hLeq.eventuallyEq_of_mem (hUo.mem_nhds hz)))).contDiffWithinAt

/-- **A smooth phase of a smooth unimodular map on the plane.** A real `Cⁿ` map `h : ℂ → ℂ` with
`‖h z‖ = 1` everywhere is `exp (f z * I)` for a real `Cⁿ` function `f : ℂ → ℝ`. -/
theorem exists_contDiff_eq_exp_ofReal_mul_I {n : WithTop ℕ∞} {h : ℂ → ℂ} (hh : ContDiff ℝ n h)
    (hnorm : ∀ z, ‖h z‖ = 1) :
    ∃ f : ℂ → ℝ, ContDiff ℝ n f ∧ ∀ z, h z = Complex.exp (f z * Complex.I) := by
  have hU : IsSimplyConnected (univ : Set ℂ) :=
    have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hLh⟩ := exists_contDiffOn_eqOn_exp_comp hU isOpen_univ hh.contDiffOn
    (by rintro ⟨z, -, hz⟩; simpa [hz] using hnorm z)
  -- `L` is purely imaginary, since `|exp (L z)| = exp (re (L z)) = 1`.
  refine ⟨fun z => (L z).im, Complex.imCLM.contDiff.comp (contDiffOn_univ.1 hL), fun z => ?_⟩
  have hLz : Complex.exp (L z) = h z := hLh (mem_univ z)
  have hre : (L z).re = 0 := by simpa [← hLz, Complex.norm_exp] using hnorm z
  rw [← hLz]
  congr 1
  apply Complex.ext <;> simp [hre]

open Filter Topology in
/-- **A smooth local phase of a nonvanishing smooth map.** Let `H : E → ℂ` be real `Cⁿ` near `c₀`
with `H c₀ ≠ 0`. Then near `c₀`, `H c = ‖H c‖ * exp (t c * I)` for a real function `t` which is
`Cⁿ` near `c₀`. -/
theorem exists_eventually_contDiffAt_eq_norm_mul_exp_ofReal_mul_I {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {H : E → ℂ} {c₀ : E}
    (hH : ∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ n H c) (h0 : H c₀ ≠ 0) :
    ∃ t : E → ℝ, (∀ᶠ c in 𝓝 c₀, ContDiffAt ℝ n t c) ∧
      ∀ᶠ c in 𝓝 c₀, H c = ‖H c‖ * Complex.exp (t c * Complex.I) := by
  -- Near `c₀` the quotient `H c / H c₀` lies in the slit plane, where the logarithm is smooth.
  have hslit : ∀ᶠ c in 𝓝 c₀, H c / H c₀ ∈ slitPlane :=
    ((hH.self_of_nhds.continuousAt.div_const (H c₀)).eventually
      (isOpen_slitPlane.mem_nhds (by simp [div_self h0, one_mem_slitPlane])))
  refine ⟨fun c ↦ arg (H c₀) + (log (H c / H c₀)).im, ?_, ?_⟩
  · filter_upwards [hH, hslit] with c hc hcs
    have h := imCLM.contDiff.contDiffAt.comp c
      (((contDiffAt_log hcs).restrict_scalars ℝ).comp c (hc.div_const (H c₀)))
    exact contDiffAt_const.add h
  · filter_upwards [hslit] with c hcs
    set w := H c / H c₀
    have hHc : H c = H c₀ * w := by rw [mul_div_cancel₀ _ h0]
    calc H c = (‖H c₀‖ * exp (arg (H c₀) * I)) * (‖w‖ * exp (arg w * I)) := by
          rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I, ← hHc]
      _ = ‖H c₀ * w‖ * exp ((arg (H c₀) + arg w : ℝ) * I) := by
          rw [norm_mul, ofReal_add, add_mul, Complex.exp_add, ofReal_mul]
          ring
      _ = ‖H c‖ * exp ((arg (H c₀) + (log w).im : ℝ) * I) := by rw [← hHc, log_im]

/-- **A holomorphic `n`-th root on a simply connected domain.** The Koebe square-root step of the
Riemann mapping theorem is the case `n = 2`. -/
theorem exists_differentiableOn_pow_eq {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hU₀ : 0 ∉ g '' U) {n : ℕ} (hn : n ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (fun z => f z ^ n) g U := by
  obtain ⟨L, hLd, hLeq⟩ := exists_differentiableOn_eqOn_exp_comp hUc hUo hg hU₀
  refine ⟨fun z => Complex.exp (L z / n), fun z hz => ((hLd z hz).div_const _).cexp,
    fun z hz => ?_⟩
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmul : (n : ℂ) * (L z / n) = L z := by field_simp
  have hpow : Complex.exp (L z / n) ^ n = Complex.exp (L z) := by
    rw [← Complex.exp_natCast_mul, hmul]
  simpa only [hpow, Function.comp_apply] using hLeq hz

/-- The germ form of `TauCeti.exists_differentiableOn_pow_eq`: a holomorphic germ that does not
vanish at `z₀` has a holomorphic `n`-th root near `z₀`. -/
private lemma exists_eventuallyEq_pow_of_ne_zero {A : ℂ → ℂ} {z₀ : ℂ} {n : ℕ}
    (hA : AnalyticAt ℂ A z₀) (h0 : A z₀ ≠ 0) (hn : n ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ ∀ᶠ z in nhds z₀, h z ^ n = A z := by
  -- A small enough disc about `z₀` is holomorphic and zero-free, and simply connected because
  -- it is contractible, so the branch above applies on it.
  have hloc : ∀ᶠ z in nhds z₀, AnalyticAt ℂ A z ∧ A z ≠ 0 :=
    hA.eventually_analyticAt.and (hA.continuousAt.eventually_ne h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  have hsc : IsSimplyConnected (Metric.ball z₀ r) := by
    have : ContractibleSpace (Metric.ball z₀ r) := Metric.contractibleSpace_ball hr
    exact SimplyConnectedSpace.ofContractible _
  have hAd : DifferentiableOn ℂ A (Metric.ball z₀ r) := fun z hz =>
    ((hball (Metric.mem_ball.mp hz)).1.differentiableAt).differentiableWithinAt
  have hA0 : (0 : ℂ) ∉ A '' Metric.ball z₀ r := by
    rintro ⟨z, hz, hz0⟩
    exact (hball (Metric.mem_ball.mp hz)).2 hz0
  obtain ⟨h, hhd, hheq⟩ := exists_differentiableOn_pow_eq hsc Metric.isOpen_ball hAd hA0 hn
  have hnhds : Metric.ball z₀ r ∈ nhds z₀ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  exact ⟨h, DifferentiableOn.analyticAt hhd hnhds,
    by filter_upwards [hnhds] with z hz using hheq hz⟩

/-- **When a holomorphic germ has a holomorphic `n`-th root**: exactly when `n` divides its order
of vanishing. This weakens the zero-free hypothesis of `TauCeti.exists_differentiableOn_pow_eq`,
which is the case of order `0`, to the divisibility condition, and records that the condition is
sharp. A germ of order `⊤`, one vanishing identically near `z₀`, is included: `n ≠ 0` divides
`⊤`. -/
theorem exists_eventuallyEq_pow_iff_dvd {A : ℂ → ℂ} {z₀ : ℂ} {n : ℕ} (hA : AnalyticAt ℂ A z₀)
    (hn : n ≠ 0) :
    (∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z₀ ∧ ∀ᶠ z in nhds z₀, A z = ψ z ^ n) ↔
      (n : ℕ∞) ∣ analyticOrderAt A z₀ := by
  constructor
  · rintro ⟨ψ, hψ, hψeq⟩
    have hpi : A =ᶠ[nhds z₀] ψ ^ n := by
      filter_upwards [hψeq] with z hz
      simpa using hz
    exact ⟨analyticOrderAt ψ z₀, by
      rw [analyticOrderAt_congr hpi, analyticOrderAt_pow hψ, nsmul_eq_mul]⟩
  · intro hdvd
    rcases eq_or_ne (analyticOrderAt A z₀) ⊤ with htop | htop
    · -- Order `⊤`: the germ vanishes near `z₀`, and the zero germ is its own `n`-th root.
      refine ⟨0, analyticAt_const, ?_⟩
      filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz
      simp [hz, zero_pow hn]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨k, hk⟩ : n ∣ m := by
        obtain ⟨c, hc⟩ := hdvd
        rcases eq_or_ne c ⊤ with rfl | hc'
        · rw [← hm, ENat.mul_top (by exact_mod_cast hn)] at hc
          exact absurd hc.symm (by simp)
        · obtain ⟨j, rfl⟩ := ENat.ne_top_iff_exists.mp hc'
          exact ⟨j, by exact_mod_cast hm.trans hc⟩
      -- Factor out the zero: `A z = (z - z₀) ^ (n * k) • g z` near `z₀`, with `g z₀ ≠ 0`.
      obtain ⟨g, hg, hg0, hgeq⟩ :=
        hA.analyticOrderAt_eq_natCast.mp (by rw [← hm, hk])
      obtain ⟨h, hh, hheq⟩ := exists_eventuallyEq_pow_of_ne_zero hg hg0 hn
      refine ⟨fun z => (z - z₀) ^ k * h z, ((analyticAt_id.sub analyticAt_const).pow k).mul hh, ?_⟩
      filter_upwards [hgeq, hheq] with z hz hz'
      rw [hz, smul_eq_mul, ← hz', mul_pow, ← pow_mul, mul_comm k n]

/-- **The derivative of a branch is the logarithmic derivative.**  Wherever a holomorphic `f`
satisfies `exp ∘ f = g` on an open set, `f' = g' / g` there.  This is what makes a branch of the
logarithm useful even though `exp` determines it only up to `2πi ℤ`: the ambiguity is a locally
constant additive one, so it disappears on differentiating. -/
theorem deriv_eq_logDeriv_of_eqOn_exp_comp {U : Set ℂ} (hUo : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (h : EqOn (Complex.exp ∘ f) g U) {z : ℂ} (hz : z ∈ U) :
    deriv f z = logDeriv g z := by
  have hfz : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hUo.mem_nhds hz)
  have heq : (Complex.exp ∘ f) =ᶠ[nhds z] g :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hz) fun w hw ↦ h hw
  rw [← (logDeriv_congr_nhds heq).eq_of_nhds, logDeriv_comp Complex.differentiableAt_exp hfz,
    Complex.logDeriv_exp]
  simp

/-- **Uniqueness of continuous branches of the logarithm.** On a preconnected set `s`, two
continuous maps `L₁, L₂ : X → ℂ` whose compositions with `Complex.exp` agree on `s` and that agree
at one point `x₀ ∈ s` agree throughout `s`. -/
theorem _root_.ContinuousOn.eqOn_of_eqOn_exp_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    {L₁ L₂ : X → ℂ} (hL₁ : ContinuousOn L₁ s) (hL₂ : ContinuousOn L₂ s) (hs : IsPreconnected s)
    (heq : EqOn (Complex.exp ∘ L₁) (Complex.exp ∘ L₂) s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (hx₀_eq : L₁ x₀ = L₂ x₀) : EqOn L₁ L₂ s :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hs hL₁ hL₂ (fun _ hx ↦ Subtype.ext (heq hx))
    hx₀ hx₀_eq

/-- Reflecting `s` to the right of the line `re = a` does not change its distance to a point of
that line. -/
private theorem dist_reflect_right (a y : ℝ) (s : ℂ) :
    dist (⟨a + |s.re - a|, s.im⟩ : ℂ) ⟨a, y⟩ = dist s ⟨a, y⟩ := by
  simp [Complex.dist_eq_re_im, sq_abs]

/-- A horizontal step of length `|d|`. -/
private theorem dist_mk_add_re (x y d : ℝ) : dist (⟨x + d, y⟩ : ℂ) ⟨x, y⟩ = |d| := by
  simp [Complex.dist_eq_re_im, Real.sqrt_sq_eq_abs]

/-- Two discs centred on the line `re = a` that meet also meet to the right of that line. -/
private theorem exists_mem_ball_inter_ball_lt_re {a y y' r r' : ℝ} {s : ℂ}
    (hs : s ∈ Metric.ball (⟨a, y⟩ : ℂ) r ∩ Metric.ball ⟨a, y'⟩ r') :
    ∃ q ∈ Metric.ball (⟨a, y⟩ : ℂ) r ∩ Metric.ball ⟨a, y'⟩ r', a < q.re := by
  -- the reflection of `s` across the line lies in both discs, on or to the right of the line
  set s₁ : ℂ := ⟨a + |s.re - a|, s.im⟩
  have hs₁ : s₁ ∈ Metric.ball (⟨a, y⟩ : ℂ) r ∩ Metric.ball ⟨a, y'⟩ r' := by
    simp only [mem_inter_iff, Metric.mem_ball, s₁, dist_reflect_right] at hs ⊢
    exact hs
  -- and a small step to the right stays in both discs
  obtain ⟨ε, hε, hεs⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.inter Metric.isOpen_ball) s₁ hs₁
  refine ⟨⟨s₁.re + ε / 2, s₁.im⟩, hεs ?_, ?_⟩
  · rw [Metric.mem_ball, dist_mk_add_re, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · have : 0 ≤ |s.re - a| := abs_nonneg _
    simp only [s₁]
    linarith

/-- On a disc centred on the line `re = a` where `g` is holomorphic and zero-free, `g` has a
holomorphic logarithm that agrees with a given holomorphic logarithm `f` of `g` on the part of the
disc to the right of the line. -/
private theorem exists_differentiableOn_eqOn_exp_comp_ball {a y r : ℝ} (hr : 0 < r)
    {f g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball ⟨a, y⟩ r))
    (hg₀ : ∀ s ∈ Metric.ball (⟨a, y⟩ : ℂ) r, g s ≠ 0)
    (hf : DifferentiableOn ℂ f {s : ℂ | a < s.re})
    (hfg : EqOn (Complex.exp ∘ f) g {s : ℂ | a < s.re}) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball ⟨a, y⟩ r) ∧
      EqOn (Complex.exp ∘ L) g (Metric.ball ⟨a, y⟩ r) ∧
      EqOn L f (Metric.ball ⟨a, y⟩ r ∩ {s : ℂ | a < s.re}) := by
  have hsc : IsSimplyConnected (Metric.ball (⟨a, y⟩ : ℂ) r) := by
    have : ContractibleSpace (Metric.ball (⟨a, y⟩ : ℂ) r) := Metric.contractibleSpace_ball hr
    exact SimplyConnectedSpace.ofContractible _
  have h0 : (0 : ℂ) ∉ g '' Metric.ball ⟨a, y⟩ r := by
    rintro ⟨s, hs, hs0⟩
    exact hg₀ s hs hs0
  obtain ⟨L₀, hL₀d, hL₀⟩ := exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball hg h0
  -- normalize `L₀` by its discrepancy with `f` at a point `p` of the right half of the disc
  set p : ℂ := ⟨a + r / 2, y⟩
  have hpB : p ∈ Metric.ball (⟨a, y⟩ : ℂ) r := by
    rw [Metric.mem_ball, dist_mk_add_re, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hpH : a < p.re := by
    simp only [p]
    linarith
  have hLd : DifferentiableOn ℂ (fun s ↦ L₀ s + (f p - L₀ p)) (Metric.ball ⟨a, y⟩ r) :=
    hL₀d.add_const _
  have hLexp : EqOn (Complex.exp ∘ fun s ↦ L₀ s + (f p - L₀ p)) g (Metric.ball ⟨a, y⟩ r) := by
    intro s hs
    have hp : Complex.exp (f p) = Complex.exp (L₀ p) := (hfg hpH).trans (hL₀ hpB).symm
    simp only [Function.comp_apply, Complex.exp_add, Complex.exp_sub, hp,
      div_self (Complex.exp_ne_zero _), mul_one]
    exact hL₀ hs
  -- the right half of the disc is convex, and both logarithms agree at `p`
  exact ⟨_, hLd, hLexp, (hLd.continuousOn.mono inter_subset_left).eqOn_of_eqOn_exp_comp
    (hf.continuousOn.mono inter_subset_right)
    ((convex_ball _ _).inter (convex_halfSpace_re_gt a)).isPreconnected
    ((hLexp.mono inter_subset_left).trans (hfg.mono inter_subset_right).symm) ⟨hpB, hpH⟩
    (by simp)⟩

/-- **A logarithm on an open half-plane extends across its boundary line.** Let `g` be holomorphic
on an open set `V` containing the closed half-plane `{s | a ≤ re s}` and zero-free on that closed
half-plane, and let `f` be a holomorphic logarithm of `g` on the open half-plane `{s | a < re s}`.
Then some open neighbourhood `Ω` of the closed half-plane carries a holomorphic logarithm `F` of
`g` that agrees with `f` on the open half-plane.

The neighbourhood is a union of discs centred on the line `re s = a`; it need not contain a strip
`{s | a - δ < re s}` of uniform width. -/
theorem exists_differentiableOn_eqOn_exp_comp_le_re {a : ℝ} {V : Set ℂ} {f g : ℂ → ℂ}
    (hV : IsOpen V) (hcover : {s : ℂ | a ≤ s.re} ⊆ V) (hg : DifferentiableOn ℂ g V)
    (hg₀ : ∀ s : ℂ, a ≤ s.re → g s ≠ 0) (hf : DifferentiableOn ℂ f {s : ℂ | a < s.re})
    (hfg : EqOn (Complex.exp ∘ f) g {s : ℂ | a < s.re}) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ {s : ℂ | a ≤ s.re} ⊆ Ω ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧
      EqOn (Complex.exp ∘ F) g Ω ∧ EqOn F f {s : ℂ | a < s.re} := by
  classical
  set H : Set ℂ := {s : ℂ | a < s.re}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  -- `g` is holomorphic and zero-free on an open neighbourhood of the closed half-plane
  have hWo : IsOpen (V ∩ g ⁻¹' {0}ᶜ) :=
    hg.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  -- so every point of the boundary line is the centre of a disc inside that neighbourhood
  have hdisc : ∀ y : ℝ, ∃ r > 0, Metric.ball (⟨a, y⟩ : ℂ) r ⊆ V ∩ g ⁻¹' {0}ᶜ := fun y ↦
    Metric.isOpen_iff.mp hWo _ ⟨@hcover ⟨a, y⟩ (by simp), hg₀ ⟨a, y⟩ (by simp)⟩
  choose r hr hrW using hdisc
  set B : ℝ → Set ℂ := fun y ↦ Metric.ball (⟨a, y⟩ : ℂ) (r y)
  -- on each disc, a branch of `log ∘ g`, normalized to agree with `f` on the right half
  have hbranch : ∀ y : ℝ, ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (B y) ∧
      EqOn (Complex.exp ∘ L) g (B y) ∧ EqOn L f (B y ∩ H) := fun y ↦
    exists_differentiableOn_eqOn_exp_comp_ball (hr y) (hg.mono fun s hs ↦ (hrW y hs).1)
      (fun s hs ↦ (hrW y hs).2) hf hfg
  choose L hLd hLexp hLf using hbranch
  -- two of these branches agree wherever their discs overlap: the overlap is convex and meets
  -- the open half-plane, where both agree with `f`
  have hagree : ∀ y y', EqOn (L y) (L y') (B y ∩ B y') := by
    intro y y' s hs
    obtain ⟨q, hq, hqH⟩ := exists_mem_ball_inter_ball_lt_re hs
    exact ((hLd y).continuousOn.mono inter_subset_left).eqOn_of_eqOn_exp_comp
      ((hLd y').continuousOn.mono inter_subset_right)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      (((hLexp y).mono inter_subset_left).trans ((hLexp y').mono inter_subset_right).symm) hq
      (by rw [hLf y ⟨hq.1, hqH⟩, hLf y' ⟨hq.2, hqH⟩]) hs
  -- glue: `f` on the open half-plane, and the branch of some disc elsewhere
  let F : ℂ → ℂ := fun s ↦ if s ∈ H then f s else if h : ∃ y, s ∈ B y then L h.choose s else 0
  have hFH : EqOn F f H := fun s hs ↦ by simp [F, hs]
  have hFB : ∀ y, EqOn F (L y) (B y) := by
    intro y s hs
    by_cases hsH : s ∈ H
    · rw [hFH hsH, hLf y ⟨hs, hsH⟩]
    · have h : ∃ y, s ∈ B y := ⟨y, hs⟩
      have hFs : F s = L h.choose s := by simp [F, hsH, h]
      exact hFs.trans (hagree _ _ ⟨h.choose_spec, hs⟩)
  refine ⟨H ∪ ⋃ y, B y, hHo.union (isOpen_iUnion fun _ ↦ Metric.isOpen_ball), ?_, F, ?_, ?_,
    hFH⟩
  · intro s hs
    rw [mem_ofPred_eq] at hs
    rcases hs.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr (mem_iUnion.mpr ⟨s.im, ?_⟩)
      have hs' : (⟨a, s.im⟩ : ℂ) = s := Complex.ext h rfl
      simpa [B, hs'] using Metric.mem_ball_self (x := (⟨a, s.im⟩ : ℂ)) (hr s.im)
  · refine differentiableOn_of_locally_differentiableOn fun s hs ↦ ?_
    rcases hs with hs | hs
    · exact ⟨H, hHo, hs, (hf.congr hFH).mono inter_subset_right⟩
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hs
      exact ⟨B y, Metric.isOpen_ball, hy, ((hLd y).congr (hFB y)).mono inter_subset_right⟩
  · rintro s (hs | hs)
    · simpa only [Function.comp_apply, hFH hs] using hfg hs
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hs
      simpa only [Function.comp_apply, hFB y hy] using hLexp y hy

end TauCeti

open Complex Metric Set

/-- **Existence of an analytic logarithm on an open disc.** If `g` is analytic and zero-free on
`ball c R` and `Complex.exp w₀ = g c`, there exists `L` analytic on `ball c R` with `L c = w₀` and
`Complex.exp ∘ L = g` on `ball c R`. -/
theorem AnalyticOnNhd.exists_eqOn_exp_comp_ball {g : ℂ → ℂ} {c w₀ : ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball c R)) (hn : ∀ z ∈ ball c R, g z ≠ 0)
    (hw₀ : Complex.exp w₀ = g c) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball c R) ∧ L c = w₀ ∧
      EqOn (Complex.exp ∘ L) g (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨fun _ ↦ w₀, analyticOnNhd_const, rfl, by simp [ball_eq_empty.mpr hR]⟩
  have hsc : IsSimplyConnected (ball c R) := by
    have : ContractibleSpace (ball c R) := Metric.contractibleSpace_ball hR
    exact SimplyConnectedSpace.ofContractible _
  have hg₀ : (0 : ℂ) ∉ g '' ball c R := by
    rintro ⟨z, hz, hz0⟩
    exact hn z hz hz0
  obtain ⟨L₀, hL₀d, hL₀exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hg.differentiableOn hg₀
  have hL₀a : AnalyticOnNhd ℂ L₀ (ball c R) := hL₀d.analyticOnNhd isOpen_ball
  refine ⟨fun z ↦ L₀ z - L₀ c + w₀, (hL₀a.sub analyticOnNhd_const).add analyticOnNhd_const,
    by ring, fun z hz ↦ ?_⟩
  have hexpc : Complex.exp (L₀ c) = g c := hL₀exp (mem_ball_self hR)
  have hexpz : Complex.exp (L₀ z) = g z := hL₀exp hz
  simp only [Function.comp_apply, Complex.exp_add, Complex.exp_sub, hexpz, hexpc, hw₀]
  exact div_mul_cancel₀ (g z) (hn c (mem_ball_self hR))

/-- **Existence of an analytic logarithm on a closed disc.** If `g` is analytic and zero-free on a
neighbourhood of `closedBall c R` and `Complex.exp w₀ = g c`, there exists `L` analytic on a
neighbourhood of `closedBall c R` with `L c = w₀` and `Complex.exp ∘ L = g` on `closedBall c R`. -/
theorem AnalyticOnNhd.exists_eqOn_exp_comp_closedBall {g : ℂ → ℂ} {c w₀ : ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hn : ∀ z ∈ closedBall c R, g z ≠ 0)
    (hw₀ : Complex.exp w₀ = g c) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (closedBall c R) ∧ L c = w₀ ∧
      EqOn (Complex.exp ∘ L) g (closedBall c R) := by
  rcases lt_or_ge R 0 with hRneg | hR
  · exact ⟨fun _ ↦ w₀, analyticOnNhd_const, rfl, by simp [closedBall_eq_empty.mpr hRneg]⟩
  have hopen : IsOpen {z : ℂ | AnalyticAt ℂ g z ∧ g z ≠ 0} :=
    isOpen_iff_eventually.2 fun z hz ↦
      hz.1.eventually_analyticAt.and (hz.1.continuousAt.eventually_ne hz.2)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c R).exists_thickening_subset_open hopen
    fun z hz ↦ ⟨hg z hz, hn z hz⟩
  rw [thickening_closedBall hδ hR, add_comm] at hsub
  have hRδ : 0 < R + δ := by linarith
  have hsc : IsSimplyConnected (ball c (R + δ)) := by
    have : ContractibleSpace (ball c (R + δ)) := Metric.contractibleSpace_ball hRδ
    exact SimplyConnectedSpace.ofContractible _
  have hgd : DifferentiableOn ℂ g (ball c (R + δ)) := fun z hz ↦
    (hsub hz).1.differentiableAt.differentiableWithinAt
  have hg₀ : (0 : ℂ) ∉ g '' ball c (R + δ) := by
    rintro ⟨z, hz, hz0⟩
    exact (hsub hz).2 hz0
  obtain ⟨L₀, hL₀d, hL₀exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hgd hg₀
  have hL₀a : AnalyticOnNhd ℂ L₀ (closedBall c R) :=
    (hL₀d.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by linarith))
  refine ⟨fun z ↦ L₀ z - L₀ c + w₀, (hL₀a.sub analyticOnNhd_const).add analyticOnNhd_const,
    by ring, fun z hz ↦ ?_⟩
  have hzc : z ∈ ball c (R + δ) := closedBall_subset_ball (by linarith) hz
  have hcc : c ∈ ball c (R + δ) := mem_ball_self hRδ
  have hexpc : Complex.exp (L₀ c) = g c := hL₀exp hcc
  have hexpz : Complex.exp (L₀ z) = g z := hL₀exp hzc
  simp only [Function.comp_apply, Complex.exp_add, Complex.exp_sub, hexpz, hexpc, hw₀]
  exact div_mul_cancel₀ (g z) (hn c (mem_closedBall_self hR))
