/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.PeriodicBump
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Variations of loops and the variational principle for periodic orbits

Let `σ` be a nondegenerate two-form on a manifold `M` modelled on a finite-dimensional space and
`H : ℝ → M → ℝ` a time-dependent Hamiltonian, with Hamiltonian vector fields
`ι_{X_{H_t}} σ = -dH_t`. A **variation through loops** is a map `w : ℝ × ℝ → M`, `1`-periodic in its
second coordinate `t`; its loops are `γ_s = w (s, ·)`. An action functional on loops has the form
`A_H(γ) = a(γ) - ∫₀¹ H(t, γ(t)) dt`, whose area term `a` is minus the integral of `σ` over a surface
attached to the loop: a cap for contractible loops (`TauCeti.contractibleLoopAction`), a cylinder to
a reference loop on all free loops (`TauCeti.SmoothTwoForm.referenceAction`). In either case moving
the loop changes the area term by the area swept out by the variation, and this file collects what
follows from that alone.

* **The first variation formula.** If the area term of the loops `w (s, ·)` has derivative
  `∫₀¹ σ(∂_s w, ∂_t w) dt` at `s₀`, then
  `d/ds A_H(γ_s) = -∫₀¹ σ(∂_t w - X_{H_t}(w), ∂_s w) dt`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_sub_intervalIntegral`).
* **Orbits are critical.** Along a variation of a solution `γ` of `γ' = X_{H_t}(γ)`, such as a
  `1`-periodic orbit of `X_H`, the integrand vanishes at `s = 0`
  (`TauCeti.SmoothTwoForm.intervalIntegral_apply_sub_hamiltonianVectorField_eq_zero`).
* **Critical loops are periodic orbits.** Conversely, for a Hamiltonian which is `1`-periodic in
  time, if `γ' ≠ X_H(γ)` at some time `t₀`, pushing `γ` near `t₀ + ℤ` in a chart direction `e`
  with `σ(γ' - X_H, e) > 0` gives a variation along which the integral is positive. So on a
  manifold without boundary, a `C^n` loop, `n ≥ 1`, along all of whose `C^n` variations the
  integral vanishes at `s = 0` is a `1`-periodic orbit of `X_H`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mem_periodicSolutions_of_forall_integral_eq_zero`).
* **Critical paths solve Hamilton's equation.** The same argument, with variations supported in
  `(0, 1)` and no periodicity, shows that a `C^n` path solves `γ' = X_{H_t}(γ)` on `[0, 1]` if
  `∫₀¹ φ g = 0` for the profiles `φ` supported in `(0, 1)` of its chart variations, the integrals
  of the first variation along them
  (`IsNondegenerate.curveVelocity_eq_hamiltonianVectorField_of_forall_integral_mul_eq_zero`, in
  the namespace `TauCeti.SmoothTwoForm`); the final step is the bump-function test
  `TauCeti.eq_zero_of_intervalIntegral_contDiffBump_mul_eq_zero`.

The converse follows the chart-variation argument of the variational characterization of
geodesics, `TauCeti.Manifold.IsEnergyCritical.isGeodesicCurveOn`, and reuses its chart variations
`TauCeti.Manifold.chartVariation` with amplitude `sin s`, `TauCeti.Manifold.sinChartVariation`, so
that the displaced loops stay in a chart for every `s`, and the smooth `1`-periodic bump profile
`TauCeti.periodicBump` so that the variations are again loops. The chart direction is supplied by
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_apply_and_eventually_add_smul_mem_target`.
These results are the common part of the variational characterizations of the critical points of
the contractible action
(`TauCeti.SmoothTwoForm.IsNondegenerate.isContractibleLoopActionCritical_iff`) and of the action
relative to a reference loop
(`TauCeti.SmoothTwoForm.IsNondegenerate.isReferenceActionCritical_iff`), and of the
characterizations of the critical points of the action of seamed paths
(`TauCeti.SmoothTwoForm.IsNondegenerate.isSeamedReferenceActionCritical_iff`) and of paths between
Lagrangians (`TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianPathActionCritical_iff`).

## Main results

* `TauCeti.SmoothTwoForm.apply_mfderiv_sinChartVariation`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.apply_sub_hamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.continuous_apply_sub_hamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.continuous_mul_apply_curveVelocity_sub`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_apply_and_eventually_add_smul_mem_target`:
  pointwise, continuity, and test-direction lemmas for the first-variation integrand along chart
  variations.
* `TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_sub_intervalIntegral`: the first variation
  formula, from the variation of the area term.
* `TauCeti.SmoothTwoForm.intervalIntegral_apply_sub_hamiltonianVectorField_eq_zero`: the first
  variation vanishes at an orbit.
* `TauCeti.SmoothTwoForm.IsNondegenerate.mem_periodicSolutions_of_forall_integral_eq_zero`:
  a loop along all of whose variations the first variation vanishes is a periodic orbit.
* `IsNondegenerate.curveVelocity_eq_hamiltonianVectorField_of_forall_integral_mul_eq_zero`, in the
  namespace `TauCeti.SmoothTwoForm`: a path along whose chart variations supported in `(0, 1)` the
  first variation integral vanishes solves Hamilton's equation.

## References

* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Chapter 3 (the action functional on loops and its critical points).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the first variation of the symplectic action).
-/

public section

noncomputable section

open Bundle Function Set Filter MeasureTheory
open scoped Manifold Interval Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### First-variation integrand and chart-variation helpers -/

section VariationHelpers

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

/-- Along the chart variation `TauCeti.Manifold.sinChartVariation` of a `C^n` curve `γ`, `n ≥ 1`,
for `C^n` data, the integrand `σ(∂_t w - X_{H_t}(w), ∂_s w)` of the first variation of an action
functional at `s = 0` is `φ t` times the pairing of `γ' - X_{H_t}` with the tangent vector of chart
coordinates `e` at `γ t`. -/
theorem SmoothTwoForm.apply_mfderiv_sinChartVariation [I.Boundaryless] {H : ℝ → M → ℝ}
    {γ : ℝ → M} {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E} {n : ℕ∞} (hn : 1 ≤ n) (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    (hT : ∀ t ∈ J, ∀ c : ℝ, |c| ≤ 1 →
      extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target)
    (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J) (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (t : ℝ) :
    σ.val (Manifold.sinChartVariation I γ x₀ J φ e (0, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (Manifold.sinChartVariation I γ x₀ J φ e) (0, t) (0, 1) -
            σ.hamiltonianVectorField (H t) (Manifold.sinChartVariation I γ x₀ J φ e (0, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (Manifold.sinChartVariation I γ x₀ J φ e) (0, t) (1, 0)] =
      φ t * σ.val (γ t) ![Manifold.curveVelocity I γ t - σ.hamiltonianVectorField (H t) (γ t),
        (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e] := by
  have : IsManifold I n M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hw0 : ∀ t, Manifold.sinChartVariation I γ x₀ J φ e (0, t) = γ t :=
    Manifold.sinChartVariation_zero hJ
  have hwd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (Manifold.sinChartVariation I γ x₀ J φ e) (0, t) :=
    (Manifold.contMDiff_sinChartVariation hJo hJ hT hφ hφJ hγ (0, t)).mdifferentiableAt
      (zero_lt_one.trans_le hn1).ne'
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) I (Manifold.sinChartVariation I γ x₀ J φ e) (0, t) (0, 1) =
      Manifold.curveVelocity I γ t := by
    rw [← Manifold.curveVelocity_eq_mfderiv_snd
      (f := fun a b ↦ Manifold.sinChartVariation I γ x₀ J φ e (a, b)) hwd, funext hw0]
  -- first the base point `w (0, t) = γ t` and the velocity `∂_t w (0, t) = γ'(t)`
  trans σ.val (γ t) ![Manifold.curveVelocity I γ t - σ.hamiltonianVectorField (H t) (γ t),
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (Manifold.sinChartVariation I γ x₀ J φ e) (0, t) (1, 0)]
  · rw [hv, hw0 t]
  -- then the variation field
  by_cases htJ : t ∈ J
  · rw [Manifold.mfderiv_sinChartVariation_of_mem hJo hJ (hφ.of_le hn1) hφJ ((hγ t).of_le hn1)
        hwd htJ,
      ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_apply, smul_eq_mul]
  · have hφt : φ t = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ htJ (hφJ h')
    rw [Manifold.mfderiv_sinChartVariation_of_notMem hwd htJ, hφt, zero_mul]
    exact (σ.val (γ t)).map_coord_zero 1 rfl

namespace SmoothTwoForm.IsNondegenerate

/-- **The test direction of a first variation argument.** For a nondegenerate `σ` on a manifold
without boundary and a nonzero tangent vector `v` at `x₀`, there is a chart vector `e` such that
`σ(v, ·)` is positive on the tangent vector at `x₀` of coordinates `e` in the tangent-bundle
trivialization at `x₀`, and, near `x₀`, the points displaced by `c • e` with `|c| ≤ 1` stay in the
target of the extended chart at `x₀`. -/
theorem exists_pos_apply_and_eventually_add_smul_mem_target [I.Boundaryless]
    (h : σ.IsNondegenerate) {x₀ : M} {v : TangentSpace I x₀} (hv : v ≠ 0) :
    ∃ e : E, 0 < σ.val x₀ ![v, (trivializationAt E (TangentSpace I) x₀).symmL ℝ x₀ e] ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt I x₀).source ∧
        ∀ c : ℝ, |c| ≤ 1 → extChartAt I x₀ x + c • e ∈ (extChartAt I x₀).target := by
  -- a tangent vector `u` at `x₀` pairing positively with `v`
  obtain ⟨u, hu⟩ : ∃ u : TangentSpace I x₀, 0 < σ.val x₀ ![v, u] := by
    obtain ⟨u, hu⟩ : ∃ u, SmoothBundleForm.eval₂ σ x₀ v u ≠ 0 := by
      by_contra hcon
      exact hv (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp h x₀ _
        fun u ↦ not_not.mp (not_exists.mp hcon u))
    rw [SmoothBundleForm.eval₂_apply] at hu
    refine ⟨σ.val x₀ ![v, u] • u, ?_⟩
    rw [← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_apply, smul_eq_mul]
    exact mul_self_pos.mpr hu
  -- a ball of radius `2ρ` around `ψ x₀` in the target of the extended chart `ψ` at `x₀`
  obtain ⟨ρ, hρ, hball⟩ :
      ∃ ρ > 0, Metric.ball (extChartAt I x₀ x₀) (2 * ρ) ⊆ (extChartAt I x₀).target := by
    obtain ⟨ε, hε, hb⟩ :=
      Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) x₀) _ (mem_extChartAt_target x₀)
    exact ⟨ε / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  -- the chart vector `e`, shorter than `ρ`, of the tangent vector `κ • u` at `x₀`
  set e₀ : E := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀ u
  set κ : ℝ := ρ / (‖e₀‖ + 1)
  have hκ : 0 < κ := by positivity
  have he : ‖κ • e₀‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg hκ.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg e₀]
  refine ⟨κ • e₀, ?_, ?_⟩
  · rw [map_smul, Bundle.Trivialization.symmL_continuousLinearMapAt _
      (FiberBundle.mem_baseSet_trivializationAt' x₀), ← SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_apply, smul_eq_mul]
    exact mul_pos hκ hu
  -- near `x₀`, the point `ψ x` lies within `ρ` of `ψ x₀`, and `c • e` is shorter than `ρ`
  filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source x₀),
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)]
    with x hx hxρ
  refine ⟨hx, fun c hc ↦ hball (Metric.mem_ball.mpr ?_)⟩
  have hce : ‖c • κ • e₀‖ ≤ ‖κ • e₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  calc dist (extChartAt I x₀ x + c • κ • e₀) (extChartAt I x₀ x₀)
      ≤ dist (extChartAt I x₀ x) (extChartAt I x₀ x₀) + ‖c • κ • e₀‖ := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
        exact norm_add_le _ _
    _ < ρ + ρ := add_lt_add_of_lt_of_le hxρ (hce.trans he.le)
    _ = 2 * ρ := by ring

variable [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
include h

/-- Pairing `a - X_f` with `b` under `σ`: `σ(a - X_f, b) = -σ(b, a) + df(b)`. This is the
integrand of the first variation of the action functional. -/
theorem apply_sub_hamiltonianVectorField (f : M → ℝ) (x : M) (a b : TangentSpace I x) :
    σ.val x ![a - σ.hamiltonianVectorField f x, b] = -σ.val x ![b, a] + mvfderiv I f x b := by
  rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, ← flat_apply, map_sub,
    sub_apply, flat_apply, flat_apply, h.eval₂_hamiltonianVectorField, SmoothBundleForm.eval₂_swap,
    sub_neg_eq_add]

/-- For a jointly `C¹` time-dependent Hamiltonian `H` and a `C¹` map `w` of the plane, the
integrand `t ↦ σ(∂_t w - X_{H_t}(w), ∂_s w)` of the first variation of an action functional,
taken at `(s₀, t)`, is continuous. -/
theorem continuous_apply_sub_hamiltonianVectorField {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry H)) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w) (s₀ : ℝ) :
    Continuous fun t ↦ σ.val (w (s₀, t))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (s₀, t)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)] :=
  ((((σ.isSmoothForm.of_le (by simp)).continuous_apply_mfderiv hw (1, 0) (0, 1)).comp
    (continuous_const.prodMk continuous_id)).neg.add
    (Manifold.continuous_mvfderiv_apply_mfderiv hH hw s₀)).congr fun t ↦
    (h.apply_sub_hamiltonianVectorField (H t) (w (s₀, t)) _ _).symm

/-- Along the chart variation `TauCeti.Manifold.sinChartVariation` of a `C^n` curve `γ`, `n ≥ 1`,
for `C^n` data, the pairing of `γ' - X_{H_t}` with the tangent vectors of chart coordinates `e`,
weighted by the profile `φ`, is continuous. -/
theorem continuous_mul_apply_curveVelocity_sub [I.Boundaryless] {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry H)) {γ : ℝ → M} {x₀ : M}
    {J : Set ℝ} {φ : ℝ → ℝ} {e : E} {n : ℕ∞} (hn : 1 ≤ n) (hJo : IsOpen J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    (hT : ∀ t ∈ J, ∀ c : ℝ, |c| ≤ 1 →
      extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target)
    (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J) (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) :
    Continuous fun t ↦ φ t * σ.val (γ t) ![Manifold.curveVelocity I γ t -
      σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ
        (γ t) e] :=
  have : IsManifold I n M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  (h.continuous_apply_sub_hamiltonianVectorField hH
    ((Manifold.contMDiff_sinChartVariation hJo hJ hT hφ hφJ hγ).of_le (by exact_mod_cast hn))
    0).congr fun t ↦ σ.apply_mfderiv_sinChartVariation hn hJo hJ hT hφ hφJ hγ t

end SmoothTwoForm.IsNondegenerate

end VariationHelpers

/-! ### The first variation formula -/

section FirstVariation

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {w : ℝ × ℝ → M}

namespace SmoothTwoForm.IsNondegenerate

/-- **The first variation of an action functional.** Let `σ` be a nondegenerate two-form, `H` a
jointly `C¹` time-dependent Hamiltonian and `w` a `C¹` map of the plane. If a function `A`, the
area term of an action functional along the loops `w (s, ·)`, has at `s₀` the derivative
`∫₀¹ σ(∂_s w, ∂_t w) dt`, minus that of the area swept out by these loops, then
`A(s) - ∫₀¹ H(t, w(s, t)) dt` has derivative `-∫₀¹ σ(∂_t w - X_{H_t}(w), ∂_s w) dt` at `s₀`,
with all terms taken at `(s₀, t)`. -/
theorem hasDerivAt_sub_intervalIntegral (h : σ.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w)
    {A : ℝ → ℝ} {s₀ : ℝ}
    (hA : HasDerivAt A (∫ t in 0..1, σ.val (w (s₀, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1)]) s₀) :
    HasDerivAt (fun s ↦ A s - ∫ t in 0..1, H t (w (s, t)))
      (-∫ t in 0..1, σ.val (w (s₀, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (s₀, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)]) s₀ := by
  have hσ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  convert hA.sub (Manifold.hasDerivAt_intervalIntegral_apply_comp hH hwc s₀ 0 1) using 1
  rw [← intervalIntegral.integral_neg]
  refine (intervalIntegral.integral_congr fun t _ ↦ by
    rw [h.apply_sub_hamiltonianVectorField (H t) (w (s₀, t)), neg_add, neg_neg,
      ← sub_eq_add_neg]).trans ?_
  exact intervalIntegral.integral_sub
    (((hσ.continuous_apply_mfderiv hwc (1, 0) (0, 1)).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((Manifold.continuous_mvfderiv_apply_mfderiv hH hwc s₀).intervalIntegrable _ _)

end SmoothTwoForm.IsNondegenerate

omit [FiniteDimensional ℝ E] in
/-- Along a variation of the loop `γ`, the first-variation integrand at `s = 0` is written with
the velocity of `γ`. -/
private theorem apply_eq_of_apply_zero {γ : ℝ → M} (h0 : ∀ t, w (0, t) = γ t) {t : ℝ}
    (hwd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I w (0, t)) :
    σ.val (w (0, t))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (0, t)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)] =
      σ.val (γ t) ![Manifold.curveVelocity I γ t - σ.hamiltonianVectorField (H t) (γ t),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)] := by
  have hγw : (fun t ↦ w (0, t)) = γ := funext h0
  have hv : Manifold.curveVelocity I γ t = mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) := by
    rw [← hγw]
    exact Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ w (a, b)) hwd
  rw [hv, h0 t]

omit [FiniteDimensional ℝ E] in
/-- **The first variation vanishes at an orbit.** Along a variation `w` of a curve `γ` solving
`γ' = X_{H_t}(γ)` between the times `a` and `b`, such as a `1`-periodic orbit or a seamed solution,
differentiable along `s = 0`, the integrand `σ(∂_t w - X_{H_t}(w), ∂_s w)` of the first variation
formula vanishes at `s = 0` and those times, since `∂_t w(0, t) = γ'(t) = X_{H_t}(γ(t))`; so does
its integral from `a` to `b`. -/
theorem SmoothTwoForm.intervalIntegral_apply_sub_hamiltonianVectorField_eq_zero {γ : ℝ → M}
    {a b : ℝ} (horbit : ∀ t ∈ uIoo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H t) (γ t))))
    (hwd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I w (0, t)) (h0 : ∀ t, w (0, t) = γ t) :
    ∫ t in a..b, σ.val (w (0, t))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (0, t)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)] = 0 := by
  refine (intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  have hv : Manifold.curveVelocity I γ t = σ.hamiltonianVectorField (H t) (γ t) := by
    rw [← Manifold.curveVelocityWithin_univ]
    exact Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (horbit t ht).hasMFDerivWithinAt uniqueDiffWithinAt_univ
  rw [apply_eq_of_apply_zero h0 (hwd t), hv, sub_self]
  exact (σ.val (γ t)).map_coord_zero 0 rfl

end FirstVariation

/-! ### Chart variations of a loop -/

section ChartVariation

variable {γ : ℝ → M} {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E}

/-- The chart variation of a `1`-periodic loop, with a `1`-periodic set of times and profile, is
`1`-periodic in `t`. -/
private theorem sinChartVariation_add_one (hγ : ∀ t, γ (t + 1) = γ t)
    (hJ : ∀ t, t + 1 ∈ J ↔ t ∈ J) (hφ : ∀ t, φ (t + 1) = φ t) (z : ℝ × ℝ) :
    Manifold.sinChartVariation I γ x₀ J φ e (z.1, z.2 + 1) =
      Manifold.sinChartVariation I γ x₀ J φ e z := by
  by_cases h : z.2 ∈ J
  · simp only [Manifold.sinChartVariation_apply, Manifold.chartVariation_of_mem h,
      Manifold.chartVariation_of_mem ((hJ _).mpr h), hγ, hφ]
  · simp only [Manifold.sinChartVariation_apply, Manifold.chartVariation_of_notMem h,
      Manifold.chartVariation_of_notMem (mt (hJ _).mp h), hγ]

end ChartVariation

/-! ### Loops along which the first variation vanishes -/

section CriticalLoops

open Real

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {γ : ℝ → M} {n : ℕ∞}

namespace SmoothTwoForm.IsNondegenerate

/-- **The chart variations of a loop.** Let `γ` be a `C^n` loop, `n ≥ 1`, along all of whose `C^n`
variations through loops the first variation vanishes at `s = 0`. Let `J` be an open `1`-periodic
set of times on which `γ` stays in the chart at `x₀`, and `φ` a `C^n` `1`-periodic profile
supported in `J` such that the points `ψ (γ t) + (c φ(t)) • e`, `|c| ≤ 1`, stay in the chart
target. Write `g t` for the pairing of the obstruction `γ' - X_H` at `t` with the tangent vector of
chart coordinates `e` at `γ t`. Then `∫₀¹ φ g = 0`, and `φ g` is continuous. -/
private theorem integral_mul_apply_eq_zero [I.Boundaryless] (h : σ.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hn : 1 ≤ n)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (hγper : ∀ t, γ (t + 1) = γ t)
    (hvar : ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n w →
      (∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) → (∀ t, w (0, t) = γ t) →
      ∫ t in 0..1, σ.val (w (0, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (0, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)] = 0)
    {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E} (hJo : IsOpen J) (hJper : ∀ t, t + 1 ∈ J ↔ t ∈ J)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    (hT : ∀ t ∈ J, ∀ c : ℝ, |c| ≤ 1 →
      extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target)
    (hφ : ContDiff ℝ n φ) (hφper : ∀ t, φ (t + 1) = φ t) (hφJ : tsupport φ ⊆ J) :
    (∫ t in 0..1, φ t * σ.val (γ t) ![Manifold.curveVelocity I γ t -
        σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ
          (γ t) e]) = 0 ∧
      Continuous fun t ↦ φ t * σ.val (γ t) ![Manifold.curveVelocity I γ t -
        σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ
          (γ t) e] := by
  have : IsManifold I n M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (Manifold.sinChartVariation I γ x₀ J φ e) :=
    Manifold.contMDiff_sinChartVariation hJo hJ hT hφ hφJ hγ
  -- the first-variation integrand along the chart variation is `φ g`
  refine ⟨(intervalIntegral.integral_congr fun t _ ↦ (σ.apply_mfderiv_sinChartVariation hn hJo hJ
    hT hφ hφJ hγ t).symm).trans (hvar hwc (sinChartVariation_add_one hγper hJper hφper)
      (Manifold.sinChartVariation_zero hJ)),
    h.continuous_mul_apply_curveVelocity_sub hH hn hJo hJ hT hφ hφJ hγ⟩

/-- **Loops along which the first variation vanishes are periodic orbits.** Let `σ` be a
nondegenerate two-form on a manifold without boundary modelled on a finite-dimensional space, and
`H` a jointly `C¹` Hamiltonian, `1`-periodic in time. Let `γ` be a `1`-periodic `C^n` loop,
`n ≥ 1`, such that for every `C^n` variation `w` through loops starting at `γ`,
`∫₀¹ σ(∂_t w - X_{H_t}(w), ∂_s w) dt = 0` at `s = 0`. Then `γ` is a `1`-periodic orbit of
`X_H`. -/
theorem mem_periodicSolutions_of_forall_integral_eq_zero [I.Boundaryless]
    (h : σ.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hP : ∀ t, H (t + 1) = H t) (hn : 1 ≤ n) (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hγper : ∀ t, γ (t + 1) = γ t)
    (hvar : ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n w →
      (∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) → (∀ t, w (0, t) = γ t) →
      ∫ t in 0..1, σ.val (w (0, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (0, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)] = 0) :
    γ ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1 := by
  have hγd : MDifferentiable 𝓘(ℝ, ℝ) I γ :=
    hγ.mdifferentiable (by exact_mod_cast (zero_lt_one.trans_le hn).ne')
  have hγp : Periodic γ 1 := hγper
  refine TauCeti.mem_periodicSolutions.mpr ⟨fun t₀ ↦ ?_, hγper⟩
  suffices hv : Manifold.curveVelocity I γ t₀ = σ.hamiltonianVectorField (H t₀) (γ t₀) by
    rw [← hv]
    exact Manifold.hasMFDerivAt_curveVelocity (hγd t₀)
  by_contra hne
  set x₀ := γ t₀
  -- a chart vector `e` whose tangent vector at `x₀` pairs positively with the obstruction
  -- `γ' - X_H` at `t₀`
  obtain ⟨e, he, hU⟩ :=
    h.exists_pos_apply_and_eventually_add_smul_mem_target (sub_ne_zero.mpr hne)
  -- a radius `δ ≤ 1/4` of times near `t₀` along which `γ` stays in the chart at `x₀` and the
  -- points displaced by at most `e` stay in the chart target
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := Metric.eventually_nhds_iff.mp
    ((hγ.continuous.continuousAt (x := t₀)).eventually hU)
  set δ := min δ₀ (1 / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hγU : ∀ t, |t - t₀| < δ → γ t ∈ (extChartAt I x₀).source ∧ ∀ c : ℝ, |c| ≤ 1 →
      extChartAt I x₀ (γ t) + c • e ∈ (extChartAt I x₀).target := fun t ht ↦
    hδ₀U (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))
  -- `g t` pairs the obstruction at `t` with the tangent vector of chart coordinates `e`
  set g : ℝ → ℝ := fun t ↦ σ.val (γ t) ![Manifold.curveVelocity I γ t -
    σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e]
  have hg₀ : 0 < g t₀ := he
  have hgper : Periodic g 1 := fun t ↦ by
    simp only [g]
    rw [hγp.curveVelocity_add, hP, hγper]
  -- the bump of radius `r ≤ δ`, supported where `cos (2π(t - t₀)) > cos (πr)`, has a chart
  -- variation, so `∫₀¹ φ g = 0` with `φ g` continuous
  have hcosr : ∀ r, 0 < r → r ≤ 1 / 2 → cos (2 * π * r) < cos (π * r) :=
    fun r hr hr2 ↦ cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  have hcos1 : ∀ r, 0 < r → r ≤ 1 / 2 → cos (π * r) < 1 := fun r hr hr2 ↦ by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [pi_pos])
      (by positivity : 0 < π * r)
  have hbump : ∀ r, 0 < r → r ≤ δ → (∫ t in 0..1, periodicBump t₀ (cos (π * r)) t * g t) = 0 ∧
      Continuous fun t ↦ periodicBump t₀ (cos (π * r)) t * g t := by
    intro r hr hrδ
    have hr2 : r ≤ 1 / 2 := hrδ.trans hδ2
    set J := {t | cos (2 * π * r) < cos (2 * π * (t - t₀))}
    -- on `J`, `γ` stays in the chart and the displaced points stay in its target, by periodicity
    have hJγ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source ∧ ∀ c : ℝ, |c| ≤ 1 →
        extChartAt I x₀ (γ t) + c • e ∈ (extChartAt I x₀).target := by
      intro t ht
      obtain ⟨k, hk⟩ := exists_abs_sub_int_lt_of_cos_lt hr.le ht
      have h' := hγU (t - k * 1) (by
        rw [mul_one, show t - k - t₀ = t - t₀ - k by ring]
        exact hk.trans_le hrδ)
      rwa [hγp.sub_int_mul_eq] at h'
    refine integral_mul_apply_eq_zero h hH hn hγ hγper hvar
      (isOpen_lt continuous_const (by fun_prop))
      (fun t ↦ by simp only [mem_ofPred_eq,
        show 2 * π * (t + 1 - t₀) = 2 * π * (t - t₀) + 2 * π by ring, cos_add_two_pi])
      (fun t ht ↦ (hJγ t ht).1) (fun t ht c hc1 ↦ ?_) (contDiff_periodicBump _ _)
      (periodicBump_add_one _ _)
      ((tsupport_periodicBump_subset (hcos1 r hr hr2)).trans fun t ht ↦
        (hcosr r hr hr2).trans_le ht)
    -- the amplitude `c φ(t)` stays in `[-1, 1]`
    refine (hJγ t ht).2 _ ?_
    rw [abs_mul, abs_of_nonneg (periodicBump_nonneg _ _ _)]
    exact (mul_le_mul hc1 (periodicBump_le_one _ _ _) (periodicBump_nonneg _ _ _)
      zero_le_one).trans_eq (one_mul 1)
  -- `g` is continuous at `t₀`, where it agrees with `φ g` for a bump `φ` equal to `1` near `t₀`
  have hgcont : ContinuousAt g t₀ := by
    refine (hbump δ hδ le_rfl).2.continuousAt.congr ?_
    filter_upwards [eventually_periodicBump_eq_one (hcos1 δ hδ hδ2)] with t ht
    rw [ht, one_mul]
  -- a bump supported, on `[t₀ - 1/2, t₀ + 1/2]`, where `g > 0` gives a nonnegative continuous
  -- periodic `φ g` with zero integral over a period, but `φ g = g > 0` at `t₀`
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.mp (hgcont.eventually (lt_mem_nhds hg₀))
  set r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hr2 : r ≤ 1 / 2 := (min_le_left _ _).trans hδ2
  obtain ⟨hint, hcont⟩ := hbump r hr (min_le_left _ _)
  have hnn : ∀ t ∈ Icc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1),
      0 ≤ periodicBump t₀ (cos (π * r)) t * g t := by
    intro t ht
    by_cases hb : periodicBump t₀ (cos (π * r)) t = 0
    · simp [hb]
    have hlt := lt_cos_of_periodicBump_ne_zero (hcos1 r hr hr2) hb
    rw [show π * r = 2 * π * (r / 2) by ring] at hlt
    obtain ⟨k, hk⟩ := exists_abs_sub_int_lt_of_cos_lt (by positivity) hlt
    -- the only integer within `r / 2 ≤ 1/4` of `t - t₀ ∈ [-1/2, 1/2]` is `0`
    have hk0 : k = 0 := by
      have htt : |t - t₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : |(k : ℝ)| < 1 := by
        calc |(k : ℝ)| = |(t - t₀) - (t - t₀ - k)| := by ring_nf
          _ ≤ |t - t₀| + |t - t₀ - k| := abs_sub _ _
          _ < 1 := by linarith
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
    subst hk0
    rw [Int.cast_zero, sub_zero] at hk
    exact mul_nonneg (periodicBump_nonneg _ _ _)
      (hεg (by rw [Real.dist_eq]; linarith [min_le_right δ ε])).le
  have heq : periodicBump t₀ (cos (π * r)) t₀ * g t₀ = 0 :=
    Periodic.eqOn_zero_of_intervalIntegral_eq_zero
    (fun t ↦ by simp only [periodicBump_add_one, hgper t]) hcont hnn hint
    (⟨by linarith, by linarith⟩ : t₀ ∈ Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1))
  rw [(eventually_periodicBump_eq_one (hcos1 r hr hr2)).self_of_nhds, one_mul] at heq
  exact hg₀.ne' heq

/-- **Paths along whose interior chart variations the first variation vanishes solve Hamilton's
equation.** Let `σ` be a nondegenerate two-form on a manifold without boundary modelled on a
finite-dimensional space, `H` a jointly `C¹` Hamiltonian and `γ` a `C^n` path, `n ≥ 1`. Suppose
that `∫₀¹ φ g = 0` for every open set `J ⊆ (0, 1)` of times on which `γ` stays in the chart at
`x₀`, every chart vector `e` and every `C^n` profile `φ` supported in `J` such that the points
`ψ (γ t) + (c φ(t)) • e`, `|c| ≤ 1`, stay in the chart target, where `g t` is the pairing of the
obstruction `γ' - X_H` at `t` with the tangent vector of chart coordinates `e` at `γ t`. This
holds when the first variation vanishes along the chart variations
`TauCeti.Manifold.sinChartVariation`, which leave `γ` unchanged outside `J`, so in particular at
the times `0` and `1`. Then `γ' = X_{H_t}(γ)` at every time `t₀ ∈ [0, 1]`. -/
theorem curveVelocity_eq_hamiltonianVectorField_of_forall_integral_mul_eq_zero [I.Boundaryless]
    (h : σ.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hn : 1 ≤ n)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hint : ∀ ⦃x₀ : M⦄ ⦃J : Set ℝ⦄ ⦃φ : ℝ → ℝ⦄ ⦃e : E⦄, IsOpen J → J ⊆ Ioo 0 1 →
      (∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) →
      (∀ t ∈ J, ∀ c : ℝ, |c| ≤ 1 →
        extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target) →
      ContDiff ℝ n φ → tsupport φ ⊆ J →
      ∫ t in 0..1, φ t * σ.val (γ t) ![Manifold.curveVelocity I γ t -
        σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ
          (γ t) e] = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Manifold.curveVelocity I γ t₀ = σ.hamiltonianVectorField (H t₀) (γ t₀) := by
  by_contra hne
  set x₀ := γ t₀
  -- a chart vector `e` whose tangent vector at `x₀` pairs positively with the obstruction
  -- `γ' - X_H` at `t₀`, and a radius `δ` of times near `t₀` along which `γ` stays in the chart at
  -- `x₀` and the points displaced by at most `e` stay in the chart target
  obtain ⟨e, he, hU⟩ :=
    h.exists_pos_apply_and_eventually_add_smul_mem_target (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp
    ((hγ.continuous.continuousAt (x := t₀)).eventually hU)
  -- `g t` pairs the obstruction at `t` with the tangent vector of chart coordinates `e`
  set g : ℝ → ℝ := fun t ↦ σ.val (γ t) ![Manifold.curveVelocity I γ t -
    σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e]
  -- on a set of times within `δ` of `t₀`, `γ` stays in the chart, and the points displaced by a
  -- bump profile stay in the chart target
  have hJ : ∀ {K : Set ℝ}, K ⊆ Metric.ball t₀ δ → ∀ t ∈ K, γ t ∈ (extChartAt I x₀).source :=
    fun hK t ht ↦ (hδU (hK ht)).1
  have hT : ∀ {K : Set ℝ} {c' : ℝ} (φ : ContDiffBump c'), K ⊆ Metric.ball t₀ δ → ∀ t ∈ K,
      ∀ c : ℝ, |c| ≤ 1 → extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target :=
    fun φ hK t ht c hc1 ↦ (hδU (hK ht)).2 _ (by
      rw [abs_mul, abs_of_nonneg φ.nonneg]
      exact (mul_le_mul hc1 φ.le_one φ.nonneg zero_le_one).trans_eq (one_mul 1))
  -- `φ g` is continuous for the bumps `φ` near `t₀`, with `∫₀¹ φ g = 0` for those supported in
  -- `(0, 1)`, so `g t₀ = 0`; but `g t₀ > 0`
  refine he.ne' (eq_zero_of_intervalIntegral_contDiffBump_mul_eq_zero (g := g)
    zero_ne_one (by simpa only [uIcc_of_le zero_le_one] using ht₀) hδ
    (fun φ hφ ↦ (h.continuous_mul_apply_curveVelocity_sub hH hn Metric.isOpen_ball
      (hJ subset_rfl) (hT φ subset_rfl) φ.contDiff hφ hγ).continuousOn)
    fun φ hφ ↦ hint (Metric.isOpen_ball.inter isOpen_Ioo) inter_subset_right
      (hJ inter_subset_left) (hT φ inter_subset_left) φ.contDiff
        (by simpa only [uIoo_of_le zero_le_one] using hφ))

end SmoothTwoForm.IsNondegenerate

end CriticalLoops

end TauCeti
