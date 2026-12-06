/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Monotonicity of functions along integral curves

Let `γ` be an integral curve of a vector field `v` on a manifold, and `f` a real function,
differentiable along `γ`, with `df(v) ≤ 0` along `γ`. Then `f` never increases along `γ`. If
moreover `df(v) < 0` at `γ s`, then `f` drops strictly below `f (γ s)` at every later time, with no
further sign condition at the later points.

These are the monotonicity statements behind the deformation of sublevels along descending
vector fields, which are allowed to vanish away from the region being deformed.

If instead `df(v) = 0` along an integral curve defined on a preconnected set of times, then
`f` is constant along it. This is the conservation statement behind first integrals of a vector
field. More generally, a map `g` into a normed space with `dg(v)` equal to a constant vector
`c` along the curve moves affinely, `g (γ t) = g (γ t₀) + (t - t₀) • c`: in coordinates
straightening `v` to a constant field, its integral curves are straight lines. The same constancy
holds for a map `g` into another manifold with `dg(v) = 0` along an integral curve on an open
preconnected set of times: the curve then stays in one fibre of `g`. Conversely, if `g` is
constant along an integral curve near a time, then `dg(v) = 0` at the point of the curve at that
time.

On a boundaryless manifold modelled on a Banach space, local integral curves of a `C¹` field pass
through every point, so a function differentiable at a point, and keeping its value there along
every integral curve of the field on an open interval through that point, is stationary along the
field there (`TauCeti.mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn`). Together with the
constancy statement, this characterizes the first integrals of a `C¹` vector field: the functions
with `df(v) = 0` are exactly those constant along its integral curves
(`TauCeti.forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn`).

If `df(v) > 0` is only known at the points of `γ` on a level `f⁻¹(c)`, then `γ` crosses that level
only upwards: once `f (γ a) ≥ c`, it stays in `{f > c}` at every later time, and once
`f (γ b) ≤ c`, it was in `{f < c}` at every earlier time. This is how the trajectories of a vector
field pointing out of a domain `{f ≤ c}` along its boundary are shown never to re-enter it.

Finally, an integral curve along which the vector field vanishes does not move at all: it is a
constant curve. On a Hausdorff manifold it suffices that the field vanishes at one point of the
curve and is `C¹` there, by uniqueness of integral curves. This holds for integral curves on any
preconnected set of times, including those with an endpoint such as `[0, ∞)`: a forward trajectory
starting at an equilibrium stays there.

Comparing with constant curves, a curve on a preconnected parameter set whose velocity vanishes
whenever it lies in an open set `U` stays at the point where it first meets `U`
(`IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero`). Hence a chord of time-dependent vector
fields vanishing on `U`, from `L₀` to `L₁`, never meets `U` when `L₀` and `L₁` have no common
point in `U` (`TauCeti.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero`). This is how a Hamiltonian
chord is shown to stay out of a region on which its Hamiltonian vector fields vanish.

## Main declarations

* `IsMIntegralCurve.antitone_comp`: `f` is antitone along `γ`.
* `IsMIntegralCurve.lt_of_mvfderiv_apply_lt_zero`: `f` strictly decreases along `γ` after a time
  at which `df(v) < 0`.
* `IsMIntegralCurve.antitone_comp_of_ne_zero`,
  `IsMIntegralCurve.lt_of_mvfderiv_apply_lt_zero_of_ne_zero`: the same for a `C¹` field, with `f`
  differentiable and `df(v) ≤ 0` only where `v ≠ 0`.
* `IsMIntegralCurveOn.strictAntiOn_comp`: `f` strictly decreases along an integral curve on a
  convex set of times when `df(v) < 0` along `γ` at its interior times.
* `IsMIntegralCurveOn.apply_eq_add_smul_of_mvfderiv_apply_eq`: a map `g` into a normed space
  moves affinely along `γ` when `dg(v)` is constant along it.
* `IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero`: `f` is constant along `γ` when
  `df(v) = 0` along it.
* `IsMIntegralCurveOn.apply_eq_of_mfderiv_apply_eq_zero`: a manifold-valued map `g` is constant
  along `γ` when `dg(v) = 0` along it.
* `IsMIntegralCurveAt.mfderiv_apply_eq_zero_of_eventuallyEq_const`: `dg(v) = 0` along `γ` where
  `g` is constant along `γ`.
* `TauCeti.mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn`: `df(v) = 0` at `x` when `f`
  keeps the value `f x` along every integral curve through `x` of the field `v`, `C¹` at `x`.
* `TauCeti.forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn`: `df(v) = 0` everywhere
  exactly when `f` is constant along every integral curve of the `C¹` field `v` on an open interval.
* `IsMIntegralCurveOn.lt_apply_of_le_apply`, `IsMIntegralCurveOn.apply_lt_of_apply_le`: `γ` crosses
  a level of `f` only upwards when `df(v) > 0` along that level.
* `IsMIntegralCurve.apply_eq_of_forall_eq_zero`: an integral curve along which the vector field
  vanishes is constant.
* `IsMIntegralCurveOn.apply_eq_of_eq_zero` and `IsMIntegralCurve.apply_eq_of_eq_zero`: an integral
  curve through a zero of the field, at which the field is `C¹`, is constant.
* `IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero`: a curve whose velocity vanishes in an open
  set `U` stays at the point where it meets `U`.
* `TauCeti.apply_notMem_of_hasMFDerivWithinAt_of_eq_zero`: a chord of vector fields vanishing on an
  open set `U`, between two sets without common point in `U`, never meets `U`.
-/

public section

open Filter Set
open scoped Manifold Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {f : M → ℝ}

namespace IsMIntegralCurve

/-- **Monotonicity along an integral curve.** If `f` is differentiable along an integral curve `γ`
of `v` and `df(v) ≤ 0` along `γ`, then `f` is antitone along `γ`. -/
theorem antitone_comp (hγ : IsMIntegralCurve γ v)
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, mvfderiv I f (γ t) (v (γ t)) ≤ 0) : Antitone (f ∘ γ) :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ TauCeti.Manifold.hasDerivAt_comp_curve (hf t) (hγ t)) hvf

/-- **Strict decrease along an integral curve.** If `f` is differentiable along an integral curve
`γ` of `v`, `df(v) ≤ 0` along `γ` and `df(v) < 0` at `γ s`, then `f (γ t) < f (γ s)` for every
`t > s`. -/
theorem lt_of_mvfderiv_apply_lt_zero (hγ : IsMIntegralCurve γ v)
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, mvfderiv I f (γ t) (v (γ t)) ≤ 0) {s t : ℝ}
    (hs : mvfderiv I f (γ s) (v (γ s)) < 0) (hst : s < t) : f (γ t) < f (γ s) := by
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve (hf s) (hγ s)
  -- Some time `z ∈ (s, t)` has negative slope `(f (γ z) - f (γ s)) / (z - s)`, so
  -- `f (γ t) ≤ f (γ z) < f (γ s)`.
  obtain ⟨z, hz, hzt⟩ := ((hd.hasDerivWithinAt.limsup_slope_le' (lt_irrefl s) hs).and
    (Ioo_mem_nhdsGT hst)).exists
  rw [slope_def_field, div_neg_iff] at hz
  have hzs : (f ∘ γ) z < (f ∘ γ) s := by
    rcases hz with ⟨-, h⟩ | ⟨h, -⟩
    · linarith [hzt.1]
    · linarith
  exact (hγ.antitone_comp hf hvf hzt.2.le).trans_lt hzs

/-- **An integral curve along which the field vanishes is constant.** If `v (γ t) = 0` for every
`t`, then the integral curve `γ` of `v` has zero derivative everywhere, so it is constant. -/
theorem apply_eq_of_forall_eq_zero [IsManifold I 1 M] (hγ : IsMIntegralCurve γ v)
    (hv : ∀ t, v (γ t) = 0) (s t : ℝ) : γ t = γ s :=
  MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun u ↦ (hγ u).mdifferentiableAt)
    (fun u ↦ by
      rw [(hγ u).mfderiv, hv u, ContinuousLinearMap.smulRight_zero]
      -- The two zeros live in the tangent-space and the model-space spelling of one type.
      rfl) t s

/-- **An integral curve through a zero of the field is constant.** On a Hausdorff manifold, if an
integral curve `γ` of `v` on a preconnected set of times `s`, possibly with endpoints such as
`[0, ∞)`, passes through a zero of `v` at the time `t₀`, and `v` is `C¹` at that point, then `γ`
stays at that point on `s`: by uniqueness of integral curves, which holds from an endpoint as well,
it agrees with the constant curve, an integral curve because `v` vanishes. -/
theorem _root_.IsMIntegralCurveOn.apply_eq_of_eq_zero [IsManifold I 1 M] [T2Space M] {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) (h : v (γ t₀) = 0)
    {t : ℝ} (ht : t ∈ s) : γ t = γ t₀ :=
  ((((isMIntegralCurve_const h).isMIntegralCurveOn s).eqOn_of_isPreconnected hγ hs ht₀
    (fun _ _ ↦ hv) rfl) ht).symm

/-- **A global integral curve through a zero of the field is constant.** On a Hausdorff manifold,
if the field `v` vanishes at the point `γ t₀` of a global integral curve `γ` and is `C¹` at that
point, then `γ` is the constant curve at that point. -/
theorem apply_eq_of_eq_zero [IsManifold I 1 M] [T2Space M] {t₀ : ℝ}
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (hγ : IsMIntegralCurve γ v) (h : v (γ t₀) = 0) (t : ℝ) : γ t = γ t₀ :=
  (hγ.isMIntegralCurveOn univ).apply_eq_of_eq_zero isPreconnected_univ (mem_univ t₀)
    hv h (mem_univ t)

/-- **Monotonicity along an integral curve, away from the zeros of the field.** Let `v` be a `C¹`
vector field on a Hausdorff manifold, and `f` a real function which is differentiable with
`df(v) ≤ 0` at every point where `v` does not vanish. Then `f` is antitone along every integral
curve of `v`: an integral curve through a zero of `v` is constant, and any other one stays where
`v ≠ 0`. Nothing is assumed of `f` at the zeros of `v`. -/
theorem antitone_comp_of_ne_zero [IsManifold I 1 M] [T2Space M]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hγ : IsMIntegralCurve γ v)
    (hf : ∀ x, v x ≠ 0 → MDifferentiableAt I 𝓘(ℝ) f x)
    (hvf : ∀ x, v x ≠ 0 → mvfderiv I f x (v x) ≤ 0) : Antitone (f ∘ γ) := by
  by_cases h : ∃ u, v (γ u) = 0
  · -- the curve passes through a zero of `v`, so it is constant
    obtain ⟨u, hu⟩ := h
    intro a b _
    simp only [Function.comp_apply, hγ.apply_eq_of_eq_zero (hv _) hu a,
      hγ.apply_eq_of_eq_zero (hv _) hu b, le_refl]
  · exact hγ.antitone_comp (fun u ↦ hf _ (not_exists.1 h u)) fun u ↦ hvf _ (not_exists.1 h u)

/-- **Strict decrease along an integral curve, away from the zeros of the field.** Let `v` be a
`C¹` vector field on a Hausdorff manifold, and `f` a real function which is differentiable with
`df(v) ≤ 0` at every point where `v` does not vanish. If `df(v) < 0` at `γ s` for an integral
curve `γ` of `v`, then `f (γ t) < f (γ s)` for every `t > s`. -/
theorem lt_of_mvfderiv_apply_lt_zero_of_ne_zero [IsManifold I 1 M] [T2Space M]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hγ : IsMIntegralCurve γ v)
    (hf : ∀ x, v x ≠ 0 → MDifferentiableAt I 𝓘(ℝ) f x)
    (hvf : ∀ x, v x ≠ 0 → mvfderiv I f x (v x) ≤ 0) {s t : ℝ}
    (hs : mvfderiv I f (γ s) (v (γ s)) < 0) (hst : s < t) : f (γ t) < f (γ s) := by
  -- `v` does not vanish at `γ s`, so the curve is not constant and avoids the zeros of `v`
  have hvs : v (γ s) ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, map_zero] at hs)
  have h (u : ℝ) : v (γ u) ≠ 0 := fun hu ↦ by
    rw [hγ.apply_eq_of_eq_zero (hv _) hu s] at hvs
    exact hvs hu
  exact hγ.lt_of_mvfderiv_apply_lt_zero (fun u ↦ hf _ (h u)) (fun u ↦ hvf _ (h u)) hs hst

end IsMIntegralCurve

/-! ### Curves whose velocity vanishes in an open set -/

/-- **A curve is constant while its velocity vanishes in an open set.** Let `γ` be continuous on
a preconnected real parameter set `s`, and let `U` be an open subset of `M`. Suppose that at every
time of `s` at which `γ` lies in `U`, its velocity within `s` is zero. If `γ` lies in `U` at some
time `t₀ ∈ s`, then `γ` stays at `γ t₀` throughout `s`. The times may be endpoints of `s`, and
the curve may meet the boundary of `M`. -/
theorem IsPreconnected.apply_eq_of_hasMFDerivWithinAt_zero [IsManifold I 1 M] [T2Space M]
    {s : Set ℝ} {U : Set M} {t₀ t : ℝ} (hs : IsPreconnected s) (hU : IsOpen U)
    (hγc : ContinuousOn γ s) (hγ : ∀ t ∈ s, γ t ∈ U → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t 0)
    (ht₀ : t₀ ∈ s) (hU₀ : γ t₀ ∈ U) (ht : t ∈ s) : γ t = γ t₀ := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  -- The set of times at which `γ` is at `γ t₀` is open in `s`: near such a time `γ` stays in
  -- `U`, so on an interval around it, it is an integral curve of the zero field through a zero
  -- of that field, hence constant.
  have hopen : IsOpen {t : s | γ t = γ t₀} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, hts⟩ (htt : γ t = γ t₀)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1
      ((hγc t hts).preimage_mem_nhdsWithin (hU.mem_nhds (htt ▸ hU₀)))
    have hs' : IsPreconnected (Metric.ball t ε ∩ s) := by
      rw [Real.ball_eq_Ioo]
      exact (ordConnected_Ioo.inter (isPreconnected_iff_ordConnected.1 hs)).isPreconnected
    have hγ' : IsMIntegralCurveOn γ (fun x ↦ (0 : TangentSpace I x)) (Metric.ball t ε ∩ s) :=
      fun t' ht' ↦ by
        rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
          ContinuousLinearMap.toSpanSingleton_zero]
        exact (hγ t' ht'.2 (hεU ht')).mono inter_subset_right
    have hmem : {t' | γ t' = γ t₀} ∈ 𝓝[s] t := by
      filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds t hε)] with t' ht'
      rw [hγ'.apply_eq_of_eq_zero hs' ⟨Metric.mem_ball_self hε, hts⟩
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I) _) rfl ⟨ht'.2, ht'.1⟩, htt]
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.preimage_mem_comap hmem
  have hall := IsClopen.eq_univ (s := {t : s | γ t = γ t₀})
    ⟨isClosed_eq hγc.domRestrict continuous_const, hopen⟩ ⟨⟨t₀, ht₀⟩, rfl⟩
  exact (Set.eq_univ_iff_forall.mp hall ⟨t, ht⟩ :)

namespace TauCeti

/-- **A chord avoids an open set in which its vector fields vanish.** Let `X_t` be time-dependent
vector fields vanishing on an open set `U`, and let `γ` be a curve with `γ'(t) = X_t(γ(t))` for
`t ∈ [a, b]`, velocities taken within `[a, b]`. If `γ` starts in `L₀`, ends in `L₁`, and `L₀` and
`L₁` have no common point in `U`, then `γ` never meets `U`: on entering `U` it would stop, so it
would stay at one point of `U` common to `L₀` and `L₁`. -/
theorem apply_notMem_of_hasMFDerivWithinAt_of_eq_zero [IsManifold I 1 M] [T2Space M]
    {U L₀ L₁ : Set M} {X : ℝ → (x : M) → TangentSpace I x} {a b t : ℝ} (hU : IsOpen U)
    (hL : ∀ x ∈ L₀, x ∈ L₁ → x ∉ U) (hX : ∀ t ∈ Icc a b, ∀ x ∈ U, X t x = 0)
    (hγ : ∀ t ∈ Icc a b,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))))
    (ha : γ a ∈ L₀) (hb : γ b ∈ L₁) (ht : t ∈ Icc a b) : γ t ∉ U := by
  intro htU
  have hab : a ≤ b := ht.1.trans ht.2
  -- In `U` the curve has velocity `0`, so it stays at `γ t`.
  have hconst (t' : ℝ) (ht' : t' ∈ Icc a b) : γ t' = γ t :=
    isPreconnected_Icc.apply_eq_of_hasMFDerivWithinAt_zero hU
      (fun t' ht' ↦ (hγ t' ht').continuousWithinAt)
      (fun t' ht' hU' ↦ by
        have := hγ t' ht'
        rwa [hX t' ht' _ hU', ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
          ContinuousLinearMap.toSpanSingleton_zero] at this)
      ht htU ht'
  exact hL _ (hconst a (left_mem_Icc.2 hab) ▸ ha) (hconst b (right_mem_Icc.2 hab) ▸ hb) htU

end TauCeti

namespace IsMIntegralCurveOn

/-- **Affine motion along an integral curve.** If a map `g` into a normed space is differentiable
along an integral curve `γ` of `v` on a preconnected set of times `s`, such as an interval, and
`dg(v)` is a constant vector `c` along `γ` on `s`, then `g` moves affinely along `γ` on `s`:
`g (γ t) = g (γ t₀) + (t - t₀) • c`. -/
theorem apply_eq_add_smul_of_mvfderiv_apply_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {c : F} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ v s)
    (hs' : IsPreconnected s) (hg : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, F) g (γ t))
    (hvg : ∀ t ∈ s, mvfderiv I g (γ t) (v (γ t)) = c) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g (γ t) = g (γ t₀) + (t - t₀) • c := by
  -- The map `u ↦ g (γ u) - u • c` has derivative `dg(v) - c = 0` on the convex set `s`.
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt (fun r ↦ g (γ r) - r • c) 0 s u := by
    have h := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hg u hu) (hγ u hu)
    rw [hvg u hu] at h
    simpa using h.fun_sub ((hasDerivWithinAt_id u s).smul_const c)
  have hconv : Convex ℝ s := Real.convex_iff_isPreconnected.2 hs'
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ 0) (C := 0) hd
    (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, sub_smul]
  abel

/-- **Constancy along an integral curve.** If `f` is differentiable along an integral curve `γ` of
`v` on a preconnected set of times `s`, such as an interval, and `df(v) = 0` along `γ` on `s`, then
`f` is constant along `γ` on `s`. -/
theorem apply_eq_of_mvfderiv_apply_eq_zero {s : Set ℝ} (hγ : IsMIntegralCurveOn γ v s)
    (hs' : IsPreconnected s) (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t ∈ s, mvfderiv I f (γ t) (v (γ t)) = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) := by
  simpa using hγ.apply_eq_add_smul_of_mvfderiv_apply_eq hs' hf hvf ht₀ ht

/-- **Strict decrease along an integral curve on a set of times.** If `f` is differentiable along
an integral curve `γ` of `v` on a convex set of times `s`, such as `[0, ∞)`, and `df(v) < 0` at the
points of `γ` at interior times of `s`, then `f` strictly decreases along `γ` on `s`, endpoints
included. -/
theorem strictAntiOn_comp {s : Set ℝ} (hγ : IsMIntegralCurveOn γ v s) (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t ∈ interior s, mvfderiv I f (γ t) (v (γ t)) < 0) : StrictAntiOn (f ∘ γ) s := by
  have hd (t : ℝ) (ht : t ∈ s) := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hf t ht) (hγ t ht)
  refine strictAntiOn_of_deriv_neg hs (fun t ht ↦ (hd t ht).continuousWithinAt) fun t ht ↦ ?_
  rw [((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv]
  exact hvf t ht

/-- **Constancy of a manifold-valued map along an integral curve.** If `g : M → N` is
differentiable along an integral curve `γ` of `v` on an open preconnected set of times `s`, such as
an open interval, and `dg(v) = 0` along `γ` on `s`, then `g` is constant along `γ` on `s`: the
curve stays in one fibre of `g`. -/
theorem apply_eq_of_mfderiv_apply_eq_zero {F H' N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {g : M → N} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hs : IsOpen s) (hs' : IsPreconnected s)
    (hg : ∀ t ∈ s, MDifferentiableAt I J g (γ t))
    (hvg : ∀ t ∈ s, mfderiv I J g (γ t) (v (γ t)) = 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g (γ t) = g (γ t₀) := by
  -- The derivative of `g ∘ γ` at a time `u ∈ s` sends `r` to `r • dg(v) = 0`, so it vanishes.
  have hd (u : ℝ) (hu : u ∈ s) :
      MDifferentiableAt 𝓘(ℝ, ℝ) J (g ∘ γ) u ∧ mfderiv 𝓘(ℝ, ℝ) J (g ∘ γ) u = 0 := by
    have hγu := (hγ u hu).hasMFDerivAt (hs.mem_nhds hu)
    refine ⟨(hg u hu).comp u hγu.mdifferentiableAt, ?_⟩
    rw [mfderiv_comp u (hg u hu) hγu.mdifferentiableAt, hγu.mfderiv]
    refine ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_
    -- The composite sends `r` to `dg (r • v)`; the tangent space of `ℝ` at `u` is `ℝ` itself, so
    -- this unfolding is definitional.
    calc (mfderiv I J g (γ u)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ u))) r
        = mfderiv I J g (γ u) (r • v (γ u)) := rfl
      _ = 0 := by rw [map_smul, hvg u hu, smul_zero]
  -- So `g ∘ γ` is locally constant on the open set `s`, hence constant on its preconnected
  -- subtype.
  have hloc (u : ℝ) (hu : u ∈ s) : (g ∘ γ) =ᶠ[𝓝 u] fun _ ↦ (g ∘ γ) u :=
    MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
      (fun w hw ↦ (hd w hw).1.mdifferentiableWithinAt) hs (fun w hw ↦ (hd w hw).2) hu
  have hlc : IsLocallyConstant (s.domRestrict (g ∘ γ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨u, hu⟩
    exact (continuous_subtypeVal.tendsto (⟨u, hu⟩ : s)).eventually (hloc u hu)
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs'
  exact hlc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₀, ht₀⟩

variable {s : Set ℝ} {c a b : ℝ}

/-- **Integral curves cross a level only upwards.** Let `γ` be an integral curve of `v` on an open
set containing `[a, b]`, with `f ∘ γ` continuous on `[a, b]`, and suppose that `f` is
differentiable with `df(v) > 0` at every point `γ t`, `t ∈ [a, b]`, of the level `f⁻¹(c)`. If
`c ≤ f (γ a)`, then `c < f (γ t)` for every `t ∈ (a, b]`. -/
theorem lt_apply_of_le_apply (hγ : IsMIntegralCurveOn γ v s) (hs : IsOpen s) (hab : Icc a b ⊆ s)
    (hf : ContinuousOn (f ∘ γ) (Icc a b))
    (hvf : ∀ t ∈ Icc a b, f (γ t) = c →
      MDifferentiableAt I 𝓘(ℝ) f (γ t) ∧ 0 < mvfderiv I f (γ t) (v (γ t)))
    (ha : c ≤ f (γ a)) : ∀ ⦃t⦄, t ∈ Ioc a b → c < f (γ t) :=
  TauCeti.lt_image_of_deriv_pos_boundary (g := f ∘ γ) (g' := fun t ↦ mvfderiv I f (γ t) (v (γ t)))
    hf (fun _ ht hft ↦
      ⟨TauCeti.Manifold.hasDerivAt_comp_curve (hvf _ ht hft).1
        ((hγ.isMIntegralCurveAt (hs.mem_nhds (hab ht))).hasMFDerivAt), (hvf _ ht hft).2⟩) ha

/-- **Integral curves cross a level only upwards, looking backwards.** Let `γ` be an integral curve
of `v` on an open set containing `[a, b]`, with `f ∘ γ` continuous on `[a, b]`, and suppose that
`f` is differentiable with `df(v) > 0` at every point `γ t`, `t ∈ [a, b]`, of the level `f⁻¹(c)`.
If `f (γ b) ≤ c`, then `f (γ t) < c` for every `t ∈ [a, b)`. -/
theorem apply_lt_of_apply_le (hγ : IsMIntegralCurveOn γ v s) (hs : IsOpen s) (hab : Icc a b ⊆ s)
    (hf : ContinuousOn (f ∘ γ) (Icc a b))
    (hvf : ∀ t ∈ Icc a b, f (γ t) = c →
      MDifferentiableAt I 𝓘(ℝ) f (γ t) ∧ 0 < mvfderiv I f (γ t) (v (γ t)))
    (hb : f (γ b) ≤ c) : ∀ ⦃t⦄, t ∈ Ico a b → f (γ t) < c := fun _ ht ↦ not_le.1 fun hct ↦
  (hγ.lt_apply_of_le_apply hs ((Icc_subset_Icc_left ht.1).trans hab)
    (hf.mono (Icc_subset_Icc_left ht.1)) (fun u hu ↦ hvf u (Icc_subset_Icc_left ht.1 hu)) hct
    ⟨ht.2, le_rfl⟩).not_ge hb

end IsMIntegralCurveOn

namespace IsMIntegralCurveAt

/-- **A map constant along an integral curve annihilates the field.** If `g : M → N` is
differentiable at `γ t₀` and constant along a local integral curve `γ` of `v` near `t₀`, then
`dg(v) = 0` at `γ t₀`: the velocity of a curve staying in one fibre of `g` is vertical. -/
theorem mfderiv_apply_eq_zero_of_eventuallyEq_const {F H' N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N]
    [ChartedSpace H' N] {g : M → N} {t₀ : ℝ} {y : N} (hγ : IsMIntegralCurveAt γ v t₀)
    (hg : MDifferentiableAt I J g (γ t₀)) (hgγ : g ∘ γ =ᶠ[𝓝 t₀] fun _ ↦ y) :
    mfderiv I J g (γ t₀) (v (γ t₀)) = 0 := by
  have hd := (hg.hasMFDerivAt.comp t₀ hγ.hasMFDerivAt).mfderiv
  rw [hgγ.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero] at hd
  -- The composite sends `1` to `dg (1 • v)`; the tangent space of `ℝ` at `t₀` is `ℝ` itself, so
  -- this unfolding is definitional.
  calc mfderiv I J g (γ t₀) (v (γ t₀))
      = mfderiv I J g (γ t₀) ((1 : ℝ) • v (γ t₀)) := by rw [one_smul]
    _ = (mfderiv I J g (γ t₀)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t₀))) (1 : ℝ) := rfl
    _ = 0 := DFunLike.congr_fun hd.symm (1 : ℝ)

end IsMIntegralCurveAt

namespace TauCeti

/-- **A function constant along the integral curves through a point is stationary there.** On a
boundaryless manifold modelled on a Banach space, let `v` be a vector field that is `C¹` at `x`,
and let `f` be differentiable at `x` and take the value `f x` along every integral curve of `v` on
an open interval passing through `x`. Then `df(v) = 0` at `x`. -/
theorem mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn [CompleteSpace E]
    [IsManifold I 1 M] [BoundarylessManifold I M] {x : M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (h : ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ v (Ioo a b) →
      ∀ t₀ ∈ Ioo a b, γ t₀ = x → ∀ t ∈ Ioo a b, f (γ t) = f x) :
    mvfderiv I f x (v x) = 0 := by
  -- Along a local integral curve through `x`, which is an integral curve on an open interval, `f`
  -- is constant, so the derivative `df(v)` of `f ∘ γ` at the time it passes through `x` vanishes.
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ) hv
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.1 hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hγε
  have hmem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hconst : f ∘ γ =ᶠ[𝓝 0] fun _ ↦ f x :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun t ht ↦ h γ _ _ hγε 0 hmem hγ0 t ht
  rw [← hγ0] at hf ⊢
  exact hγ.mfderiv_apply_eq_zero_of_eventuallyEq_const hf hconst

/-- **First integrals of a vector field.** On a boundaryless manifold modelled on a Banach space,
a differentiable function `f` is stationary along a `C¹` vector field `v`, `df(v) = 0` everywhere,
exactly when `f` is constant along every integral curve of `v` on an open interval. -/
theorem forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn [CompleteSpace E]
    [IsManifold I 1 M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hf : MDifferentiable I 𝓘(ℝ) f) :
    (∀ x, mvfderiv I f x (v x) = 0) ↔
      ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn γ v (Ioo a b) →
        ∀ t₀ ∈ Ioo a b, ∀ t ∈ Ioo a b, f (γ t) = f (γ t₀) :=
  ⟨fun h γ _ _ hγ _ ht₀ _ ht ↦ hγ.apply_eq_of_mvfderiv_apply_eq_zero isPreconnected_Ioo
    (fun u _ ↦ hf (γ u)) (fun u _ ↦ h (γ u)) ht₀ ht,
    fun h x ↦ mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn (hv x) (hf x)
      fun γ _ _ hγ _ ht₀ hγt₀ _ ht ↦ (h γ _ _ hγ _ ht₀ _ ht).trans (congrArg f hγt₀)⟩

end TauCeti
