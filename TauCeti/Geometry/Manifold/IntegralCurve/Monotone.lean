/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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
straightening `v` to a constant field, its integral curves are straight lines. If instead
`dg(v) = a • g`, then `g` grows like `e^(a t)` along the curve. If a manifold-valued map
`g` is constant along an integral curve near a time, then `dg(v) = 0` at the point of the curve at
that time.

If `df(v) > 0` along an integral curve away from the zeros of the field, the curve cannot converge
in both directions of time to the same point `p`, with `f` continuous at `p`, unless it is constant.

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

## Main declarations

* `IsMIntegralCurve.antitone_comp`: `f` is antitone along `γ`.
* `IsMIntegralCurve.lt_of_mvfderiv_apply_lt_zero`: `f` strictly decreases along `γ` after a time
  at which `df(v) < 0`.
* `IsMIntegralCurve.comap_nhds_le_nhds_of_mvfderiv_apply_lt_zero`: `γ` passes close to `γ s` only
  at times close to `s`, when `df(v) < 0` at `γ s`.
* `IsMIntegralCurve.antitone_comp_of_ne_zero`,
  `IsMIntegralCurve.lt_of_mvfderiv_apply_lt_zero_of_ne_zero`: the same when the field is
  `C¹` at its zeros on `γ` and `f` is differentiable with `df(v) ≤ 0` elsewhere on `γ`.
* `IsMIntegralCurve.strictAnti_comp_of_ne_zero`: `f` strictly decreases along `γ` when the field is
  `C¹` at its zeros on `γ`, `df(v) < 0` elsewhere on `γ`, and the field does not vanish at some
  point of `γ`.
* `IsMIntegralCurve.apply_eq_of_tendsto_atTop_of_tendsto_atBot`: when `df(v) > 0` along `γ` away
  from the zeros of the field, `γ` converges to the same point forward and backward in time, and `f`
  is continuous at that point, `γ` is constant.
* `IsMIntegralCurveOn.strictAntiOn_comp`: `f` strictly decreases along an integral curve on a
  convex set of times when `df(v) < 0` along `γ` at its interior times.
* `IsMIntegralCurveOn.apply_eq_add_smul_of_mvfderiv_apply_eq`: a map `g` into a normed space
  moves affinely along `γ` when `dg(v)` is constant along it.
* `IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero`: `f` is constant along `γ` when
  `df(v) = 0` along it.
* `IsMIntegralCurveOn.apply_eq_exp_smul_of_mvfderiv_apply_eq_smul`: a map `g` into a normed space
  grows exponentially along `γ` when `dg(v) = a • g` along it.
* `IsMIntegralCurveAt.mfderiv_apply_eq_zero_of_eventuallyEq_const`: `dg(v) = 0` along `γ` where
  `g` is constant along `γ`.
* `TauCeti.mvfderiv_apply_eq_zero_of_forall_isMIntegralCurveOn`: `df(v) = 0` at `x` when `f`
  keeps the value `f x` along every integral curve through `x` of the field `v`, `C¹` at `x`.
* `TauCeti.forall_mvfderiv_apply_eq_zero_iff_forall_isMIntegralCurveOn`: `df(v) = 0` everywhere
  exactly when `f` is constant along every integral curve of the `C¹` field `v` on an open interval.
* `IsMIntegralCurveOn.lt_apply_of_le_apply`, `IsMIntegralCurveOn.apply_lt_of_apply_le`: `γ` crosses
  a level of `f` only upwards when `df(v) > 0` along that level.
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

/-- **An integral curve descending through a point passes close to it only at nearby times.** If
`f` is differentiable along an integral curve `γ` of `v`, `df(v) ≤ 0` along `γ` and `df(v) < 0` at
`γ s`, then `γ t → γ s` forces `t → s`. -/
theorem comap_nhds_le_nhds_of_mvfderiv_apply_lt_zero (hγ : IsMIntegralCurve γ v)
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, mvfderiv I f (γ t) (v (γ t)) ≤ 0) {s : ℝ}
    (hs : mvfderiv I f (γ s) (v (γ s)) < 0) : comap γ (𝓝 (γ s)) ≤ 𝓝 s :=
  ((comap_mono (hf s).continuousAt.le_comap).trans_eq comap_comap).trans <|
    (hγ.antitone_comp hf hvf).comap_nhds_le_nhds_of_hasDerivAt_neg
      (TauCeti.Manifold.hasDerivAt_comp_curve (hf s) (hγ s)) hs

/-- **Monotonicity along an integral curve, away from the zeros of the field.** Let `v` be
`C¹` at the zeros it has on its integral curve `γ`. If `f` is differentiable with `df(v) ≤ 0`
elsewhere on `γ`, then `f` is antitone along `γ`. A curve through a zero is constant, so
nothing is assumed of `f` at the zeros of `v`. -/
theorem antitone_comp_of_ne_zero [IsManifold I 1 M]
    (hv : ∀ t, v (γ t) = 0 → CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ t))
    (hγ : IsMIntegralCurve γ v)
    (hf : ∀ t, v (γ t) ≠ 0 → MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, v (γ t) ≠ 0 → mvfderiv I f (γ t) (v (γ t)) ≤ 0) : Antitone (f ∘ γ) := by
  by_cases h : ∃ u, v (γ u) = 0
  · -- the curve passes through a zero of `v`, so it is constant
    obtain ⟨u, hu⟩ := h
    intro a b _
    simp only [Function.comp_apply, hγ.apply_eq_of_eq_zero (hv _ hu) hu a,
      hγ.apply_eq_of_eq_zero (hv _ hu) hu b, le_refl]
  · exact hγ.antitone_comp (fun u ↦ hf _ (not_exists.1 h u)) fun u ↦ hvf _ (not_exists.1 h u)

/-- **Strict decrease along an integral curve, away from the zeros of the field.** Let `v` be
`C¹` at the zeros it has on its integral curve `γ`. Suppose `f` is differentiable with `df(v) ≤ 0`
elsewhere on `γ`. If `df(v) < 0` at `γ s`, then `f (γ t) < f (γ s)` for every `t > s`. -/
theorem lt_of_mvfderiv_apply_lt_zero_of_ne_zero [IsManifold I 1 M]
    (hv : ∀ t, v (γ t) = 0 → CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ t))
    (hγ : IsMIntegralCurve γ v)
    (hf : ∀ t, v (γ t) ≠ 0 → MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, v (γ t) ≠ 0 → mvfderiv I f (γ t) (v (γ t)) ≤ 0) {s t : ℝ}
    (hs : mvfderiv I f (γ s) (v (γ s)) < 0) (hst : s < t) : f (γ t) < f (γ s) := by
  -- `v` does not vanish at `γ s`, so the curve is not constant and avoids the zeros of `v`
  have hvs : v (γ s) ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, map_zero] at hs)
  have h (u : ℝ) : v (γ u) ≠ 0 := fun hu ↦ by
    rw [hγ.apply_eq_of_eq_zero (hv _ hu) hu s] at hvs
    exact hvs hu
  exact hγ.lt_of_mvfderiv_apply_lt_zero (fun u ↦ hf _ (h u)) (fun u ↦ hvf _ (h u)) hs hst

/-- **A strict Lyapunov function strictly decreases along nonconstant integral curves.** Let `v` be
`C¹` at the zeros it has on its integral curve `γ`, and let `df(v) < 0` elsewhere on `γ`. If `v`
does not vanish at some point of `γ`, then `f` strictly decreases along `γ`. -/
theorem strictAnti_comp_of_ne_zero [IsManifold I 1 M]
    (hv : ∀ t, v (γ t) = 0 → CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) (γ t))
    (hγ : IsMIntegralCurve γ v) (hvf : ∀ t, v (γ t) ≠ 0 → mvfderiv I f (γ t) (v (γ t)) < 0)
    {t₀ : ℝ} (ht₀ : v (γ t₀) ≠ 0) : StrictAnti (f ∘ γ) := by
  -- A curve through a zero of `v` is constant, so `γ` avoids the zeros of `v`.
  have hne (t : ℝ) : v (γ t) ≠ 0 := fun ht ↦ ht₀ <| by
    rwa [hγ.apply_eq_of_eq_zero (hv _ ht) ht t₀]
  exact fun s t hst ↦ hγ.lt_of_mvfderiv_apply_lt_zero_of_ne_zero hv
    (fun u hu ↦ TauCeti.mdifferentiableAt_of_mvfderiv_apply_ne_zero (hvf u hu).ne)
    (fun u hu ↦ (hvf u hu).le) (hvf s (hne s)) hst

/-- **A field with a strict Lyapunov function has no homoclinic integral curves.** Let `f` be
differentiable along the integral curve `γ` of `v`, with `df(v) > 0` at the points of `γ` which are
not zeros of `v`. If `γ` converges both forward and backward in time to the same point `p`, and `f`
is continuous at `p`, then `γ` is constant. No regularity of `v` is needed. -/
theorem apply_eq_of_tendsto_atTop_of_tendsto_atBot [IsManifold I 1 M] {p : M}
    (hγ : IsMIntegralCurve γ v) (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t))
    (hvf : ∀ t, v (γ t) ≠ 0 → 0 < mvfderiv I f (γ t) (v (γ t))) (hfp : ContinuousAt f p)
    (htop : Tendsto γ atTop (𝓝 p)) (hbot : Tendsto γ atBot (𝓝 p)) (t : ℝ) : γ t = p := by
  have hd (s : ℝ) := TauCeti.Manifold.hasDerivAt_comp_curve (hf s) (hγ s)
  -- `f` is monotone along `γ` and has the same limit at both ends, so it is constant along `γ`.
  have hmono : Monotone (f ∘ γ) := monotone_of_hasDerivAt_nonneg hd fun s ↦ by
    by_cases hs : v (γ s) = 0
    · simp [hs]
    · exact (hvf s hs).le
  have hconst : f ∘ γ = fun _ ↦ f p := funext fun s ↦
    (hmono.ge_of_tendsto (hfp.tendsto.comp htop) s).antisymm
      (hmono.le_of_tendsto (hfp.tendsto.comp hbot) s)
  -- So `df(v) = 0` along `γ`, hence `v = 0` along `γ`, and `γ` is constant.
  have hv (s : ℝ) : v (γ s) = 0 := by_contra fun hs ↦
    (hvf s hs).ne' ((hd s).unique (hconst ▸ hasDerivAt_const s (f p)))
  have := I.t1Space M
  exact tendsto_const_nhds_iff.1 (htop.congr fun s ↦ hγ.apply_eq_of_forall_eq_zero hv t s)

end IsMIntegralCurve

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

/-- **Exponential growth along an integral curve.** If a map `g` into a normed space is
differentiable along an integral curve `γ` of `v` on a preconnected set of times `s`, such as an
interval, and `dg(v) = a • g` along `γ` on `s`, then `g` grows exponentially along `γ` on `s`:
`g (γ t) = e^(a (t - t₀)) • g (γ t₀)`. -/
theorem apply_eq_exp_smul_of_mvfderiv_apply_eq_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {s : Set ℝ} {a : ℝ} (hγ : IsMIntegralCurveOn γ v s)
    (hs' : IsPreconnected s) (hg : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, F) g (γ t))
    (hvg : ∀ t ∈ s, mvfderiv I g (γ t) (v (γ t)) = a • g (γ t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : g (γ t) = Real.exp (a * (t - t₀)) • g (γ t₀) := by
  -- Restrict to the times between `t₀` and `t`, and solve `(g ∘ γ)' = a • (g ∘ γ)` there.
  have hsub := (isPreconnected_iff_ordConnected.1 hs').uIcc_subset ht₀ ht
  exact TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul (v := g ∘ γ) (c := a) fun u hu ↦ by
    rw [Function.comp_apply, ← hvg u (hsub hu)]
    exact (TauCeti.Manifold.hasDerivWithinAt_comp_curve (hg u (hsub hu))
      (hγ u (hsub hu))).mono hsub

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

/-- **Exponential scaling determines the derivative along the field.** If a map `g` is
differentiable at `γ t₀` and scales exponentially at rate `a` along a local integral curve
`γ` of `v` near `t₀`, then `dg(v) = a • g` at that point. -/
theorem mvfderiv_apply_eq_smul_of_eventuallyEq_exp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {t₀ a : ℝ} (hγ : IsMIntegralCurveAt γ v t₀)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (γ t₀))
    (heq : g ∘ γ =ᶠ[𝓝 t₀] fun t ↦ Real.exp (a * (t - t₀)) • g (γ t₀)) :
    mvfderiv I g (γ t₀) (v (γ t₀)) = a • g (γ t₀) := by
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve hg hγ.hasMFDerivAt
  refine hd.unique (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  simpa using (((hasDerivAt_id' t₀).sub_const t₀).const_mul a).exp.smul_const (g (γ t₀))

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
