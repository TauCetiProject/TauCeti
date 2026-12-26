/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Separation
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Topology.Frontier

/-!
# Compactness of subgradient images of convex functions

Let `E` be a finite-dimensional real inner product space and let `f : E → EReal` be convex
(convex real epigraph, never `⊥`), with `D` the interior of its effective domain `{x | f x ≠ ⊤}`.
Since `f` is continuous on `D`, its subgradients for the inner product are bounded over every
compact `K ⊆ D`, and the graph of the subdifferential over a closed `K ⊆ D` is closed. More
generally, closedness of this graph only needs finiteness and continuity of the real representative
on `K`. Hence
the subgradient image `∂f(K) = ⋃ x ∈ K, ∂f(x)` of a compact subset of `D` is compact. Since `f`
has a subgradient at every point of `D`
(`TauCeti.nonempty_subdifferential_of_mem_intrinsicInterior`), a real function convex on an open
set has a supporting hyperplane at each point.
Combining local nonemptiness of the subdifferential with continuity of local subgradient selections
at single-valued points yields Rockafellar's differentiability criterion
(`TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential`): at `x ∈ D`, the real
representative `(f ·).toReal` is differentiable at `x` precisely when `∂f(x)` is a subsingleton.

For a real function `u` continuous on the compact closure of a set `Ω`, every slope of an affine
function through a point of the graph over `Ω` that lies below `u` on the frontier of `Ω` is a
supporting slope on the closure at some point of `Ω`. The argument works for continuous linear
functionals on a real normed space; the inner-product form is a specialization.
Consequently, if `w ≤ u` on the frontier
of `Ω`, the subgradients of `w` relative to `Ω` at points where `u < w`, and their small
perturbations, are subgradients of `u` relative to `Ω`: this is the comparison step behind the
comparison principle for the Monge–Ampère equation.

The set of pairs `(x, p)` with `p` a subgradient of a continuous real function at `x` is closed.

In a seminormed real inner product space, if real functions `F k` converge to `u` locally
uniformly on an open set `Ω`, with `u` continuous on `Ω`, their subgradients relative to `Ω` at
points of a compact `K ⊆ Ω` are eventually bounded. If the space is proper, every open
neighbourhood of the subgradient image of `K` under `u` eventually contains that of `K` under `F k`.
Moreover, if `u` is continuous on an open `Ω` containing `closedBall x₀ δ` (`δ > 0`) and every
supporting plane of `u` at `x₀` stays strictly below `u` on `sphere x₀ δ`, then supporting planes
at points near `x₀` stay uniformly below `u` on `sphere x₀ δ`; for a convex function on an open
set in a finite-dimensional real inner product space, their sublevel sets of a small common height
therefore remain inside `ball x₀ δ`.

## Main statements

* `TauCeti.mul_norm_le_of_forall_add_inner_le` — a subgradient of `u` at `x` relative to `Ω` is
  bounded in terms of a bound for `|u|` on a ball about `x` inside `Ω`;
* `TauCeti.mul_norm_le_of_mem_subdifferential_add_smul` — the subgradients of `f` along a segment
  from a point with a subgradient to the centre of a ball on which `f` is bounded above are
  bounded, uniformly along the segment;
* `TauCeti.exists_norm_le_of_mem_subdifferential` — the subgradients of `f` are bounded over
  compact subsets of `D`;
* `ConvexOn.exists_norm_le_of_forall_add_inner_le` — the supporting slopes of a real convex
  function are uniformly bounded on compact subsets of the interior of its domain;
* `TauCeti.isClosed_setOf_mem_subdifferential` — the graph of the subdifferential over a closed
  set on which the function is finite and its real representative is continuous is closed;
* `TauCeti.isCompact_setOf_mem_subdifferential` and `TauCeti.isCompact_subgradientImage` — the
  graph of the subdifferential over a compact subset of `D`, and the subgradient image of such a
  set, are compact;
* `TauCeti.continuousAt_of_subsingleton_subdifferential` — any local selection of subgradients is
  continuous at an interior point of the effective domain where the subdifferential is a
  subsingleton;
* `TauCeti.eventually_nonempty_subdifferential` — the subdifferential is nonempty at every point
  near a point around which `f` is finite;
* `TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential` — **Rockafellar's
  differentiability criterion**: on `D`, `(f ·).toReal` is differentiable at `x` if and only if
  `(subdifferential (innerₗ E) f x).Subsingleton`;
* `TauCeti.hasGradientAt_toReal_iff_subdifferential_eq_singleton` and
  `TauCeti.differentiableAt_toReal_iff_exists_subdifferential_eq_singleton` — on `D`,
  `(f ·).toReal` has gradient `y` at `x` if and only if `y` is the only subgradient of `f` at `x`,
  and is differentiable at `x` if and only if `f` has exactly one subgradient there;
* `TauCeti.mem_interior_of_subsingleton_subdifferential` — a point with exactly one subgradient is
  an interior point of the effective domain;
* `TauCeti.ne_top_of_tendsto_of_mem_subdifferential` and
  `TauCeti.nonempty_subdifferential_of_tendsto` — a function that is lower semicontinuous at
  the limit of a sequence with uniformly bounded subgradients is finite and has a subgradient there;
* `TauCeti.interior_nonempty_of_forall_norm_le_of_mem_subdifferential` — a nonempty effective
  domain has nonempty interior when all subgradients are bounded;
* `TauCeti.ne_top_of_forall_norm_le_of_mem_subdifferential` — a lower semicontinuous `f` with
  bounded subgradients and nonempty effective domain is finite everywhere;
* `ConvexOn.exists_forall_add_inner_le` — a real function convex on an open set has a subgradient
  relative to that set at each of its points;
* `ConvexOn.strictConvexOn_of_forall_add_inner_le_eq` — a convex function is strictly convex on a
  convex set over which every plane supporting it at a point of the set touches it only there;
* `TauCeti.exists_forall_add_apply_le_of_forall_frontier` — continuous-linear-functional slopes
  below the boundary values support the function on the closure at an interior-domain point;
* `TauCeti.exists_forall_add_inner_le_of_forall_frontier` — slopes of affine functions through a
  point of the graph that lie below the boundary values are subgradients at points of `Ω`;
* `TauCeti.exists_forall_add_inner_add_le_of_forall_frontier_le` — if `w ≤ u` on the frontier of
  `Ω`, small perturbations of a subgradient of `w` at a point where `u < w` are subgradients of
  `u` at points of `Ω`;
* `Continuous.isClosed_setOf_forall_add_inner_le` — the subgradient graph of a continuous real
  function is closed;
* `TauCeti.inner_eq_of_forall_add_inner_le` — a function increasing by `c * t` along `t • v` has
  subgradients with component `c` along `v`;
* `TauCeti.exists_eventually_norm_le_of_tendstoLocallyUniformlyOn` — subgradients of a locally
  uniformly convergent family are eventually bounded over compact sets;
* `TauCeti.eventually_biUnion_subset_of_tendstoLocallyUniformlyOn` — upper semicontinuity of
  subgradient images under locally uniform convergence;
* `ContinuousOn.exists_forall_mem_sphere_add_inner_add_le` — uniform separation on a sphere near a
  point where every supporting plane stays strictly below the function on that sphere;
* `ConvexOn.exists_forall_mem_ball_of_lt_add_inner` — uniform containment of sublevel sets in a
  ball near a point where every supporting plane stays strictly below the function on its sphere.

## Formalization provenance

The uniform sphere-separation and sublevel-containment lemmas near a point of strict contact adapt
G. Chazareix's SexionDasso/VarOpt formalization in `VarOpt/Regularity/BrenierRegularity.lean` at
revision `842ae3b`.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorems 24.7 and
  25.1.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §§1.1–1.2.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  proof of Theorem 2.14 (arXiv p. 15).
-/

public section

namespace TauCeti

open Set Metric

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Subgradients are bounded by the size of the function.** If `y` is a subgradient of `u`
relative to `Ω` at `x`, the closed ball of radius `δ ≥ 0` about `x` lies in `Ω`, and `|u| ≤ M` on
that ball, then `δ * ‖y‖ ≤ 2 * M`. -/
theorem mul_norm_le_of_forall_add_inner_le {Ω : Set E} {u : E → ℝ} {x y : E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hΩ : closedBall x δ ⊆ Ω) (hM : ∀ z ∈ closedBall x δ, |u z| ≤ M)
    (hy : ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x') : δ * ‖y‖ ≤ 2 * M := by
  have hx := (abs_le.1 (hM x (mem_closedBall_self hδ))).1
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy0'
  · have := (abs_le.1 (hM x (mem_closedBall_self hδ))).2
    rw [← hy0, mul_zero]
    linarith
  -- Compare `u` at `x` and at the point `x + δ • y / ‖y‖` of the sphere in the direction `y`.
  set x' := x + (δ / ‖y‖) • y
  have hx' : x' ∈ closedBall x δ := by
    simp [x', dist_eq_norm, norm_smul, hy0'.ne', abs_of_nonneg hδ]
  have hinner : inner ℝ (x' - x) y = δ * ‖y‖ := by
    simp only [x', add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h := hy x' (hΩ hx')
  rw [hinner] at h
  linarith [(abs_le.1 (hM x' hx')).2]

open RealInnerProductSpace in
/-- **Subgradients along a segment into a ball are uniformly bounded.** Let `u` be a subgradient of
`f` at `x`, and let `f ≤ M` on the closed ball of radius `r ≥ 0` about `x₀`. For `0 < t ≤ 1`, every
subgradient `q` of `f` at `x + t • (x₀ - x)` satisfies `r * ‖q‖ ≤ M - f x - ⟪x₀ - x, u⟫`, a bound
that does not depend on `t`. -/
theorem mul_norm_le_of_mem_subdifferential_add_smul {f : E → EReal} {x x₀ u q : E} {r t M : ℝ}
    (hu : u ∈ subdifferential (innerₗ E) f x)
    (hq : q ∈ subdifferential (innerₗ E) f (x + t • (x₀ - x))) (hr : 0 ≤ r) (ht : 0 < t)
    (ht1 : t ≤ 1) (hM : ∀ w ∈ closedBall x₀ r, f w ≤ M) :
    r * ‖q‖ ≤ M - (f x).toReal - ⟪x₀ - x, u⟫ := by
  have h₂ := toReal_add_le_toReal_of_mem_subdifferential _ hu
    (ne_top_of_mem_subdifferential _ hq)
  have h₃ := apply_le_apply_of_mem_subdifferential _ hu hq
  simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left] at h₂ h₃
  have h₅ : ⟪x₀ - x, u⟫ ≤ ⟪x₀ - x, q⟫ := le_of_mul_le_mul_left h₃ ht
  -- The subgradient inequality at `x + t • (x₀ - x)` bounds the support function of the ball.
  have h₁ : (closedBall x₀ r).realSupportFunction q ≤
      M - (f (x + t • (x₀ - x))).toReal + ⟪x + t • (x₀ - x), q⟫ := by
    refine (realSupportFunction_le_iff (nonempty_closedBall.2 hr)
      (isBounded_closedBall.image_inner q).bddAbove).2 fun w hw => ?_
    have h := toReal_add_le_toReal_of_mem_subdifferential _ hq
      (ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM w hw))
    have h' := EReal.toReal_le_toReal (hM w hw) (apply_ne_bot_of_mem_subdifferential _ hu _)
      (EReal.coe_ne_top M)
    rw [innerₗ_apply_apply, inner_sub_left] at h
    rw [EReal.toReal_coe] at h'
    linarith
  rw [realSupportFunction_closedBall x₀ q hr, inner_add_left, real_inner_smul_left] at h₁
  have h₆ : ⟪x₀, q⟫ = ⟪x, q⟫ + ⟪x₀ - x, q⟫ := by rw [inner_sub_left]; ring
  nlinarith [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.2 ht1)]

/-- The graph of the subdifferential of `f : E → EReal`, never `⊥`, over a closed set `K` is
closed if `f` is finite on `K` and its real representative is continuous there. -/
theorem isClosed_setOf_mem_subdifferential {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    {K : Set E} (hK : IsClosed K) (hKf : K ⊆ {x | f x ≠ ⊤})
    (hf : ContinuousOn (fun x => (f x).toReal) K) :
    IsClosed {z : E × E | z.1 ∈ K ∧ z.2 ∈ subdifferential (innerₗ E) f z.1} := by
  -- The graph is cut out of `K × E` by the subgradient inequalities, which are closed conditions
  -- because `f` is continuous there.
  set h : E → ℝ := fun x => (f x).toReal
  have hG : {z : E × E | z.1 ∈ K ∧ z.2 ∈ subdifferential (innerₗ E) f z.1} =
      (K ×ˢ univ) ∩ ⋂ x' ∈ {x' | f x' ≠ ⊤},
        ((K ×ˢ univ) ∩ (fun z : E × E => h z.1 + innerₗ E (x' - z.1) z.2) ⁻¹' Iic (h x')) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
      mem_preimage, mem_Iic]
    refine and_congr_right fun hx => ?_
    rw [mem_subdifferential_iff_forall_toReal_add_le _ hbot (hKf hx)]
    exact forall₂_congr fun x' _ => (and_iff_right hx).symm
  rw [hG]
  refine (hK.prod isClosed_univ).inter (isClosed_biInter fun x' _ => ?_)
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (hK.prod isClosed_univ)
    isClosed_Iic
  refine ContinuousOn.add (hf.comp continuousOn_fst fun z hz => hz.1) ?_
  simp only [innerₗ_apply_apply]
  exact ((continuous_const.sub continuous_fst).inner continuous_snd).continuousOn

/-- **The subgradient graph is closed.** For a continuous real function `u`, the set of pairs
`(x, p)` with `p` a subgradient of `u` at `x` is closed. -/
theorem _root_.Continuous.isClosed_setOf_forall_add_inner_le {u : E → ℝ} (hu : Continuous u) :
    IsClosed {q : E × E | ∀ y, u q.1 + inner ℝ (y - q.1) q.2 ≤ u y} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun y => isClosed_le
    ((hu.comp continuous_fst).add ((continuous_const.sub continuous_fst).inner continuous_snd))
    continuous_const

/-- If `φ` increases by `c * t` along `t • v`, every subgradient of `φ` has component `c`
along `v`. -/
theorem inner_eq_of_forall_add_inner_le {φ : E → ℝ} {x v p : E} {c : ℝ}
    (hφ : ∀ t : ℝ, φ (x + t • v) = φ x + c * t) (hp : ∀ y, φ x + inner ℝ (y - x) p ≤ φ y) :
    inner ℝ p v = c := by
  have h₁ := hp (x + (1 : ℝ) • v)
  have h₂ := hp (x + (-1 : ℝ) • v)
  rw [hφ, add_sub_cancel_left, real_inner_smul_left, real_inner_comm] at h₁ h₂
  linarith

end Seminormed

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
include hf hbot

/-- **Subgradients of a convex function are locally bounded.** The subgradients of a convex
`f : E → EReal` on a finite-dimensional real inner product space are bounded over a compact
subset `K` of the interior of the effective domain. -/
theorem exists_norm_le_of_mem_subdifferential {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    ∃ R, ∀ x ∈ K, ∀ y ∈ subdifferential (innerₗ E) f x, ‖y‖ ≤ R := by
  -- `f` is continuous, hence bounded, on a compact thickening of `K` inside the domain.
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
  obtain ⟨M, hM⟩ := hK.cthickening.exists_bound_of_continuousOn
    ((convexOn_toReal hf hbot).continuousOn_interior.mono hKδ)
  refine ⟨2 * M / δ, fun x hx y hy => ?_⟩
  have hball : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  rw [le_div_iff₀ hδ, mul_comm]
  refine mul_norm_le_of_forall_add_inner_le (Ω := {x | f x ≠ ⊤}) (u := fun x => (f x).toReal)
    hδ.le ((hball.trans hKδ).trans interior_subset)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hM z (hball hz)) ?_
  simpa only [innerₗ_apply_apply, mem_ofPred_eq] using
    (mem_subdifferential_iff_forall_toReal_add_le _ hbot (ne_top_of_mem_subdifferential _ hy)).1 hy

/-- The graph of the subdifferential of a convex `f : E → EReal` over a compact subset `K` of the
interior of the effective domain is compact. -/
theorem isCompact_setOf_mem_subdifferential {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    IsCompact {z : E × E | z.1 ∈ K ∧ z.2 ∈ subdifferential (innerₗ E) f z.1} := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_mem_subdifferential hf hbot hK hKD
  exact (hK.prod (isCompact_closedBall (0 : E) R)).of_isClosed_subset
    (isClosed_setOf_mem_subdifferential hbot hK.isClosed (hKD.trans interior_subset)
      ((convexOn_toReal hf hbot).continuousOn_interior.mono hKD))
    fun z hz => ⟨hz.1, mem_closedBall_zero_iff.2 (hR z.1 hz.1 z.2 hz.2)⟩

open scoped Topology in
/-- A local selection of subgradients of a convex function on a finite-dimensional real inner
product space is continuous at any interior point of the effective domain where the
subdifferential is a subsingleton. -/
theorem continuousAt_of_subsingleton_subdifferential {x : E} (hx : x ∈ interior {x | f x ≠ ⊤})
    (hsub : (subdifferential (innerₗ E) f x).Subsingleton) {T : E → E}
    (hT : ∀ᶠ z in 𝓝 x, T z ∈ subdifferential (innerₗ E) f z) :
    ContinuousAt T x := by
  obtain ⟨r, hr, hrD⟩ : ∃ r > 0, closedBall x r ⊆ interior {x | f x ≠ ⊤} :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hx)
  have hG :
      IsCompact {p : E × E | p.1 ∈ closedBall x r ∧ p.2 ∈ subdifferential (innerₗ E) f p.1} :=
    isCompact_setOf_mem_subdifferential hf hbot (isCompact_closedBall x r) hrD
  have hball : ∀ᶠ z in 𝓝 x, z ∈ closedBall x r := closedBall_mem_nhds x hr
  have hmem : ∀ᶠ z in 𝓝 x,
      (z, T z) ∈ {p : E × E | p.1 ∈ closedBall x r ∧ p.2 ∈ subdifferential (innerₗ E) f p.1} :=
    hball.and hT
  have hpair : Filter.Tendsto (fun z => (z, T z)) (𝓝 x) (𝓝 (x, T x)) := by
    refine hG.tendsto_nhds_of_unique_mapClusterPt hmem ?_
    rintro ⟨z, y⟩ ⟨-, hy⟩ hcl
    have hzx : z = x := eq_of_nhds_neBot
      (mapClusterPt_id_iff.mp (hcl.continuousAt_comp continuous_fst.continuousAt))
    subst hzx
    exact Prod.ext rfl (hsub hy hT.self_of_nhds)
  exact continuous_snd.continuousAt.tendsto.comp hpair

/-- **Subgradient images of compact sets are compact.** For a convex `f : E → EReal` on a
finite-dimensional real inner product space, the subgradient image of a compact subset of the
interior of the effective domain is compact. -/
theorem isCompact_subgradientImage {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    IsCompact (subgradientImage (innerₗ E) f K) := by
  convert (isCompact_setOf_mem_subdifferential hf hbot hK hKD).image continuous_snd using 1
  ext y
  simp

open scoped Topology in
/-- If a convex `f : E → EReal` is finite at every point near `x`, then it has a subgradient at
every point near `x`. -/
theorem eventually_nonempty_subdifferential {x : E} (hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) :
    ∀ᶠ x' in 𝓝 x, (subdifferential (innerₗ E) f x').Nonempty :=
  Filter.eventually_of_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hdom))
    fun _ hx' => nonempty_subdifferential_of_mem_intrinsicInterior hf (hbot _)
      (interior_subset_intrinsicInterior hx')

open scoped Topology in
/-- **Rockafellar's differentiability criterion** (Rockafellar, *Convex Analysis*, Theorem 25.1).
Let `f : E → EReal` have convex real epigraph and never take the value `⊥` on a finite-dimensional
real inner product space `E`. At an interior point `x` of `{x | f x ≠ ⊤}`, the real representative
`x' ↦ (f x').toReal` is differentiable at `x` if and only if the subdifferential
`subdifferential (innerₗ E) f x` contains at most one element. -/
theorem differentiableAt_toReal_iff_subsingleton_subdifferential {x : E}
    (hx : x ∈ interior {x | f x ≠ ⊤}) :
    DifferentiableAt ℝ (fun x' => (f x').toReal) x ↔
      (subdifferential (innerₗ E) f x).Subsingleton := by
  have hdom : ∀ᶠ x' in 𝓝 x, f x' ≠ ⊤ := mem_interior_iff_mem_nhds.1 hx
  refine ⟨subsingleton_subdifferential_of_differentiableAt hdom, fun hsub => ?_⟩
  classical
  let T : E → E := fun z =>
    if h : (subdifferential (innerₗ E) f z).Nonempty then h.choose else 0
  have hT : ∀ᶠ z in 𝓝 x, T z ∈ subdifferential (innerₗ E) f z := by
    filter_upwards [eventually_nonempty_subdifferential hf hbot hdom] with z hz
    simp only [T, hz, ↓reduceDIte]
    exact hz.choose_spec
  exact (hasGradientAt_toReal_of_continuousAt_subgradient
    (continuousAt_of_subsingleton_subdifferential hf hbot hx hsub hT) hT).differentiableAt

/-- **The gradient is the only subgradient.** Let `f : E → EReal` have convex real epigraph and
never take the value `⊥` on a finite-dimensional real inner product space `E`. At an interior point
`x` of `{x | f x ≠ ⊤}`, the real representative `x' ↦ (f x').toReal` has gradient `y` if and only
if the subdifferential `subdifferential (innerₗ E) f x` is `{y}`. -/
theorem hasGradientAt_toReal_iff_subdifferential_eq_singleton {x y : E}
    (hx : x ∈ interior {x | f x ≠ ⊤}) :
    HasGradientAt (fun x' => (f x').toReal) y x ↔ subdifferential (innerₗ E) f x = {y} := by
  constructor
  · intro h
    have hmem := gradient_toReal_mem_subdifferential hf hbot (interior_subset hx) h.differentiableAt
    rw [h.gradient] at hmem
    exact ((differentiableAt_toReal_iff_subsingleton_subdifferential hf hbot hx).1
      h.differentiableAt).eq_singleton_of_mem hmem
  · intro h
    have hsub : (subdifferential (innerₗ E) f x).Subsingleton := h ▸ subsingleton_singleton
    exact hasGradientAt_toReal_of_mem_subdifferential (h ▸ mem_singleton y)
      (mem_interior_iff_mem_nhds.1 hx)
      ((differentiableAt_toReal_iff_subsingleton_subdifferential hf hbot hx).2 hsub)

/-- **Differentiability is a singleton subdifferential.** Let `f : E → EReal` have convex real
epigraph and never take the value `⊥` on a finite-dimensional real inner product space `E`. At an
interior point `x` of `{x | f x ≠ ⊤}`, the real representative `x' ↦ (f x').toReal` is
differentiable if and only if `f` has exactly one subgradient at `x`. -/
theorem differentiableAt_toReal_iff_exists_subdifferential_eq_singleton {x : E}
    (hx : x ∈ interior {x | f x ≠ ⊤}) :
    DifferentiableAt ℝ (fun x' => (f x').toReal) x ↔
      ∃ y, subdifferential (innerₗ E) f x = {y} := by
  simp only [← hasGradientAt_toReal_iff_subdifferential_eq_singleton hf hbot hx]
  exact ⟨fun h => ⟨_, h.hasGradientAt⟩, fun ⟨_, h⟩ => h.differentiableAt⟩

omit hbot in
/-- A point at which a convex function has exactly one subgradient is an interior point of the
effective domain. -/
theorem mem_interior_of_subsingleton_subdifferential {x : E}
    (hne : (subdifferential (innerₗ E) f x).Nonempty)
    (hsub : (subdifferential (innerₗ E) f x).Subsingleton) : x ∈ interior {x | f x ≠ ⊤} := by
  by_contra hx
  obtain ⟨y, hy⟩ := hne
  -- Otherwise a nonzero outer normal of the effective domain can be added to the subgradient.
  obtain ⟨v, hv0, hv⟩ := (convex_setOf_ne_top hf).exists_ne_zero_forall_closure_inner_sub_nonpos
    ⟨x, ne_top_of_mem_subdifferential _ hy⟩ hx
  exact hv0 (left_eq_add.1 (hsub hy (add_mem_subdifferential_of_forall_apply_sub_nonpos _ hy
    fun x' hx' => hv x' (subset_closure hx'))))

omit [FiniteDimensional ℝ E] hf hbot in
open Filter Topology RealInnerProductSpace in
/-- If `f` is lower semicontinuous at `z`, and the points of a sequence converging to `z` admit
uniformly bounded subgradients, then `f` is finite at `z`. -/
theorem ne_top_of_tendsto_of_mem_subdifferential {z : E} (hlsc : LowerSemicontinuousAt f z)
    {y q : ℕ → E} (hy : Tendsto y atTop (𝓝 z))
    (hq : ∀ n, q n ∈ subdifferential (innerₗ E) f (y n)) {R : ℝ} (hR : ∀ n, ‖q n‖ ≤ R) :
    f z ≠ ⊤ := by
  intro hz
  -- The subgradient inequality at `y 0` bounds `f (y n)` above.
  have h1 : ∀ᶠ n in atTop,
      (((f (y 0)).toReal + (‖y 0 - z‖ + 1) * R : ℝ) : EReal) < f (y n) :=
    hy.eventually (hlsc _ (by beta_reduce; rw [hz]; exact EReal.coe_lt_top _))
  have h2 : ∀ᶠ n in atTop, ‖y 0 - y n‖ < ‖y 0 - z‖ + 1 :=
    (tendsto_const_nhds.sub hy).norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have h3 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hq n)
    (ne_top_of_mem_subdifferential _ (hq 0))
  rw [innerₗ_apply_apply] at h3
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential _ (hq n))
    (ne_bot_of_mem_subdifferential _ (hq n)), EReal.coe_lt_coe_iff] at hn1
  have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (y 0 - y n) (q n))
  nlinarith [norm_nonneg (y 0 - y n), norm_nonneg (q n), hR n]

omit hf hbot in
open Filter Topology RealInnerProductSpace in
/-- If `f` is lower semicontinuous at `z`, and the points of a sequence converging to `z` admit
uniformly bounded subgradients, then `f` has a subgradient at `z`. -/
theorem nonempty_subdifferential_of_tendsto {z : E} (hlsc : LowerSemicontinuousAt f z)
    {y q : ℕ → E} (hy : Tendsto y atTop (𝓝 z))
    (hq : ∀ n, q n ∈ subdifferential (innerₗ E) f (y n)) {R : ℝ} (hR : ∀ n, ‖q n‖ ≤ R) :
    (subdifferential (innerₗ E) f z).Nonempty := by
  have hz := ne_top_of_tendsto_of_mem_subdifferential hlsc hy hq hR
  have hbot := apply_ne_bot_of_mem_subdifferential (innerₗ E) (hq 0)
  obtain ⟨q₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (hR n)
  refine ⟨q₀, (mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hz).2 fun x' hx' => ?_⟩
  rw [innerₗ_apply_apply]
  by_contra! hlt
  set ε := ((f z).toReal + ⟪x' - z, q₀⟫ - (f x').toReal) / 2
  have hε : 0 < ε := half_pos (by linarith)
  have hyφ := hy.comp hφ.tendsto_atTop
  -- Eventually `f (y (φ n)) > f z - ε` and `⟪x' - y (φ n), q (φ n)⟫ > ⟪x' - z, q₀⟫ - ε`.
  have h1 : ∀ᶠ n in atTop, (((f z).toReal - ε : ℝ) : EReal) < f (y (φ n)) :=
    hyφ.eventually (hlsc _ ((EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε)).trans_eq
      (EReal.coe_toReal hz (hbot z))))
  have h2 : ∀ᶠ n in atTop, ⟪x' - z, q₀⟫ - ε < ⟪x' - y (φ n), q (φ n)⟫ :=
    ((tendsto_const_nhds.sub hyφ).inner hlim).eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have h3 := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hq (φ n)) hx'
  rw [innerₗ_apply_apply] at h3
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential (innerₗ E) (hq (φ n))) (hbot _),
    EReal.coe_lt_coe_iff] at hn1
  have h4 : 2 * ε = (f z).toReal + ⟪x' - z, q₀⟫ - (f x').toReal := by simp only [ε]; ring
  linarith

open Topology RealInnerProductSpace in
omit [FiniteDimensional ℝ E] hf hbot in
/-- Adding nonnegative multiples of a nonzero outer normal of the effective domain at `z` to a
subgradient at `z` gives unbounded subgradients. -/
private lemma false_of_mem_subdifferential_of_inner_sub_nonpos {z q₀ v : E} {R : ℝ}
    (hq₀ : q₀ ∈ subdifferential (innerₗ E) f z)
    (hR : ∀ x, ∀ y ∈ subdifferential (innerₗ E) f x, ‖y‖ ≤ R) (hv0 : v ≠ 0)
    (hv : ∀ x' ∈ closure {x | f x ≠ ⊤}, ⟪x' - z, v⟫ ≤ 0) : False := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hR0 : 0 ≤ R := (norm_nonneg q₀).trans (hR z q₀ hq₀)
  set s := (R + ‖q₀‖ + 1) / ‖v‖
  have hs : 0 < s := by positivity
  have hsub : q₀ + s • v ∈ subdifferential (innerₗ E) f z :=
    add_mem_subdifferential_of_forall_apply_sub_nonpos (innerₗ E) hq₀ fun x' hx' => by
      rw [innerₗ_apply_apply, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (hv x' (subset_closure hx'))
  have hsv : ‖s • v‖ = R + ‖q₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ hvn.ne']
  have h3 := norm_sub_le (q₀ + s • v) q₀
  rw [add_sub_cancel_left, hsv] at h3
  linarith [hR z _ hsub]

open Topology RealInnerProductSpace in
/-- A convex extended-real function that never takes `⊥`, has nonempty effective domain, and has
uniformly bounded subgradients has an effective domain with nonempty interior. -/
theorem interior_nonempty_of_forall_norm_le_of_mem_subdifferential
    (hS : {x | f x ≠ ⊤}.Nonempty) {R : ℝ}
    (hR : ∀ x, ∀ y ∈ subdifferential (innerₗ E) f x, ‖y‖ ≤ R) :
    (interior {x | f x ≠ ⊤}).Nonempty := by
  have hSc : Convex ℝ {x | f x ≠ ⊤} := convex_setOf_ne_top hf
  obtain ⟨x₁, hx₁⟩ := hS.intrinsicInterior hSc
  refine ⟨x₁, ?_⟩
  by_contra hx₁D
  obtain ⟨q, hq⟩ := nonempty_subdifferential_of_mem_intrinsicInterior hf (hbot _) hx₁
  obtain ⟨v, hv0, hv⟩ := hSc.exists_ne_zero_forall_closure_inner_sub_nonpos hS hx₁D
  exact false_of_mem_subdifferential_of_inner_sub_nonpos hq hR hv0 hv

open Topology RealInnerProductSpace in
/-- **Convex functions with bounded subgradients are finite.** Let `f : E → EReal`, never `⊥`, have
convex real epigraph, be lower semicontinuous, and have a nonempty effective domain. If all its
subgradients have norm at most `R`, then `f` is finite everywhere. -/
theorem ne_top_of_forall_norm_le_of_mem_subdifferential (hlsc : LowerSemicontinuous f)
    (hS : {x | f x ≠ ⊤}.Nonempty) {R : ℝ}
    (hR : ∀ x, ∀ y ∈ subdifferential (innerₗ E) f x, ‖y‖ ≤ R) (x : E) : f x ≠ ⊤ := by
  set D := interior {x | f x ≠ ⊤}
  obtain ⟨x₀, hx₀⟩ := interior_nonempty_of_forall_norm_le_of_mem_subdifferential hf hbot hS hR
  have hx₀t : f x₀ ≠ ⊤ := interior_subset hx₀
  have hclosed : IsClosed D := isClosed_of_closure_subset fun z hz => by
    -- A subgradient `q₀` at `z`, a limit of subgradients at points of `D`.
    obtain ⟨y, hyD, hyz⟩ := mem_closure_iff_seq_limit.1 hz
    choose q hq using fun n => nonempty_subdifferential_of_mem_intrinsicInterior hf (hbot _)
      (interior_subset_intrinsicInterior (hyD n))
    obtain ⟨q₀, hq₀⟩ := nonempty_subdifferential_of_tendsto (hlsc z) hyz hq
      fun n => hR _ _ (hq n)
    by_contra hzD
    obtain ⟨v, hv0, hv⟩ :=
      (convex_setOf_ne_top hf).exists_ne_zero_forall_closure_inner_sub_nonpos ⟨x₀, hx₀t⟩ hzD
    exact false_of_mem_subdifferential_of_inner_sub_nonpos hq₀ hR hv0 hv
  have huniv : D = univ := IsClopen.eq_univ ⟨hclosed, isOpen_interior⟩ ⟨x₀, hx₀⟩
  exact interior_subset (show x ∈ D from huniv ▸ mem_univ x)

end FiniteDimensional

section OpenDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slopes supporting a convex function on `Ω` are uniformly bounded on every compact
subset of the interior of `Ω`. -/
theorem _root_.ConvexOn.exists_norm_le_of_forall_add_inner_le {Ω K : Set E} {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) (hK : IsCompact K) (hKΩ : K ⊆ interior Ω) :
    ∃ L : ℝ, ∀ z ∈ K, ∀ q : E, (∀ y ∈ Ω, u z + inner ℝ (y - z) q ≤ u y) → ‖q‖ ≤ L := by
  classical
  obtain ⟨L, hL⟩ := exists_norm_le_of_mem_subdifferential
    (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot hK
    (by simpa only [setOf_ite_ne_top] using hKΩ)
  refine ⟨L, fun z hz q hq => hL z hz q ?_⟩
  apply (mem_subdifferential_ite_iff (innerₗ E) (interior_subset (hKΩ hz))).2
  simpa only [innerₗ_apply_apply] using hq

/-- **Supporting hyperplanes of convex functions.** A real function convex on an open subset `Ω`
of a finite-dimensional real inner product space has a subgradient relative to `Ω` at every point
`x ∈ Ω`: some `p` satisfies `u x + ⟪y - x, p⟫ ≤ u y` for every `y ∈ Ω`. -/
theorem _root_.ConvexOn.exists_forall_add_inner_le {Ω : Set E} {u : E → ℝ} (hΩ : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) {x : E} (hx : x ∈ Ω) :
    ∃ p : E, ∀ y ∈ Ω, u x + inner ℝ (y - x) p ≤ u y := by
  classical
  obtain ⟨p, hp⟩ := nonempty_subdifferential_of_mem_intrinsicInterior
    (f := fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) (convexOn_iff_convex_epigraph_ite.1 hu)
    (ite_ne_bot x) (interior_subset_intrinsicInterior (by rwa [setOf_ite_ne_top, hΩ.interior_eq]))
  exact ⟨p, by simpa only [innerₗ_apply_apply] using
    (mem_subdifferential_ite_iff (innerₗ E) hx).1 hp⟩

/-- **Strict convexity from planes touching at one point.** Let `u` be convex on an open subset `Ω`
of a finite-dimensional real inner product space, and let `s ⊆ Ω` be convex. If every plane
supporting `u` on `Ω` at a point `x` of `s` meets the graph of `u` over `s` only at `x`, then `u` is
strictly convex on `s`. -/
theorem _root_.ConvexOn.strictConvexOn_of_forall_add_inner_le_eq {Ω s : Set E} {u : E → ℝ}
    (hu : ConvexOn ℝ Ω u) (hΩ : IsOpen Ω) (hs : Convex ℝ s) (hsΩ : s ⊆ Ω)
    (h : ∀ x ∈ s, ∀ p : E, (∀ y ∈ Ω, u x + inner ℝ (y - x) p ≤ u y) →
      ∀ y ∈ s, u y = u x + inner ℝ (y - x) p → y = x) : StrictConvexOn ℝ s u := by
  refine hs.strictConvexOn_of_forall_exists_add_lt fun x hx => ?_
  obtain ⟨p, hp⟩ := hu.exists_forall_add_inner_le hΩ (hsΩ hx)
  refine ⟨innerₗ E p, fun y hy hne => ?_⟩
  rw [innerₗ_apply_apply, real_inner_comm]
  exact (hp y (hsΩ hy)).lt_of_ne fun heq => hne (h x hx p hp y hy heq.symm)

end OpenDomain

section CompactClosure

/-- A slope of an affine function through a graph point over the domain that lies below `u` on
the frontier is a supporting slope on the closure at some point of the domain. -/
theorem exists_forall_add_apply_le_of_forall_frontier
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {u : E → ℝ}
    (hS : IsCompact (closure S)) (hu : ContinuousOn u (closure S)) {x₀ : E} (hx₀ : x₀ ∈ S)
    {p : E →L[ℝ] ℝ} (hp : ∀ y ∈ frontier S, u x₀ + p (y - x₀) ≤ u y) :
    ∃ x ∈ S, ∀ y ∈ closure S, u x + p (y - x) ≤ u y := by
  let φ := fun x => u x - p x
  have hφ : ContinuousOn φ (closure S) := hu.sub p.continuous.continuousOn
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn ⟨x₀, subset_closure hx₀⟩ hφ
  by_cases hxs : x ∈ S
  · refine ⟨x, hxs, fun y hy => ?_⟩
    have h := isMinOn_iff.1 hmin y hy
    simp only [φ] at h
    rw [map_sub]
    linarith
  · refine ⟨x₀, hx₀, fun y hy => ?_⟩
    have h := isMinOn_iff.1 hmin y hy
    have hfront := hp x ⟨hx, fun hi => hxs (interior_subset hi)⟩
    simp only [φ] at h
    rw [map_sub] at hfront ⊢
    linarith

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Slopes below the boundary values are subgradients.** Let `Ω` have compact closure, let `u`
be continuous on its closure, and let `x₀ ∈ Ω`. If the affine function
`x ↦ u x₀ + ⟪x - x₀, p⟫` lies below `u`
on the frontier of `Ω`, then `p` is a subgradient of `u` relative to `Ω` at some point `x₁ ∈ Ω`:
`u x₁ + ⟪x - x₁, p⟫ ≤ u x` for every `x ∈ Ω`. -/
theorem exists_forall_add_inner_le_of_forall_frontier {Ω : Set E} {u : E → ℝ}
    (hΩ : IsCompact (closure Ω)) (hu : ContinuousOn u (closure Ω)) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {p : E} (hp : ∀ x ∈ frontier Ω, u x₀ + inner ℝ (x - x₀) p ≤ u x) :
    ∃ x₁ ∈ Ω, ∀ x ∈ Ω, u x₁ + inner ℝ (x - x₁) p ≤ u x := by
  obtain ⟨x, hx, h⟩ := exists_forall_add_apply_le_of_forall_frontier hΩ hu hx₀
    (p := innerSL ℝ p) (fun y hy => by
      simpa only [innerSL_apply_apply, real_inner_comm p (y - x₀)] using hp y hy)
  refine ⟨x, hx, fun y hy => ?_⟩
  simpa only [innerSL_apply_apply, real_inner_comm p (y - x)] using h y (subset_closure hy)

/-- **Supporting slopes of a function lying above at `x₀` and below on the frontier.** Let `Ω` have
compact closure, let `u` and `w` be continuous on its closure with `w ≤ u` on the frontier of `Ω`,
and let `p` be a subgradient of `w` relative to `Ω` at `x₀ ∈ Ω`. Then for every `q` with
`‖q‖ * diam Ω ≤ w x₀ - u x₀`, the slope `p + q` is a subgradient of `u` relative to `Ω` at some
point `x₁ ∈ Ω`. For `q = 0` this says that the subgradients of `w` at points where `u ≤ w` are
subgradients of `u`. -/
theorem exists_forall_add_inner_add_le_of_forall_frontier_le {Ω : Set E}
    {u w : E → ℝ} (hΩ : IsCompact (closure Ω)) (hu : ContinuousOn u (closure Ω))
    (hw : ContinuousOn w (closure Ω)) (hfr : ∀ x ∈ frontier Ω, w x ≤ u x) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {p q : E} (hp : ∀ x ∈ Ω, w x₀ + inner ℝ (x - x₀) p ≤ w x)
    (hq : ‖q‖ * diam Ω ≤ w x₀ - u x₀) :
    ∃ x₁ ∈ Ω, ∀ x ∈ Ω, u x₁ + inner ℝ (x - x₁) (p + q) ≤ u x := by
  -- The affine function through `(x₀, u x₀)` with slope `p + q` lies below `w` on the frontier.
  refine exists_forall_add_inner_le_of_forall_frontier hΩ hu hx₀ fun x hx => ?_
  have hxc := frontier_subset_closure hx
  have h₁ : w x₀ + inner ℝ (x - x₀) p ≤ w x := le_on_closure hp (continuousOn_const.add
    ((continuous_id.sub continuous_const).inner continuous_const).continuousOn) hw hxc
  have h₂ : inner ℝ (x - x₀) q ≤ ‖q‖ * diam Ω := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm, ← dist_eq_norm, ← diam_closure Ω]
    gcongr
    exact dist_le_diam_of_mem hΩ.isBounded hxc (subset_closure hx₀)
  rw [inner_add_right]
  linarith [hfr x hx]

end CompactClosure

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Topology in
/-- **Subgradients are eventually locally bounded.** Let `F k → u` locally uniformly on an open
set `Ω`, with `u` continuous on `Ω`, and let `K ⊆ Ω` be compact. Then the subgradients of `F k`
relative to `Ω` at points of `K` are eventually bounded, uniformly in `k`. -/
theorem exists_eventually_norm_le_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → E → ℝ} {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hFu : TendstoLocallyUniformlyOn F u l Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ R, ∀ᶠ k in l, ∀ x ∈ K, ∀ y, (∀ x' ∈ Ω, F k x + inner ℝ (x' - x) y ≤ F k x') →
      ‖y‖ ≤ R := by
  -- Compact induction combines finitely many local bounds by taking their maximum.
  -- Each local bound controls a smaller ball, leaving room for the norm estimate at its points.
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, Filter.Eventually.of_forall fun _ x hx => (notMem_empty x hx).elim⟩
  · rintro s t hst ⟨R, hR⟩
    exact ⟨R, hR.mono fun _ hk x hx => hk x (hst hx)⟩
  · rintro s t ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨max R S, ?_⟩
    filter_upwards [hR, hS] with k hkR hkS x hx y hy
    rcases hx with hx | hx
    · exact (hkR x hx y hy).trans (le_max_left _ _)
    · exact (hkS x hx y hy).trans (le_max_right _ _)
  · intro x hx
    have hxΩ := hKΩ hx
    obtain ⟨t, ht, hFt⟩ := hFu _ (dist_mem_uniformity zero_lt_one) x hxΩ
    rw [hΩ.nhdsWithin_eq hxΩ] at ht
    have hux : ∀ᶠ z in 𝓝 x, |u z| < |u x| + 1 :=
      (hu.continuousAt (hΩ.mem_nhds hxΩ)).abs.eventually_lt_const (lt_add_one _)
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (Filter.inter_mem (hΩ.mem_nhds hxΩ) ht) hux)
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)),
      2 * (|u x| + 2) / (r / 2), ?_⟩
    filter_upwards [hFt] with k hk z hz y hy
    have hsub : closedBall z (r / 2) ⊆ closedBall x r :=
      closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])
    rw [le_div_iff₀ (half_pos hr), mul_comm]
    refine mul_norm_le_of_forall_add_inner_le (half_pos hr).le
      (fun w hw => (hball (hsub hw)).1.1) (fun w hw => ?_) hy
    have hw' := hball (hsub hw)
    have huw : |u w| < |u x| + 1 := hw'.2
    have hF : |F k w - u w| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hk w hw'.1.2
    linarith [abs_sub_abs_le_abs_sub (F k w) (u w)]

end Seminormed

section Proper

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Upper semicontinuity of subgradient images.** Let `F k → u` locally uniformly on an open
set `Ω`, with `u` continuous on `Ω`, and let `K ⊆ Ω` be compact. Then every open set `V`
containing the subgradients of `u` relative to `Ω` at points of `K` eventually contains the
subgradients of `F k` relative to `Ω` at points of `K`. -/
theorem eventually_biUnion_subset_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι}
    {F : ι → E → ℝ} {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hFu : TendstoLocallyUniformlyOn F u l Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {V : Set E} (hV : IsOpen V)
    (hKV : ⋃ x ∈ K, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'} ⊆ V) :
    ∀ᶠ k in l, ⋃ x ∈ K, {y | ∀ x' ∈ Ω, F k x + inner ℝ (x' - x) y ≤ F k x'} ⊆ V := by
  obtain ⟨R, hbd⟩ := exists_eventually_norm_le_of_tendstoLocallyUniformlyOn hΩ hu hFu hK hKΩ
  -- A pair `(x, y)` with `x ∈ K`, `‖y‖ ≤ R` and `y ∉ V` violates one of the relaxed subgradient
  -- inequalities `u x + ⟪x' - x, y⟫ ≤ u x' + η`; by compactness, finitely many of them suffice.
  set Z : Ω × Ioi (0 : ℝ) → Set (E × E) := fun i =>
    {p | p.1 ∈ closure K ∧ u p.1 + inner ℝ ((i.1 : E) - p.1) p.2 ≤ u i.1 + i.2}
  have hZ : ∀ i, IsClosed (Z i) := fun i => by
    have : Z i = (closure K ×ˢ univ) ∩
        (fun p : E × E => u p.1 + inner ℝ ((i.1 : E) - p.1) p.2) ⁻¹' Iic (u i.1 + i.2) := by
      ext p
      simp [Z]
    rw [this]
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_closure.prod isClosed_univ)
      isClosed_Iic
    exact ((hu.mono (hK.closure_subset_of_isOpen hΩ hKΩ)).comp continuousOn_fst
      fun p (hp : p ∈ closure K ×ˢ univ) => hp.1).add
      ((continuous_const.sub continuous_fst).inner continuous_snd).continuousOn
  have hempty : Disjoint (K ×ˢ (closedBall (0 : E) R \ V)) (⋂ i, Z i) := by
    refine disjoint_left.2 ?_
    rintro p ⟨hpK, -, hpV⟩ hpZ
    refine hpV (hKV ?_)
    refine mem_biUnion hpK fun x' hx' => le_of_forall_pos_le_add fun η hη => ?_
    exact (mem_iInter.1 hpZ ⟨⟨x', hx'⟩, ⟨η, hη⟩⟩).2
  obtain ⟨t, ht⟩ := (hK.prod ((isCompact_closedBall _ _).diff hV)).elim_finite_subfamily_closed
    Z hZ hempty
  -- Eventually `|F k - u| < η / 2` on `K` and at `x'` for each of these finitely many `(x', η)`.
  have hclose : ∀ᶠ k in l, ∀ i ∈ t, |F k i.1 - u i.1| < (i.2 : ℝ) / 2 ∧
      ∀ x ∈ K, |F k x - u x| < (i.2 : ℝ) / 2 := by
    refine (Filter.eventually_all_finset t).2 fun i _ => ?_
    have hi : 0 < (i.2 : ℝ) / 2 := half_pos i.2.property
    filter_upwards [hFu.eventually_forall_dist_lt isCompact_singleton
      (singleton_subset_iff.2 i.1.property) hi, hFu.eventually_forall_dist_lt hK hKΩ hi] with k h₁
          h₂
    simp only [Real.dist_eq] at h₁ h₂
    exact ⟨h₁ _ rfl, h₂⟩
  filter_upwards [hbd, hclose] with k hk hk' y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
  by_contra hyV
  have hmem : (x, y) ∈ K ×ˢ (closedBall (0 : E) R \ V) :=
    ⟨hx, mem_closedBall_zero_iff.2 (hk x hx y hxy), hyV⟩
  refine disjoint_left.1 ht hmem (mem_iInter₂.2 fun i hi => ⟨subset_closure hx, ?_⟩)
  obtain ⟨h₁, h₂⟩ := hk' i hi
  have h₃ := hxy i.1 i.1.property
  dsimp only
  linarith [(abs_lt.1 h₁).2, (abs_lt.1 (h₂ x hx)).1]

open Filter Topology in
/-- **Uniform separation on a sphere at a point of strict contact.** Let `u` be continuous on an
open set `Ω` containing `closedBall x₀ δ` (`δ > 0`) in a proper real inner product space. If every
plane supporting `u` relative to `Ω` at `x₀` lies strictly below `u` on `sphere x₀ δ`, then there
are `δ₁ > 0` and `H > 0` such that `u x + ⟪y - x, p⟫ + H ≤ u y` for every `x ∈ ball x₀ δ₁`, every
slope `p` supporting `u` relative to `Ω` at `x`, and every `y ∈ sphere x₀ δ`. -/
theorem _root_.ContinuousOn.exists_forall_mem_sphere_add_inner_add_le
    {Ω : Set E} {u : E → ℝ} (hu : ContinuousOn u Ω) (hΩ : IsOpen Ω) {x₀ : E} {δ : ℝ}
    (hδ : 0 < δ) (hball : closedBall x₀ δ ⊆ Ω)
    (hstrict : ∀ p, (∀ z ∈ Ω, u x₀ + inner ℝ (z - x₀) p ≤ u z) →
      ∀ y ∈ sphere x₀ δ, u x₀ + inner ℝ (y - x₀) p < u y) :
    ∃ δ₁ > 0, ∃ H > 0, ∀ x ∈ ball x₀ δ₁, ∀ p,
      (∀ z ∈ Ω, u x + inner ℝ (z - x) p ≤ u z) →
      ∀ y ∈ sphere x₀ δ, u x + inner ℝ (y - x) p + H ≤ u y := by
  by_contra! h
  choose x hx p hp y hy hlt using fun n : ℕ =>
    h (min (δ / 2) (1 / (n + 1))) (lt_min (half_pos hδ) Nat.one_div_pos_of_nat)
      (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn (hu.mono hball)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hpM (n : ℕ) : ‖p n‖ ≤ 2 * M / (δ / 2) := by
    have hxn : dist (x n) x₀ < δ / 2 := mem_ball.1 (ball_subset_ball (min_le_left _ _) (hx n))
    have hsub : closedBall (x n) (δ / 2) ⊆ closedBall x₀ δ :=
      closedBall_subset_closedBall' (by linarith)
    rw [le_div_iff₀ hδ2, mul_comm]
    exact mul_norm_le_of_forall_add_inner_le hδ2.le (hsub.trans hball)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hM z (hsub hz)) (hp n)
  obtain ⟨⟨q, w⟩, hqw, φ, hφ, hlim⟩ := ((isCompact_closedBall (0 : E) (2 * M / (δ / 2))).prod
    (isCompact_sphere x₀ δ)).tendsto_subseq (x := fun n => (p n, y n))
    fun n => ⟨mem_closedBall_zero_iff.2 (hpM n), hy n⟩
  have hxφ : Tendsto (x ∘ φ) atTop (𝓝 x₀) := (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg)
    (fun n => (mem_ball.1 (ball_subset_ball (min_le_right _ _) (hx n))).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)).comp hφ.tendsto_atTop
  have hpφ : Tendsto (p ∘ φ) atTop (𝓝 q) := (continuous_fst.tendsto _).comp hlim
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hlim
  have huxφ : Tendsto (u ∘ x ∘ φ) atTop (𝓝 (u x₀)) :=
    (hu.continuousAt (hΩ.mem_nhds (hball (mem_closedBall_self hδ.le)))).tendsto.comp hxφ
  have huyφ : Tendsto (u ∘ y ∘ φ) atTop (𝓝 (u w)) :=
    (hu.continuousAt (hΩ.mem_nhds (hball (sphere_subset_closedBall hqw.2)))).tendsto.comp hyφ
  have hq (z : E) (hz : z ∈ Ω) : u x₀ + inner ℝ (z - x₀) q ≤ u z :=
    le_of_tendsto' (huxφ.add ((tendsto_const_nhds.sub hxφ).inner hpφ)) fun n => hp (φ n) z hz
  have hw : u w ≤ u x₀ + inner ℝ (w - x₀) q + 0 :=
    le_of_tendsto_of_tendsto' huyφ ((huxφ.add ((hyφ.sub hxφ).inner hpφ)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)) fun n => (hlt (φ n)).le
  linarith [hstrict q hq w hqw.2]

end Proper

section StrictContact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform containment of sublevel sets near a point of strict contact.** Let `u` be convex on
an open set `Ω` containing `closedBall x₀ δ` (`δ > 0`). If every plane supporting `u` relative to
`Ω` at `x₀` stays strictly below `u` on `sphere x₀ δ`, then there are `δ₁ > 0` and `H > 0` such
that for every `x ∈ ball x₀ δ₁`, every slope `p` supporting `u` relative to `Ω` at `x`, and every
`y ∈ Ω`, `u y < u x + ⟪y - x, p⟫ + H` implies `y ∈ ball x₀ δ`. -/
theorem _root_.ConvexOn.exists_forall_mem_ball_of_lt_add_inner
    {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (hΩ : IsOpen Ω) {x₀ : E} {δ : ℝ}
    (hδ : 0 < δ) (hball : closedBall x₀ δ ⊆ Ω)
    (hstrict : ∀ p, (∀ z ∈ Ω, u x₀ + inner ℝ (z - x₀) p ≤ u z) →
      ∀ y ∈ sphere x₀ δ, u x₀ + inner ℝ (y - x₀) p < u y) :
    ∃ δ₁ > 0, ∃ H > 0, ∀ x ∈ ball x₀ δ₁, ∀ p,
      (∀ z ∈ Ω, u x + inner ℝ (z - x) p ≤ u z) →
      ∀ y ∈ Ω, u y < u x + inner ℝ (y - x) p + H → y ∈ ball x₀ δ := by
  obtain ⟨δ₁, hδ₁, H, hH, h⟩ :=
    (hu.continuousOn hΩ).exists_forall_mem_sphere_add_inner_add_le hΩ hδ hball hstrict
  refine ⟨min δ₁ δ, lt_min hδ₁ hδ, H, hH, fun x hx p hp y hyΩ hy => by_contra fun hyδ => ?_⟩
  have hxδ : x ∈ ball x₀ δ := ball_subset_ball (min_le_right _ _) hx
  obtain ⟨w, hwseg, hwfr⟩ := (convex_segment x y).isPreconnected.inter_frontier_nonempty
    ⟨x, left_mem_segment ℝ x y, hxδ⟩ ⟨y, right_mem_segment ℝ x y, hyδ⟩
  rw [frontier_ball x₀ hδ.ne'] at hwfr
  have hle := (hu.sub ((innerₗ E p).concaveOn hu.1)).le_max_of_mem_segment
    (hball (ball_subset_closedBall hxδ)) hyΩ hwseg
  have hw := h x (ball_subset_ball (min_le_left _ _) hx) p hp w hwfr
  simp only [Pi.sub_apply, innerₗ_apply_apply] at hle
  rw [inner_sub_left, real_inner_comm] at hw hy
  rw [real_inner_comm p x] at hw hy
  rcases le_max_iff.1 hle with h1 | h1 <;> linarith

end StrictContact

end TauCeti
