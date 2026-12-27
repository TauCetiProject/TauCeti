/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Symplectic.Liouville.Completion
public import TauCeti.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Weinstein manifolds

A **Weinstein manifold** is a Liouville manifold, the completion of a compact Liouville domain,
with a proper Morse function `φ`, bounded below and with finitely many critical points, for which
the Liouville field `Z` is gradient-like: for a Riemannian metric and some `δ > 0`,
`dφ(Z) ≥ δ (|Z|² + |dφ|²)` at every point, with `|dφ|` the dual norm.

This file defines Weinstein manifolds (`TauCeti.IsWeinstein`) and proves the elementary facts about
the dynamics of `Z`. The zeros of `Z` are the critical points of `φ`, and `φ` strictly increases
along the other trajectories. The points whose forward trajectory stays in a compact set form the
**skeleton** (or core) of the Liouville manifold (`TauCeti.liouvilleSkeleton`), and it is the union
of the stable sets of the zeros of `Z` (`TauCeti.IsWeinstein.liouvilleSkeleton_eq_biUnion`). Every
point lies in the unstable set of a zero, since `φ` is proper and bounded below
(`TauCeti.IsWeinstein.exists_tendsto_flowOf_atBot`), so the unstable sets of the zeros partition
the manifold. A limit of points of the stable set of `p` lies in the stable set of a zero at a level
at most `φ p` (`TauCeti.IsWeinstein.closure_setOf_tendsto_subset`). These results on trajectories
assume that the manifold is Hausdorff and has no boundary. They do not assume that the model
space is finite-dimensional: a Hausdorff manifold with a proper real function is locally compact
(`IsProperMap.weaklyLocallyCompactSpace`), so its model space is finite-dimensional if it is
nonempty (`IsProperMap.finiteDimensional_of_manifold`).

The metric is a Mathlib `Bundle.RiemannianBundle` instance, a family of inner products on the
tangent spaces with no continuity condition, and nothing here needs it to be continuous. Some such
family satisfies the inequality as soon as `Z` and `dφ` have the same zeros and `dφ(Z) > 0`
elsewhere. For a continuous metric on a manifold without boundary the inequality says more: it
makes the zeros of `Z` hyperbolic.

## Main definitions

* `TauCeti.IsWeinstein`: the structure of a Weinstein manifold.

## Main results

* `TauCeti.IsWeinstein.eq_zero_iff`: the zeros of `Z` are the critical points of `φ`.
* `TauCeti.IsWeinstein.finite_setOf_eq_zero`: the field `Z` has finitely many zeros.
* `TauCeti.IsWeinstein.exists_flow`: the trajectories of `Z` are the orbits of a continuous flow.
* `TauCeti.IsWeinstein.strictMono_apply_flowOf`: `φ` strictly increases along the trajectory of a
  point which is not a zero of `Z`.
* `TauCeti.IsWeinstein.mem_liouvilleSkeleton_iff`,
  `TauCeti.IsWeinstein.liouvilleSkeleton_eq_biUnion`: the skeleton is the union of the stable sets
  of the zeros of `Z`.
* `TauCeti.IsWeinstein.exists_tendsto_flowOf_atBot`: every trajectory converges backward in time to
  a zero of `Z`.
* `TauCeti.IsWeinstein.apply_lt_of_tendsto_flowOf_atTop`,
  `TauCeti.IsWeinstein.apply_lt_of_tendsto_flowOf_atBot`: the stable set of a zero `p`, without `p`,
  lies below the level `φ p`, and the unstable set, without `p`, lies above it.
* `TauCeti.IsWeinstein.eq_of_tendsto_flowOf_atTop_of_tendsto_flowOf_atBot`: no nonconstant
  trajectory converges to the same point in both directions of time.
* `TauCeti.IsWeinstein.setOf_tendsto_atTop_inter_setOf_tendsto_atBot`: the stable and the unstable
  set of a zero of `Z` meet only at the zero.
* `TauCeti.IsWeinstein.closure_setOf_tendsto_subset`: the closure of the stable set of `p` lies in
  the union of the stable sets of the zeros `q` with `φ q ≤ φ p`.
* `TauCeti.IsWeinstein.eq_zero_of_tendsto_flowOf_atTop`,
  `TauCeti.IsWeinstein.eq_zero_of_tendsto_flowOf_atBot`: only the zeros of `Z` have a nonempty
  stable or unstable set.

## References

* J. Hedicke, E. Shelukhin, *Non-orderability and the contact Hofer norm*, Duke Math. J. 175
  (2026), arXiv:2411.19887, §2.3 (Weinstein manifolds and the inequality used here).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012 (gradient-like fields and Weinstein structures).
* Y. Eliashberg, *Weinstein manifolds revisited*, arXiv:1707.03442.
-/

public section

open Bundle Filter Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A manifold `M` with a two-form `σ`, a one-form `α`, a vector field `Z` and a function `φ` is a
**Weinstein manifold**, for the Riemannian metric of the `Bundle.RiemannianBundle` instance, when
`M` is the completion of some compact Liouville domain of `(σ, α)`, `Z` is the Liouville field of
`α`, `φ` is a proper Morse function, bounded below, with finitely many critical points, and `Z` is
gradient-like for `φ`: `dφ(Z) ≥ δ (|Z|² + |dφ|²)` for some `δ > 0`, with `|dφ|` the dual norm. The
metric is not assumed continuous. -/
structure IsWeinstein (σ : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1)
    (Z : (x : M) → TangentSpace I x) (φ : M → ℝ) : Prop where
  /-- A Weinstein manifold is the completion of some compact Liouville domain. -/
  exists_isLiouvilleCompletion : ∃ W : Set M, IsLiouvilleCompletion σ α W
  /-- The field `Z` is the Liouville field of `α`. -/
  interior_eq : RoughForm.interior Z σ.val = α.val
  /-- The function `φ` is a Morse function. -/
  isMorse : IsMorse I φ
  /-- The function `φ` is proper. -/
  isProperMap : IsProperMap φ
  /-- The function `φ` is bounded below. -/
  bddBelow : BddBelow (range φ)
  /-- The function `φ` has finitely many critical points. -/
  finite_criticalPoints : (criticalPoints I φ).Finite
  /-- The Liouville field `Z` is gradient-like for `φ`. -/
  gradientLike : ∃ δ : ℝ, 0 < δ ∧ ∀ x,
    δ * (‖Z x‖ ^ 2 + ‖mvfderiv I φ x‖ ^ 2) ≤ mvfderiv I φ x (Z x)

namespace IsWeinstein

variable {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {φ : M → ℝ} {p q x : M} {c : ℝ}

/-- The Liouville field of a Weinstein manifold is smooth. -/
theorem contMDiff (h : IsWeinstein σ α Z φ) : ContMDiff I I.tangent ∞ (T% Z) :=
  let ⟨_, hW⟩ := h.exists_isLiouvilleCompletion
  hW.contMDiff_of_interior_eq h.interior_eq

/-- The Liouville field of a Weinstein manifold is complete. -/
theorem isCompleteVectorField (h : IsWeinstein σ α Z φ) : IsCompleteVectorField Z :=
  let ⟨_, hW⟩ := h.exists_isLiouvilleCompletion
  hW.isCompleteVectorField h.interior_eq

/-- The function of a Weinstein manifold increases in the direction of the Liouville field, at every
point where the field does not vanish. -/
theorem mvfderiv_apply_pos (h : IsWeinstein σ α Z φ) (hx : Z x ≠ 0) :
    0 < mvfderiv I φ x (Z x) := by
  obtain ⟨δ, hδ, hle⟩ := h.gradientLike
  have := norm_pos_iff.2 hx
  exact lt_of_lt_of_le (by positivity) (hle x)

/-- **The zeros of the Liouville field of a Weinstein manifold are the critical points of its
function.** -/
theorem eq_zero_iff (h : IsWeinstein σ α Z φ) : Z x = 0 ↔ x ∈ criticalPoints I φ := by
  rw [mem_criticalPoints]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by_contra fun hZ ↦ ?_⟩
  · obtain ⟨δ, hδ, hle⟩ := h.gradientLike
    have h0 := hle x
    rw [hx, map_zero, norm_zero, zero_pow two_ne_zero, zero_add] at h0
    have hnorm : ‖mvfderiv I φ x‖ = 0 :=
      sq_nonpos_iff _ |>.1 (nonpos_of_mul_nonpos_right h0 hδ)
    ext w
    simpa only [hnorm, zero_mul, norm_le_zero_iff, zero_apply] using (mvfderiv I φ x).le_opNorm w
  · have h0 := h.mvfderiv_apply_pos hZ
    rw [hx, zero_apply] at h0
    exact h0.false

/-- The zero set of the Liouville field of a Weinstein manifold is the set of critical points of its
function. -/
theorem setOf_eq_zero_eq_criticalPoints (h : IsWeinstein σ α Z φ) :
    {p | Z p = 0} = criticalPoints I φ :=
  Set.ext fun _ ↦ h.eq_zero_iff

/-- The Liouville field of a Weinstein manifold has finitely many zeros. -/
theorem finite_setOf_eq_zero (h : IsWeinstein σ α Z φ) : {p | Z p = 0}.Finite :=
  h.setOf_eq_zero_eq_criticalPoints ▸ h.finite_criticalPoints

/-- The function `-φ` of a Weinstein manifold decreases in the direction of the Liouville field, at
every point where the field does not vanish. -/
private theorem mvfderiv_neg_apply_neg (h : IsWeinstein σ α Z φ) (hx : Z x ≠ 0) :
    mvfderiv I (-φ) x (Z x) < 0 := by
  rw [mvfderiv_neg, neg_apply]
  exact neg_lt_zero.2 (h.mvfderiv_apply_pos hx)

/-- The zeros of the Liouville field of a Weinstein manifold in any set are finitely many, so they
form a totally disconnected set. -/
private theorem isTotallyDisconnected_setOf_eq_zero_inter [T1Space M] (h : IsWeinstein σ α Z φ)
    (K : Set M) : IsTotallyDisconnected ({p | Z p = 0} ∩ K) :=
  (h.finite_setOf_eq_zero.inter_of_left K).isDiscrete.isTotallyDisconnected

variable [T2Space M] [BoundarylessManifold I M]

/-- **The trajectories of the Liouville field of a Weinstein manifold are the orbits of a flow.**
The maximal flow `flowOf Z` of the Liouville field `Z` is a continuous flow of `ℝ` on the manifold,
and its orbits are integral curves of `Z`. -/
theorem exists_flow (h : IsWeinstein σ α Z φ) :
    ∃ ψ : Flow ℝ M, flowOf Z = ψ ∧ ∀ y, IsMIntegralCurve (fun t ↦ ψ t y) Z := by
  cases isEmpty_or_nonempty M
  · exact ⟨default, Subsingleton.elim _ _, isEmptyElim⟩
  have := h.isProperMap.weaklyLocallyCompactSpace
  have := CompleteSpace.of_locallyCompact_manifold M I
  have hZ : ContMDiff I I.tangent 1 (T% Z) := h.contMDiff.of_le (by simp)
  exact ⟨globalFlow Z hZ h.isCompleteVectorField, flowOf_eq_globalFlow hZ h.isCompleteVectorField,
    isMIntegralCurve_globalFlow hZ h.isCompleteVectorField⟩

/-- **The function of a Weinstein manifold strictly increases along the nonconstant trajectories**
of the Liouville field. -/
theorem strictMono_apply_flowOf (h : IsWeinstein σ α Z φ) (hx : Z x ≠ 0) :
    StrictMono fun t ↦ φ (flowOf Z t x) := by
  obtain ⟨ψ, hψ, hcurve⟩ := h.exists_flow
  rw [hψ]
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
    ((hcurve x).strictAnti_comp_of_ne_zero (fun _ _ ↦ h.contMDiff.of_le (by simp) _)
      (fun _ ↦ h.mvfderiv_neg_apply_neg)
      (t₀ := 0) (by rwa [Flow.map_zero_apply])).neg

/-- The function of a Weinstein manifold is monotone along every trajectory of the Liouville
field. -/
theorem monotone_apply_flowOf (h : IsWeinstein σ α Z φ) (x : M) :
    Monotone fun t ↦ φ (flowOf Z t x) := by
  obtain ⟨ψ, hψ, hcurve⟩ := h.exists_flow
  rw [hψ]
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
    ((hcurve x).antitone_comp_of_ne_zero (fun _ _ ↦ h.contMDiff.of_le (by simp) _)
      (fun _ _ ↦ (h.isMorse.contMDiff.mdifferentiable (by simp) _).neg)
      fun _ hy ↦ (h.mvfderiv_neg_apply_neg hy).le).neg

/-- **Trajectories of a Weinstein manifold trapped in a compact set converge.** If the forward
trajectory of `x` under the Liouville field stays in the compact set `K` for all large times, it
converges to a zero of the field in `K`. -/
theorem exists_tendsto_flowOf_atTop (h : IsWeinstein σ α Z φ) {K : Set M} (hK : IsCompact K)
    (hxK : ∀ᶠ t in atTop, flowOf Z t x ∈ K) :
    ∃ p ∈ K, Z p = 0 ∧ Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p) := by
  obtain ⟨ψ, hψ, hcurve⟩ := h.exists_flow
  rw [hψ] at hxK ⊢
  exact Flow.exists_tendsto_atTop_of_mvfderiv_apply_lt_zero
    (fun _ _ ↦ h.contMDiff.of_le (by simp) _) hcurve (fun _ ↦ h.mvfderiv_neg_apply_neg) hK
    (h.isTotallyDisconnected_setOf_eq_zero_inter K) hxK

/-- **Every trajectory of a Weinstein manifold converges backward in time** to a zero of the
Liouville field, at a level of `φ` at most that of the starting point: the backward trajectory of
`x` stays in the compact sublevel set `{φ ≤ φ x}`. So the unstable sets of the zeros cover the
manifold. -/
theorem exists_tendsto_flowOf_atBot (h : IsWeinstein σ α Z φ) (x : M) :
    ∃ p, Z p = 0 ∧ φ p ≤ φ x ∧ Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 p) := by
  have hxK : ∀ᶠ t in atBot, flowOf Z t x ∈ φ ⁻¹' Iic (φ x) := by
    filter_upwards [eventually_le_atBot 0] with t ht
    simpa only [mem_preimage, mem_Iic, flowOf_zero] using h.monotone_apply_flowOf x ht
  obtain ⟨ψ, hψ, hcurve⟩ := h.exists_flow
  rw [hψ] at hxK ⊢
  obtain ⟨p, hpx, hp, hlim⟩ := Flow.exists_tendsto_atBot_of_mvfderiv_apply_lt_zero
    (fun _ _ ↦ h.contMDiff.of_le (by simp) _) hcurve (fun _ ↦ h.mvfderiv_neg_apply_neg)
    (h.isProperMap.isCompact_preimage_Iic h.bddBelow (φ x))
    (h.isTotallyDisconnected_setOf_eq_zero_inter _) hxK
  exact ⟨p, hp, hpx, hlim⟩

/-- On a Weinstein manifold, the points `x ≠ p` whose trajectory converges to `p` forward in time
lie below `p`: the function `φ` strictly increases along their trajectories, to the limit `φ p`. -/
theorem apply_lt_of_tendsto_flowOf_atTop (h : IsWeinstein σ α Z φ)
    (hx : Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)) (hxp : x ≠ p) : φ x < φ p := by
  have hmono := h.strictMono_apply_flowOf fun hZ ↦
    hxp ((h.contMDiff.of_le (by simp) x).eq_of_tendsto_flowOf_of_eq_zero hZ hx)
  simpa only [flowOf_zero] using
    hmono.gt_of_tendsto ((h.isProperMap.continuous.tendsto p).comp hx) 0

/-- On a Weinstein manifold, the points `x ≠ p` whose trajectory converges to `p` backward in time
lie above `p`: the function `φ` strictly increases along their trajectories, from the limit `φ p` at
`-∞`. -/
theorem apply_lt_of_tendsto_flowOf_atBot (h : IsWeinstein σ α Z φ)
    (hx : Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 p)) (hxp : x ≠ p) : φ p < φ x := by
  have hmono := h.strictMono_apply_flowOf fun hZ ↦
    hxp ((h.contMDiff.of_le (by simp) x).eq_of_tendsto_flowOf_of_eq_zero hZ hx)
  simpa only [flowOf_zero] using
    hmono.lt_of_tendsto ((h.isProperMap.continuous.tendsto p).comp hx) 0

/-- **A Weinstein manifold has no homoclinic trajectories.** If the trajectory of `x` under the
Liouville field converges to the same point `q` forward and backward in time, then `x = q`. -/
theorem eq_of_tendsto_flowOf_atTop_of_tendsto_flowOf_atBot (h : IsWeinstein σ α Z φ)
    (htop : Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 q))
    (hbot : Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 q)) : x = q :=
  by_contra fun hxq ↦ (h.apply_lt_of_tendsto_flowOf_atTop htop hxq).asymm
    (h.apply_lt_of_tendsto_flowOf_atBot hbot hxq)

/-- **The stable and the unstable set of a zero meet only at the zero.** On a Weinstein manifold,
the only point whose trajectory converges to the zero `p` of the Liouville field both forward and
backward in time is `p`. -/
theorem setOf_tendsto_atTop_inter_setOf_tendsto_atBot (h : IsWeinstein σ α Z φ) (hp : Z p = 0) :
    {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} ∩
      {x : M | Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 p)} = {p} := by
  refine Subset.antisymm (fun x hx ↦
    h.eq_of_tendsto_flowOf_atTop_of_tendsto_flowOf_atBot hx.1 hx.2) (singleton_subset_iff.2 ?_)
  have hfix (t : ℝ) : flowOf Z t p = p :=
    (h.contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) p).flowOf_eq_self_of_eq_zero hp t
  constructor <;> simp only [mem_ofPred_eq, hfix, tendsto_const_nhds]

/-- **A point of a Weinstein manifold lies in the skeleton exactly when its forward trajectory
converges to a zero of the Liouville field.** -/
theorem mem_liouvilleSkeleton_iff (h : IsWeinstein σ α Z φ) :
    x ∈ liouvilleSkeleton Z ↔
      ∃ p, Z p = 0 ∧ Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p) := by
  have hc : ContinuousOn (fun t ↦ flowOf Z t x) (Ici 0) :=
    (h.isCompleteVectorField.isMIntegralCurve_flowOf
      (h.contMDiff.of_le (by simp)) x).continuous.continuousOn
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, hlim⟩ ↦ hc.mem_liouvilleSkeleton_of_tendsto hlim⟩
  obtain ⟨K, hK, hxK⟩ := mem_liouvilleSkeleton.1 hx
  obtain ⟨p, -, hp⟩ := h.exists_tendsto_flowOf_atTop hK ((eventually_ge_atTop 0).mono hxK)
  exact ⟨p, hp⟩

/-- **The skeleton of a Weinstein manifold is the union of the stable sets of the zeros of its
Liouville field.** The skeleton is the set of points whose forward trajectory stays in some compact
set, and the stable set of a zero `p` is the set of points whose forward trajectory converges to
`p`. -/
theorem liouvilleSkeleton_eq_biUnion (h : IsWeinstein σ α Z φ) :
    liouvilleSkeleton Z =
      ⋃ p ∈ {p : M | Z p = 0}, {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop, h.mem_liouvilleSkeleton_iff]

/-- **Limits of the stable set of a zero lie at most as high.** For a Weinstein manifold, the
closure of the stable set of a point `p` lies in the union of the stable sets of the zeros `q` of
the Liouville field with `φ q ≤ φ p`. -/
theorem closure_setOf_tendsto_subset (h : IsWeinstein σ α Z φ) (p : M) :
    closure {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} ⊆
      ⋃ q ∈ {q : M | Z q = 0 ∧ φ q ≤ φ p},
        {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 q)} := by
  intro x hx
  -- Along the trajectories of the stable set, and so of its closure, `φ` stays at most `φ p`.
  have hle (t : ℝ) : φ (flowOf Z t x) ≤ φ p := by
    obtain ⟨ψ, hψ, -⟩ := h.exists_flow
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_Iic.preimage (h.isProperMap.continuous.comp
      (hψ ▸ (ψ.continuous continuous_const continuous_id : Continuous (ψ t))))) hx
    exact (h.monotone_apply_flowOf y).ge_of_tendsto
      ((h.isProperMap.continuous.tendsto p).comp hy) t
  obtain ⟨q, hqp, hq, hlim⟩ := h.exists_tendsto_flowOf_atTop
    (h.isProperMap.isCompact_preimage_Iic h.bddBelow (φ p)) (.of_forall hle)
  exact mem_biUnion (show q ∈ {q : M | Z q = 0 ∧ φ q ≤ φ p} from ⟨hq, hqp⟩) hlim

/-- The limit of a forward trajectory of the Liouville field of a Weinstein manifold is a zero of
the field, so only the zeros have a nonempty stable set. -/
theorem eq_zero_of_tendsto_flowOf_atTop (h : IsWeinstein σ α Z φ)
    (hx : Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)) : Z p = 0 := by
  obtain ⟨ψ, hψ, hcurve⟩ := h.exists_flow
  exact Flow.eq_zero_of_tendsto_of_tendsto_add (hcurve p) (hψ ▸ hx)
    fun s ↦ tendsto_atTop_add_const_left _ s tendsto_id

/-- The limit of a backward trajectory of the Liouville field of a Weinstein manifold is a zero of
the field, so only the zeros have a nonempty unstable set. -/
theorem eq_zero_of_tendsto_flowOf_atBot (h : IsWeinstein σ α Z φ)
    (hx : Tendsto (fun t ↦ flowOf Z t x) atBot (𝓝 p)) : Z p = 0 := by
  obtain ⟨ψ, hψ, hcurve⟩ := h.exists_flow
  exact Flow.eq_zero_of_tendsto_of_tendsto_add (hcurve p) (hψ ▸ hx)
    fun s ↦ tendsto_atBot_add_const_left _ s tendsto_id

end IsWeinstein

end TauCeti
