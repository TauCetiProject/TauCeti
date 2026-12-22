/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DirectionalDerivative
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct

import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.LocalUpperBound
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Instances.EReal

/-!
# The max formula

Let `f : E → EReal` have convex real epigraph on a real topological vector space `E` (addition and
scalar multiplication continuous), and let `f x ≠ ⊥` and `f` be bounded above by a real number near
`x`, for instance because `f` is finite and continuous at `x`. Then the directional derivative
`d ↦ dirDeriv f x d` is a real-valued sublinear function bounded above near `0`, and for every
direction `d` it is the largest value `u d` over the continuous linear subgradients `u` of `f` at
`x`: the *max formula*. The supremum is attained by a Hahn–Banach extension of
`t • d ↦ t * dirDeriv f x d` dominated by `dirDeriv f x`.

In finite dimension a convex function is bounded above by a real number near every interior point
of its effective domain, so the max formula holds at every such point where `f` is not `⊥`. On a
finite-dimensional inner product space it is restated for the inner product, through the
correspondence of `TauCeti.Analysis.Convex.Subdifferential.InnerProduct` between the subgradients
for the evaluation pairing and those for `innerₗ E`.

## Main results

* `TauCeti.dirDeriv_ne_top_of_eventually_le`: if `f` is bounded above near `x` and `f x ≠ ⊥`,
  no directional derivative at `x` is `⊤`.
* `Convex.dirDeriv_ne_bot_of_eventually_le`: if a convex `f` is bounded above near `x` and
  `f x ≠ ⊥`, no directional derivative at `x` is `⊥`.
* `Convex.dirDeriv_eq_bot_of_eventually_le_of_eq_bot`: if a convex `f` is bounded above near `x`
  and `f x = ⊥`, every directional derivative at `x` is `⊥`.
* `Convex.dirDeriv_add_le_of_eventually_le`: if a convex `f` is bounded above near `x`, its
  directional derivative at `x` is subadditive in the direction.
* `TauCeti.isGreatest_dirDeriv_of_eventually_le`: the max formula under a local upper bound.
* `TauCeti.isGreatest_dirDeriv`: the max formula at a point of continuity where `f` is finite.
* `TauCeti.isGreatest_dirDeriv_of_mem_interior`: the max formula at an interior point of the
  domain in finite dimension, for the evaluation pairing.
* `TauCeti.isGreatest_dirDeriv_innerₗ_of_mem_interior`: the max formula at an interior point of
  the domain in finite dimension, for the inner product.

## References

* J. M. Borwein and J. D. Vanderwerff, *Convex Functions*, Cambridge University Press, 2010,
  Theorem 4.1.10, p. 131.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Theorem 17.18, p. 296.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, 2nd ed.,
  Springer, 2006, Theorem 3.1.8, p. 36.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} {f : E → EReal} {x : E}

/-- If `f` is bounded above by a real number near `x` and `f x ≠ ⊥`, then no directional
derivative of `f` at `x` is `⊤`. No convexity is needed. -/
theorem dirDeriv_ne_top_of_eventually_le [AddZeroClass E] [SMulWithZero ℝ E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E] (hxb : f x ≠ ⊥) {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : E) : dirDeriv f x d ≠ ⊤ := by
  obtain ⟨t, htM, ht⟩ := ((tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) x d).eventually hM).and
    self_mem_nhdsWithin |>.exists
  have hx : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hM.self_of_nhds
  have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx hxb).symm
  refine ne_top_of_le_ne_top ?_ ((dirDeriv_le (Set.mem_Ioi.1 ht)).trans
    (mul_le_mul_of_nonneg_left (EReal.sub_le_sub htM le_rfl)
      (EReal.coe_nonneg.2 (inv_nonneg.2 (le_of_lt ht)))))
  rw [hr, ← EReal.coe_sub, ← EReal.coe_mul]
  exact EReal.coe_ne_top _

section TopologicalVectorSpace

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- A real vector space with continuous addition and scalar multiplication is a topological
additive group: negation is scalar multiplication by `-1`. -/
local instance : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul ℝ E }

/-- If a function with convex real epigraph is bounded above by a real number near `x` and
`f x ≠ ⊥`, no directional derivative at `x` is `⊥`: each is at least `u d` for a continuous linear
subgradient `u`. -/
theorem _root_.Convex.dirDeriv_ne_bot_of_eventually_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : E) : dirDeriv f x d ≠ ⊥ := by
  obtain ⟨u, hu⟩ := nonempty_subdifferential_of_eventually_le hf hxb hM
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    ((mem_subdifferential_iff_forall_le_dirDeriv _).1 hu d)

/-- If a function with convex real epigraph is bounded above by a real number near `x` and takes
the value `⊥` at `x`, every directional derivative at `x` is `⊥`: the function is `⊥` at the
midpoint of `x` and any nearby point. -/
theorem _root_.Convex.dirDeriv_eq_bot_of_eventually_le_of_eq_bot
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M)
    (hxb : f x = ⊥) (d : E) : dirDeriv f x d = ⊥ := by
  obtain ⟨t, htM, ht⟩ := ((tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) x d).eventually hM).and
    self_mem_nhdsWithin |>.exists
  have ht : 0 < t := ht
  have hmid := hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hxb
    (ne_top_of_le_ne_top (EReal.coe_ne_top M) htM) (a := 2⁻¹) (b := 2⁻¹) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (x + t • d) = x + (t / 2) • d by module] at hmid
  refine le_bot_iff.1 ((dirDeriv_le (half_pos ht)).trans_eq ?_)
  rw [hmid, hxb, EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 (half_pos ht))]

/-- If a function with convex real epigraph is bounded above by a real number near `x`, its
directional derivative at `x` is subadditive in the direction:
`dirDeriv f x (d + e) ≤ dirDeriv f x d + dirDeriv f x e`. -/
theorem _root_.Convex.dirDeriv_add_le_of_eventually_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d e : E) :
    dirDeriv f x (d + e) ≤ dirDeriv f x d + dirDeriv f x e := by
  rcases eq_or_ne (f x) ⊥ with hxb | hxb
  · rw [hf.dirDeriv_eq_bot_of_eventually_le_of_eq_bot hM hxb]
    exact bot_le
  have hx : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hM.self_of_nhds
  have hbot := apply_ne_bot_of_eventually_le hf hxb hM
  set r := (f x).toReal
  have hr : f x = r := (EReal.coe_toReal hx hxb).symm
  have h2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero two_pos).ge
  -- Near `t = 0`, the values at `x + (2 * t) • d` and `x + (2 * t) • e` are at most `M`.
  have hnear (v : E) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + (2 * t) • v) ≤ M :=
    h2.eventually ((tendsto_add_smul_nhdsWithin_zero (Ioi (0 : ℝ)) x v).eventually hM)
  have hlim := EReal.Tendsto.add ((hf.tendsto_dirDeriv x d).comp h2)
    ((hf.tendsto_dirDeriv x e).comp h2) (.inl (dirDeriv_ne_top_of_eventually_le hxb hM d))
    (.inl (hf.dirDeriv_ne_bot_of_eventually_le hxb hM d))
  refine le_of_tendsto_of_tendsto (hf.tendsto_dirDeriv x (d + e)) hlim ?_
  filter_upwards [hnear d, hnear e, self_mem_nhdsWithin] with t hd he ht
  have ht : 0 < t := ht
  have hA := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) hd) (hbot _)
  have hB := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) he) (hbot _)
  -- The midpoint of `x + (2 * t) • d` and `x + (2 * t) • e` is `x + t • (d + e)`.
  have hmid := le_coe_of_convex_epigraph hf (ne_top_of_le_ne_top (EReal.coe_ne_top M) hd)
    (ne_top_of_le_ne_top (EReal.coe_ne_top M) he) (a := 2⁻¹) (b := 2⁻¹) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (2⁻¹ : ℝ) • (x + (2 * t) • d) + (2⁻¹ : ℝ) • (x + (2 * t) • e) = x + t • (d + e) by
    module] at hmid
  have hC := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hmid) (hbot _)
  rw [← hC, EReal.coe_le_coe_iff] at hmid
  simp only [Function.comp_apply]
  rw [← hA, ← hB, ← hC, hr]
  norm_cast
  -- the difference quotient at `t` is at most the average of those at `2 * t`
  calc t⁻¹ * ((f (x + t • (d + e))).toReal - r)
      ≤ t⁻¹ * (2⁻¹ * (f (x + (2 * t) • d)).toReal + 2⁻¹ * (f (x + (2 * t) • e)).toReal - r) := by
        gcongr
    _ = (2 * t)⁻¹ * ((f (x + (2 * t) • d)).toReal - r) +
          (2 * t)⁻¹ * ((f (x + (2 * t) • e)).toReal - r) := by
        ring

/-- **The max formula under a local upper bound.** Let `f : E → EReal` have convex real epigraph
on a real topological vector space, with `f x ≠ ⊥` and `f` bounded above by a real number near
`x`. Then for every direction `d`, the directional derivative `dirDeriv f x d` is the greatest
value of `u d` over the continuous linear subgradients `u` of `f` at `x`. -/
theorem isGreatest_dirDeriv_of_eventually_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) {M : ℝ} (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) := by
  have hx : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hM.self_of_nhds
  have hfin (v : E) : dirDeriv f x v = ((dirDeriv f x v).toReal : EReal) :=
    (EReal.coe_toReal (dirDeriv_ne_top_of_eventually_le hxb hM v)
      (hf.dirDeriv_ne_bot_of_eventually_le hxb hM v)).symm
  -- The directional derivative is a real sublinear function, bounded above near `0`.
  have hhom (c : ℝ) (hc : 0 < c) (v : E) :
      (dirDeriv f x (c • v)).toReal = c * (dirDeriv f x v).toReal := by
    rw [dirDeriv_smul_of_pos hc, EReal.toReal_mul, EReal.toReal_coe]
  have hadd (v w : E) :
      (dirDeriv f x (v + w)).toReal ≤ (dirDeriv f x v).toReal + (dirDeriv f x w).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← hfin, ← hfin, ← hfin]
    exact hf.dirDeriv_add_le_of_eventually_le hM v w
  have hnear : ∀ᶠ v in 𝓝 (0 : E), (dirDeriv f x v).toReal ≤ M - (f x).toReal := by
    have hs : Tendsto (fun v : E ↦ x + v) (𝓝 0) (𝓝 x) :=
      (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
    filter_upwards [hs.eventually hM] with v hv
    rw [← EReal.coe_le_coe_iff, ← hfin, EReal.coe_sub, EReal.coe_toReal hx hxb]
    exact dirDeriv_le_sub.trans (EReal.sub_le_sub hv le_rfl)
  obtain ⟨u, hu_le, hu_d⟩ :=
    exists_continuousLinearMap_le_sublinear_apply_eq _ hhom hadd hnear d
  refine ⟨⟨u, (mem_subdifferential_iff_forall_le_dirDeriv _).2 fun v ↦ ?_, ?_⟩, ?_⟩
  · rw [LinearMap.flip_apply, topDualPairing_apply, hfin]
    exact EReal.coe_le_coe_iff.2 (hu_le v)
  · dsimp only
    rw [hu_d, ← hfin]
  · rintro _ ⟨w, hw, rfl⟩
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      (mem_subdifferential_iff_forall_le_dirDeriv _).1 hw d

/-- **The max formula.** Let `f : E → EReal` have convex real epigraph on a real topological
vector space, and let `f` be finite and continuous at `x`. Then for every direction `d`, the
directional derivative `dirDeriv f x d` is the greatest value of `u d` over the continuous linear
subgradients `u` of `f` at `x`; in particular the subdifferential is nonempty. -/
theorem isGreatest_dirDeriv (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x ≠ ⊥)
    (hx : f x ≠ ⊤) (hc : ContinuousAt f x) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) := by
  obtain ⟨M, hM⟩ := hc.exists_eventually_le_real_of_ne_top hx
  exact isGreatest_dirDeriv_of_eventually_le hf hxb hM d

end TopologicalVectorSpace

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The max formula at an interior point of the domain.** Let `f : E → EReal` have convex real
epigraph on a finite-dimensional real normed space, and let `x` be an interior point of its
effective domain with `f x ≠ ⊥`. Then for every direction `d`, the directional derivative
`dirDeriv f x d` is the greatest value of `u d` over the continuous linear subgradients `u` of `f`
at `x`; in particular the subdifferential is nonempty. -/
theorem isGreatest_dirDeriv_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {x | f x ≠ ⊤}) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) :=
  let ⟨_, hM⟩ := hf.exists_eventually_le_real_of_mem_interior hx
  isGreatest_dirDeriv_of_eventually_le hf hxb hM d

end Normed

section InnerProduct

open InnerProductSpace RealInnerProductSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The max formula at an interior point of the domain, for the inner product.** Let
`f : E → EReal` have convex real epigraph on a finite-dimensional real inner product space, and let
`x` be an interior point of its effective domain with `f x ≠ ⊥`. Then for every direction `d`, the
directional derivative `dirDeriv f x d` is the greatest value of `⟪d, y⟫` over the subgradients `y`
of `f` at `x` for the inner product. -/
theorem isGreatest_dirDeriv_innerₗ_of_mem_interior (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : x ∈ interior {x | f x ≠ ⊤}) (d : E) :
    IsGreatest ((fun y : E => (⟪d, y⟫ : EReal)) '' subdifferential (innerₗ E) f x)
      (dirDeriv f x d) := by
  have h := isGreatest_dirDeriv_of_mem_interior hf hxb hx d
  rw [subdifferential_topDualPairing_flip_eq_image_toDual, image_image] at h
  simpa only [toDual_apply_apply, real_inner_comm] using h

end InnerProduct

end TauCeti
