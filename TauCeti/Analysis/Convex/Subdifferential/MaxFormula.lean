/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DirectionalDerivative
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.Topology.Instances.EReal

/-!
# The max formula

Let `f : E → EReal` have convex real epigraph on a real topological vector space `E` (addition and
scalar multiplication continuous), and let `f` be finite and continuous at `x`. Then the
directional derivative `d ↦ dirDeriv f x d` is a real-valued sublinear function bounded above
near `0`, and for every direction `d` it is the largest value `u d` over the continuous linear
subgradients `u` of `f` at `x`: the *max formula*. The supremum is attained by a Hahn–Banach
extension of `t • d ↦ t * dirDeriv f x d` dominated by `dirDeriv f x`.

## Main results

* `TauCeti.dirDeriv_ne_top_of_eventually_le`: if `f` is bounded above near `x` and `f x ≠ ⊥`,
  no directional derivative at `x` is `⊤`.
* `Convex.dirDeriv_ne_bot_of_continuousAt`: at a point of continuity where `f` is finite, no
  directional derivative of a convex `f` is `⊥`.
* `Convex.dirDeriv_eq_bot_of_continuousAt_of_eq_bot`: at a point of continuity where a convex `f`
  is `⊥`, every directional derivative is `⊥`.
* `Convex.dirDeriv_add_le_of_continuousAt`: at a point of continuity, the directional derivative
  of a convex `f` is subadditive in the direction.
* `TauCeti.isGreatest_dirDeriv`: the max formula.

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
    [ContinuousAdd E] [ContinuousSMul ℝ E] (hxb : f x ≠ ⊥) {M : ℝ}
    (hM : ∀ᶠ y in 𝓝 x, f y ≤ M) (d : E) : dirDeriv f x d ≠ ⊤ := by
  have hs : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x (by simp)
  obtain ⟨t, htM, ht⟩ := ((hs.eventually hM).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  have hx : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hM.self_of_nhds
  have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx hxb).symm
  refine ne_top_of_le_ne_top ?_ ((dirDeriv_le (Set.mem_Ioi.1 ht)).trans
    (mul_le_mul_of_nonneg_left (EReal.sub_le_sub htM le_rfl)
      (EReal.coe_nonneg.2 (inv_nonneg.2 (le_of_lt ht)))))
  rw [hr, ← EReal.coe_sub, ← EReal.coe_mul]
  exact EReal.coe_ne_top _

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- At a point where a function with convex real epigraph is finite and continuous, no
directional derivative is `⊥`: each is at least `u d` for a continuous linear subgradient `u`. -/
theorem _root_.Convex.dirDeriv_ne_bot_of_continuousAt (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hxb : f x ≠ ⊥) (hx : f x ≠ ⊤) (hc : ContinuousAt f x) (d : E) : dirDeriv f x d ≠ ⊥ := by
  have : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul ℝ E }
  obtain ⟨u, hu⟩ := nonempty_subdifferential_of_continuousAt hf hxb hx hc
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    ((mem_subdifferential_iff_forall_le_dirDeriv _).1 hu d)

/-- At a point of continuity where a function with convex real epigraph takes the value `⊥`, every
directional derivative is `⊥`: the function is `⊥` at the midpoint of `x` and any nearby point
where it is not `⊤`. -/
theorem _root_.Convex.dirDeriv_eq_bot_of_continuousAt_of_eq_bot
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hc : ContinuousAt f x) (hxb : f x = ⊥) (d : E) :
    dirDeriv f x d = ⊥ := by
  have hs : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x (by simp)
  have hlt : ∀ᶠ y in 𝓝 x, f y < (0 : ℝ) := hc.eventually (gt_mem_nhds (hxb ▸ EReal.bot_lt_coe 0))
  obtain ⟨t, htM, ht⟩ := ((hs.eventually hlt).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
  have ht : 0 < t := ht
  have hmid := hf.apply_smul_add_smul_eq_bot_of_convex_epigraph hxb
    (ne_top_of_lt (htM.trans (EReal.coe_lt_top 0))) (a := 2⁻¹) (b := 2⁻¹) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (x + t • d) = x + (t / 2) • d by module] at hmid
  refine le_bot_iff.1 ((dirDeriv_le (half_pos ht)).trans_eq ?_)
  rw [hmid, hxb, EReal.bot_sub, EReal.coe_mul_bot_of_pos (inv_pos.2 (half_pos ht))]

/-- At a point of continuity, the directional derivative of a function with convex real
epigraph is subadditive in the direction:
`dirDeriv f x (d + e) ≤ dirDeriv f x d + dirDeriv f x e`. -/
theorem _root_.Convex.dirDeriv_add_le_of_continuousAt (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hc : ContinuousAt f x) (d e : E) :
    dirDeriv f x (d + e) ≤ dirDeriv f x d + dirDeriv f x e := by
  rcases eq_or_ne (f x) ⊤ with hx | hx
  · rw [dirDeriv_eq_bot_of_eq_top hx]
    exact bot_le
  rcases eq_or_ne (f x) ⊥ with hxb | hxb
  · rw [hf.dirDeriv_eq_bot_of_continuousAt_of_eq_bot hc hxb]
    exact bot_le
  have : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul ℝ E }
  obtain ⟨M, hM⟩ := hc.exists_eventually_le_real_of_ne_top hx
  have hbot := apply_ne_bot_of_eventually_le hf hxb hM
  set r := (f x).toReal
  have hr : f x = r := (EReal.coe_toReal hx hxb).symm
  -- Near `t = 0`, the values at `x + (2 * t) • d` and `x + (2 * t) • e` are finite.
  have hnear (v : E) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + (2 * t) • v) ≤ M :=
    ((((continuous_const.add ((continuous_const.mul continuous_id).smul
      continuous_const)).tendsto' 0 x (by simp)).eventually hM).filter_mono nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht ↦
        mul_pos two_pos ht⟩
  have hlim := EReal.Tendsto.add ((hf.tendsto_dirDeriv x d).comp h2)
    ((hf.tendsto_dirDeriv x e).comp h2) (.inl (dirDeriv_ne_top_of_eventually_le hxb hM d))
    (.inl (hf.dirDeriv_ne_bot_of_continuousAt hxb hx hc d))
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
  rw [← hA, ← hB, ← hC, hr, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [mul_inv, ← mul_add, mul_comm (2⁻¹ : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le)
  linarith

/-- **The max formula.** Let `f : E → EReal` have convex real epigraph on a real topological
vector space, and let `f` be finite and continuous at `x`. Then for every direction `d`, the
directional derivative `dirDeriv f x d` is the greatest value of `u d` over the continuous linear
subgradients `u` of `f` at `x`; in particular the subdifferential is nonempty. -/
theorem isGreatest_dirDeriv (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hxb : f x ≠ ⊥)
    (hx : f x ≠ ⊤) (hc : ContinuousAt f x) (d : E) :
    IsGreatest ((fun u : StrongDual ℝ E => (u d : EReal)) ''
      subdifferential (topDualPairing ℝ E).flip f x) (dirDeriv f x d) := by
  have : IsTopologicalAddGroup E := { toContinuousNeg := .of_continuousConstSMul ℝ E }
  obtain ⟨M, hM⟩ := hc.exists_eventually_le_real_of_ne_top hx
  have hfin (v : E) : dirDeriv f x v = ((dirDeriv f x v).toReal : EReal) :=
    (EReal.coe_toReal (dirDeriv_ne_top_of_eventually_le hxb hM v)
      (hf.dirDeriv_ne_bot_of_continuousAt hxb hx hc v)).symm
  -- The directional derivative is a real sublinear function, bounded above near `0`.
  have hhom (c : ℝ) (hc : 0 < c) (v : E) :
      (dirDeriv f x (c • v)).toReal = c * (dirDeriv f x v).toReal := by
    rw [dirDeriv_smul_of_pos hc, EReal.toReal_mul, EReal.toReal_coe]
  have hadd (v w : E) :
      (dirDeriv f x (v + w)).toReal ≤ (dirDeriv f x v).toReal + (dirDeriv f x w).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, ← hfin, ← hfin, ← hfin]
    exact hf.dirDeriv_add_le_of_continuousAt hc v w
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

end TauCeti
