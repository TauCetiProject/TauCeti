/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Polynomial.AtInfinity
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.RootLocation
import TauCeti.Topology.Algebra.Polynomial.Basic
import TauCeti.Topology.Algebra.Polynomial.Root.Extension

/-!
# Limits of roots

## Roots along an ultrafilter

Over any normed field, choose roots of polynomials whose coefficients converge along an ultrafilter
to those of a nonzero split polynomial `f`, and whose degrees are at most that of `f`. The roots
then converge along the ultrafilter to a root of `f`
(`Polynomial.Splits.exists_mem_roots_tendsto_of_ultrafilter`): the values of `f` at them tend to
zero, and so do their distances to the nearest root of `f`, which is the same root along the
ultrafilter. The field need not be complete or locally compact.

## Roots at a puncture

Let `F y` be polynomials over a proper algebraically closed normed field, such as `ℂ`, whose
coefficients are continuous at a point `c`. If `F y` has degree exactly `d` near `c`, a root of
`F y`, continuous on a punctured ball about `c` in a real normed space of dimension greater than
one, converges at `c` to a root of `F c`
(`TauCeti.Polynomial.exists_isRoot_tendsto_of_continuousOn`): near `c` the roots of `F y` lie close
to the roots of `F c` (`Polynomial.eventually_rel_roots_norm_sub_lt`), so the root is bounded there,
and the cluster set at `c` of a bounded root over the connected punctured balls is a single root
of `F c` (`TauCeti.subsingleton_clusterSetOn_of_polynomial_root`). Taking these limits as values at
`c` extends continuous roots on the punctured ball to continuous roots on the whole ball
(`TauCeti.Polynomial.exists_continuousOn_isRoot_of_continuousOn`).
-/

public section

open Filter Metric Polynomial Set Topology

namespace Polynomial

/-- **Continuity of roots along an ultrafilter.** Let `f` be a nonzero split polynomial over a
normed field, and let `F x` be polynomials of degree at most that of `f` whose coefficients converge
to those of `f` along an ultrafilter. Then any choice of roots `a x` of the `F x` converges along
the ultrafilter to a root of `f`. -/
theorem Splits.exists_mem_roots_tendsto_of_ultrafilter {X K : Type*} [NormedField K]
    {𝒰 : Ultrafilter X} {f : K[X]} (hs : f.Splits) (hf : f ≠ 0) {F : X → K[X]} {a : X → K}
    (hdeg : ∀ᶠ x in 𝒰, (F x).natDegree ≤ f.natDegree)
    (hF : ∀ i ≤ f.natDegree, Tendsto (fun x ↦ (F x).coeff i) 𝒰 (𝓝 (f.coeff i)))
    (ha : ∀ᶠ x in 𝒰, (F x).IsRoot (a x)) :
    ∃ b ∈ f.roots, Tendsto a 𝒰 (𝓝 b) := by
  have hcoeff (i : ℕ) : Tendsto (fun x ↦ (F x).coeff i) 𝒰 (𝓝 (f.coeff i)) := by
    obtain hi | hi := le_or_gt i f.natDegree
    · exact hF i hi
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      exact tendsto_const_nhds.congr' <|
        hdeg.mono fun x hx ↦ (coeff_eq_zero_of_natDegree_lt (hx.trans_lt hi)).symm
  -- the values of `f` at the roots of the `F x` tend to zero
  have hfa : Tendsto (fun x ↦ f.eval (a x)) 𝒰 (𝓝 0) := by
    obtain ⟨δ, -, hδ, hle⟩ := exists_tendsto_eventually_norm_eval_sub_le hdeg hcoeff
    refine squeeze_zero_norm' ?_ (by simpa using hδ.const_mul 2)
    filter_upwards [hle, ha, hδ.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with x hx hax hδx
    have h := (hx (a x)).1
    rw [hax.eq_zero, zero_sub, norm_neg] at h
    nlinarith [norm_nonneg (f.eval (a x))]
  have hn : f.natDegree ≠ 0 := fun h ↦ hf <| by
    rw [eq_C_of_natDegree_eq_zero h] at hfa ⊢
    simp only [eval_C] at hfa
    rw [tendsto_nhds_unique tendsto_const_nhds hfa, C_0]
  -- a root of `f` nearest to `a x` is the same root `b` for all `x` in a set of the ultrafilter
  obtain ⟨b, hb, hab⟩ := (Ultrafilter.eventually_exists_mem_iff
    (P := fun b x ↦ ‖f.leadingCoeff‖ * ‖a x - b‖ ^ f.natDegree ≤ ‖f.eval (a x)‖)
    (Multiset.finite_toSet f.roots)).1
      (.of_forall fun x ↦ hs.exists_mem_roots_norm_sub_pow_le hn (a x))
  have hlc : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hf)
  refine ⟨b, hb, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  filter_upwards [hab, Metric.tendsto_nhds.1 hfa _ (mul_pos hlc (pow_pos hε f.natDegree))]
    with x hx hxε
  rw [dist_zero_right] at hxε
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ _ hε.le (lt_of_mul_lt_mul_left (hx.trans_lt hxε) hlc.le)

end Polynomial

namespace TauCeti.Polynomial

/-- **A continuous root extends across a puncture.** Let `F y` be polynomials over a proper
algebraically closed normed field, of degree `d` near `c`, a point of a real normed space of
dimension greater than one, with coefficients continuous at `c`. A root `v` of `F`, continuous
on a punctured ball about `c`, converges at `c` to a root of `F c`. -/
theorem exists_isRoot_tendsto_of_continuousOn {K E : Type*} [NormedField K] [IsAlgClosed K]
    [ProperSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E)
    {F : E → K[X]} {c : E} {d : ℕ} (hF : ∀ i ≤ d, ContinuousAt (fun y => (F y).coeff i) c)
    (hdeg : ∀ᶠ y in 𝓝 c, (F y).degree = d) {δ : ℝ} (hδ : 0 < δ) {v : E → K}
    (hv : ContinuousOn v (ball c δ \ {c})) (hroot : ∀ z ∈ ball c δ \ {c}, (F z).IsRoot (v z)) :
    ∃ w, (F c).IsRoot w ∧ Tendsto v (𝓝[≠] c) (𝓝 w) := by
  classical
  -- near `c`, every root of `F y` lies within `1` of a root of `F c`
  obtain ⟨ε, hε, hnear⟩ :=
    eventually_nhds_iff_ball.1 ((eventually_rel_roots_norm_sub_lt hF hdeg one_pos).and hdeg)
  obtain ⟨δ', hδ', hδ'δ, hδ'ε⟩ : ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧ δ' ≤ ε :=
    ⟨min δ ε, lt_min hδ hε, min_le_left _ _, min_le_right _ _⟩
  have hU : ball c δ' \ {c} ⊆ ball c δ \ {c} := sdiff_subset_sdiff_left (ball_subset_ball hδ'δ)
  have hroot' (z) (hz : z ∈ ball c δ' \ {c}) : (F z).eval (v z) = 0 := hroot z (hU hz)
  have hbdd : Bornology.IsBounded (v '' (ball c δ' \ {c})) := by
    refine ((F c).roots.toFinset.finite_toSet.isBounded.thickening (δ := 1)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hrel, hzd⟩ := hnear z (ball_subset_ball hδ'ε hz.1)
    have hvz : v z ∈ (F z).roots := (mem_roots (ne_zero_of_coe_le_degree hzd.ge)).2 (hroot' z hz)
    obtain ⟨s, hs, hsv⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 hrel) hvz
    exact mem_thickening_iff.2 ⟨s, Multiset.mem_toFinset.2 hs, by rwa [dist_eq_norm, norm_sub_rev]⟩
  -- the punctured balls about `c` are connected, so the cluster set of `v` at `c` is too
  have hconn : IsPreconnectedApproachAt (ball c δ' \ {c}) c :=
    isPreconnectedApproachAt_of_isPreconnected_inter_ball hδ' fun r hr hrδ' => by
      rw [show ball c δ' \ {c} ∩ ball c r = ball c r \ {c} from Set.ext fun z =>
        ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ball_subset_ball hrδ' h.1, h.2⟩, h.1⟩⟩]
      exact (isPathConnected_ball_sdiff_singleton hE c hr).isConnected.isPreconnected
  have hUc : 𝓝[ball c δ' \ {c}] c = 𝓝[≠] c := by
    rw [sdiff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hδ'))]
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  have hc : c ∈ closure (ball c δ' \ {c}) :=
    mem_closure_iff_nhdsWithin_neBot.2 (hUc ▸ inferInstance)
  -- evaluation is jointly continuous at `c`, so the cluster values are among the roots of `F c`
  have hdeg' : ∀ᶠ y in 𝓝 c, (F y).natDegree ≤ d :=
    hdeg.mono fun y hy => natDegree_le_of_degree_le hy.le
  have hp (t : K) :
      ContinuousWithinAt (fun z : E × K ↦ (F z.1).eval z.2) ((ball c δ' \ {c}) ×ˢ univ) (c, t) :=
    (continuousAt_eval (fun i hi => (hF i hi).fst')
      ((continuousAt_fst (p := (c, t))).tendsto.eventually hdeg')
      continuousAt_snd).continuousWithinAt
  have hsub := subsingleton_clusterSetOn_of_polynomial_root hp hroot'
    (ne_zero_of_coe_le_degree hdeg.self_of_nhds.ge)
    (isConnected_clusterSetOn_of_isBounded (hv.mono hU) hbdd hc hconn).isPreconnected
  obtain ⟨w, hw⟩ := exists_tendsto_of_clusterSetOn_subsingleton hbdd.isCompact_closure
    (fun y hy => subset_closure (mem_image_of_mem v hy)) hc hsub
  refine ⟨w, eval_eq_zero_of_mem_clusterSetOn (hp w) hroot' ?_, hUc ▸ hw⟩
  rw [clusterSetOn_eq_singleton_of_tendsto hc hw]
  exact mem_singleton w


/-- **Continuous roots extend continuously across a puncture.** Under the hypotheses of
`TauCeti.Polynomial.exists_isRoot_tendsto_of_continuousOn`, roots `v_i` of `F` continuous on a
punctured ball about `c` agree off `c` with roots `u_i` continuous on the whole ball, whose values
at `c` are roots of `F c`: `u_i` takes at `c` the limit of `v_i`. -/
theorem exists_continuousOn_isRoot_of_continuousOn {K E : Type*} [NormedField K] [IsAlgClosed K]
    [ProperSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E)
    {F : E → K[X]} {c : E} {d : ℕ} (hF : ∀ i ≤ d, ContinuousAt (fun y => (F y).coeff i) c)
    (hdeg : ∀ᶠ y in 𝓝 c, (F y).degree = d) {δ : ℝ} (hδ : 0 < δ) {ι : Type*} {v : ι → E → K}
    (hv : ∀ i, ContinuousOn (v i) (ball c δ \ {c}))
    (hroot : ∀ i, ∀ z ∈ ball c δ \ {c}, (F z).IsRoot (v i z)) :
    ∃ u : ι → E → K, (∀ i, ContinuousOn (u i) (ball c δ)) ∧ (∀ i, (F c).IsRoot (u i c)) ∧
      ∀ i z, z ≠ c → u i z = v i z := by
  classical
  choose w hwR hw using fun i =>
    exists_isRoot_tendsto_of_continuousOn hE hF hdeg hδ (hv i) (hroot i)
  exact ⟨fun i => Function.update (v i) c (w i), fun i => continuousOn_update_iff.2
    ⟨hv i, fun _ => (hw i).mono_left (nhdsWithin_mono _ fun z hz => hz.2)⟩,
    fun i => by simpa using hwR i, fun i z hz => Function.update_of_ne hz _ _⟩

end TauCeti.Polynomial
