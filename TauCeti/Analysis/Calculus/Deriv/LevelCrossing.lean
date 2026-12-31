/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Calculus.Deriv.SignChange
import TauCeti.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith

/-!
# Crossing a scalar level

Let `g : ℝ → ℝ` be continuous on `[a, b]`, and suppose that at every point of `[a, b]` where `g`
takes the value `c` it is differentiable within `[a, b]` with positive derivative. Then `g` can
cross the level `c` only upwards: once `g ≥ c`, it stays strictly above `c` at every later time of
`[a, b]` (`TauCeti.lt_image_of_derivWithin_pos_boundary`), and once `g ≤ c`, it was strictly below
`c` at every earlier time (`TauCeti.image_lt_of_derivWithin_pos_boundary`). The versions for
two-sided derivatives are `TauCeti.lt_image_of_deriv_pos_boundary` and
`TauCeti.image_lt_of_deriv_pos_boundary`.

No differentiability is assumed away from the level. The statements are the strict, one-level
counterpart of Mathlib's fencing inequalities such as `image_le_of_deriv_right_lt_deriv_boundary`,
which assume a derivative estimate at every point of `[a, b)`. They are what is needed to show
that the trajectories of a vector field which crosses a hypersurface transversally in one
direction cross it only in that direction.

A uniform derivative lower bound also gives a crossing inside an open interval for
levels close to the value at an interior reference point. The absolute derivative version
allows either direction.

Transverse crossings also persist under pointwise convergence: if `g` crosses the level `g x₀` at
`x₀` with nonzero derivative, then functions `f i` continuous on a fixed neighbourhood of `x₀` and
converging to `g` pointwise near `x₀` also cross that level, at points `s i` with `s i → x₀`. No
convergence of derivatives is needed, and the crossings of `f i` need not be transverse or unique.
For maps into a normed space the same holds for the crossings of a hyperplane `m = c` along a line
`s ↦ z₀ + s • e` on which the derivative of `m ∘ g` is nonzero.
This also applies to maps on a half-space of `ℝ × E`, for any topological space `E`, whose
translates by `T i → ∞` in the first coordinate converge: they cross the hyperplane at heights
`T i + s i` above `z₀`, with `s i → 0`.

Conversely, locally uniform convergence of derivatives makes such a crossing unique nearby: if the
derivatives of maps `w k` converge locally uniformly to a family of linear maps `D` that is
continuous at `z` and with `l (D z e) ≠ 0` for a functional `l`, then `l ∘ w k` takes its value at
`z` at no other nearby point of the line `b ↦ z + b • e`, for large `k`
(`TendstoLocallyUniformly.eventually_eq_zero_of_apply_add_smul_eq`).

## Main results

* `TauCeti.lt_image_of_derivWithin_pos_boundary`, `TauCeti.lt_image_of_deriv_pos_boundary`: if
  `c ≤ g a`, then `c < g t` for every `t ∈ (a, b]`.
* `TauCeti.image_lt_of_derivWithin_pos_boundary`, `TauCeti.image_lt_of_deriv_pos_boundary`: if
  `g b ≤ c`, then `g t < c` for every `t ∈ [a, b)`.
* `TauCeti.existsUnique_level_of_le_abs_deriv`: quantitative existence and uniqueness.
* `TauCeti.surjective_of_le_abs_deriv`: a real function whose absolute derivative is bounded
  below by a positive constant is surjective.
* `TauCeti.exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt`: transverse level crossings
  persist under pointwise convergence.
* `TauCeti.exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt`: the same for
  crossings of a hyperplane along a line.
* `Filter.Tendsto.exists_tendsto_eventually_apply_prodMk_add_eq`: the same for maps whose
  translates by `T i → ∞` in the first coordinate converge.
* `Filter.Tendsto.exists_tendsto_sub_eventually_apply_add_prodMk_eq`: the same for translates by
  `c * R i`, with the crossing at `z₀ + (c * R' i, 0)` for adjusted parameters `R' i - R i → 0`.
* `TendstoLocallyUniformly.eventually_eq_zero_of_apply_add_smul_eq`: under locally uniform
  convergence of derivatives, such a crossing does not recur nearby.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Set Topology

variable {g g' : ℝ → ℝ} {a b c : ℝ}

namespace TauCeti

/-- **A level crossed with positive derivative is crossed only upwards.** Let `g` be continuous
on `[a, b]`, with a positive derivative within `[a, b]` at every point of `[a, b]` where it takes
the value `c`. If `c ≤ g a`, then `c < g t` for every `t ∈ (a, b]`. -/
theorem lt_image_of_derivWithin_pos_boundary (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, g t = c → HasDerivWithinAt g (g' t) (Icc a b) t ∧ 0 < g' t)
    (ha : c ≤ g a) : ∀ ⦃t⦄, t ∈ Ioc a b → c < g t := by
  -- First `c ≤ g` on `[a, b]`, by continuous induction.
  have hle : Icc a b ⊆ {t | c ≤ g t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ha fun x ⟨hx, hxab⟩ y hy ↦ ?_
    · rw [inter_comm]
      exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hnhds : Icc a b ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hxab
    rcases (show c ≤ g x from hx).lt_or_eq with hlt | heq
    · -- Above the level, `g` stays above it for a while by continuity.
      have : ∀ᶠ s in 𝓝[>] x, c < g s := nhdsWithin_le_of_mem hnhds
        (hg x (Ico_subset_Icc_self hxab) (Ioi_mem_nhds hlt))
      exact (this.and (Ioc_mem_nhdsGT hy)).exists.imp fun s hs ↦ ⟨hs.1.le, hs.2⟩
    · -- On the level, `g` increases for a while since its derivative is positive.
      obtain ⟨hd, hpos⟩ := hg' x (Ico_subset_Icc_self hxab) heq.symm
      exact (((hd.mono_of_mem_nhdsWithin hnhds).eventually_nhdsGT_lt_of_pos hpos).and
        (Ioc_mem_nhdsGT hy)).exists.imp fun s hs ↦ ⟨(heq.trans_lt hs.1).le, hs.2⟩
  -- A later return to the level would be approached from below, contradicting `c ≤ g`.
  intro t ht
  refine (hle (Ioc_subset_Icc_self ht)).lt_of_ne fun heq ↦ ?_
  obtain ⟨hd, hpos⟩ := hg' t (Ioc_subset_Icc_self ht) heq.symm
  obtain ⟨s, hs, hsab⟩ := (((hd.mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT_of_mem ht)).eventually_nhdsLT_lt_of_pos hpos).and
    (Ioo_mem_nhdsLT ht.1)).exists
  exact (heq ▸ hs).not_ge (hle ⟨hsab.1.le, hsab.2.le.trans ht.2⟩)

/-- **A level crossed with positive derivative is crossed only upwards, looking backwards.** Let
`g` be continuous on `[a, b]`, with a positive derivative within `[a, b]` at every point of
`[a, b]` where it takes the value `c`. If `g b ≤ c`, then `g t < c` for every `t ∈ [a, b)`. -/
theorem image_lt_of_derivWithin_pos_boundary (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, g t = c → HasDerivWithinAt g (g' t) (Icc a b) t ∧ 0 < g' t)
    (hb : g b ≤ c) : ∀ ⦃t⦄, t ∈ Ico a b → g t < c := fun _ ht ↦ not_le.1 fun hct ↦
  have hsub := Icc_subset_Icc_left ht.1
  (lt_image_of_derivWithin_pos_boundary (hg.mono hsub)
    (fun s hs hsc ↦ (hg' s (hsub hs) hsc).imp_left fun h ↦ h.mono hsub) hct
    ⟨ht.2, le_rfl⟩).not_ge hb

/-- **A level crossed with positive derivative is crossed only upwards**, for two-sided
derivatives. Let `g` be continuous on `[a, b]`, with a positive derivative at every point of
`[a, b]` where it takes the value `c`. If `c ≤ g a`, then `c < g t` for every `t ∈ (a, b]`. -/
theorem lt_image_of_deriv_pos_boundary (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, g t = c → HasDerivAt g (g' t) t ∧ 0 < g' t) (ha : c ≤ g a) :
    ∀ ⦃t⦄, t ∈ Ioc a b → c < g t :=
  lt_image_of_derivWithin_pos_boundary hg
    (fun t ht htc ↦ (hg' t ht htc).imp_left HasDerivAt.hasDerivWithinAt) ha

/-- **A level crossed with positive derivative is crossed only upwards, looking backwards**, for
two-sided derivatives. Let `g` be continuous on `[a, b]`, with a positive derivative at every point
of `[a, b]` where it takes the value `c`. If `g b ≤ c`, then `g t < c` for every `t ∈ [a, b)`. -/
theorem image_lt_of_deriv_pos_boundary (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, g t = c → HasDerivAt g (g' t) t ∧ 0 < g' t) (hb : g b ≤ c) :
    ∀ ⦃t⦄, t ∈ Ico a b → g t < c :=
  image_lt_of_derivWithin_pos_boundary hg
    (fun t ht htc ↦ (hg' t ht htc).imp_left HasDerivAt.hasDerivWithinAt) hb

/-- A positive derivative lower bound on `(a, b)` forces a unique crossing of each level
whose distance from `F x₀` is less than the bound times the distance from `x₀` to the nearer
endpoint. The strict bound forces `x₀` to lie in the interval. -/
theorem existsUnique_level_of_le_deriv {F : ℝ → ℝ} {a b x₀ m c : ℝ}
    (hm : 0 < m)
    (hderiv : ∀ t ∈ Ioo a b, m ≤ deriv F t)
    (hcenter : |F x₀ - c| < m * min (x₀ - a) (b - x₀)) :
    ∃! t : ℝ, t ∈ Ioo a b ∧ F t = c := by
  have hpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < deriv F t := hm.trans_le (hderiv t ht)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : DifferentiableAt ℝ F t :=
    differentiableAt_of_deriv_ne_zero (hpos t ht).ne'
  have hF : ContinuousOn F (Ioo a b) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hdiv : |F x₀ - c| / m < min (x₀ - a) (b - x₀) :=
    (div_lt_iff₀ hm).2 (by simpa only [mul_comm] using hcenter)
  obtain ⟨δ, hδ, hδmin⟩ := exists_between hdiv
  have hδpos : 0 < δ := (div_nonneg (abs_nonneg _) hm.le).trans_lt hδ
  have hδa : δ < x₀ - a := hδmin.trans_le (min_le_left _ _)
  have hδb : δ < b - x₀ := hδmin.trans_le (min_le_right _ _)
  have hsub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b := fun t ht ↦
    ⟨(by linarith : a < x₀ - δ).trans_le ht.1,
      ht.2.trans_lt (by linarith : x₀ + δ < b)⟩
  have hx : x₀ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hle : x₀ - δ ≤ x₀ + δ := hx.1.trans hx.2
  have hFc := hF.mono hsub
  have hbound (t : ℝ) (ht : t ∈ interior (Icc (x₀ - δ) (x₀ + δ))) : m ≤ deriv F t :=
    hderiv t (hsub (interior_subset ht))
  have hdc : DifferentiableOn ℝ F (interior (Icc (x₀ - δ) (x₀ + δ))) :=
    fun t ht ↦ (hd t (hsub (interior_subset ht))).differentiableWithinAt
  have hmean := (convex_Icc (x₀ - δ) (x₀ + δ)).mul_sub_le_image_sub_of_le_deriv hFc hdc hbound
  have hl := hmean (x₀ - δ) ⟨le_rfl, hle⟩ x₀ hx hx.1
  have hr := hmean x₀ hx (x₀ + δ) ⟨hle, le_rfl⟩ hx.2
  have hlδ : m * δ ≤ F x₀ - F (x₀ - δ) := by linarith only [hl]
  have hrδ : m * δ ≤ F (x₀ + δ) - F x₀ := by linarith only [hr]
  have hvalues : F (x₀ - δ) < c ∧ c < F (x₀ + δ) := by
    have hc := abs_lt.mp ((div_lt_iff₀ hm).1 hδ)
    rw [mul_comm δ m] at hc
    exact ⟨by linarith only [hlδ, hc.2], by linarith only [hrδ, hc.1]⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo hle hFc hvalues
  have htab := hsub (Ioo_subset_Icc_self ht)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioo a b) hF
    (fun t ht ↦ hpos t (interior_subset ht))
  exact ⟨t, ⟨htab, htc⟩, fun s hs ↦ hmono.injOn hs.1 htab (hs.2.trans htc.symm)⟩

/-- A positive lower bound on the absolute derivative gives a unique crossing in the open
interval when the error at the reference point is less than the lower bound times the distance
to the nearer endpoint. -/
theorem existsUnique_level_of_le_abs_deriv {F : ℝ → ℝ} {a b x₀ m c : ℝ}
    (hm : 0 < m)
    (hderiv : ∀ t ∈ Ioo a b, m ≤ |deriv F t|)
    (hcenter : |F x₀ - c| < m * min (x₀ - a) (b - x₀)) :
    ∃! t : ℝ, t ∈ Ioo a b ∧ F t = c := by
  have hne (t : ℝ) (ht : t ∈ Ioo a b) : deriv F t ≠ 0 :=
    abs_pos.mp (hm.trans_le (hderiv t ht))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt F (deriv F t) (Ioo a b) t :=
    (differentiableAt_of_deriv_ne_zero (hne t ht)).hasDerivAt.hasDerivWithinAt
  rcases (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b) hd hne).symm
    with hpos | hneg
  · exact existsUnique_level_of_le_deriv hm
      (fun t ht ↦ by simpa only [abs_of_pos (hpos t ht)] using hderiv t ht) hcenter
  · have hn (t : ℝ) (ht : t ∈ Ioo a b) : m ≤ deriv (fun s ↦ -F s) t := by
      rw [deriv.fun_neg]
      simpa only [abs_of_neg (hneg t ht)] using hderiv t ht
    have hc : |(-F x₀) - (-c)| < m * min (x₀ - a) (b - x₀) := by
      simpa only [neg_sub_neg, abs_sub_comm] using hcenter
    obtain ⟨t, ht, hu⟩ := existsUnique_level_of_le_deriv hm hn hc
    exact ⟨t, ⟨ht.1, neg_injective ht.2⟩,
      fun s hs ↦ hu s ⟨hs.1, congrArg Neg.neg hs.2⟩⟩

/-- A function on the real line whose absolute derivative is bounded away from zero takes
every real value. The lower bound already implies differentiability. -/
theorem surjective_of_le_abs_deriv {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ |deriv f x|) : Function.Surjective f := by
  intro y
  let r := |f 0 - y| / c + 1
  have hcenter : |f 0 - y| < c * min (0 - -r) (r - 0) := by
    rw [zero_sub, neg_neg, sub_zero, min_self, mul_comm, ← div_lt_iff₀ hc]
    exact lt_add_one _
  obtain ⟨x, ⟨-, hx⟩, -⟩ := existsUnique_level_of_le_abs_deriv hc (fun t _ ↦ hf t) hcenter
  exact ⟨x, hx⟩

/-- **Transverse level crossings persist.** Let `g` have a nonzero derivative at `x₀`, and let
functions `f i`, continuous on a fixed neighbourhood `U` of `x₀`, converge to `g` at every point
near `x₀`. Then there are points `s i`, tending to `x₀`, with `f i (s i) = g x₀` for all large
`i`. -/
theorem exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {g' x₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x₀)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) U)
    (hfg : ∀ᶠ x in 𝓝 x₀, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) (hg : HasDerivAt g g' x₀)
    (hg' : g' ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 x₀) ∧ ∀ᶠ i in l, f i (s i) = g x₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨hlt, hgt⟩ := hg.frequently_lt_and_frequently_gt hg'
  -- For every `ε ≤ r`, the functions `f i` eventually cross the level in the `ε`-ball.
  have hcross (ε : ℝ) (hε : 0 < ε) (hεr : ε ≤ r) :
      ∀ᶠ i in l, ∃ x ∈ Metric.ball x₀ ε, f i x = g x₀ := by
    have hball := Metric.ball_mem_nhds x₀ hε
    obtain ⟨a, hga, hfa, ha⟩ := (hlt.and_eventually (hfg.and hball)).exists
    obtain ⟨b, hgb, hfb, hb⟩ := (hgt.and_eventually (hfg.and hball)).exists
    have hsub : uIcc a b ⊆ Metric.ball x₀ ε :=
      (convex_ball x₀ ε).ordConnected.uIcc_subset (Metric.mem_ball.2 ha) (Metric.mem_ball.2 hb)
    filter_upwards [hf, hfa.eventually_lt_const hga, hfb.eventually_const_lt hgb]
      with i hi hia hib
    obtain ⟨x, hx, hxc⟩ := intermediate_value_uIcc
      (hi.mono (hsub.trans ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hεr)).trans hrU)))
      (mem_uIcc.2 (Or.inl ⟨hia.le, hib.le⟩))
    exact ⟨x, hsub hx, hxc⟩
  -- Take the crossing in the closed `r`-ball closest to `x₀`.
  have hclosest : ∀ᶠ i in l, ∃ x, f i x = g x₀ ∧
      ∀ y ∈ Metric.closedBall x₀ r, f i y = g x₀ → dist x x₀ ≤ dist y x₀ := by
    filter_upwards [hf, hcross r hr le_rfl] with i hi ⟨x, hx, hxc⟩
    obtain ⟨y, hy, hyd⟩ := ((hi.mono hrU).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (isClosed_singleton (x := g x₀))).exists_infDist_eq_dist
        ⟨x, Metric.ball_subset_closedBall hx, hxc⟩ x₀
    refine ⟨y, hy.2, fun z hz hzc ↦ ?_⟩
    rw [dist_comm y, dist_comm z, ← hyd]
    exact Metric.infDist_le_dist_of_mem ⟨hz, hzc⟩
  obtain ⟨s, hs⟩ := Filter.skolem.1 hclosest
  refine ⟨s, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, hs.mono fun _ h ↦ h.1⟩
  filter_upwards [hs, hcross (min ε r) (lt_min hε hr) (min_le_right ε r)] with i hi ⟨x, hx, hxc⟩
  have hx' := lt_min_iff.1 (Metric.mem_ball.1 hx)
  exact (hi.2 x (Metric.mem_closedBall.2 hx'.2.le) hxc).trans_lt hx'.1

/-- **Transverse crossings of a hyperplane persist.** Let `g` be a map into a normed space with
derivative `g'` at `z₀` in the direction `e`, let `m` be a functional with `m g' ≠ 0`, and let
maps `f i`, continuous on a fixed neighbourhood `U` of `z₀`, converge to `g` at every point near
`z₀`. Then there are `s i → 0` for which `f i` meets the hyperplane `m = m (g z₀)` at
`z₀ + s i • e`, for all large `i`. -/
theorem exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt {ι E V : Type*}
    {l : Filter ι} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → E → V} {g : E → V}
    {g' : V} {z₀ e : E} {U : Set E} (hU : U ∈ 𝓝 z₀) (hf : ∀ᶠ i in l, ContinuousOn (f i) U)
    (hfg : ∀ᶠ z in 𝓝 z₀, Tendsto (fun i ↦ f i z) l (𝓝 (g z))) (hg : HasLineDerivAt ℝ g g' z₀ e)
    {m : V →L[ℝ] ℝ} (hm : m g' ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧ ∀ᶠ i in l, m (f i (z₀ + s i • e)) = m (g z₀) := by
  have hline : Continuous fun s : ℝ ↦ z₀ + s • e := by fun_prop
  have hz₀ : Tendsto (fun s : ℝ ↦ z₀ + s • e) (𝓝 0) (𝓝 z₀) := by simpa using hline.tendsto 0
  simpa using exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt (l := l)
    (f := fun i s ↦ m (f i (z₀ + s • e))) (g := fun s ↦ m (g (z₀ + s • e)))
    (hz₀ hU) (hf.mono fun i hi ↦ m.continuous.comp_continuousOn
      (hi.comp hline.continuousOn (mapsTo_preimage _ U)))
    ((hz₀.eventually hfg).mono fun s hs ↦ (m.continuous.tendsto _).comp hs)
    (m.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg) hm

end TauCeti

/-- **Transverse crossings of a hyperplane persist along an end.** Let `T k → ∞`, and let maps
`g k`, continuous on the half-space `{z | a < z.1}` of `ℝ × E`, translated by `T k` in the first
coordinate, converge to `v` at every point near `z₀`. Let `v'` be the derivative of `v` at `z₀` in
the first coordinate, and `m` a functional with `m v' ≠ 0`. Then there are `s k → 0` for which `g k`
meets the hyperplane `m = m (v z₀)` at `(z₀.1 + (T k + s k), z₀.2)`, for all large `k`. -/
theorem Filter.Tendsto.exists_tendsto_eventually_apply_prodMk_add_eq {ι E V : Type*}
    {l : Filter ι} [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ι → ℝ × E → V} {v : ℝ × E → V} {v' : V} {z₀ : ℝ × E} {a : ℝ} {T : ι → ℝ}
    (hT : Tendsto T l atTop) (hg : ∀ᶠ k in l, ContinuousOn (g k) {z | a < z.1})
    (hgv : ∀ᶠ z in 𝓝 z₀, Tendsto (fun k ↦ g k (z.1 + T k, z.2)) l (𝓝 (v z)))
    (hv : HasDerivAt (fun s ↦ v (s, z₀.2)) v' z₀.1) {m : V →L[ℝ] ℝ} (hm : m v' ≠ 0) :
    ∃ s : ι → ℝ, Tendsto s l (𝓝 0) ∧
      ∀ᶠ k in l, m (g k (z₀.1 + (T k + s k), z₀.2)) = m (v z₀) := by
  -- Along the line through `z₀` in the first coordinate this is a crossing of a real level.
  have hline : Continuous fun s : ℝ ↦ (z₀.1 + s, z₀.2) := by fun_prop
  have hz₀ : Tendsto (fun s : ℝ ↦ (z₀.1 + s, z₀.2)) (𝓝 0) (𝓝 z₀) := by
    simpa using hline.tendsto 0
  have hc : ∀ᶠ k in l, ContinuousOn (fun s ↦ m (g k (z₀.1 + s + T k, z₀.2))) (Ioi (-1)) := by
    filter_upwards [hg, hT.eventually_ge_atTop (a - z₀.1 + 1)] with k hk hTk
    refine m.continuous.comp_continuousOn (hk.comp (by fun_prop) fun s (hs : -1 < s) ↦ ?_)
    simp only [mem_ofPred_eq]
    linarith
  obtain ⟨s, hs, hsv⟩ := TauCeti.exists_tendsto_eventually_eq_of_tendsto_of_hasDerivAt
    (g := fun s ↦ m (v (z₀.1 + s, z₀.2))) (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ))) hc
    ((hz₀.eventually hgv).mono fun s hs ↦ (m.continuous.tendsto _).comp hs)
    (m.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (.comp_const_add z₀.1 0 (by rwa [add_zero]))) hm
  refine ⟨s, hs, hsv.mono fun k hk ↦ ?_⟩
  simpa [add_assoc, add_comm (T k)] using hk

/-- **Transverse crossings of a hyperplane persist along an end, after adjusting the parameter.**
Let `R k → ∞`, `c > 0`, and let maps `g k`, continuous on the half-space `{z | a < z.1}` of
`ℝ × E`, translated by `c * R k` in the first coordinate, converge to `v` at every point near `z₀`.
Let `v'` be the derivative of `v` at `z₀` in the first coordinate, and `m` a functional with
`m v' ≠ 0`. Then there are parameters `R' k` with `R' k - R k → 0`, so that also
`(c * R' k, 0) - (c * R k, 0) → 0`, for which `g k` meets the hyperplane `m = m (v z₀)` at
`z₀ + (c * R' k, 0)`, for all large `k`. -/
theorem Filter.Tendsto.exists_tendsto_sub_eventually_apply_add_prodMk_eq {ι E V : Type*}
    {l : Filter ι} [AddGroup E] [TopologicalSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ι → ℝ × E → V} {v : ℝ × E → V} {v' : V} {z₀ : ℝ × E} {a c : ℝ} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hc : 0 < c) (hg : ∀ᶠ k in l, ContinuousOn (g k) {z | a < z.1})
    (hgv : ∀ᶠ z in 𝓝 z₀, Tendsto (fun k ↦ g k (z + (c * R k, 0))) l (𝓝 (v z)))
    (hv : HasDerivAt (fun s ↦ v (s, z₀.2)) v' z₀.1) {m : V →L[ℝ] ℝ} (hm : m v' ≠ 0) :
    ∃ R' : ι → ℝ, Tendsto (fun k ↦ R' k - R k) l (𝓝 0) ∧
      Tendsto (fun k ↦ ((c * R' k, 0) - (c * R k, 0) : ℝ × E)) l (𝓝 0) ∧
      ∀ᶠ k in l, m (g k (z₀ + (c * R' k, 0))) = m (v z₀) := by
  have hadd (z : ℝ × E) (b : ℝ) : z + (b, 0) = (z.1 + b, z.2) := Prod.ext rfl (add_zero _)
  obtain ⟨s, hs, hsm⟩ := (hR.const_mul_atTop hc).exists_tendsto_eventually_apply_prodMk_add_eq
    hg (hgv.mono fun z hz ↦ by simpa only [hadd] using hz) hv hm
  refine ⟨fun k ↦ R k + s k / c, by simpa using hs.div_const c, ?_,
    hsm.mono fun k hk ↦ by rwa [mul_add, mul_div_cancel₀ _ hc.ne', hadd]⟩
  simpa [mul_add, mul_div_cancel₀ _ hc.ne', Prod.mk_zero_zero] using
    hs.prodMk_nhds (tendsto_const_nhds (x := (0 : E)))

/-- **A transverse crossing of a hyperplane cannot recur nearby.** Let `w k` be maps
whose derivatives converge locally uniformly to a family of linear maps `D` continuous at `z`, for
instance the derivative of a limit map, and let `l (D z e) ≠ 0` for a continuous linear functional
`l`. If `a k → 0` and, eventually, `l ∘ w k` takes the same value at `z + a k • e` as at `z`, then
`a k = 0` eventually. -/
theorem TendstoLocallyUniformly.eventually_eq_zero_of_apply_add_smul_eq {E V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Filter ι} {w : ι → E → V} {D : E → E →L[ℝ] V}
    (hwf : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) D p)
    {z e : E} (hf : ContinuousAt D z)
    {l : V →L[ℝ] ℝ} (hl : l (D z e) ≠ 0) {a : ι → ℝ} (ha : Tendsto a p (𝓝 0))
    (h : ∀ᶠ k in p, l (w k (z + a k • e)) = l (w k z)) : ∀ᶠ k in p, a k = 0 := by
  -- For large `k` the derivative of `l ∘ w k` along `e` does not vanish near `z`.
  have hlim : Tendsto (fun q : ι × E ↦ l (fderiv ℝ (w q.1) q.2 e)) (p ×ˢ 𝓝 z) (𝓝 (l (D z e))) := by
    have hwf' : TendstoLocallyUniformly (fun q : ι × E ↦ fderiv ℝ (w q.1)) D (p ×ˢ 𝓝 z) :=
      fun U hU y ↦ (hwf U hU y).imp fun _ ht ↦ ⟨ht.1, tendsto_fst.eventually ht.2⟩
    exact (l.continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ V e).continuous.tendsto _).comp
        (hwf'.tendsto_comp hf tendsto_snd))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hlim.eventually_ne hl)
  have hline : Tendsto (fun b : ℝ ↦ z + b • e) (𝓝 0) (𝓝 z) := by
    simpa using (by fun_prop : Continuous fun b : ℝ ↦ z + b • e).tendsto 0
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hQ)
  filter_upwards [hP, h, Metric.tendsto_nhds.1 ha δ hδ] with k hPk hk hak
  have hd (b : ℝ) (hb : |b| < δ) : HasDerivAt (fun b : ℝ ↦ l (w k (z + b • e)))
      (l (fderiv ℝ (w k) (z + b • e) e)) b := by
    have h₁ : HasDerivAt (fun b : ℝ ↦ z + b • e) e b := by
      simpa using ((hasDerivAt_id b).smul_const e).const_add z
    have h₂ : DifferentiableAt ℝ (w k) (z + b • e) := by
      by_contra h0
      exact hPQ hPk (hδQ (by simpa using hb)) (by simp [fderiv_zero_of_not_differentiableAt h0])
    exact l.hasFDerivAt.comp_hasDerivAt b (h₂.hasFDerivAt.comp_hasDerivAt b h₁)
  -- So `l ∘ w k` is injective on the line near `z`.
  have hinj : InjOn (fun b : ℝ ↦ l (w k (z + b • e))) (Ioo (-δ) δ) :=
    ordConnected_Ioo.injOn_of_deriv_ne_zero fun b hb ↦ by
      rw [(hd b (abs_lt.2 hb)).deriv]
      exact hPQ hPk (hδQ (by simpa using abs_lt.2 hb))
  exact hinj (abs_lt.1 (by simpa using hak)) ⟨neg_lt_zero.2 hδ, hδ⟩ (by simpa using hk)
