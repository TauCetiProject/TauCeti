/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Baire.Lemmas

-- Proof-only: `HasFiniteFPowerSeriesOnBall.changeOrigin`, the identity principle
-- `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`, and its analytic inputs.
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Analytic.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Restrictions to lines and iterated derivatives of analytic functions

A continuous homogeneous polynomial `v ↦ m (v, …, v)` over a nontrivially normed field that
vanishes on a neighbourhood of a single point vanishes everywhere
(`ContinuousMultilinearMap.apply_diag_eq_zero_of_eventuallyEq`). Over the same fields, a function
analytic at `x` that vanishes on a neighbourhood of points arbitrarily close to `x` vanishes on a
neighbourhood of `x` (`AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`), without any
connectedness: this is the local step of the identity principle.

Over any nontrivially normed field, a function analytic at `p` vanishes on a neighbourhood of `p`
exactly when its restriction `t ↦ f (p + t • v)` to every line through `p` vanishes on a
neighbourhood of `0`: the coefficients of the restrictions are the diagonal values `q n (v, …, v)`
of the power series `q` of `f` at `p`
(`HasFPowerSeriesAt.eventually_apply_add_smul_eq_zero_iff`), and these determine the sum of `q`.
So a function that is analytic on a preconnected set and not identically zero there has finite order
along some line through each point of the set
(`AnalyticOnNhd.exists_analyticOrderAt_comp_add_smul_ne_top`).

Over a characteristic-zero normed field and into a complete codomain,
`HasFPowerSeriesOnBall.hasSum_iteratedFDeriv` expresses a germ analytic at `p` on a ball around `p`
through the diagonal values of its iterated Fréchet derivatives at `p`. Consequently `f` vanishes
near `p` if and only if `iteratedFDeriv 𝕜 n f p = 0` for every `n : ℕ`, and Mathlib's identity
principle extends this pointwise jet condition along any preconnected set on which `f` is analytic
on neighbourhoods.

The identity principle also shows that an analytic function on a preconnected set which does not
vanish identically does not vanish on a dense subset: otherwise it would vanish on an open set.
Combined with continuity, the nonvanishing set of an entire function such as a polynomial in the
entries of a matrix is open and dense, which is how genericity statements for finitely many
polynomial conditions are proved. In the same way, if a product of two functions analytic on a
preconnected open set vanishes there, one of the factors vanishes there. If functions of one
variable are analytic on a preconnected punctured neighbourhood of a point and linearly independent
near that point, then they are linearly independent near each point of the neighbourhood
(`AnalyticOnNhd.eq_zero_of_eventually_sum_smul_eq_zero_of_isPreconnected`).

The name follows Mathlib's `Mathlib.Analysis.Analytic.Uniqueness`, where the identity principle
lives. The linear general-position corollary (generalized to finite families over any nontrivially
normed field) lives in `TauCeti.Analysis.Analytic.SingularDirection`.

## Main declarations

* `ContinuousMultilinearMap.apply_diag_eq_zero_of_eventuallyEq`: a continuous homogeneous
  polynomial vanishing near a point vanishes identically.
* `AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`,
  `AnalyticAt.eventuallyEq_of_frequently_eventuallyEq`: over any nontrivially normed field, a
  function analytic at `x` that vanishes near points arbitrarily close to `x` vanishes near `x`,
  and likewise for two functions that agree near such points.
* `Continuous.eventuallyEq_zero_of_analyticContinuation`,
  `Continuous.eventuallyEq_of_analyticContinuation`: vanishing and equality of germs persist
  under analytic continuation along a continuous map from a preconnected space.
* `HasFPowerSeriesAt.eventually_apply_add_smul_eq_zero_iff`: a function with power series `p` at `x`
  vanishes near `x` on the line in the direction `v` exactly when all `p n (v, …, v)` vanish.
* `AnalyticAt.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul`: an analytic function
  vanishes near `p` exactly when all its restrictions to lines through `p` vanish near `0`.
* `AnalyticOnNhd.exists_analyticOrderAt_comp_add_smul_ne_top`: a function analytic on a preconnected
  set and not identically zero there has finite order along some line through each point of the set.
* `AnalyticAt.eventuallyEq_zero_iff_forall_iteratedFDeriv_eq_zero`,
  `AnalyticAt.eventuallyEq_iff_forall_iteratedFDeriv_eq`: over a characteristic-zero field and into
  a complete space, an analytic germ is determined by its iterated Fréchet derivatives at a single
  point.
* `AnalyticOnNhd.eqOn_zero_of_preconnected_of_forall_iteratedFDeriv_eq_zero`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_forall_iteratedFDeriv_eq`: the corresponding identity
  principles on preconnected sets.
* `AnalyticOnNhd.iteratedFDeriv_eq_zero_of_eventuallyEq_zero`: for a function analytic on a
  preconnected space, an iterated derivative vanishing near one point vanishes everywhere, together
  with all iterated derivatives of higher order.
* `AnalyticOnNhd.subset_closure_setOf_ne_zero`: on a preconnected set, an analytic function not
  vanishing at some point does not vanish on a dense subset.
* `AnalyticOnNhd.dense_setOf_ne_zero`: the same for a function analytic on the whole space.
* `IsOpen.exists_mem_forall_ne_zero_of_analyticOnNhd`: in a Baire normed space, for countably
  many functions analytic on a preconnected open set `N` and an open set `V` meeting `N`, some
  point of `N ∩ V` is a zero only of those functions that vanish identically on `N`.
* `AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero`: on a preconnected open set, if a product
  of analytic functions vanishes, one factor does.
* `TauCeti.mem_interior_or_exists_eventually_frequently_ne_zero`: over an `RCLike` field, a point
  of an open set `U` either lies in the interior of the common zero set of a family of functions
  analytic on `U`, or one member of the family vanishes identically near none of the nearby points.
* `TauCeti.eq_zero_of_hasSum_pow_smul_of_eventuallyEq_zero`: over an `RCLike` field, a power series
  whose sum vanishes on the points of its ball near one point of the closure has zero coefficients.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §6.1.
* R. C. Gunning, H. Rossi, *Analytic Functions of Several Complex Variables*, Ch. II, §B.
-/

public section

open Filter Metric Topology
open scoped ENNReal NNReal

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If the homogeneous polynomial `v ↦ m (v, …, v)` associated to a continuous multilinear map
vanishes near a point `v₀`, then it vanishes on the whole space. -/
theorem ContinuousMultilinearMap.apply_diag_eq_zero_of_eventuallyEq {n : ℕ}
    (m : E [×n]→L[𝕜] F) {v₀ : E} (h : (fun v ↦ m fun _ ↦ v) =ᶠ[𝓝 v₀] 0) (v : E) :
    (m fun _ ↦ v) = 0 := by
  let q : FormalMultilinearSeries 𝕜 E F := fun k ↦ if hk : k = n then hk ▸ m else 0
  have hq₀ : HasFiniteFPowerSeriesOnBall (fun y ↦ m fun _ ↦ y) q 0 (n + 1) ⊤ := by
    refine .mk' (fun k hk ↦ dite_eq_right (by omega)) ENNReal.zero_lt_top fun y _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ n)
      fun k _ hkn ↦ by simp [q, hkn]]
    simp [q]
  have hq : HasFPowerSeriesOnBall (fun y ↦ m fun _ ↦ y) (q.changeOrigin v₀) v₀ ⊤ := by
    simpa using (hq₀.changeOrigin (y := v₀) ENNReal.coe_lt_top).toHasFPowerSeriesOnBall
  have hzero : HasFPowerSeriesAt 0 (q.changeOrigin v₀) v₀ := hq.hasFPowerSeriesAt.congr h
  have hsum : HasSum (fun k ↦ q.changeOrigin v₀ k fun _ ↦ v - v₀) 0 := by
    convert hasSum_zero (α := F) using 1
    ext k
    exact hzero.apply_eq_zero k (v - v₀)
  exact (hq.hasSum_sub (Metric.mem_eball.2 (edist_lt_top v v₀))).unique hsum

/-- The case of a complete codomain of `AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`.
The proof is adapted from the closure step of Mathlib's
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero_aux`
(`Mathlib/Analysis/Analytic/Uniqueness.lean`). -/
private theorem AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq_zero_of_completeSpace
    [CompleteSpace F] {f : E → F} {x : E} (hf : AnalyticAt 𝕜 f x)
    (h : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] 0) : f =ᶠ[𝓝 x] 0 := by
  -- Re-expand the power series of `f` at `x` around a point `y` near which `f` vanishes and with
  -- `edist y x < r / 2`; its coefficients vanish, and it converges on a ball around `y` containing
  -- `x`.
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨y, hy0, hyx⟩ : ∃ y, f =ᶠ[𝓝 y] 0 ∧ y ∈ Metric.eball x (r / 2) :=
    (h.and_eventually (Metric.eball_mem_nhds x (ENNReal.half_pos hp.r_pos.ne'))).exists
  have hA : (‖y - x‖₊ : ℝ≥0∞) < r / 2 := by
    rwa [Metric.mem_eball, eDist_eq_eNorm_sub] at hyx
  have hq : HasFPowerSeriesOnBall f (p.changeOrigin (y - x)) y (r / 2) := by
    have := hp.changeOrigin (hA.trans_le ENNReal.half_le_self)
    simp only [add_sub_cancel] at this
    refine this.mono (ENNReal.half_pos hp.r_pos.ne') ?_
    refine ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top ?_
    exact (add_le_add hA.le le_rfl).trans (ENNReal.add_halves r).le
  have hzero : HasFPowerSeriesAt 0 (p.changeOrigin (y - x)) y := hq.hasFPowerSeriesAt.congr hy0
  filter_upwards [Metric.isOpen_eball.mem_nhds (by rwa [Metric.mem_eball, edist_comm] at hyx)]
    with z hz
  refine (hq.hasSum_sub hz).unique ?_
  convert hasSum_zero (α := F) using 1
  ext n
  exact hzero.apply_eq_zero n _

/-- **Vanishing near accumulating points.** If `f` is analytic at `x` and vanishes on a
neighbourhood of points arbitrarily close to `x`, then `f` vanishes on a neighbourhood of `x`. No
connectedness is needed. -/
theorem AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (h : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] 0) : f =ᶠ[𝓝 x] 0 := by
  -- Pass to the completion of `F`, as in Mathlib's identity principle.
  let e : F →L[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have he : (e ∘ f) =ᶠ[𝓝 x] 0 :=
    ((e.analyticAt _).comp hf).eventuallyEq_zero_of_frequently_eventuallyEq_zero_of_completeSpace
      (h.mono fun y hy ↦ hy.mono fun z hz ↦ by simp [hz])
  exact he.mono fun z hz ↦ UniformSpace.Completion.coe_injective F (by simpa [e] using hz)

/-- **Agreement near accumulating points.** If `f` and `g` are analytic at `x` and agree on a
neighbourhood of points arbitrarily close to `x`, then they agree on a neighbourhood of `x`. -/
theorem AnalyticAt.eventuallyEq_of_frequently_eventuallyEq {f g : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) (h : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g) :
    f =ᶠ[𝓝 x] g :=
  eventuallyEq_iff_sub.2 <| (hf.sub hg).eventuallyEq_zero_of_frequently_eventuallyEq <|
    h.mono fun _ hy ↦ eventuallyEq_iff_sub.1 hy

/-- Suppose analytic germs along a continuous map from a preconnected space agree locally in
the parameter. If one germ is zero, then every germ is zero. -/
theorem Continuous.eventuallyEq_zero_of_analyticContinuation {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] {c : X → E} {f : X → E → F} {a : X}
    (hc : Continuous c) (ha : ∀ u, AnalyticAt 𝕜 (f u) (c u))
    (hl : ∀ u, ∀ᶠ v in 𝓝 u, f v =ᶠ[𝓝 (c v)] f u)
    (h₀ : f a =ᶠ[𝓝 (c a)] 0) (t : X) : f t =ᶠ[𝓝 (c t)] 0 := by
  let S := {u | f u =ᶠ[𝓝 (c u)] 0}
  have hclosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro u hu
    apply (ha u).eventuallyEq_zero_of_frequently_eventuallyEq
    apply (hc.tendsto u).frequently
    refine ((mem_closure_iff_frequently.mp hu).and_eventually (hl u)).mono ?_
    rintro v ⟨hv, he⟩
    exact he.symm.trans hv
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have he : f u =ᶠ[𝓝 (c u)] 0 := hu
    filter_upwards [hl u, (hc.tendsto u).eventually he.eventuallyEq_nhds] with v hv h
    exact hv.trans h
  exact Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, h₀⟩) t

/-- If two families of analytic germs along a continuous map from a preconnected space each
agree locally in the parameter, then agreement at one parameter implies agreement everywhere. -/
theorem Continuous.eventuallyEq_of_analyticContinuation {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] {c : X → E} {f g : X → E → F} {a : X}
    (hc : Continuous c) (hf : ∀ u, AnalyticAt 𝕜 (f u) (c u))
    (hg : ∀ u, AnalyticAt 𝕜 (g u) (c u))
    (hfl : ∀ u, ∀ᶠ v in 𝓝 u, f v =ᶠ[𝓝 (c v)] f u)
    (hgl : ∀ u, ∀ᶠ v in 𝓝 u, g v =ᶠ[𝓝 (c v)] g u)
    (h₀ : f a =ᶠ[𝓝 (c a)] g a) (t : X) : f t =ᶠ[𝓝 (c t)] g t :=
  eventuallyEq_iff_sub.2 <| hc.eventuallyEq_zero_of_analyticContinuation (f := f - g)
    (fun u ↦ (hf u).sub (hg u))
    (fun u ↦ ((hfl u).and (hgl u)).mono fun _ h ↦ h.1.sub h.2)
    (eventuallyEq_iff_sub.1 h₀) t

/-- **Restrictions to lines and power series.** If `f` has the power series `p` at `x`, then `f`
vanishes near `x` on the line through `x` in the direction `v` if and only if every homogeneous
term `p n` of the series vanishes at `(v, …, v)`. -/
theorem HasFPowerSeriesAt.eventually_apply_add_smul_eq_zero_iff {f : E → F} {x v : E}
    {p : FormalMultilinearSeries 𝕜 E F} (hf : HasFPowerSeriesAt f p x) :
    (∀ᶠ ξ in 𝓝 (0 : 𝕜), f (x + ξ • v) = 0) ↔ ∀ n, p n (fun _ ↦ v) = 0 := by
  set u : 𝕜 →L[𝕜] E := (ContinuousLinearMap.id 𝕜 𝕜).smulRight v
  -- the restriction of `f` to the line has the power series `p` composed with `ξ ↦ ξ • v`
  have h0 : HasFPowerSeriesAt (fun z ↦ f (x + z)) p (u 0) := by
    rw [map_zero]
    convert hf.comp_sub (-x) using 1
    · ext z
      rw [sub_neg_eq_add, add_comm]
    · rw [add_neg_cancel]
  have hline : HasFPowerSeriesAt (fun ξ : 𝕜 ↦ f (x + ξ • v)) (p.compContinuousLinearMap u) 0 :=
    h0.compContinuousLinearMap
  have hcoeff (n : ℕ) : p.compContinuousLinearMap u n (fun _ ↦ 1) = p n (fun _ ↦ v) := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1
    ext
    simp [u]
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← hcoeff, hline.eq_zero_of_eventually h]
    simp
  · have hzero : p.compContinuousLinearMap u = 0 := by
      ext n : 1
      rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p.compContinuousLinearMap u n)]
      ext
      simp [hcoeff, h]
    exact (hzero ▸ hline).eventually_eq_zero

/-- **An analytic function is determined near a point by its restrictions to lines.** A function
analytic at `p` vanishes on a neighbourhood of `p` exactly when, for every direction `v`, the
restriction `t ↦ f (p + t • v)` vanishes on a neighbourhood of `0`. -/
theorem AnalyticAt.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul {f : E → F}
    {p : E} (hf : AnalyticAt 𝕜 f p) :
    f =ᶠ[𝓝 p] 0 ↔ ∀ v : E, (fun t : 𝕜 ↦ f (p + t • v)) =ᶠ[𝓝 0] 0 := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · have hline : Tendsto (fun t : 𝕜 ↦ p + t • v) (𝓝 0) (𝓝 p) := by
      have : Continuous fun t : 𝕜 ↦ p + t • v := by fun_prop
      simpa using this.tendsto (0 : 𝕜)
    exact hline.eventually h
  obtain ⟨q, r, hq⟩ := hf
  have hqv (v : E) (n : ℕ) : (q n fun _ ↦ v) = 0 :=
    hq.hasFPowerSeriesAt.eventually_apply_add_smul_eq_zero_iff.1 (h v) n
  filter_upwards [Metric.eball_mem_nhds p hq.r_pos] with y hy
  have := hq.hasSum_sub hy
  simp only [hqv] at this
  exact this.unique hasSum_zero

/-- A function that is analytic on a preconnected set `U` and does not vanish at some point of `U`
has finite order at each `x ∈ U` along some line through `x`. -/
theorem AnalyticOnNhd.exists_analyticOrderAt_comp_add_smul_ne_top {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hfy : f y ≠ 0) : ∃ v : E, analyticOrderAt (fun t : 𝕜 ↦ f (x + t • v)) 0 ≠ ⊤ := by
  by_contra! h
  have h0 := (hf x hx).eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul.2
    fun v ↦ analyticOrderAt_eq_top.1 (h v)
  exact hfy (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx h0 hy)

end NontriviallyNormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The identity theorem for a family of analytic functions.** A point `x` of an open set `U`
either lies in the interior of the common zero set of a family of functions analytic on `U`, or
some member of the family vanishes identically near none of the points close to `x`. -/
theorem TauCeti.mem_interior_or_exists_eventually_frequently_ne_zero {ι : Type*}
    {g : ι → E → F} {U : Set E} (hU : IsOpen U) (hg : ∀ i, AnalyticOnNhd 𝕜 (g i) U) {x : E}
    (hx : x ∈ U) :
    x ∈ interior {z | ∀ i, g i z = 0} ∨ ∃ i, ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, g i z ≠ 0 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨δ, hδ, hδU⟩ := isOpen_iff.1 hU x hx
  -- On the ball `ball x δ`, each `g i` vanishes as soon as it vanishes near one of its points.
  have hδ0 (i : ι) (y : E) (hy : y ∈ ball x δ) (hy0 : ∀ᶠ z in 𝓝 y, g i z = 0) :
      ∀ z ∈ ball x δ, g i z = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w hw ↦ hg i w (hδU hw)) (convex_ball x δ).isPreconnected hy hy0
  by_cases hex : ∃ i, ∃ᶠ z in 𝓝 x, g i z ≠ 0
  · obtain ⟨i, hi⟩ := hex
    refine Or.inr ⟨i, ?_⟩
    filter_upwards [ball_mem_nhds x hδ] with y hy
    refine not_eventually.1 fun hy0 ↦ not_eventually.2 hi ?_
    filter_upwards [ball_mem_nhds x hδ] with z hz using hδ0 i y hy hy0 z hz
  · refine Or.inl (mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds x hδ)
      fun z hz i ↦ hδ0 i x (mem_ball_self hδ) ?_ z hz))
    exact by_contra fun h ↦ hex ⟨i, not_eventually.1 h⟩

/-- **The identity theorem for power series, up to the boundary.** Let `f (x + z) = ∑ₙ zⁿ • aₙ` for
all `z` in the ball of radius `r` about `0`, and let `w` be in the closure of the ball of radius `r`
about `x`. If `f` vanishes at the points of this ball near `w`, then all `aₙ` vanish. -/
theorem TauCeti.eq_zero_of_hasSum_pow_smul_of_eventuallyEq_zero {f : 𝕜 → F} {a : ℕ → F} {x w : 𝕜}
    {r : ℝ≥0∞} (ha : ∀ z ∈ eball (0 : 𝕜) r, HasSum (fun n ↦ z ^ n • a n) (f (x + z)))
    (hw : w ∈ closure (eball x r)) (hf : f =ᶠ[𝓝[eball x r] w] 0) : a = 0 := by
  -- Pass to the completion of `F`, where the sum is analytic on the whole ball.
  let ι := UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := F)
  have := mem_closure_iff_nhdsWithin_neBot.1 hw
  obtain ⟨z₀, hz₀, hz₀f⟩ :=
    (eventually_mem_nhdsWithin.and (eventually_eventually_nhdsWithin.2 hf)).exists
  rw [isOpen_eball.nhdsWithin_eq hz₀] at hz₀f
  have hr : 0 < r := pos_of_gt hz₀
  have h : HasFPowerSeriesOnBall (ι ∘ f) (mkPiRingSeries 𝕜 (ι ∘ a)) x r :=
    hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum hr fun z hz ↦ by
      simpa only [Function.comp_def, map_smul] using (ha z hz).map ι ι.continuous
  let : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
  have hzero : Set.EqOn (ι ∘ f) 0 (eball x r) :=
    h.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_eball x r).isPreconnected hz₀ <| by
        filter_upwards [hz₀f] with z hz
        simp only [Function.comp_apply, hz, Pi.zero_apply, map_zero]
  have hp := (h.hasFPowerSeriesAt.congr
    (hzero.eventuallyEq_of_mem (eball_mem_nhds x hr))).eq_zero
  ext n
  have hn := congrArg (fun p ↦ p.coeff n) hp
  simp only [coeff_mkPiRingSeries, Function.comp_apply] at hn
  exact ι.injective (hn.trans (map_zero ι).symm)

end RCLike

section IteratedFDeriv

variable {𝕜' E' F' : Type*} [NontriviallyNormedField 𝕜'] [CharZero 𝕜']
  [NormedAddCommGroup E'] [NormedSpace 𝕜' E']
  [NormedAddCommGroup F'] [NormedSpace 𝕜' F'] [CompleteSpace F']

/-- Over a characteristic-zero field and into a complete normed space, an analytic germ vanishes
near `p` if and only if all of its iterated Fréchet derivatives at `p` vanish. -/
theorem AnalyticAt.eventuallyEq_zero_iff_forall_iteratedFDeriv_eq_zero
    {f : E' → F'} {p : E'} (hf : AnalyticAt 𝕜' f p) :
    f =ᶠ[𝓝 p] 0 ↔ ∀ n : ℕ, iteratedFDeriv 𝕜' n f p = 0 := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · simpa [iteratedFDeriv_zero] using (h.iteratedFDeriv 𝕜' n).eq_of_nhds
  · obtain ⟨P, r, hP⟩ := hf
    filter_upwards [Metric.eball_mem_nhds p hP.r_pos] with y hy
    have hy' : y - p ∈ Metric.eball 0 r := by
      simpa [eDist_eq_eNorm_sub] using hy
    have hsum := hP.hasSum_iteratedFDeriv hy'
    simp only [h, zero_apply, smul_zero, add_sub_cancel] at hsum
    exact hsum.unique hasSum_zero

/-- Over a characteristic-zero field and into a complete normed space, two germs analytic at `p`
agree near `p` if and only if all of their iterated Fréchet derivatives at `p` agree. -/
theorem AnalyticAt.eventuallyEq_iff_forall_iteratedFDeriv_eq
    {f g : E' → F'} {p : E'} (hf : AnalyticAt 𝕜' f p) (hg : AnalyticAt 𝕜' g p) :
    f =ᶠ[𝓝 p] g ↔ ∀ n : ℕ, iteratedFDeriv 𝕜' n f p = iteratedFDeriv 𝕜' n g p := by
  rw [Filter.eventuallyEq_iff_sub,
    (hf.sub hg).eventuallyEq_zero_iff_forall_iteratedFDeriv_eq_zero]
  refine forall_congr' fun n ↦ ?_
  rw [iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt, sub_eq_zero]

/-- **Identity principle via iterated derivatives.** If a function into a complete normed space is
analytic on neighbourhoods along a preconnected set `U` over a characteristic-zero field and all of
its iterated Fréchet derivatives vanish at one point `z₀ ∈ U`, then it vanishes on `U`. -/
theorem AnalyticOnNhd.eqOn_zero_of_preconnected_of_forall_iteratedFDeriv_eq_zero
    {f : E' → F'} {U : Set E'} (hf : AnalyticOnNhd 𝕜' f U) (hU : IsPreconnected U)
    {z₀ : E'} (h₀ : z₀ ∈ U) (hfz₀ : ∀ n : ℕ, iteratedFDeriv 𝕜' n f z₀ = 0) :
    Set.EqOn f 0 U :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h₀
    ((hf z₀ h₀).eventuallyEq_zero_iff_forall_iteratedFDeriv_eq_zero.2 hfz₀)

/-- **Identity principle via iterated derivatives.** Two functions into a complete normed space
that are analytic on neighbourhoods along a preconnected set `U` over a characteristic-zero field
and have equal iterated Fréchet derivatives at one point `z₀ ∈ U` agree on `U`. -/
theorem AnalyticOnNhd.eqOn_of_preconnected_of_forall_iteratedFDeriv_eq
    {f g : E' → F'} {U : Set E'} (hf : AnalyticOnNhd 𝕜' f U) (hg : AnalyticOnNhd 𝕜' g U)
    (hU : IsPreconnected U) {z₀ : E'} (h₀ : z₀ ∈ U)
    (hfg : ∀ n : ℕ, iteratedFDeriv 𝕜' n f z₀ = iteratedFDeriv 𝕜' n g z₀) :
    Set.EqOn f g U :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg hU h₀
    (((hf z₀ h₀).eventuallyEq_iff_forall_iteratedFDeriv_eq (hg z₀ h₀)).2 hfg)

end IteratedFDeriv

section HigherIteratedFDeriv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If the `m`-th iterated derivative of a function analytic on a preconnected space vanishes near
one point, then the `l`-th iterated derivative vanishes everywhere for every `l ≥ m`. -/
theorem AnalyticOnNhd.iteratedFDeriv_eq_zero_of_eventuallyEq_zero [PreconnectedSpace E]
    {f : E → F} (hf : AnalyticOnNhd 𝕜 f Set.univ) {m l : ℕ} (hml : m ≤ l) {x : E}
    (hx : iteratedFDeriv 𝕜 m f =ᶠ[𝓝 x] 0) : iteratedFDeriv 𝕜 l f = 0 := by
  have hm : iteratedFDeriv 𝕜 m f = 0 := funext fun y ↦
    (hf.iteratedFDeriv_of_isOpen isOpen_univ m).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ x) hx (Set.mem_univ y)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hml
  -- `‖D^(i + m) f y‖ = ‖D^i (D^m f) y‖`, and `D^m f = 0`.
  funext y
  rw [Pi.zero_apply, ← norm_eq_zero, ← TauCeti.norm_iteratedFDeriv_iteratedFDeriv, hm]
  simp

end HigherIteratedFDeriv

section NonvanishingSet

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The nonvanishing set of an analytic function is dense.** If `f` is analytic on a
preconnected set `U` and does not vanish at some point of `U`, then every point of `U` is a limit
of points where `f` does not vanish. Otherwise `f` would vanish on a neighbourhood of a point of
`U`, hence on all of `U` by the identity principle. -/
theorem AnalyticOnNhd.subset_closure_setOf_ne_zero {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) {z₀ : E} (hz₀U : z₀ ∈ U)
    (hz₀ : f z₀ ≠ 0) : U ⊆ closure {x | f x ≠ 0} := by
  intro x hx
  by_contra hcl
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
    by_contra hfy
    exact hy (subset_closure hfy)
  exact hz₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx hzero hz₀U)

/-- **The nonvanishing set of an entire function is dense.** A function analytic on a preconnected
space that does not vanish at some point does not vanish on a dense set. Preconnectedness holds for
real and complex normed spaces; over a totally disconnected field such as `ℚ_[p]` the indicator
function of a ball is analytic, and the statement fails. -/
theorem AnalyticOnNhd.dense_setOf_ne_zero [PreconnectedSpace E] {f : E → F}
    (hf : AnalyticOnNhd 𝕜 f Set.univ) {z₀ : E} (hz₀ : f z₀ ≠ 0) : Dense {x | f x ≠ 0} := fun x ↦
  hf.subset_closure_setOf_ne_zero isPreconnected_univ (Set.mem_univ z₀) hz₀ (Set.mem_univ x)

/-- For countably many functions analytic on a preconnected open set `N` in a Baire normed space
and an open set `V` meeting `N`, some point `b ∈ N ∩ V` is a zero only of those functions that
vanish identically on `N`.

Adapted from `New.Variety.exists_mem_forall_ne_zero_of_analyticOnNhd` in
`grh/src/Lib/General/Geometry/GaloisCovers.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem IsOpen.exists_mem_forall_ne_zero_of_analyticOnNhd [BaireSpace E] {ι : Type*}
    [Countable ι] {g : ι → E → F} {N V : Set E} (hN_open : IsOpen N) (hN_conn : IsPreconnected N)
    (hg : ∀ i : ι, AnalyticOnNhd 𝕜 (g i) N) (hV : IsOpen V) (hne : (N ∩ V).Nonempty) :
    ∃ b ∈ N, b ∈ V ∧ ∀ i : ι, ∀ e ∈ N, g i e ≠ 0 → g i b ≠ 0 := by
  have : BaireSpace N := hN_open.baireSpace
  have hdense : Dense (⋂ i ∈ {i | ∃ e ∈ N, g i e ≠ 0}, {x : N | g i x ≠ 0}) := by
    refine dense_biInter_of_isOpen
      (fun i _ ↦ isOpen_ne.preimage (hg i).continuousOn.domRestrict) (Set.to_countable _) ?_
    rintro i ⟨e, heN, hne_e⟩ x
    exact hN_open.isOpenMap_subtypeVal.preimage_closure_subset_closure_preimage
      ((hg i).subset_closure_setOf_ne_zero hN_conn heN hne_e x.property)
  obtain ⟨x, hxN, hxV⟩ := hne
  obtain ⟨b, hb, hbV⟩ :=
    hdense.exists_mem_open (hV.preimage continuous_subtypeVal) ⟨⟨x, hxN⟩, hxV⟩
  exact ⟨b, b.property, hbV, fun i e heN hne_e ↦ Set.mem_iInter₂.mp hb i ⟨e, heN, hne_e⟩⟩

end NonvanishingSet

section Mul

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing A] [NormedAlgebra 𝕜 A] [NoZeroDivisors A]

/-- **Analytic functions on a connected open set have no zero divisors.** If `f` and `g` are
analytic on a preconnected open set `U` of a normed space, with values in a normed algebra without
zero divisors, and `f g = 0` on `U`, then `f = 0` or `g = 0` on `U`. In one variable Mathlib's
`AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero` needs no openness; in several variables zeros
need not be isolated, and openness lets the identity principle apply near a point where `f ≠ 0`. -/
theorem AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero {f g : E → A} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) (hU : IsPreconnected U)
    (hUo : IsOpen U) (hfg : ∀ z ∈ U, f z * g z = 0) : Set.EqOn f 0 U ∨ Set.EqOn g 0 U := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ U, f z ≠ 0 := by
    simpa [Set.EqOn] using h
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz ?_
  filter_upwards [(hf z hz).continuousAt.eventually_ne hfz, hUo.mem_nhds hz] with w hw hwU
  exact (mul_eq_zero.mp (hfg w hwU)).resolve_left hw

end Mul

section LinearIndependence

open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If functions analytic on a preconnected punctured neighbourhood `S` of `α` are linearly
independent near `α`, then they are linearly independent near each point `w` of `S ∪ {α}`. -/
theorem AnalyticOnNhd.eq_zero_of_eventually_sum_smul_eq_zero_of_isPreconnected {ι : Type*}
    [Fintype ι] {f : ι → 𝕜 → E} {S : Set 𝕜} {α w : 𝕜} (hf : ∀ j, AnalyticOnNhd 𝕜 (f j) S)
    (hS : IsPreconnected S) (hSα : S ∈ 𝓝[≠] α)
    (hli : ∀ c : ι → 𝕜, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j • f j z = 0) → c = 0) (hw : w ∈ insert α S)
    (c : ι → 𝕜) (hc : ∀ᶠ z in 𝓝[≠] w, ∑ j, c j • f j z = 0) : c = 0 := by
  rcases hw with rfl | hw
  · exact hli c hc
  exact hli c <| (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z hz ↦ Finset.univ.analyticAt_fun_sum fun j _ ↦ analyticAt_const.smul (hf j z hz))
    hS hw hc.frequently).eventuallyEq_of_mem hSα

end LinearIndependence

end
