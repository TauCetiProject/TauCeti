/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Monotone.Basic
public import TauCeti.Dynamics.Flow.Nonwandering
import TauCeti.Algebra.Order.Monoid.Submonoid
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Order.Interval.Gap

/-!
# Ordered orbit closures of strongly monotone semiflows

Let `φ` be a semiflow on a space `X`, strongly monotone with respect to a closed set `C` through
a continuous map `e : X → G` into a topological additive group, and call two points `x`, `y`
related when `e x - e y ∈ C`. A set is ordered when any two of its points are related. This file
proves that orbit closures are ordered in two situations: for a non-wandering point related to a
different point of its own forward orbit, and for every point of the ω-limit set of a
pseudo-ordered point. The second result is what makes the order usable on limit sets: it is
the first step of the trichotomy of Feng, Wang and Wu for the ω-limit set of a pseudo-ordered
point.

The set `C` is not assumed to be a cone; only closedness and, where both orders of a pair occur,
symmetry `∀ v ∈ C, -v ∈ C` are used.

## Main results

* `Flow.IsStronglyMonotoneWrt.sub_apply_mem_of_mem_nonwanderingSet`: a non-wandering point related
  to a different point of its forward orbit is related to every point of its forward orbit.
* `Flow.IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit_of_mem_nonwanderingSet`: the closure of
  that forward orbit is then ordered (Feng–Wang–Wu, Proposition 3.1).
* `Flow.IsStronglyMonotoneWrt.pairwise_sub_mem_interior_or_pairwise_sub_notMem_of_apply_eq_self`:
  two distinct points of a periodic forward orbit are always related through `interior C`, or never
  related (Sánchez, Proposition 2).
* `Flow.IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit_of_mem_omegaLimit`: the closure of the
  forward orbit of every ω-limit point of a pseudo-ordered point is ordered.
* `Flow.IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit`: if the semiflow extends to a flow on
  the ω-limit set of a pseudo-ordered point, the closure of every full orbit of that flow is
  ordered (Feng–Wang–Wu, Theorem A).

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Proposition 2.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, Proposition 3.1 and Theorem A.
-/

public section

open Filter Set Topology
open scoped omegaLimit

namespace Flow

variable {X G : Type*} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {φ : Flow (AddSubmonoid.nonneg ℝ) X} {e : X → G} {C : Set G} {x : X}

/-! ### Non-wandering points -/

/-- If a non-wandering point `x` is related to `φ s x ≠ x`, it is related to `φ r x` for all times
`r` near `s`. -/
private theorem IsStronglyMonotoneWrt.eventually_sub_apply_mem [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {s : AddSubmonoid.nonneg ℝ} (hne : x ≠ φ s x)
    (h : e x - e (φ s x) ∈ C) : ∀ᶠ r in 𝓝 s, e x - e (φ r x) ∈ C := by
  let T : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := hφ.exists_mem_nhds_forall_sub_mem he hne h (T := T)
    (Subtype.coe_lt_coe.1 (by simp [T]))
  have hcont : Tendsto (fun p : AddSubmonoid.nonneg ℝ × X ↦ φ p.1 p.2) (𝓝 s ×ˢ 𝓝 x)
      (𝓝 (φ s x)) := by
    rw [← nhds_prod_eq]
    exact (φ.continuous continuous_fst continuous_snd).tendsto (s, x)
  -- For `r` near `s` and `y` near `x`, the points `φ t y` and `φ r (φ t y)` are related for all
  -- `t ≥ 1`, and `φ t y` returns to every neighbourhood of `x`.
  filter_upwards [(hcont.eventually_mem hV).curry] with r hr
  have hP : IsClosed {y | e y - e (φ r y) ∈ C} := hC.preimage (by fun_prop)
  refine hP.closure_subset (mem_closure_iff_nhds.2 fun N hN ↦ ?_)
  obtain ⟨t, ht, y, hy, hty⟩ := frequently_atTop.1
    (mem_nonwanderingSet_iff_exists_apply_mem.1 hx _ (inter_mem hN (inter_mem hU hr))) T
  refine ⟨φ t y, hty.1, ?_⟩
  have := hUV y hy.2.1 (φ r y) hy.2.2 t ht
  rwa [φ.apply_comm t r] at this

/-- Along an interval of times without periods of the non-wandering point `x`, either every point
of the orbit is related to `x` or none is. -/
private theorem IsStronglyMonotoneWrt.sub_apply_mem_of_isPreconnected [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {I : Set ℝ} (hI : IsPreconnected I) (hI₀ : ∀ r ∈ I, 0 ≤ r)
    (hIx : ∀ r : AddSubmonoid.nonneg ℝ, (r : ℝ) ∈ I → φ r x ≠ x) {T : AddSubmonoid.nonneg ℝ}
    (hT : (T : ℝ) ∈ I) (h : e x - e (φ T x) ∈ C) {r : AddSubmonoid.nonneg ℝ}
    (hr : (r : ℝ) ∈ closure I) : e x - e (φ r x) ∈ C := by
  -- The times in `I` form a preconnected set `J` whose closure contains `r`.
  let J : Set (AddSubmonoid.nonneg ℝ) := (↑) ⁻¹' I
  have hJI : ((↑) : AddSubmonoid.nonneg ℝ → ℝ) '' J = I :=
    image_preimage_eq_of_subset fun s hs ↦ ⟨⟨s, AddSubmonoid.mem_nonneg.2 (hI₀ s hs)⟩, rfl⟩
  have hJ : IsPreconnected J := IsInducing.subtypeVal.isPreconnected_image.1 (hJI.symm ▸ hI)
  have hrJ : r ∈ closure J := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact closure_mono hJI.ge hr
  have hA : IsClosed {r | e x - e (φ r x) ∈ C} := hC.preimage (by fun_prop)
  have hint : ∀ r ∈ J, e x - e (φ r x) ∈ C → r ∈ interior {r | e x - e (φ r x) ∈ C} :=
    fun r hrJ hrC ↦ mem_interior_iff_mem_nhds.2
      (hφ.eventually_sub_apply_mem he hC hx (hIx r hrJ).symm hrC)
  refine closure_minimal ((hJ.subset_left_of_subset_union isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun r hrJ ↦ ?_)
    ⟨T, hT, hint T hT h⟩).trans interior_subset) hA hrJ
  by_cases hrC : e x - e (φ r x) ∈ C
  · exact .inl (hint r hrJ hrC)
  · exact .inr hrC

/-- If `a < b` are periods of `x`, every point of the forward orbit of `x` is `φ r x` for some
`r ∈ [a, b)`. -/
private theorem exists_mem_Ico_apply_eq {a b : AddSubmonoid.nonneg ℝ} (hab : a < b)
    (ha : φ a x = x) (hb : φ b x = x) (s : AddSubmonoid.nonneg ℝ) :
    ∃ r ∈ Ico a b, φ s x = φ r x := by
  obtain ⟨L, rfl⟩ := exists_add_of_le hab.le
  have hL : φ L x = x := by rwa [add_comm, map_add, ha] at hb
  obtain ⟨r, hr, hsr⟩ := exists_mem_Ico_apply_eq_of_apply_eq_self (pos_of_lt_add_right hab) hL s
  exact ⟨a + r, ⟨le_add_of_nonneg_right hr.1, by gcongr; exact hr.2⟩,
    by rw [add_comm, map_add, ha, hsr]⟩

/-- Under a strongly monotone semiflow, a non-wandering point related to a different point of its
forward orbit is related to every point of its forward orbit. The set `C` is assumed closed but
need not be symmetric. -/
theorem IsStronglyMonotoneWrt.sub_apply_mem_of_mem_nonwanderingSet [T1Space X] [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {T : AddSubmonoid.nonneg ℝ} (hne : x ≠ φ T x)
    (h : e x - e (φ T x) ∈ C) (s : AddSubmonoid.nonneg ℝ) : e x - e (φ s x) ∈ C := by
  by_cases hP : ∃ P > 0, φ P x = x
  · -- `T` lies in an interval `(a, b)` between two consecutive periods, and the times in `[a, b)`
    -- give the whole forward orbit.
    obtain ⟨P, hP, hPx⟩ := hP
    obtain ⟨n, hn⟩ := Archimedean.arch T hP
    -- The periods of `x` form a closed set of real numbers.
    have hPer : IsClosed (((↑) : AddSubmonoid.nonneg ℝ → ℝ) '' {r | φ r x = x}) :=
      (isClosed_Ici.isClosedEmbedding_subtypeVal : IsClosedEmbedding
        ((↑) : AddSubmonoid.nonneg ℝ → ℝ)).isClosedMap _
        (isClosed_singleton.preimage (φ.continuous_eval_const x))
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, -, -, hT, hI⟩ := hPer.exists_gap_of_mem_Icc
      (x := (T : ℝ)) (mem_image_of_mem _ (φ.map_zero_apply x))
      (mem_image_of_mem _ (nsmul_apply_eq_self hPx n)) ⟨AddSubmonoid.mem_nonneg.1 T.property, hn⟩
    have haT : a < T := lt_of_le_of_ne hT.1 fun h ↦ hne (h ▸ ha.symm)
    have hTb : T < b := lt_of_le_of_ne hT.2 fun h ↦ hne (h ▸ hb.symm)
    obtain ⟨r, hr, hsr⟩ := exists_mem_Ico_apply_eq (haT.trans hTb) ha hb s
    rw [hsr]
    refine hφ.sub_apply_mem_of_isPreconnected he hC hx (I := Ioo (a : ℝ) b) isPreconnected_Ioo
      (fun r hr ↦ (AddSubmonoid.mem_nonneg.1 a.property).trans hr.1.le)
      (fun r hr hrx ↦ (hI r (mem_image_of_mem _ hrx)).elim hr.1.not_ge hr.2.not_ge)
      ⟨haT, hTb⟩ h ?_
    rw [closure_Ioo (Subtype.coe_lt_coe.2 (haT.trans hTb)).ne]
    exact ⟨hr.1, hr.2.le⟩
  · -- No positive time is a period.
    push Not at hP
    refine hφ.sub_apply_mem_of_isPreconnected he hC hx (I := Ioi 0) isPreconnected_Ioi
      (fun r hr ↦ le_of_lt hr) (fun r hr ↦ hP r hr)
      ((AddSubmonoid.mem_nonneg.1 T.property).lt_of_ne fun h₀ ↦ hne ?_) h ?_
    · rw [ZeroMemClass.coe_eq_zero.1 h₀.symm, map_zero_apply]
    · rw [closure_Ioi]
      exact AddSubmonoid.mem_nonneg.1 s.property

/-- If a point `x` is related to every point of its forward orbit under a monotone semiflow, the
closure of the forward orbit is ordered, for `C` closed and symmetric. -/
private theorem IsMonotoneWrt.sub_mem_of_mem_closure_orbit [ContinuousSub G]
    (hφ : IsMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C) (hneg : ∀ v ∈ C, -v ∈ C)
    (h : ∀ s, e x - e (φ s x) ∈ C) :
    ∀ y ∈ closure (orbit φ x), ∀ z ∈ closure (orbit φ x), e y - e z ∈ C := by
  refine hC.sub_mem_of_mem_closure he fun y hy z hz ↦ ?_
  obtain ⟨a, rfl⟩ := φ.mem_orbit_iff.1 hy
  obtain ⟨b, rfl⟩ := φ.mem_orbit_iff.1 hz
  wlog hab : a ≤ b generalizing a b
  · simpa using hneg _ (this b hz a hy (le_of_not_ge hab))
  obtain ⟨c, rfl⟩ := exists_add_of_le hab
  simpa only [map_add] using hφ.sub_mem (h c) a

/-- (Feng–Wang–Wu, Proposition 3.1.) Let `φ` be a semiflow that is strongly monotone with respect
to a closed symmetric set `C`. If a non-wandering point `x` is related to a different point `φ T x`
of its forward orbit, then the closure of its forward orbit is ordered. -/
theorem IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit_of_mem_nonwanderingSet [T1Space X]
    [ContinuousSub G] (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hneg : ∀ v ∈ C, -v ∈ C) (hx : x ∈ φ.nonwanderingSet) {T : AddSubmonoid.nonneg ℝ}
    (hne : x ≠ φ T x) (h : e x - e (φ T x) ∈ C) :
    ∀ y ∈ closure (orbit φ x), ∀ z ∈ closure (orbit φ x), e y - e z ∈ C :=
  hφ.isMonotoneWrt.sub_mem_of_mem_closure_orbit he hC hneg
    (hφ.sub_apply_mem_of_mem_nonwanderingSet he hC hx hne h)

/-- (Sánchez, Proposition 2.) Let `φ` be a semiflow that is strongly monotone with respect to a
closed set `C`. The forward orbit of a point `x` with `φ T x = x` for some `T > 0` is either
strongly ordered, that is any two distinct points of it are related through `interior C`, or
unordered, that is no two distinct points of it are related. -/
theorem IsStronglyMonotoneWrt.pairwise_sub_mem_interior_or_pairwise_sub_notMem_of_apply_eq_self
    [T1Space X] [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    {T : AddSubmonoid.nonneg ℝ} (hT : 0 < T) (hx : φ T x = x) :
    ((orbit φ x).Pairwise fun u v ↦ e u - e v ∈ interior C) ∨
      (orbit φ x).Pairwise fun u v ↦ e u - e v ∉ C := by
  rw [or_iff_not_imp_right, ← not_isPseudoOrdered_iff, not_not]
  intro hpo
  obtain ⟨s, t, hst, h⟩ := isPseudoOrdered_iff.1 hpo
  -- Every point of the orbit is periodic and has the same orbit as `x`.
  have hper {y : X} (hy : y ∈ orbit φ x) : φ T y = y := by
    obtain ⟨a, rfl⟩ := φ.mem_orbit_iff.1 hy
    rw [φ.apply_comm, hx]
  have horbit {y : X} (hy : y ∈ orbit φ x) : orbit φ y = orbit φ x :=
    orbit_eq_of_apply_eq_self hT hx hy
  have hs := φ.mem_orbit x s
  obtain ⟨r, hr⟩ := φ.mem_orbit_iff.1 (horbit hs ▸ φ.mem_orbit x t)
  rw [← hr] at hst h
  -- So `φ s x` is related to its whole orbit, and by monotonicity so is every point of it.
  have hall := hφ.sub_apply_mem_of_mem_nonwanderingSet he hC
    (mem_nonwanderingSet_of_apply_eq_self hT (hper hs)) hst h
  refine hφ.pairwise_sub_mem_interior (fun u hu v hv ↦ ?_) hT fun u hu ↦ ⟨u, hu, hper hu⟩
  obtain ⟨b, rfl⟩ := φ.mem_orbit_iff.1 (horbit hu ▸ hv)
  obtain ⟨a, rfl⟩ := φ.mem_orbit_iff.1 (horbit hs ▸ hu)
  have := hφ.isMonotoneWrt.sub_mem (hall b) a
  rwa [φ.apply_comm a b] at this

/-! ### Limit sets of pseudo-ordered points -/

/-- Under a strongly monotone semiflow, every ω-limit point `q` of a pseudo-ordered point is
related to every point of its own forward orbit, for `C` closed and symmetric. -/
theorem IsStronglyMonotoneWrt.sub_apply_mem_of_mem_omegaLimit [T1Space X] [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hneg : ∀ v ∈ C, -v ∈ C) (hx : IsPseudoOrdered φ e C x) {q : X} (hq : q ∈ ω atTop φ {x})
    (s : AddSubmonoid.nonneg ℝ) : e q - e (φ s q) ∈ C := by
  obtain ⟨a, b, hab, h⟩ := isPseudoOrdered_iff.1 hx
  wlog hle : a ≤ b generalizing a b
  · exact this b a hab.symm (by simpa using hneg _ h) (le_of_not_ge hle)
  obtain ⟨L, rfl⟩ := exists_add_of_le hle
  -- A closed condition that holds along the late forward orbit of `x` holds at `q`.
  have hlim {K : Set X} (hK : IsClosed K) (T : AddSubmonoid.nonneg ℝ)
      (h : ∀ t, T ≤ t → φ t (φ a x) ∈ K) : q ∈ K := by
    refine hK.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hq) ?_
    filter_upwards [eventually_ge_atTop (T + a)] with t ht
    obtain ⟨c, rfl⟩ := exists_add_of_le ht
    rw [add_right_comm, map_add]
    exact h _ (le_add_of_nonneg_right c.property)
  have hqL : e q - e (φ L q) ∈ C := by
    refine hlim (K := {y | e y - e (φ L y) ∈ C}) (hC.preimage (by fun_prop)) 0 fun t _ ↦ ?_
    simpa only [mem_ofPred_eq, ← map_add, add_comm, add_left_comm] using
      hφ.isMonotoneWrt.sub_mem h t
  by_cases hq' : φ L q = q
  swap
  · exact hφ.sub_apply_mem_of_mem_nonwanderingSet he hC (φ.omegaLimit_subset_nonwanderingSet x hq)
      (Ne.symm hq') hqL s
  -- Now `q` has period `L`. The points `φ r q` for small `r` are related to `φ L q = q`.
  let T : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := hφ.exists_mem_nhds_forall_sub_mem he hab h (T := T)
    (Subtype.coe_lt_coe.1 (by simp [T]))
  have hcont : Continuous fun r : AddSubmonoid.nonneg ℝ ↦ φ r (φ a x) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt (x := 0) (by simpa using hU))
  have hsmall (r : AddSubmonoid.nonneg ℝ) (hr : (r : ℝ) ≤ δ / 2) : e q - e (φ r q) ∈ C := by
    have hrU : φ r (φ a x) ∈ U := hball <| by
      have := AddSubmonoid.mem_nonneg.1 r.property
      simp only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ZeroMemClass.coe_zero, sub_zero,
        abs_of_nonneg this]
      linarith
    have : e (φ r q) - e (φ L q) ∈ C := by
      refine hlim (K := {y | e (φ r y) - e (φ L y) ∈ C}) (hC.preimage (by fun_prop)) T
        fun t ht ↦ ?_
      simpa only [mem_ofPred_eq, ← map_add, add_comm, add_left_comm] using
        hUV _ hrU _ (mem_of_mem_nhds hV) t ht
    simpa [hq'] using hneg _ this
  by_cases hfix : ∀ r : AddSubmonoid.nonneg ℝ, (r : ℝ) ≤ δ / 2 → φ r q = q
  · have hδ' : 0 < (⟨δ / 2, AddSubmonoid.mem_nonneg.2 (half_pos hδ).le⟩ : AddSubmonoid.nonneg ℝ) :=
      Subtype.coe_lt_coe.1 (half_pos hδ)
    rw [apply_eq_self_of_forall_le hδ' (fun r _ hr ↦ hfix r hr) s]
    rwa [hq'] at hqL
  · push Not at hfix
    obtain ⟨r, hr, hrq⟩ := hfix
    exact hφ.sub_apply_mem_of_mem_nonwanderingSet he hC
      (φ.omegaLimit_subset_nonwanderingSet x hq) hrq.symm (hsmall r hr) s

/-- Under a strongly monotone semiflow, the closure of the forward orbit of every ω-limit point of
a pseudo-ordered point is ordered, for `C` closed and symmetric. -/
theorem IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit_of_mem_omegaLimit [T1Space X]
    [ContinuousSub G] (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hneg : ∀ v ∈ C, -v ∈ C) (hx : IsPseudoOrdered φ e C x) {q : X} (hq : q ∈ ω atTop φ {x}) :
    ∀ y ∈ closure (orbit φ q), ∀ z ∈ closure (orbit φ q), e y - e z ∈ C :=
  hφ.isMonotoneWrt.sub_mem_of_mem_closure_orbit he hC hneg
    (hφ.sub_apply_mem_of_mem_omegaLimit he hC hneg hx hq)

/-- (Feng–Wang–Wu, Theorem A.) Let `φ` be a semiflow that is strongly monotone with respect to a
closed symmetric set `C`, let `x` be a pseudo-ordered point, and let `ψ` be a flow on the ω-limit
set of `x` that agrees with `φ` at nonnegative times. Then the closure of the full `ψ`-orbit of
every point `p` of the ω-limit set is ordered. The forward orbit of `x` need not be precompact. -/
theorem IsStronglyMonotoneWrt.sub_mem_of_mem_closure_orbit [T1Space X] [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hneg : ∀ v ∈ C, -v ∈ C) (hx : IsPseudoOrdered φ e C x) (ψ : Flow ℝ (ω atTop φ {x}))
    (hψ : ∀ (t : AddSubmonoid.nonneg ℝ) (p : ω atTop φ {x}), (ψ t p : X) = φ t p)
    (p : ω atTop φ {x}) :
    ∀ y ∈ closure (orbit ψ p), ∀ z ∈ closure (orbit ψ p), e y - e z ∈ C := by
  refine hC.sub_mem_of_mem_closure (f := fun y : ω atTop φ {x} ↦ e y) (by fun_prop)
    fun y hy z hz ↦ ?_
  obtain ⟨a, rfl⟩ := ψ.mem_orbit_iff.1 hy
  obtain ⟨b, rfl⟩ := ψ.mem_orbit_iff.1 hz
  wlog hab : a ≤ b generalizing a b
  · simpa using hneg _ (this b hz a hy (le_of_not_ge hab))
  -- The later point is on the forward orbit of the earlier one.
  have h := hφ.sub_apply_mem_of_mem_omegaLimit he hC hneg hx (ψ a p).property
    ⟨b - a, AddSubmonoid.mem_nonneg.2 (sub_nonneg.2 hab)⟩
  rwa [← hψ, ← map_add, sub_add_cancel] at h

end Flow
