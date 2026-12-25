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
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.OmegaLimit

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
* `Flow.IsStronglyMonotoneWrt.pairwise_orbit_of_apply_eq_self`: two distinct points of a periodic
  forward orbit are always related through `interior C`, or never related (Sánchez,
  Proposition 2).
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

open Filter Function Set Topology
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
  rwa [← map_add, add_comm, map_add] at this

/-- The real number `r` as a nonnegative time, negative numbers being sent to `0`. -/
private def time (r : ℝ) : AddSubmonoid.nonneg ℝ :=
  ⟨max r 0, AddSubmonoid.mem_nonneg.2 (le_max_right r 0)⟩

private theorem time_coe (s : AddSubmonoid.nonneg ℝ) : time s = s :=
  Subtype.ext (max_eq_left (AddSubmonoid.mem_nonneg.1 s.property))

private theorem time_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : time (r + s) = time r + time s :=
  Subtype.ext (by simp [time, hr, hs, add_nonneg])

private theorem time_nsmul (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : time (n * r) = n • time r :=
  Subtype.ext (by simp [time, hr, mul_nonneg])

private theorem continuous_time : Continuous time := by
  unfold time
  fun_prop

/-- Along an interval of times without periods of the non-wandering point `x`, either every point
of the orbit is related to `x` or none is. -/
private theorem IsStronglyMonotoneWrt.sub_apply_mem_of_isPreconnected [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {I : Set ℝ} (hI : IsPreconnected I)
    (hIx : ∀ r ∈ I, φ (time r) x ≠ x) {T : ℝ} (hT : T ∈ I) (h : e x - e (φ (time T) x) ∈ C)
    {r : ℝ} (hr : r ∈ closure I) : e x - e (φ (time r) x) ∈ C := by
  have hct := continuous_time
  have hA : IsClosed {r : ℝ | e x - e (φ (time r) x) ∈ C} := hC.preimage (by fun_prop)
  have hint : ∀ r ∈ I, e x - e (φ (time r) x) ∈ C →
      r ∈ interior {r : ℝ | e x - e (φ (time r) x) ∈ C} := fun r hrI hrC ↦
    mem_interior_iff_mem_nhds.2 <| hct.continuousAt.eventually
      (hφ.eventually_sub_apply_mem he hC hx (hIx r hrI).symm hrC)
  refine closure_minimal ((hI.subset_left_of_subset_union isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun r hrI ↦ ?_)
    ⟨T, hT, hint T hT h⟩).trans interior_subset) hA hr
  by_cases hrC : e x - e (φ (time r) x) ∈ C
  · exact .inl (hint r hrI hrC)
  · exact .inr hrC

/-- A point outside a closed set `P` of real numbers, lying between two points of `P`, lies in an
open interval disjoint from `P` with both endpoints in `P`. -/
private theorem exists_Ioo_subset_compl {P : Set ℝ} (hP : IsClosed P) {t₀ T t₁ : ℝ} (h₀ : t₀ ∈ P)
    (h₁ : t₁ ∈ P) (hT : T ∉ P) (h₀T : t₀ ≤ T) (hT₁ : T ≤ t₁) :
    ∃ a ∈ P, ∃ b ∈ P, t₀ ≤ a ∧ T ∈ Ioo a b ∧ ∀ r ∈ Ioo a b, r ∉ P := by
  obtain ⟨a, ⟨ha, ha₀, haT⟩, ha'⟩ := (isCompact_Icc.inter_left hP).exists_isGreatest
    ⟨t₀, h₀, le_rfl, h₀T⟩
  obtain ⟨b, ⟨hb, hTb, hb₁⟩, hb'⟩ := (isCompact_Icc.inter_left hP).exists_isLeast
    ⟨t₁, h₁, hT₁, le_rfl⟩
  refine ⟨a, ha, b, hb, ha₀, ⟨haT.lt_of_ne fun h ↦ hT (h ▸ ha), hTb.lt_of_ne fun h ↦ hT (h ▸ hb)⟩,
    fun r hr hrP ↦ ?_⟩
  rcases le_total r T with hrT | hrT
  · exact (ha' ⟨hrP, ha₀.trans hr.1.le, hrT⟩).not_gt hr.1
  · exact (hb' ⟨hrP, hrT, hr.2.le.trans hb₁⟩).not_gt hr.2

private theorem apply_time_natCast_mul {P : ℝ} (hP : 0 ≤ P) (hPx : φ (time P) x = x) (n : ℕ) :
    φ (time (n * P)) x = x := by
  rw [time_nsmul n hP, map_nsmul]
  exact IsFixedPt.iterate hPx n

/-- If `a < b` are periods of `x`, every point of the forward orbit of `x` is `φ r x` for some
`r ∈ [a, b)`. -/
private theorem exists_mem_Ico_apply_time_eq {a b : ℝ} (ha₀ : 0 ≤ a) (hab : a < b)
    (ha : φ (time a) x = x) (hb : φ (time b) x = x) {s : ℝ} (hs : 0 ≤ s) :
    ∃ r ∈ Ico a b, φ (time s) x = φ (time r) x := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hLx : φ (time (b - a)) x = x := by
    conv_lhs => rw [← ha]
    rwa [← map_add, ← time_add hL.le ha₀, sub_add_cancel]
  let k := ⌊s / (b - a)⌋₊
  have hk : k * (b - a) ≤ s := (le_div_iff₀ hL).1 (Nat.floor_le (by positivity))
  have hk' : s < (k + 1) * (b - a) := (div_lt_iff₀ hL).1 (Nat.lt_floor_add_one _)
  refine ⟨s - k * (b - a) + a, ⟨by linarith, by linarith⟩, ?_⟩
  rw [time_add (sub_nonneg.2 hk) ha₀, map_add, ha]
  conv_lhs => rw [← sub_add_cancel s (k * (b - a)), time_add (sub_nonneg.2 hk) (by positivity),
    map_add, apply_time_natCast_mul hL.le hLx]

/-- Under a strongly monotone semiflow, a non-wandering point related to a different point of its
forward orbit is related to every point of its forward orbit. The set `C` need not be
symmetric. -/
theorem IsStronglyMonotoneWrt.sub_apply_mem_of_mem_nonwanderingSet [T1Space X] [ContinuousSub G]
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    (hx : x ∈ φ.nonwanderingSet) {T : AddSubmonoid.nonneg ℝ} (hne : x ≠ φ T x)
    (h : e x - e (φ T x) ∈ C) (s : AddSubmonoid.nonneg ℝ) : e x - e (φ s x) ∈ C := by
  have hT₀ : (0 : ℝ) ≤ T := AddSubmonoid.mem_nonneg.1 T.property
  have hs₀ : (0 : ℝ) ≤ s := AddSubmonoid.mem_nonneg.1 s.property
  rw [← time_coe T] at h hne
  rw [← time_coe s]
  -- The periods of `x` form a closed set of times that contains `0` but not `T`.
  have hPer : IsClosed {r | φ (time r) x = x} :=
    isClosed_singleton.preimage (φ.continuous continuous_time continuous_const)
  have hper₀ : φ (time 0) x = x := by
    rw [show time 0 = 0 from time_coe 0, map_zero_apply]
  by_cases hP : ∃ P > 0, φ (time P) x = x
  · -- `T` lies in an interval `(a, b)` between two consecutive periods, and the times in `[a, b)`
    -- give the whole forward orbit.
    obtain ⟨P, hP, hPx⟩ := hP
    obtain ⟨n, hn⟩ := exists_nat_ge ((T : ℝ) / P)
    obtain ⟨a, ha, b, hb, ha₀, hT, hI⟩ := exists_Ioo_subset_compl hPer hper₀
      (apply_time_natCast_mul hP.le hPx n) hne.symm hT₀ ((div_le_iff₀ hP).1 hn)
    have hab := hT.1.trans hT.2
    obtain ⟨r, hr, hsr⟩ := exists_mem_Ico_apply_time_eq ha₀ hab ha hb hs₀
    rw [hsr]
    refine hφ.sub_apply_mem_of_isPreconnected he hC hx isPreconnected_Ioo hI hT h ?_
    rw [closure_Ioo hab.ne]
    exact Ico_subset_Icc_self hr
  · -- No positive time is a period.
    push Not at hP
    refine hφ.sub_apply_mem_of_isPreconnected he hC hx isPreconnected_Ioi
      (I := Ioi 0) hP (hT₀.lt_of_ne fun h₀ ↦ hne (by rw [← h₀, hper₀])) h ?_
    rwa [closure_Ioi]

/-- The closure of a set of pairwise related points consists of pairwise related points. -/
private theorem sub_mem_of_mem_closure [ContinuousSub G] {Y : Type*} [TopologicalSpace Y]
    {f : Y → G} (hf : Continuous f) (hC : IsClosed C) {S : Set Y}
    (hS : ∀ y ∈ S, ∀ z ∈ S, f y - f z ∈ C) :
    ∀ y ∈ closure S, ∀ z ∈ closure S, f y - f z ∈ C := fun _ hy _ hz ↦
  hC.closure_subset (map_mem_closure₂ (f := fun y z ↦ f y - f z) (by fun_prop) hy hz hS)

/-- If a point `x` is related to every point of its forward orbit under a monotone semiflow, the
closure of the forward orbit is ordered, for `C` closed and symmetric. -/
private theorem IsMonotoneWrt.sub_mem_of_mem_closure_orbit [ContinuousSub G]
    (hφ : IsMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C) (hneg : ∀ v ∈ C, -v ∈ C)
    (h : ∀ s, e x - e (φ s x) ∈ C) :
    ∀ y ∈ closure (orbit φ x), ∀ z ∈ closure (orbit φ x), e y - e z ∈ C := by
  refine sub_mem_of_mem_closure he hC fun y hy z hz ↦ ?_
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
theorem IsStronglyMonotoneWrt.pairwise_orbit_of_apply_eq_self [T1Space X] [ContinuousSub G]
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
    rw [← map_add, add_comm, map_add, hx]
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
  rwa [← map_add φ a b, add_comm a b, map_add] at this

/-! ### Limit sets of pseudo-ordered points -/

/-- A point fixed by the time maps of a semiflow at all small times is fixed at all times. -/
private theorem apply_eq_self_of_forall_le {q : X} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ r : AddSubmonoid.nonneg ℝ, (r : ℝ) ≤ δ → φ r q = q) (s : AddSubmonoid.nonneg ℝ) :
    φ s q = q := by
  have hs0 : (0 : ℝ) ≤ s := AddSubmonoid.mem_nonneg.1 s.property
  obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) / δ)
  have hn0 : (0 : ℝ) < n := (by positivity : 0 ≤ (s : ℝ) / δ).trans_lt hn
  let r : AddSubmonoid.nonneg ℝ := ⟨s / n, AddSubmonoid.mem_nonneg.2 (by positivity)⟩
  have hr : φ r q = q := h r ((div_le_iff₀ hn0).2 (by linarith [(div_lt_iff₀ hδ).1 hn]))
  have hsr : s = n • r := Subtype.ext (by simp [r, mul_div_cancel₀ _ hn0.ne'])
  rw [hsr, map_nsmul]
  exact IsFixedPt.iterate hr n

/-- Under a strongly monotone semiflow, every ω-limit point `q` of a pseudo-ordered point is
related to every point of its own forward orbit. -/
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
  · rw [apply_eq_self_of_forall_le (half_pos hδ) hfix s]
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
  refine sub_mem_of_mem_closure (f := fun y : ω atTop φ {x} ↦ e y) (by fun_prop) hC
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
