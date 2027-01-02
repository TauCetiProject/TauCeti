/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.Conjugacy
-- Private: used only for the arithmetic progression tending to infinity.
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Stable and unstable sets of a flow

For a real flow `φ`, the stable set of `x` consists of the points whose trajectories converge to
`x` as time tends to `+∞`; the unstable set uses time tending to `-∞`.  These are the underlying
sets which the stable-manifold theorem identifies locally as smooth manifolds near a hyperbolic
fixed point.

Both sets are invariant under the entire flow.  Moreover, either set can be nonempty only when
its limiting point is fixed by the flow.  Time reversal exchanges the two constructions.

## Main declarations

* `Flow.stableSet`: points converging to a given point in forward time.
* `Flow.unstableSet`: points converging to a given point in backward time.
* `Flow.stableSet_prod` and `Flow.unstableSet_prod`: the stable and unstable sets of a product of
  flows are the products of the stable and unstable sets.
* `Flow.isInvariant_stableSet` and `Flow.isInvariant_unstableSet`: invariance
  under time translation (and `Flow.isInvariant_unstableSet_inter_stableSet` for their
  intersection, `Flow.isInvariant_biUnion_unstableSet_inter_biUnion_stableSet` for the
  points running from one set to another), and `Flow.apply_mem_stableSet_iff` and
  `Flow.apply_mem_unstableSet_iff`: a point and its images under the flow lie in the same stable
  and unstable sets (`IsInvariant.flow_apply_mem_iff` for any invariant set).
* `Flow.stableSet_eq_iUnion_image_of_subset` and `Flow.unstableSet_eq_iUnion_image_of_subset`: a
  local stable (respectively unstable) set, containing every point whose forward (respectively
  backward) trajectory stays near `x`, generates the whole stable (respectively unstable) set under
  the flow.
* `Flow.fixed_of_mem_stableSet` and `Flow.fixed_of_mem_unstableSet`: a limiting
  point of a trajectory is fixed.
* `Flow.disjoint_stableSet` and `Flow.disjoint_unstableSet`: stable (respectively unstable) sets
  of distinct points are disjoint, and `Flow.eq_of_mem_stableSet_of_mem_stableSet`: a trajectory
  converges to at most one point.
* `Flow.subset_biUnion_stableSet` and `Flow.subset_biUnion_unstableSet`: a set of fixed points
  lies in the union of the stable (respectively unstable) sets of its points, and
  `Flow.limUnder_atTop_mem_of_mem_biUnion_stableSet` and
  `Flow.limUnder_atBot_mem_of_mem_biUnion_unstableSet`: a point of that union has its limit in
  the set.
* `Flow.eq_of_mem_stableSet` and `Flow.eq_of_mem_unstableSet`: a fixed point lies on no stable
  (respectively unstable) set but its own, so an orbit between different points contains no fixed
  point (`Flow.not_forall_eq_of_ne_of_mem_unstableSet_inter_stableSet`).
* `Flow.exists_tendsto_of_mem_stableSet` and `Flow.exists_tendsto_of_mem_unstableSet`: orbits
  converging forward (respectively backward) to a point, one for each `n`, converge to it at
  suitable times arbitrarily far after (respectively before) prescribed ones.
* `Flow.stableSet_reverse` and `Flow.unstableSet_reverse`: time reversal exchanges
  stable and unstable sets.
* `Flow.stableSet_timeChange` and `Flow.unstableSet_timeChange`: a positive time change keeps the
  stable and unstable sets; `Flow.stableSet_timeChange_of_neg` and
  `Flow.unstableSet_timeChange_of_neg`: a negative one exchanges them.
* `Flow.stableSet_eq_of_forall_notMem` and `Flow.unstableSet_eq_of_forall_notMem`: let `q` lie
  in the interior of the complement of a set `A`, and let the `φ`-orbits of the points of its
  stable (resp. unstable) set avoid `A`. If `ψ` agrees with `φ` along every full `φ`-orbit avoiding
  `A`, and `φ` agrees with `ψ` along every forward (resp. backward) `ψ`-half-orbit avoiding `A`,
  then `q` has the same stable (resp. unstable) set for `ψ` as for `φ`.
* `Homeomorph.image_stableSet_eq` and `Homeomorph.image_unstableSet_eq`: a topological conjugacy
  transports stable and unstable sets.

## References

The stable and unstable set viewpoint follows M. Audin and M. Damian, *Morse Theory and Floer
Homology*, Springer Universitext (2014), Chapter 2, §2.1.d.  The conjugacy and coordinate-transport
perspective is used throughout D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic
Topology*, 2nd ed., AMS (2012), Chapters 2–4 and 10, with analytic background in Appendices A–C.
-/

public section

open Filter Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α]

/-- The **stable set** of `x` under a real flow `φ`: the points whose trajectories converge to
`x` as time tends to `+∞`. -/
def stableSet (φ : _root_.Flow ℝ α) (x : α) : Set α :=
  {y | Tendsto (fun t ↦ φ t y) atTop (𝓝 x)}

/-- The **unstable set** of `x` under a real flow `φ`: the points whose trajectories converge to
`x` as time tends to `-∞`. -/
def unstableSet (φ : _root_.Flow ℝ α) (x : α) : Set α :=
  {y | Tendsto (fun t ↦ φ t y) atBot (𝓝 x)}

/-- Membership in a stable set means convergence of the trajectory in forward time. -/
@[simp]
theorem mem_stableSet {φ : _root_.Flow ℝ α} {x y : α} :
    y ∈ stableSet φ x ↔ Tendsto (fun t ↦ φ t y) atTop (𝓝 x) :=
  Iff.rfl

/-- Membership in an unstable set means convergence of the trajectory in backward time. -/
@[simp]
theorem mem_unstableSet {φ : _root_.Flow ℝ α} {x y : α} :
    y ∈ unstableSet φ x ↔ Tendsto (fun t ↦ φ t y) atBot (𝓝 x) :=
  Iff.rfl

/-- The stable set of a point under a product of flows is the product of the stable sets. -/
@[simp]
theorem stableSet_prod {β : Type*} [TopologicalSpace β] (φ : _root_.Flow ℝ α)
    (ψ : _root_.Flow ℝ β) (x : α × β) :
    stableSet (φ.prod ψ) x = stableSet φ x.1 ×ˢ stableSet ψ x.2 := by
  obtain ⟨x₁, x₂⟩ := x
  ext p
  simp only [mem_stableSet, mem_prod, prod_apply, nhds_prod_eq]
  exact tendsto_prod_iff'

/-- The unstable set of a point under a product of flows is the product of the unstable sets. -/
@[simp]
theorem unstableSet_prod {β : Type*} [TopologicalSpace β] (φ : _root_.Flow ℝ α)
    (ψ : _root_.Flow ℝ β) (x : α × β) :
    unstableSet (φ.prod ψ) x = unstableSet φ x.1 ×ˢ unstableSet ψ x.2 := by
  obtain ⟨x₁, x₂⟩ := x
  ext p
  simp only [mem_unstableSet, mem_prod, prod_apply, nhds_prod_eq]
  exact tendsto_prod_iff'

/-- The stable set of a point is invariant under every time map of the flow. -/
theorem isInvariant_stableSet (φ : _root_.Flow ℝ α) (x : α) :
    IsInvariant φ (stableSet φ x) := by
  intro t y hy
  rw [mem_stableSet] at hy ⊢
  simpa only [Function.comp_def, ← φ.map_add, id_eq] using
    hy.comp (tendsto_atTop_add_const_right atTop t tendsto_id)

/-- The unstable set of a point is invariant under every time map of the flow. -/
theorem isInvariant_unstableSet (φ : _root_.Flow ℝ α) (x : α) :
    IsInvariant φ (unstableSet φ x) := by
  intro t y hy
  rw [mem_unstableSet] at hy ⊢
  simpa only [Function.comp_def, ← φ.map_add, id_eq] using
    hy.comp (tendsto_atBot_add_const_right atBot t tendsto_id)

/-- The set of points on trajectories running from `x` to `y` is invariant under every time map of
the flow. -/
theorem isInvariant_unstableSet_inter_stableSet (φ : _root_.Flow ℝ α) (x y : α) :
    IsInvariant φ (unstableSet φ x ∩ stableSet φ y) := fun t _ hz ↦
  ⟨isInvariant_unstableSet φ x t hz.1, isInvariant_stableSet φ y t hz.2⟩

/-- The set of points on trajectories running from a point of `s` to a point of `s'` is invariant
under every time map of the flow. -/
theorem isInvariant_biUnion_unstableSet_inter_biUnion_stableSet (φ : _root_.Flow ℝ α)
    (s s' : Set α) :
    IsInvariant φ ((⋃ x ∈ s, unstableSet φ x) ∩ ⋃ y ∈ s', stableSet φ y) := fun t z hz ↦ by
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz.1
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz.2
  exact ⟨mem_iUnion₂.2 ⟨x, hx, isInvariant_unstableSet φ x t hzx⟩,
    mem_iUnion₂.2 ⟨y, hy, isInvariant_stableSet φ y t hzy⟩⟩

/-- A point lies in a set invariant under a flow exactly when its image under a time map of the
flow does. -/
theorem _root_.IsInvariant.flow_apply_mem_iff {τ : Type*} [TopologicalSpace τ] [AddGroup τ]
    {ϕ : _root_.Flow τ α} {s : Set α} (h : IsInvariant ϕ s) (t : τ) {y : α} :
    ϕ t y ∈ s ↔ y ∈ s :=
  ⟨fun hy ↦ by simpa only [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply] using h (-t) hy,
    fun hy ↦ h t hy⟩

/-- A point lies in a stable set exactly when its image under a time map of the flow does. -/
theorem apply_mem_stableSet_iff (φ : _root_.Flow ℝ α) (t : ℝ) {x y : α} :
    φ t y ∈ stableSet φ x ↔ y ∈ stableSet φ x :=
  (isInvariant_stableSet φ x).flow_apply_mem_iff t

/-- A point lies in an unstable set exactly when its image under a time map of the flow does. -/
theorem apply_mem_unstableSet_iff (φ : _root_.Flow ℝ α) (t : ℝ) {x y : α} :
    φ t y ∈ unstableSet φ x ↔ y ∈ unstableSet φ x :=
  (isInvariant_unstableSet φ x).flow_apply_mem_iff t

/-- A curve which from time `b` on is the trajectory of `y`, shifted by `b`, converges to `x` in
forward time exactly when `y` lies in the stable set of `x`. -/
theorem tendsto_atTop_iff_mem_stableSet_of_eqOn {φ : _root_.Flow ℝ α} {γ : ℝ → α} {b : ℝ}
    {x y : α} (h : EqOn γ (fun s ↦ φ (s - b) y) (Ici b)) :
    Tendsto γ atTop (𝓝 x) ↔ y ∈ stableSet φ x := by
  rw [tendsto_congr' (eventuallyEq_of_mem (Ici_mem_atTop b) h), mem_stableSet]
  exact ⟨fun h ↦ (h.comp (tendsto_atTop_add_const_right _ b tendsto_id)).congr fun s ↦ by simp,
    fun h ↦ h.comp (tendsto_atTop_add_const_right _ (-b) tendsto_id) |>.congr fun s ↦ by
      simp [sub_eq_add_neg]⟩

/-- A curve which up to time `a` is the trajectory of `y`, shifted by `a`, converges to `x` in
backward time exactly when `y` lies in the unstable set of `x`. -/
theorem tendsto_atBot_iff_mem_unstableSet_of_eqOn {φ : _root_.Flow ℝ α} {γ : ℝ → α} {a : ℝ}
    {x y : α} (h : EqOn γ (fun s ↦ φ (s - a) y) (Iic a)) :
    Tendsto γ atBot (𝓝 x) ↔ y ∈ unstableSet φ x := by
  rw [tendsto_congr' (eventuallyEq_of_mem (Iic_mem_atBot a) h), mem_unstableSet]
  exact ⟨fun h ↦ (h.comp (tendsto_atBot_add_const_right _ a tendsto_id)).congr fun s ↦ by simp,
    fun h ↦ h.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id) |>.congr fun s ↦ by
      simp [sub_eq_add_neg]⟩

/-- **Local stable sets generate the stable set.** Let `W` be a subset of the stable set of `x`
containing every point whose forward trajectory stays in some fixed neighbourhood `N` of `x`. Then
the stable set of `x` is the union of the images of `W` under the time maps of the flow. -/
theorem stableSet_eq_iUnion_image_of_subset {φ : _root_.Flow ℝ α} {x : α} {W N : Set α}
    (hW : W ⊆ stableSet φ x) (hN : N ∈ 𝓝 x) (hNW : ∀ y, (∀ t, 0 ≤ t → φ t y ∈ N) → y ∈ W) :
    stableSet φ x = ⋃ t, φ t '' W := by
  refine Subset.antisymm (fun y hy ↦ ?_) (iUnion_subset fun t ↦ image_subset_iff.2 fun y hy ↦
    (apply_mem_stableSet_iff φ t).2 (hW hy))
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((mem_stableSet.1 hy).eventually hN)
  refine mem_iUnion.2 ⟨-max T 0, φ (max T 0) y, hNW _ fun t ht ↦ ?_, by
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]⟩
  rw [← φ.map_add]
  exact hT _ ((le_max_left T 0).trans (le_add_of_nonneg_left ht))

/-- If some trajectory converges to `x` in forward time, then `x` is fixed by every time map of
the flow. -/
theorem fixed_of_mem_stableSet [T2Space α] {φ : _root_.Flow ℝ α} {x y : α}
    (hy : y ∈ stableSet φ x) (t : ℝ) :
    φ t x = x :=
  (φ.isFixedPt_of_tendsto_of_tendsto_add (mem_stableSet.1 hy)
    (tendsto_atTop_add_const_left _ t tendsto_id)).eq

/-- If some trajectory converges to `x` in backward time, then `x` is fixed by every time map of
the flow. -/
theorem fixed_of_mem_unstableSet [T2Space α] {φ : _root_.Flow ℝ α} {x y : α}
    (hy : y ∈ unstableSet φ x) (t : ℝ) :
    φ t x = x :=
  (φ.isFixedPt_of_tendsto_of_tendsto_add (mem_unstableSet.1 hy)
    (tendsto_atBot_add_const_left _ t tendsto_id)).eq

/-- A point belongs to its stable set exactly when it is fixed by the flow. -/
@[simp 1200]
theorem self_mem_stableSet_iff [T2Space α] {φ : _root_.Flow ℝ α} {x : α} :
    x ∈ stableSet φ x ↔ ∀ t, φ t x = x := by
  refine ⟨fun hx t ↦ fixed_of_mem_stableSet hx t, fun hx ↦ ?_⟩
  rw [mem_stableSet]
  simpa only [hx] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x))

/-- A point belongs to its unstable set exactly when it is fixed by the flow. -/
@[simp 1200]
theorem self_mem_unstableSet_iff [T2Space α] {φ : _root_.Flow ℝ α} {x : α} :
    x ∈ unstableSet φ x ↔ ∀ t, φ t x = x := by
  refine ⟨fun hx t ↦ fixed_of_mem_unstableSet hx t, fun hx ↦ ?_⟩
  rw [mem_unstableSet]
  simpa only [hx] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ x) atBot (𝓝 x))

/-- Stable sets of distinct points are disjoint: a trajectory has at most one forward limit. -/
theorem disjoint_stableSet [T2Space α] {φ : _root_.Flow ℝ α} {x y : α} (hxy : x ≠ y) :
    Disjoint (stableSet φ x) (stableSet φ y) :=
  disjoint_left.2 fun _ hx hy ↦ hxy (tendsto_nhds_unique (mem_stableSet.1 hx) (mem_stableSet.1 hy))

/-- A trajectory converges to at most one point: a point lying on the stable sets of `z` and `z'`
forces `z = z'`. -/
theorem eq_of_mem_stableSet_of_mem_stableSet [T2Space α] {φ : _root_.Flow ℝ α} {p z z' : α}
    (hz : p ∈ stableSet φ z) (hz' : p ∈ stableSet φ z') : z = z' :=
  by_contra fun hne ↦ disjoint_left.1 (disjoint_stableSet hne) hz hz'

/-- Unstable sets of distinct points are disjoint: a trajectory has at most one backward limit. -/
theorem disjoint_unstableSet [T2Space α] {φ : _root_.Flow ℝ α} {x y : α} (hxy : x ≠ y) :
    Disjoint (unstableSet φ x) (unstableSet φ y) :=
  disjoint_left.2 fun _ hx hy ↦
    hxy (tendsto_nhds_unique (mem_unstableSet.1 hx) (mem_unstableSet.1 hy))

/-- A set of fixed points lies in the union of the stable sets of its points. -/
theorem subset_biUnion_stableSet {φ : _root_.Flow ℝ α} {C : Set α}
    (hfix : ∀ p ∈ C, ∀ t, φ t p = p) : C ⊆ ⋃ p ∈ C, stableSet φ p := fun p hp ↦
  mem_biUnion hp (mem_stableSet.2 (tendsto_const_nhds.congr fun t ↦ (hfix p hp t).symm))

/-- A set of fixed points lies in the union of the unstable sets of its points. -/
theorem subset_biUnion_unstableSet {φ : _root_.Flow ℝ α} {C : Set α}
    (hfix : ∀ p ∈ C, ∀ t, φ t p = p) : C ⊆ ⋃ p ∈ C, unstableSet φ p := fun p hp ↦
  mem_biUnion hp (mem_unstableSet.2 (tendsto_const_nhds.congr fun t ↦ (hfix p hp t).symm))

/-- The forward limit of a trajectory in the stable set of `x` is `x`. -/
theorem limUnder_atTop_eq_of_mem_stableSet [T2Space α] [Nonempty α] {φ : _root_.Flow ℝ α}
    {x y : α} (hy : y ∈ stableSet φ x) : limUnder atTop (fun t ↦ φ t y) = x :=
  (mem_stableSet.1 hy).limUnder_eq

/-- The backward limit of a trajectory in the unstable set of `x` is `x`. -/
theorem limUnder_atBot_eq_of_mem_unstableSet [T2Space α] [Nonempty α] {φ : _root_.Flow ℝ α}
    {x y : α} (hy : y ∈ unstableSet φ x) : limUnder atBot (fun t ↦ φ t y) = x :=
  (mem_unstableSet.1 hy).limUnder_eq

/-- A trajectory converging forward to a point of `C` has its forward limit in `C`. -/
theorem limUnder_atTop_mem_of_mem_biUnion_stableSet [T2Space α] [Nonempty α]
    {φ : _root_.Flow ℝ α} {C : Set α} {y : α} (hy : y ∈ ⋃ x ∈ C, stableSet φ x) :
    limUnder atTop (fun t ↦ φ t y) ∈ C := by
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  rwa [limUnder_atTop_eq_of_mem_stableSet hyx]

/-- A trajectory converging backward to a point of `C` has its backward limit in `C`. -/
theorem limUnder_atBot_mem_of_mem_biUnion_unstableSet [T2Space α] [Nonempty α]
    {φ : _root_.Flow ℝ α} {C : Set α} {y : α} (hy : y ∈ ⋃ x ∈ C, unstableSet φ x) :
    limUnder atBot (fun t ↦ φ t y) ∈ C := by
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  rwa [limUnder_atBot_eq_of_mem_unstableSet hyx]

/-- Along points whose orbits all start at `p`, there are times before any prescribed times, by
margins tending to infinity, at which the orbits converge to `p`. -/
theorem exists_tendsto_of_mem_unstableSet [FirstCountableTopology α] {φ : _root_.Flow ℝ α}
    {x : ℕ → α} {p : α} (hp : ∀ n, x n ∈ unstableSet φ p) (σ : ℕ → ℝ) :
    ∃ σ' : ℕ → ℝ, Tendsto (fun n ↦ σ n - σ' n) atTop atTop ∧
      Tendsto (fun n ↦ φ (σ' n) (x n)) atTop (𝓝 p) := by
  obtain ⟨U, hU⟩ := (𝓝 p).exists_antitone_basis
  choose σ' hσ' hσ'U using fun n ↦ ((eventually_le_atBot (σ n - n)).and
    ((mem_unstableSet.1 (hp n)).eventually (hU.mem n))).exists
  exact ⟨σ', tendsto_atTop_mono (fun n ↦ by linarith [hσ' n]) tendsto_natCast_atTop_atTop,
    hU.tendsto hσ'U⟩

/-- Time reversal exchanges stable and unstable sets. -/
@[simp]
theorem stableSet_reverse (φ : _root_.Flow ℝ α) (x : α) :
    stableSet φ.reverse x = unstableSet φ x := by
  ext y
  simp only [mem_stableSet, mem_unstableSet, _root_.Flow.reverse_apply]
  constructor
  · intro h
    simpa only [Function.comp_def, neg_neg] using h.comp tendsto_neg_atBot_atTop
  · intro h
    simpa only [Function.comp_def, neg_neg] using h.comp tendsto_neg_atTop_atBot

/-- Time reversal exchanges unstable and stable sets. -/
@[simp]
theorem unstableSet_reverse (φ : _root_.Flow ℝ α) (x : α) :
    unstableSet φ.reverse x = stableSet φ x := by
  rw [← stableSet_reverse φ.reverse x, _root_.Flow.reverse_reverse]

/-- Along points whose orbits all end at `q`, there are times after any prescribed times, by
margins tending to infinity, at which the orbits converge to `q`. This is the time reversal of
`Flow.exists_tendsto_of_mem_unstableSet`. -/
theorem exists_tendsto_of_mem_stableSet [FirstCountableTopology α] {φ : _root_.Flow ℝ α}
    {x : ℕ → α} {q : α} (hq : ∀ n, x n ∈ stableSet φ q) (σ : ℕ → ℝ) :
    ∃ σ' : ℕ → ℝ, Tendsto (fun n ↦ σ' n - σ n) atTop atTop ∧
      Tendsto (fun n ↦ φ (σ' n) (x n)) atTop (𝓝 q) := by
  obtain ⟨σ', hσ', hlim⟩ := exists_tendsto_of_mem_unstableSet (φ := φ.reverse)
    (by simpa only [unstableSet_reverse] using hq) fun n ↦ -σ n
  exact ⟨fun n ↦ -σ' n, by simpa only [neg_sub_comm] using hσ', hlim⟩

/-- **A positive time change keeps the stable sets.** For `c > 0` the flow `t ↦ φ (c * t)` has the
same stable set as `φ` at every point. -/
@[simp]
theorem stableSet_timeChange (φ : _root_.Flow ℝ α) {c : ℝ} (hc : 0 < c) (x : α) :
    stableSet (φ.timeChange c) x = stableSet φ x := by
  ext y
  simp only [mem_stableSet, _root_.Flow.timeChange_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop hc)⟩
  simpa [Function.comp_def, mul_inv_cancel_left₀ hc.ne'] using
    h.comp (tendsto_id.const_mul_atTop (inv_pos.2 hc))

/-- **A positive time change keeps the unstable sets.** For `c > 0` the flow `t ↦ φ (c * t)` has
the same unstable set as `φ` at every point. -/
@[simp]
theorem unstableSet_timeChange (φ : _root_.Flow ℝ α) {c : ℝ} (hc : 0 < c) (x : α) :
    unstableSet (φ.timeChange c) x = unstableSet φ x := by
  rw [← stableSet_reverse, ← stableSet_reverse, _root_.Flow.reverse_timeChange,
    stableSet_timeChange _ hc]

/-- **A negative time change exchanges the stable and unstable sets.** For `c < 0` the stable set
of the flow `t ↦ φ (c * t)` at a point is the unstable set of `φ` there. -/
@[simp]
theorem stableSet_timeChange_of_neg (φ : _root_.Flow ℝ α) {c : ℝ} (hc : c < 0) (x : α) :
    stableSet (φ.timeChange c) x = unstableSet φ x := by
  rw [← neg_neg c, _root_.Flow.timeChange_neg, stableSet_timeChange _ (neg_pos.2 hc),
    stableSet_reverse]

/-- **A negative time change exchanges the unstable and stable sets.** For `c < 0` the unstable set
of the flow `t ↦ φ (c * t)` at a point is the stable set of `φ` there. -/
@[simp]
theorem unstableSet_timeChange_of_neg (φ : _root_.Flow ℝ α) {c : ℝ} (hc : c < 0) (x : α) :
    unstableSet (φ.timeChange c) x = stableSet φ x := by
  rw [← neg_neg c, _root_.Flow.timeChange_neg, unstableSet_timeChange _ (neg_pos.2 hc),
    unstableSet_reverse]

/-- **Local unstable sets generate the unstable set.** Let `W` be a subset of the unstable set of
`x` containing every point whose backward trajectory stays in some fixed neighbourhood `N` of `x`.
Then the unstable set of `x` is the union of the images of `W` under the time maps of the flow.
This is the time reversal of `Flow.stableSet_eq_iUnion_image_of_subset`. -/
theorem unstableSet_eq_iUnion_image_of_subset {φ : _root_.Flow ℝ α} {x : α} {W N : Set α}
    (hW : W ⊆ unstableSet φ x) (hN : N ∈ 𝓝 x) (hNW : ∀ y, (∀ t, t ≤ 0 → φ t y ∈ N) → y ∈ W) :
    unstableSet φ x = ⋃ t, φ t '' W := by
  rw [← stableSet_reverse] at hW ⊢
  rw [stableSet_eq_iUnion_image_of_subset hW hN fun y hy ↦ hNW y fun t ht ↦ by
    simpa only [_root_.Flow.reverse_apply, neg_neg] using hy (-t) (neg_nonneg.2 ht)]
  exact neg_surjective.iUnion_comp fun t ↦ φ t '' W

/-- **Stable sets of two flows agreeing off a set.** Let `q` lie in the interior of the complement
of a set `A`. Suppose that the orbits under `φ` of the points of its stable set avoid `A`, that
`ψ` agrees with `φ` along every `φ`-orbit avoiding `A`, and that `φ` agrees with `ψ` in forward
time along every forward `ψ`-orbit avoiding `A`. Then `q` has the same stable set for `ψ` as
for `φ`. -/
theorem stableSet_eq_of_forall_notMem {φ ψ : _root_.Flow ℝ α} {A : Set α} {q : α}
    (hq : Aᶜ ∈ 𝓝 q) (hφA : ∀ y ∈ stableSet φ q, ∀ t, φ t y ∉ A)
    (hφψ : ∀ y, (∀ t, φ t y ∉ A) → ∀ t, ψ t y = φ t y)
    (hψφ : ∀ y, (∀ t, 0 ≤ t → ψ t y ∉ A) → ∀ t, 0 ≤ t → φ t y = ψ t y) :
    stableSet ψ q = stableSet φ q := by
  ext y
  constructor
  · intro hy
    -- Far ahead, the `ψ`-orbit of `y` stays outside `A`; restarted there, it is a `φ`-orbit.
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((mem_stableSet.1 hy).eventually hq)
    set T := max T₀ 0
    have hz : ψ T y ∈ stableSet φ q := by
      have hagree := hψφ (ψ T y) fun t ht ↦ by
        rw [← ψ.map_add]
        exact hT₀ _ (by linarith [le_max_left T₀ 0])
      refine (tendsto_atTop_iff_mem_stableSet_of_eqOn (b := T) fun t ht ↦ ?_).1
        (mem_stableSet.1 hy)
      have ht' : 0 ≤ t - T := sub_nonneg.2 ht
      simp only
      rw [hagree _ ht', ← ψ.map_add, sub_add_cancel]
    have hyz : φ (-T) (ψ T y) = y := by
      rw [← hφψ _ (hφA _ hz) (-T), map_neg_apply_map]
    rw [← hyz]
    exact isInvariant_stableSet φ q (-T) hz
  · intro hy
    rw [mem_stableSet]
    simpa only [hφψ y (hφA y hy)] using mem_stableSet.1 hy

/-- **Unstable sets of two flows agreeing off a set.** The time reversal of
`Flow.stableSet_eq_of_forall_notMem`. -/
theorem unstableSet_eq_of_forall_notMem {φ ψ : _root_.Flow ℝ α} {A : Set α} {q : α}
    (hq : Aᶜ ∈ 𝓝 q) (hφA : ∀ y ∈ unstableSet φ q, ∀ t, φ t y ∉ A)
    (hφψ : ∀ y, (∀ t, φ t y ∉ A) → ∀ t, ψ t y = φ t y)
    (hψφ : ∀ y, (∀ t, t ≤ 0 → ψ t y ∉ A) → ∀ t, t ≤ 0 → φ t y = ψ t y) :
    unstableSet ψ q = unstableSet φ q := by
  rw [← stableSet_reverse, ← stableSet_reverse]
  refine stableSet_eq_of_forall_notMem hq (fun y hy t ↦ ?_) (fun y hy t ↦ ?_)
    fun y hy t ht ↦ ?_
  · rw [stableSet_reverse] at hy
    simpa only [_root_.Flow.reverse_apply] using hφA y hy (-t)
  · simpa only [_root_.Flow.reverse_apply] using
      hφψ y (fun t ↦ by simpa only [_root_.Flow.reverse_apply, neg_neg] using hy (-t)) (-t)
  · have hy' : ∀ t, t ≤ 0 → ψ t y ∉ A := fun t ht' ↦ by
      simpa only [_root_.Flow.reverse_apply, neg_neg] using hy (-t) (neg_nonneg.2 ht')
    simpa only [_root_.Flow.reverse_apply] using hψφ y hy' (-t) (neg_nonpos.2 ht)

/-- Reversing the flow and negating a function preserves antitonicity of the function along an
orbit. -/
theorem antitone_reverse_neg {β : Type*} [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {φ : _root_.Flow ℝ α} {g : α → β} {y : α}
    (hanti : Antitone fun t ↦ g (φ t y)) : Antitone fun t ↦ (-g) (φ.reverse t y) :=
  fun _ _ hst ↦ by
  simp only [_root_.Flow.reverse_apply, Pi.neg_apply]
  exact neg_le_neg (hanti (neg_le_neg hst))

/-- Reversing time and negating a strict Lyapunov function preserves strict decrease
along nonconstant orbits. -/
theorem lt_reverse_neg {β : Type*} [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {φ : Flow ℝ α} {g : α → β}
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → g (φ t y) < g y)
    (y : α) (t : ℝ) (ht : 0 < t) (hne : φ.reverse t y ≠ y) :
    (-g) (φ.reverse t y) < (-g) y := by
  rw [Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff, reverse_apply]
  simpa only [map_apply_map_neg] using hlt (φ (-t) y) t ht (by
    rw [map_apply_map_neg]
    exact Ne.symm hne)

/-- Under the identity flow, the stable set of `x` is the singleton `{x}`. -/
@[simp]
theorem stableSet_id [T1Space α] (x : α) :
    stableSet (_root_.Flow.id ℝ α) x = {x} := by
  ext y
  simp [stableSet]

/-- Under the identity flow, the unstable set of `x` is the singleton `{x}`. -/
@[simp]
theorem unstableSet_id [T1Space α] (x : α) :
    unstableSet (_root_.Flow.id ℝ α) x = {x} := by
  ext y
  simp [unstableSet]

section Conjugacy

variable {β : Type*} [TopologicalSpace β]
  {φ : _root_.Flow ℝ α} {ψ : _root_.Flow ℝ β}

/-- An inducing map intertwining two flows carries membership in a stable set to membership in
the corresponding stable set. -/
theorem _root_.Topology.IsInducing.map_mem_stableSet_iff {f : α → β} (hf : IsInducing f)
    (hconj : ∀ t, Function.Semiconj f (φ t) (ψ t)) {x y : α} :
    f y ∈ stableSet ψ (f x) ↔ y ∈ stableSet φ x := by
  rw [mem_stableSet, mem_stableSet]
  exact hf.tendsto_flow_iff hconj

/-- A topological conjugacy carries membership in a stable set to membership in the
corresponding stable set. This is stated as an explicit rewrite lemma because
`Flow.mem_stableSet` already puts its left-hand side in simp-normal form. -/
theorem _root_.Homeomorph.map_mem_stableSet_iff
    (e : α ≃ₜ β) (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) {x : α} {y : α} :
    e y ∈ stableSet ψ (e x) ↔ y ∈ stableSet φ x := by
  exact e.isInducing.map_mem_stableSet_iff hconj.semiconj

/-- A topological conjugacy carries a stable set to the corresponding stable set. -/
/- This is an explicit rewrite lemma: the target flow is not determined by the left-hand
side when this equality is used as a global simp rule. -/
theorem _root_.Homeomorph.image_stableSet_eq
    (e : α ≃ₜ β) (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) (x : α) :
    e '' stableSet φ x = stableSet ψ (e x) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (e.map_mem_stableSet_iff hconj).2 hz
  · intro hy
    refine ⟨e.symm y, (e.map_mem_stableSet_iff hconj).1 ?_, e.apply_symm_apply y⟩
    simpa only [e.apply_symm_apply] using hy

/-- An inducing map intertwining two flows carries membership in an unstable set to membership in
the corresponding unstable set. This is stated as an explicit rewrite lemma because
`Flow.mem_unstableSet` already puts its left-hand side in simp-normal form. -/
theorem _root_.Topology.IsInducing.map_mem_unstableSet_iff {f : α → β} (hf : IsInducing f)
    (hconj : ∀ t, Function.Semiconj f (φ t) (ψ t)) {x y : α} :
    f y ∈ unstableSet ψ (f x) ↔ y ∈ unstableSet φ x := by
  rw [mem_unstableSet, mem_unstableSet]
  exact hf.tendsto_flow_iff hconj

/-- A topological conjugacy carries membership in an unstable set to membership in the
corresponding unstable set. This is stated as an explicit rewrite lemma because
`Flow.mem_unstableSet` already puts its left-hand side in simp-normal form. -/
theorem _root_.Homeomorph.map_mem_unstableSet_iff
    (e : α ≃ₜ β) (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) {x : α} {y : α} :
    e y ∈ unstableSet ψ (e x) ↔ y ∈ unstableSet φ x := by
  exact e.isInducing.map_mem_unstableSet_iff hconj.semiconj

/-- A topological conjugacy carries an unstable set to the corresponding unstable set. -/
/- This is an explicit rewrite lemma: the target flow is not determined by the left-hand
side when this equality is used as a global simp rule. -/
theorem _root_.Homeomorph.image_unstableSet_eq
    (e : α ≃ₜ β) (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) (x : α) :
    e '' unstableSet φ x = unstableSet ψ (e x) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (e.map_mem_unstableSet_iff hconj).2 hz
  · intro hy
    refine ⟨e.symm y, (e.map_mem_unstableSet_iff hconj).1 ?_, e.apply_symm_apply y⟩
    simpa only [e.apply_symm_apply] using hy

end Conjugacy

variable [T1Space α] {φ : _root_.Flow ℝ α} {q x : α}

/-- A periodic flow orbit with a forward limit equals its limit. -/
theorem eq_of_mem_stableSet_of_periodic (hx : x ∈ stableSet φ q) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic (fun t => φ t x) T) : x = q := by
  have hpos : ∃ T' : ℝ, 0 < T' ∧ Function.Periodic (fun t => φ t x) T' := by
    rcases lt_trichotomy T 0 with hneg | heq | hpositive
    · exact ⟨-T, neg_pos.mpr hneg, hper.neg⟩
    · exact (hT heq).elim
    · exact ⟨T, hpositive, hper⟩
  obtain ⟨T', hT', hper'⟩ := hpos
  have htend : Tendsto (fun n : ℕ => n • T') atTop atTop :=
    tendsto_id.atTop_nsmul_const hT'
  have hlim : Tendsto (fun n : ℕ => φ (n • T') x) atTop (𝓝 q) :=
    (mem_stableSet.mp hx).comp htend
  have hconst : (fun n : ℕ => φ (n • T') x) = fun _ => x := by
    funext n
    simpa only [φ.map_zero_apply] using (hper'.nsmul_eq n)
  have hlim' : Tendsto (fun _ : ℕ => x) atTop (𝓝 q) := by
    simpa only [hconst] using hlim
  exact tendsto_const_nhds_iff.mp hlim'

/-- A periodic flow orbit with a backward limit equals its limit. -/
theorem eq_of_mem_unstableSet_of_periodic (hx : x ∈ unstableSet φ q) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic (fun t => φ t x) T) : x = q := by
  apply eq_of_mem_stableSet_of_periodic (φ := φ.reverse) (by simpa using hx) hT
  intro t
  simpa only [_root_.Flow.reverse_apply, neg_add_rev, add_comm] using (hper.neg (-t))

/-- A fixed point of the flow lies on no stable set but its own. -/
theorem eq_of_mem_stableSet {c : α} (hx : ∀ t, φ t x = x) (h : x ∈ stableSet φ c) : x = c :=
  eq_of_mem_stableSet_of_periodic h one_ne_zero fun t ↦ by simp only [hx]

/-- A fixed point of the flow lies on no unstable set but its own. -/
theorem eq_of_mem_unstableSet {c : α} (hx : ∀ t, φ t x = x) (h : x ∈ unstableSet φ c) : x = c :=
  eq_of_mem_unstableSet_of_periodic h one_ne_zero fun t ↦ by simp only [hx]

/-- A point whose orbit runs between different points is not a fixed point. -/
theorem not_forall_eq_of_ne_of_mem_unstableSet_inter_stableSet {p : α} (hpq : p ≠ q)
    (hx : x ∈ unstableSet φ p ∩ stableSet φ q) : ¬ ∀ t, φ t x = x :=
  fun h ↦ hpq ((eq_of_mem_unstableSet h hx.1).symm.trans (eq_of_mem_stableSet h hx.2))

/-- A nonconstant orbit that converges in forward time is injectively parametrized by time. -/
theorem orbit_injective_of_mem_stableSet_of_ne
    (hx : x ∈ stableSet φ q) (hxq : x ≠ q) :
    Function.Injective (fun t : ℝ => φ t x) := by
  intro t u htu
  by_contra hne
  have hper : Function.Periodic (fun v => φ v x) (t - u) := by
    intro v
    calc
      φ (v + (t - u)) x = φ (v - u) (φ t x) := by
        rw [← φ.map_add]
        congr 1
        ring
      _ = φ (v - u) (φ u x) := congrArg (φ (v - u)) htu
      _ = φ v x := by rw [← φ.map_add, sub_add_cancel]
  exact hxq (eq_of_mem_stableSet_of_periodic hx (sub_ne_zero.mpr hne) hper)

/-- A nonconstant orbit that converges in backward time is injectively parametrized by time. -/
theorem orbit_injective_of_mem_unstableSet_of_ne
    (hx : x ∈ unstableSet φ q) (hxq : x ≠ q) :
    Function.Injective (fun t : ℝ => φ t x) := by
  have h := orbit_injective_of_mem_stableSet_of_ne (φ := φ.reverse) (by simpa using hx) hxq
  intro t u htu
  apply neg_injective
  apply h
  simpa only [_root_.Flow.reverse_apply, neg_neg] using htu

end Flow
