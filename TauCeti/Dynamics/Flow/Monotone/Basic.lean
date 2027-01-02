/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Monotone and strongly monotone flows with respect to a set

Let `φ` be a flow on a topological space `X`, mapped into an additive group `G` by `e : X → G`,
and let `C ⊆ G`. Two points `x y : X` are *related* when `e x - e y ∈ C`. For a closed convex cone
`K`, taking `C = K ∪ -K` (a cone of rank `1`) makes monotonicity the preservation of
comparability with respect to `K`, which is implied by, but weaker than, the classical
preservation of the order defined by `K`; the sets `C` of interest here are more general closed
sets invariant under multiplication by real numbers, the cones of rank `k` of Sánchez and of Feng,
Wang and Wu, for which the relation is reflexive and symmetric but not transitive.

* `Flow.IsMonotoneWrt φ e C`: the flow preserves the relation, at every time.
* `Flow.IsStronglyMonotoneWrt φ e C`: the flow carries two distinct related points, after any
  positive time, to points whose difference lies in `interior C`.
* `Flow.IsPseudoOrdered φ e C x`: two distinct points of the orbit of `x` are related. For a
  semiflow the orbit is the forward orbit, and a point that is not pseudo-ordered has a forward
  orbit no two distinct points of which are related.

The phase space is a space `X` with a map `e` rather than a subset of `G` so that the same
statements cover a semiflow on a subset `D ⊆ G` (`X = ↥D`, `e = Subtype.val`) and a flow on `G`
itself (`e = id`). The map `e` need not be injective. The time-dependent results are stated for
semiflows, flows by the nonnegative reals `AddSubmonoid.nonneg ℝ`, where every time is `0` or
positive and a later time is an earlier one plus a nonnegative time.

## Main results

* `Flow.IsStronglyMonotoneWrt.isMonotoneWrt`: a strongly monotone semiflow is monotone, for every
  set `C`.
* `Flow.IsStronglyMonotoneWrt.comp`: strong monotonicity pulls back along an injective map that
  intertwines the time maps; `Flow.IsStronglyMonotoneWrt.restrict` restricts it to an invariant
  set.
* `Flow.IsStronglyMonotoneWrt.closure_interior`: strong monotonicity with respect to a closed set
  `C` passes to `closure (interior C)`.
* `Flow.IsStronglyMonotoneWrt.exists_isOpen_forall_sub_mem`: two disjoint compact sets whose
  points are pairwise related have, for every positive time `T`, open neighbourhoods whose points
  are related at all times `t ≥ T` (Feng–Wang–Wu, Lemma 4.1);
  `Flow.IsStronglyMonotoneWrt.exists_mem_nhds_forall_sub_mem` is the case of two points
  (Feng–Wang–Wu, Remark 3.2).
* `Flow.IsStronglyMonotoneWrt.eventually_forall_sub_mem_of_mem_omegaLimit` and
  `Flow.IsStronglyMonotoneWrt.forall_sub_mem_of_mem_omegaLimit`: for a compact set covered by
  each of its time images, comparison with a limit point outside it extends to the tail of the
  orbit and, for closed `C`, to the entire ω-limit set (Feng–Wang–Wu, Lemma 4.2).
* `Flow.IsStronglyMonotoneWrt.pairwise_sub_mem_interior`: a set of pairwise related points that
  is covered by its own image at a positive time has its distinct points related through
  `interior C`.
* `Flow.IsMonotoneWrt.sub_mem_of_le`, `Flow.IsMonotoneWrt.sub_notMem_of_le`: under a monotone
  semiflow, being related is inherited by later times, and being unrelated by earlier times.
* `Flow.IsMonotoneWrt.union_neg`: a flow that preserves the order given by a cone `K` is monotone
  with respect to `K ∪ -K`.
* `Flow.isMonotoneWrt_id_iff`, `Flow.isStronglyMonotoneWrt_id_iff`: for a flow on `G` whose time
  maps commute with subtraction, such as the flow of a linear vector field, (strong) monotonicity
  says that the time maps send `C` into `C` (send `C \ {0}` into `interior C` at positive times).
* `Flow.not_isPseudoOrdered_iff`: a point is not pseudo-ordered exactly when its orbit is
  unordered; `Flow.IsPseudoOrdered.not_forall_isFixedPt`: a pseudo-ordered point is not an
  equilibrium.
* `Flow.IsStronglyMonotoneWrt.isPseudoOrdered_interior_iff`,
  `Flow.IsPseudoOrdered.closure_interior`: under a strongly monotone semiflow on a Hausdorff space,
  a point pseudo-ordered with respect to `C` is pseudo-ordered with respect to `interior C`, and so
  with respect to `closure (interior C)`.
* `Flow.IsStronglyMonotoneWrt.isOpen_setOf_isPseudoOrdered`: the pseudo-ordered points of a
  strongly monotone semiflow on a Hausdorff space, with `e` and subtraction on `G` continuous, form
  an open set.
* `Flow.IsStronglyMonotoneWrt.sub_notMem_of_not_isPseudoOrdered`: if `x` is not pseudo-ordered
  for a strongly monotone semiflow on a Hausdorff space, with `e` and subtraction on `G`
  continuous, then no two distinct points of its ω-limit set are related (Feng–Wang–Wu,
  Theorem D).

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Definition 5.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, Definitions 2.2 and 2.3, Remark 3.2,
  Lemmas 4.1 and 4.2, and Theorem D.
-/

public section

open Filter Function Set Topology
open scoped omegaLimit Pointwise

namespace Flow

variable {τ X Y G : Type*} [TopologicalSpace τ] [TopologicalSpace X] [TopologicalSpace Y]

section Defs

variable [AddZero τ] [Sub G]

/-- A flow `φ` is *monotone* with respect to `C` through `e` when it preserves the relation
`e x - e y ∈ C`: if `e x - e y ∈ C`, then `e (φ t x) - e (φ t y) ∈ C` for every time `t`. -/
def IsMonotoneWrt (φ : Flow τ X) (e : X → G) (C : Set G) : Prop :=
  ∀ ⦃x y : X⦄, e x - e y ∈ C → ∀ t, e (φ t x) - e (φ t y) ∈ C

/-- A flow `φ` is *strongly monotone* with respect to `C` through `e` when it carries two distinct
points `x ≠ y` with `e x - e y ∈ C`, after any positive time `t`, to points with
`e (φ t x) - e (φ t y) ∈ interior C`. -/
def IsStronglyMonotoneWrt [LT τ] [TopologicalSpace G] (φ : Flow τ X) (e : X → G) (C : Set G) :
    Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → e x - e y ∈ C → ∀ ⦃t : τ⦄, 0 < t → e (φ t x) - e (φ t y) ∈ interior C

/-- A point `x` is *pseudo-ordered* for a flow `φ`, with respect to `C` through `e`, when two
distinct points of its orbit are related: `φ s x ≠ φ t x` and `e (φ s x) - e (φ t x) ∈ C` for
some times `s` and `t`. For a semiflow the orbit is the forward orbit of `x`. -/
def IsPseudoOrdered (φ : Flow τ X) (e : X → G) (C : Set G) (x : X) : Prop :=
  ∃ s t, φ s x ≠ φ t x ∧ e (φ s x) - e (φ t x) ∈ C

end Defs

section General

variable [AddZero τ] {φ : Flow τ X} {e : X → G} {C : Set G}

section Sub

variable [Sub G]

theorem isMonotoneWrt_iff :
    IsMonotoneWrt φ e C ↔ ∀ ⦃x y : X⦄, e x - e y ∈ C → ∀ t, e (φ t x) - e (φ t y) ∈ C :=
  Iff.rfl

theorem isStronglyMonotoneWrt_iff [LT τ] [TopologicalSpace G] :
    IsStronglyMonotoneWrt φ e C ↔ ∀ ⦃x y : X⦄, x ≠ y → e x - e y ∈ C →
      ∀ ⦃t : τ⦄, 0 < t → e (φ t x) - e (φ t y) ∈ interior C :=
  Iff.rfl

theorem IsMonotoneWrt.sub_mem (hφ : IsMonotoneWrt φ e C) {x y : X} (h : e x - e y ∈ C) (t : τ) :
    e (φ t x) - e (φ t y) ∈ C :=
  hφ h t

theorem IsStronglyMonotoneWrt.sub_mem_interior [LT τ] [TopologicalSpace G]
    (hφ : IsStronglyMonotoneWrt φ e C) {x y : X} (hxy : x ≠ y) (h : e x - e y ∈ C) {t : τ}
    (ht : 0 < t) : e (φ t x) - e (φ t y) ∈ interior C :=
  hφ hxy h ht

/-- Every flow is monotone with respect to the whole space. -/
@[simp]
theorem isMonotoneWrt_univ : IsMonotoneWrt φ e univ :=
  fun _ _ _ _ ↦ mem_univ _

/-- Every flow is strongly monotone with respect to the whole space. -/
@[simp]
theorem isStronglyMonotoneWrt_univ [LT τ] [TopologicalSpace G] :
    IsStronglyMonotoneWrt φ e univ :=
  fun _ _ _ _ _ _ ↦ by rw [interior_univ]; exact mem_univ _

/-- A flow that is monotone with respect to two sets is monotone with respect to their union. -/
theorem IsMonotoneWrt.union {D : Set G} (hC : IsMonotoneWrt φ e C) (hD : IsMonotoneWrt φ e D) :
    IsMonotoneWrt φ e (C ∪ D) :=
  fun _ _ h t ↦ h.imp (hC · t) (hD · t)

/-- Monotonicity pulls back along a map `f` that intertwines the time maps of `ψ` and `φ`. -/
theorem IsMonotoneWrt.comp {ψ : Flow τ Y} (hφ : IsMonotoneWrt φ e C) {f : Y → X}
    (hf : ∀ t, Semiconj f (ψ t) (φ t)) : IsMonotoneWrt ψ (e ∘ f) C := by
  intro x y h t
  simpa only [comp_apply, (hf t).eq] using hφ h t

/-- Strong monotonicity pulls back along an injective map `f` that intertwines the time maps of
`ψ` and `φ`. Injectivity is needed: a constant map `f` onto a fixed point of `φ` intertwines any
`ψ` with `φ`, and if `0 ∈ C \ interior C` it makes any two distinct points of `Y` related through
`e ∘ f` at every time but never through `interior C`. -/
theorem IsStronglyMonotoneWrt.comp [LT τ] [TopologicalSpace G] {ψ : Flow τ Y}
    (hφ : IsStronglyMonotoneWrt φ e C) {f : Y → X} (hinj : Injective f)
    (hf : ∀ t, Semiconj f (ψ t) (φ t)) : IsStronglyMonotoneWrt ψ (e ∘ f) C := by
  intro x y hxy h t ht
  simpa only [comp_apply, (hf t).eq] using hφ (hinj.ne hxy) h ht

/-- A monotone flow is monotone on an invariant set, through the inclusion. -/
theorem IsMonotoneWrt.restrict (hφ : IsMonotoneWrt φ e C) {s : Set X} (hs : IsInvariant φ s) :
    IsMonotoneWrt (φ.restrict hs) (e ∘ Subtype.val) C :=
  hφ.comp fun t x ↦ coe_restrict_apply φ hs t x

/-- A strongly monotone flow is strongly monotone on an invariant set, through the inclusion. -/
theorem IsStronglyMonotoneWrt.restrict [LT τ] [TopologicalSpace G]
    (hφ : IsStronglyMonotoneWrt φ e C) {s : Set X} (hs : IsInvariant φ s) :
    IsStronglyMonotoneWrt (φ.restrict hs) (e ∘ Subtype.val) C :=
  hφ.comp Subtype.val_injective fun t x ↦ coe_restrict_apply φ hs t x

/-- Strong monotonicity with respect to a closed set `C` passes to `closure (interior C)`, which
is contained in `C` and whose interior contains `interior C`. -/
theorem IsStronglyMonotoneWrt.closure_interior [LT τ] [TopologicalSpace G]
    (hφ : IsStronglyMonotoneWrt φ e C) (hC : IsClosed C) :
    IsStronglyMonotoneWrt φ e (closure (interior C)) := fun _ _ hxy h _ ht ↦
  interior_maximal subset_closure isOpen_interior
    (hφ hxy (closure_minimal interior_subset hC h) ht)

/-- If a strongly monotone flow maps a set `S` of pairwise related points onto a superset of `S`
at some positive time (for instance when `φ t '' S = S`), then any two distinct points of `S` are
related through `interior C`. -/
theorem IsStronglyMonotoneWrt.pairwise_sub_mem_interior [LT τ] [TopologicalSpace G]
    (hφ : IsStronglyMonotoneWrt φ e C) {S : Set X} (hS : ∀ x ∈ S, ∀ y ∈ S, e x - e y ∈ C)
    {t : τ} (ht : 0 < t) (hSt : S ⊆ φ t '' S) : S.Pairwise fun x y ↦ e x - e y ∈ interior C := by
  intro x hx y hy hxy
  obtain ⟨x', hx', rfl⟩ := hSt hx
  obtain ⟨y', hy', rfl⟩ := hSt hy
  exact hφ (fun h ↦ hxy (congrArg (φ t) h)) (hS x' hx' y' hy') ht

section PseudoOrdered

variable {D : Set G} {x : X}

theorem isPseudoOrdered_iff :
    IsPseudoOrdered φ e C x ↔ ∃ s t, φ s x ≠ φ t x ∧ e (φ s x) - e (φ t x) ∈ C :=
  Iff.rfl

/-- Being pseudo-ordered is monotone in the set `C`. -/
theorem IsPseudoOrdered.mono (hx : IsPseudoOrdered φ e C x) (hCD : C ⊆ D) :
    IsPseudoOrdered φ e D x :=
  let ⟨s, t, hst, h⟩ := hx
  ⟨s, t, hst, hCD h⟩

/-- A pseudo-ordered point is not an equilibrium: its orbit has two distinct points. -/
theorem IsPseudoOrdered.not_forall_isFixedPt (hx : IsPseudoOrdered φ e C x) :
    ¬∀ t, IsFixedPt (φ t) x := fun h ↦
  let ⟨s, t, hst, _⟩ := hx
  hst ((h s).trans (h t).symm)

/-- A point is not pseudo-ordered exactly when its orbit is *unordered*: no two distinct points of
it are related. For a semiflow the orbit is the forward orbit. -/
theorem not_isPseudoOrdered_iff {σ : Type*} [TopologicalSpace σ] [AddMonoid σ] {ψ : Flow σ X} :
    ¬IsPseudoOrdered ψ e C x ↔ (orbit ψ x).Pairwise fun u v ↦ e u - e v ∉ C := by
  simp [IsPseudoOrdered, Set.Pairwise, orbit_eq_range]

end PseudoOrdered

end Sub

section AddGroup

variable [AddGroup G]

/-- A flow is monotone with respect to `-C` exactly when it is monotone with respect to `C`. -/
@[simp]
theorem isMonotoneWrt_neg : IsMonotoneWrt φ e (-C) ↔ IsMonotoneWrt φ e C := by
  simp only [isMonotoneWrt_iff, Set.mem_neg, neg_sub]
  exact forall_comm

/-- A flow that preserves the relation `e x - e y ∈ C` preserves comparability for it. When `C` is
the set of nonnegative elements of an order on `G`, this says that an order-preserving flow is
monotone with respect to `C ∪ -C`. -/
theorem IsMonotoneWrt.union_neg (hφ : IsMonotoneWrt φ e C) : IsMonotoneWrt φ e (C ∪ -C) :=
  hφ.union (isMonotoneWrt_neg.2 hφ)

/-- A map on `G` that commutes with subtraction fixes `0`; this is shared by the two `_id_iff`
characterisations below. -/
private theorem map_zero_of_map_sub [TopologicalSpace G] {φ : Flow τ G}
    (hφ : ∀ t x y, φ t (x - y) = φ t x - φ t y) (t : τ) : φ t 0 = 0 := by
  simpa using hφ t 0 0

/-- A flow is strongly monotone with respect to `{0}` through any injective map, vacuously: two
distinct points are never related. -/
theorem isStronglyMonotoneWrt_singleton_zero [LT τ] [TopologicalSpace G] (he : Injective e) :
    IsStronglyMonotoneWrt φ e {0} :=
  fun _ _ hxy h ↦ (hxy (he (sub_eq_zero.1 h))).elim

/-- A flow on `G` whose time maps commute with subtraction, such as the flow `t ↦ exp (t A)` of a
linear vector field, is monotone with respect to `C` exactly when every time map sends `C` into
`C`. -/
theorem isMonotoneWrt_id_iff [TopologicalSpace G] {φ : Flow τ G}
    (hφ : ∀ t x y, φ t (x - y) = φ t x - φ t y) :
    IsMonotoneWrt φ id C ↔ ∀ t, ∀ v ∈ C, φ t v ∈ C := by
  refine ⟨fun h t v hv ↦ ?_, fun h x y hxy t ↦ ?_⟩
  · simpa [map_zero_of_map_sub hφ] using h (x := v) (y := 0) (by simpa using hv) t
  · simpa [hφ] using h t _ hxy

/-- A flow on `G` whose time maps commute with subtraction, such as the flow `t ↦ exp (t A)` of a
linear vector field, is strongly monotone with respect to `C` exactly when every positive time map
sends the nonzero points of `C` into `interior C`. -/
theorem isStronglyMonotoneWrt_id_iff [LT τ] [TopologicalSpace G] {φ : Flow τ G}
    (hφ : ∀ t x y, φ t (x - y) = φ t x - φ t y) :
    IsStronglyMonotoneWrt φ id C ↔ ∀ ⦃t : τ⦄, 0 < t → ∀ v ∈ C, v ≠ 0 → φ t v ∈ interior C := by
  refine ⟨fun h t ht v hv hv0 ↦ ?_, fun h x y hxy hC t ht ↦ ?_⟩
  · simpa [map_zero_of_map_sub hφ] using h (x := v) (y := 0) hv0 (by simpa using hv) ht
  · simpa [hφ] using h ht _ hC (sub_ne_zero.2 hxy)

end AddGroup

end General

section Semiflow

/-! ### Semiflows

From here on `φ` is a semiflow, a flow by the nonnegative reals. -/

variable {φ : Flow (AddSubmonoid.nonneg ℝ) X} {e : X → G} {C : Set G}

/-- Under a monotone semiflow, two orbits that are related at some time stay related at every
later time. -/
theorem IsMonotoneWrt.sub_mem_of_le [Sub G] (hφ : IsMonotoneWrt φ e C) {x y : X}
    {s t : AddSubmonoid.nonneg ℝ} (hst : s ≤ t) (h : e (φ s x) - e (φ s y) ∈ C) :
    e (φ t x) - e (φ t y) ∈ C := by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [add_comm s r, map_add] using hφ h r

/-- Under a monotone semiflow, two orbits that are unrelated at some time are unrelated at every
earlier time. -/
theorem IsMonotoneWrt.sub_notMem_of_le [Sub G] (hφ : IsMonotoneWrt φ e C) {x y : X}
    {s t : AddSubmonoid.nonneg ℝ} (hst : s ≤ t) (h : e (φ t x) - e (φ t y) ∉ C) :
    e (φ s x) - e (φ s y) ∉ C :=
  mt (hφ.sub_mem_of_le hst) h

/-- A strongly monotone semiflow is monotone, for every set `C`: for `x = y` the hypothesis
`e x - e y ∈ C` already says `0 ∈ C`. -/
theorem IsStronglyMonotoneWrt.isMonotoneWrt [AddGroup G] [TopologicalSpace G]
    (hφ : IsStronglyMonotoneWrt φ e C) : IsMonotoneWrt φ e C := by
  intro x y h t
  obtain rfl | hxy := eq_or_ne x y
  · simpa only [sub_self] using h
  obtain ht | ht := (AddSubmonoid.mem_nonneg.1 t.property).eq_or_lt
  · obtain rfl : t = 0 := Subtype.ext (by simpa using ht.symm)
    simpa only [map_zero_apply] using h
  exact interior_subset (hφ hxy h (Subtype.coe_lt_coe.1 (by simpa using ht)))

/-- (Feng–Wang–Wu, Lemma 4.1.) Let `φ` be a strongly monotone semiflow and `K₁`, `K₂` disjoint
compact sets with `e a - e b ∈ C` for all `a ∈ K₁`, `b ∈ K₂`. For every positive time `T` there
are open sets `U ⊇ K₁` and `V ⊇ K₂` with `e (φ t u) - e (φ t v) ∈ C` for all `u ∈ U`, `v ∈ V`
and `t ≥ T`. -/
theorem IsStronglyMonotoneWrt.exists_isOpen_forall_sub_mem [AddGroup G] [TopologicalSpace G]
    [ContinuousSub G] (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK : Disjoint K₁ K₂)
    (hrel : ∀ a ∈ K₁, ∀ b ∈ K₂, e a - e b ∈ C) {T : AddSubmonoid.nonneg ℝ} (hT : 0 < T) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K₁ ⊆ U ∧ K₂ ⊆ V ∧
      ∀ u ∈ U, ∀ v ∈ V, ∀ t, T ≤ t → e (φ t u) - e (φ t v) ∈ C := by
  have hW : IsOpen {p : X × X | e (φ T p.1) - e (φ T p.2) ∈ interior C} :=
    isOpen_interior.preimage <| by fun_prop
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := generalized_tube_lemma hK₁ hK₂ hW
    fun p ⟨ha, hb⟩ ↦ hφ (hK.ne_of_mem ha hb) (hrel _ ha _ hb) hT
  exact ⟨U, V, hU, hV, hKU, hKV, fun u hu v hv t ht ↦
    hφ.isMonotoneWrt.sub_mem_of_le ht (interior_subset (hUV (mk_mem_prod hu hv)))⟩

/-- (Feng–Wang–Wu, Remark 3.2.) Let `φ` be a strongly monotone semiflow and `x ≠ y` with
`e x - e y ∈ C`. For every positive time `T` there are neighbourhoods `U` of `x` and `V` of `y`
with `e (φ t u) - e (φ t v) ∈ C` for all `u ∈ U`, `v ∈ V` and `t ≥ T`. -/
theorem IsStronglyMonotoneWrt.exists_mem_nhds_forall_sub_mem [AddGroup G] [TopologicalSpace G]
    [ContinuousSub G] (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) {x y : X}
    (hxy : x ≠ y) (h : e x - e y ∈ C) {T : AddSubmonoid.nonneg ℝ} (hT : 0 < T) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ u ∈ U, ∀ v ∈ V, ∀ t, T ≤ t → e (φ t u) - e (φ t v) ∈ C := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := hφ.exists_isOpen_forall_sub_mem he isCompact_singleton
    isCompact_singleton (disjoint_singleton.2 hxy) (by simpa using h) hT
  exact ⟨U, hU.mem_nhds (singleton_subset_iff.1 hxU), V, hV.mem_nhds (singleton_subset_iff.1 hyV),
    hUV⟩

/-- If a limit point outside a compact set is related to the entire set, and the time maps
cover the set, then the late forward orbit is related to it too (Feng–Wang–Wu, Lemma 4.2).
This does not require pseudo-order or precompactness. -/
theorem IsStronglyMonotoneWrt.eventually_forall_sub_mem_of_mem_omegaLimit
    [AddGroup G] [TopologicalSpace G] [ContinuousSub G] {x : X}
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    {A : Set X} (hA : IsCompact A) (hcov : ∀ t, A ⊆ φ t '' A)
    {a : X} (ha : a ∈ ω atTop φ {x}) (haA : a ∉ A) (h : ∀ b ∈ A, e a - e b ∈ C) :
    ∀ᶠ t in atTop, ∀ b ∈ A, e (φ t x) - e b ∈ C := by
  let T : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
  obtain ⟨U, V, hU, -, haU, hAV, hUV⟩ := hφ.exists_isOpen_forall_sub_mem he
    isCompact_singleton hA (disjoint_singleton_left.2 haA) (by simpa using h)
    (T := T) (Subtype.coe_lt_coe.1 (by simp [T]))
  obtain ⟨s, hs⟩ := (((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 ha).frequently
    (hU.eventually_mem (singleton_subset_iff.1 haU))).exists
  filter_upwards [eventually_ge_atTop (s + T)] with t ht b hb
  obtain ⟨r, rfl⟩ := exists_add_of_le ht
  obtain ⟨c, hc, rfl⟩ := hcov (T + r) hb
  rw [add_assoc, add_comm s, map_add]
  exact hUV _ hs _ (hAV hc) _ (le_add_of_nonneg_right (AddSubmonoid.mem_nonneg.1 r.property))

/-- Under the hypotheses of Feng–Wang–Wu's Lemma 4.2, every limit point is related to
the compact set if the relation is closed. -/
theorem IsStronglyMonotoneWrt.forall_sub_mem_of_mem_omegaLimit
    [AddGroup G] [TopologicalSpace G] [ContinuousSub G] {x : X}
    (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) (hC : IsClosed C)
    {A : Set X} (hA : IsCompact A) (hcov : ∀ t, A ⊆ φ t '' A)
    {a : X} (ha : a ∈ ω atTop φ {x}) (haA : a ∉ A) (h : ∀ b ∈ A, e a - e b ∈ C)
    {p : X} (hp : p ∈ ω atTop φ {x}) (b : X) (hb : b ∈ A) : e p - e b ∈ C := by
  have hc : IsClosed {y | e y - e b ∈ C} := hC.preimage (by fun_prop)
  exact hc.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hp)
    ((hφ.eventually_forall_sub_mem_of_mem_omegaLimit he hA hcov ha haA h).mono
      fun _ ht ↦ ht b hb)

/-! ### Pseudo-ordered points of a strongly monotone semiflow -/

/-- Under a strongly monotone semiflow on a Hausdorff space, a point is pseudo-ordered with
respect to `interior C` exactly when it is pseudo-ordered with respect to `C`. -/
theorem IsStronglyMonotoneWrt.isPseudoOrdered_interior_iff [T2Space X] [Sub G]
    [TopologicalSpace G] (hφ : IsStronglyMonotoneWrt φ e C) {x : X} :
    IsPseudoOrdered φ e (interior C) x ↔ IsPseudoOrdered φ e C x := by
  refine ⟨fun hx ↦ hx.mono interior_subset, fun ⟨s, t, hst, h⟩ ↦ ?_⟩
  -- Two distinct related points of the forward orbit, advanced by a small positive time, are
  -- still distinct and are related through `interior C`.
  -- The times `r` at which `φ (r + s) x ≠ φ (r + t) x` form an open set containing `0`.
  have hopen : IsOpen {r : AddSubmonoid.nonneg ℝ | φ (r + s) x ≠ φ (r + t) x} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hst)
  let r : AddSubmonoid.nonneg ℝ := ⟨ε / 2, AddSubmonoid.mem_nonneg.2 (by positivity)⟩
  have hr : r ∈ Metric.ball 0 ε := by
    simpa [r, Subtype.dist_eq, Real.dist_eq, abs_of_pos (half_pos hε)] using half_lt_self hε
  refine ⟨r + s, r + t, hball hr, ?_⟩
  simpa only [map_add] using hφ hst h (Subtype.coe_lt_coe.1 (by simpa [r] using half_pos hε))

/-- Under a strongly monotone semiflow on a Hausdorff space, a point pseudo-ordered with respect to
`C` is pseudo-ordered with respect to `closure (interior C)`. -/
theorem IsPseudoOrdered.closure_interior [T2Space X] [Sub G] [TopologicalSpace G] {x : X}
    (hx : IsPseudoOrdered φ e C x) (hφ : IsStronglyMonotoneWrt φ e C) :
    IsPseudoOrdered φ e (closure (interior C)) x :=
  (hφ.isPseudoOrdered_interior_iff.2 hx).mono subset_closure

/-- The pseudo-ordered points of a strongly monotone semiflow on a Hausdorff space, with `e` and
subtraction on `G` continuous, form an open set. -/
theorem IsStronglyMonotoneWrt.isOpen_setOf_isPseudoOrdered [T2Space X] [Sub G]
    [TopologicalSpace G] [ContinuousSub G] (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e) :
    IsOpen {x | IsPseudoOrdered φ e C x} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨s, t, hst, h⟩ := hφ.isPseudoOrdered_interior_iff.2 hx
  exact ⟨{y | φ s y ≠ φ t y ∧ e (φ s y) - e (φ t y) ∈ interior C},
    fun y hy ↦ ⟨s, t, hy.1, interior_subset hy.2⟩,
    (isOpen_ne_fun (φ.continuous_toFun s) (φ.continuous_toFun t)).inter
      (isOpen_interior.preimage (by fun_prop)), hst, h⟩

/-- (Feng–Wang–Wu, Theorem D.) If `φ` is a strongly monotone semiflow on a Hausdorff space, with
`e` and subtraction on `G` continuous, and `x` is not pseudo-ordered, then the ω-limit set of `x` is
unordered: `e p - e q ∉ C` for any two distinct points `p`, `q` of it. No compactness of the
forward orbit and no hypothesis on `C` are needed. -/
theorem IsStronglyMonotoneWrt.sub_notMem_of_not_isPseudoOrdered [T2Space X] [Sub G]
    [TopologicalSpace G] [ContinuousSub G] (hφ : IsStronglyMonotoneWrt φ e C) (he : Continuous e)
    {x : X} (hx : ¬IsPseudoOrdered φ e C x) {p q : X} (hp : p ∈ ω atTop φ {x})
    (hq : q ∈ ω atTop φ {x}) (hpq : p ≠ q) : e p - e q ∉ C := by
  intro h
  let T : AddSubmonoid.nonneg ℝ := ⟨1, AddSubmonoid.mem_nonneg.2 zero_le_one⟩
  -- Points near `p` and near `q` are related at time `T`.
  have hW : {z : X × X | e (φ T z.1) - e (φ T z.2) ∈ interior C} ∈ 𝓝 (p, q) :=
    (isOpen_interior.preimage (by fun_prop)).mem_nhds
      (hφ hpq h (Subtype.coe_lt_coe.1 (by simp [T])))
  -- The forward orbit of `x` visits both at times `t₁`, `t₂` with distinct orbit points.
  obtain ⟨⟨t₁, t₂⟩, hmem⟩ :=
    ((((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hp).prodMap
      ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hq)).frequently
      (inter_mem hW ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpq))).exists
  simp only [Prod.map_apply, mem_ofPred_eq] at hmem
  obtain ⟨hrel, hne⟩ := hmem
  have ht : T + t₁ ≠ T + t₂ := fun h ↦ hne (by rw [add_left_cancel h])
  replace hrel : e (φ (T + t₁) x) - e (φ (T + t₂) x) ∈ C := by
    simpa only [map_add] using interior_subset hrel
  by_cases heq : φ (T + t₁) x = φ (T + t₂) x
  · -- The orbit is eventually periodic, so `p` and `q` lie on the forward orbit of `x`.
    obtain ⟨a, rfl⟩ := φ.mem_orbit_iff.1 (omegaLimit_subset_orbit_of_apply_eq ht heq hp)
    obtain ⟨b, rfl⟩ := φ.mem_orbit_iff.1 (omegaLimit_subset_orbit_of_apply_eq ht heq hq)
    exact hx ⟨a, b, hpq, h⟩
  · exact hx ⟨_, _, heq, hrel⟩

end Semiflow

end Flow
