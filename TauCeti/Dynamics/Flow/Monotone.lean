/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact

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
* `Flow.IsStronglyMonotoneWrt.pairwise_sub_mem_interior`: a set of pairwise related points that
  is covered by its own image at a positive time has its distinct points related through
  `interior C`.
* `Flow.IsMonotoneWrt.sub_mem_of_le`, `Flow.IsMonotoneWrt.sub_notMem_of_le`: under a monotone
  semiflow, being related is inherited by later times, and being unrelated by earlier times.
* `Flow.isMonotoneWrt_id_iff`, `Flow.isStronglyMonotoneWrt_id_iff`: for a flow on `G` whose time
  maps commute with subtraction, such as the flow of a linear vector field, (strong) monotonicity
  says that the time maps send `C` into `C` (send `C \ {0}` into `interior C` at positive times).

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Definition 5.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, Definition 2.2, Remark 3.2 and
  Lemma 4.1.
-/

public section

open Function Set Topology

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

end Sub

section AddGroup

variable [AddGroup G]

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
  obtain ⟨r, rfl⟩ : ∃ r : AddSubmonoid.nonneg ℝ, r + s = t :=
    ⟨⟨t - s, AddSubmonoid.mem_nonneg.2 (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))⟩,
      Subtype.ext (by rw [AddSubmonoid.coe_add, sub_add_cancel])⟩
  simpa only [map_add] using hφ h r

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

end Semiflow

end Flow
