/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Relatively compact forward orbits and Liouville skeleta

The skeleton of a finite-type Liouville manifold consists of the points whose forward Liouville
trajectories stay in a compact set. The compactness, invariance, independence of the choice of
Liouville domain, escape of the other trajectories, and product formula are consequences of the
underlying global flow. We establish these facts for flows with ordered time, using a compact
backward-invariant set whose interior meets every orbit for the compactness and escape statements.

For the Liouville skeleton see J. Hedicke and E. Shelukhin, *Non-orderability and the contact Hofer
norm*, Duke Math. J. 175 (2026), §2.3 (arXiv:2411.19887), and Y. Eliashberg, *Weinstein manifolds
revisited*, Proc. Sympos. Pure Math. 99 (2018), §1 (arXiv:1707.03442).
-/

public section

open Set Filter Topology

namespace Flow

variable {τ X Y : Type*} [TopologicalSpace τ] [TopologicalSpace X] [TopologicalSpace Y]

section Monoid

variable [AddMonoid τ] [Preorder τ] [AddLeftMono τ] (ϕ : Flow τ X)

/-- The points whose forward orbits under `ϕ` are contained in some compact set. -/
def relativelyCompactForwardOrbitSet : Set X :=
  {x | ∃ K : Set X, IsCompact K ∧ ϕ.forwardOrbit x ⊆ K}

/-- Membership in the set of relatively compact forward orbits, expressed in terms of times. -/
theorem mem_relativelyCompactForwardOrbitSet_iff {x : X} :
    x ∈ ϕ.relativelyCompactForwardOrbitSet ↔
      ∃ K : Set X, IsCompact K ∧ ∀ t : τ, 0 ≤ t → ϕ t x ∈ K := by
  simp only [relativelyCompactForwardOrbitSet, mem_ofPred_eq, forwardOrbit_eq_range_nonneg,
    range_subset_iff, Subtype.forall]

/-- In a Hausdorff space, a forward orbit lies in a compact set exactly when its closure is
compact. -/
theorem mem_relativelyCompactForwardOrbitSet_iff_isCompact_closure [T2Space X] {x : X} :
    x ∈ ϕ.relativelyCompactForwardOrbitSet ↔ IsCompact (closure (ϕ.forwardOrbit x)) :=
  ⟨fun ⟨_, hK, hx⟩ ↦ hK.of_isClosed_subset isClosed_closure (closure_minimal hx hK.isClosed),
    fun h ↦ ⟨_, h, subset_closure⟩⟩

/-- All forward orbits in a compact space are relatively compact. -/
@[simp] theorem relativelyCompactForwardOrbitSet_eq_univ [CompactSpace X] :
    ϕ.relativelyCompactForwardOrbitSet = univ :=
  eq_univ_of_forall fun _ ↦ ⟨univ, isCompact_univ, subset_univ _⟩

/-- The relatively compact forward orbits of the product flow are precisely the pairs of
relatively compact forward orbits of the two flow factors. -/
@[simp] theorem relativelyCompactForwardOrbitSet_prod (ψ : Flow τ Y) :
    (ϕ.prod ψ).relativelyCompactForwardOrbitSet =
      ϕ.relativelyCompactForwardOrbitSet ×ˢ ψ.relativelyCompactForwardOrbitSet := by
  ext p
  simp only [mem_prod, mem_relativelyCompactForwardOrbitSet_iff, prod_apply]
  constructor
  · rintro ⟨K, hK, hp⟩
    exact ⟨⟨Prod.fst '' K, hK.image continuous_fst, fun t ht ↦ mem_image_of_mem _ (hp t ht)⟩,
      ⟨Prod.snd '' K, hK.image continuous_snd, fun t ht ↦ mem_image_of_mem _ (hp t ht)⟩⟩
  · rintro ⟨⟨K, hK, hp₁⟩, L, hL, hp₂⟩
    exact ⟨K ×ˢ L, hK.prod hL, fun t ht ↦ ⟨hp₁ t ht, hp₂ t ht⟩⟩

end Monoid

/-- The set of points with relatively compact forward orbits is invariant under every time map
of a commutative flow. -/
theorem isInvariant_relativelyCompactForwardOrbitSet [AddCommMonoid τ] [Preorder τ]
    [AddLeftMono τ] (ϕ : Flow τ X) : IsInvariant ϕ ϕ.relativelyCompactForwardOrbitSet := by
  intro t x hx
  obtain ⟨K, hK, hx⟩ := (ϕ.mem_relativelyCompactForwardOrbitSet_iff).1 hx
  refine (ϕ.mem_relativelyCompactForwardOrbitSet_iff).2
    ⟨ϕ t '' K, hK.image (ϕ.continuous_toFun t), fun s hs ↦ ?_⟩
  rw [ϕ.apply_comm s t]
  exact mem_image_of_mem _ (hx s hs)

section Group

variable [AddCommGroup τ] [LinearOrder τ] [IsOrderedAddMonoid τ]
  (ϕ : Flow τ X) {W : Set X}

/-- If `W` is invariant under the backward flow, a trajectory in `W` at time `t` is in `W` at
any earlier time `s`. -/
theorem apply_mem_of_le_of_apply_mem (hW : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) W W)
    {s t : τ} (hst : s ≤ t) {x : X} (hx : ϕ t x ∈ W) : ϕ s x ∈ W := by
  have h := hW (t - s) (sub_nonneg.mpr hst) hx
  rwa [← ϕ.map_add, neg_sub, sub_add_cancel] at h

/-- For a backward-invariant set `W` whose interior meets every orbit, each compact set is
carried into `interior W` by a single nonpositive time map. -/
theorem exists_mapsTo_neg_interior_of_isCompact
    (hW : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) W W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) {K : Set X} (hK : IsCompact K) :
    ∃ t : τ, 0 ≤ t ∧ MapsTo (ϕ (-t)) K (interior W) := by
  let U : τ → Set X := fun t ↦ ϕ (-t) ⁻¹' interior W
  have hmono : Monotone U := by
    intro a b hab x hx
    have hback : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) (interior W) (interior W) :=
      fun t ht ↦ (ϕ.toHomeomorph (-t)).isOpenMap.mapsTo_interior (hW t ht)
    have h := hback (b - a) (sub_nonneg.mpr hab) hx
    change ϕ (-(b - a)) (ϕ (-a) x) ∈ interior W at h
    rwa [← ϕ.map_add, ← neg_add, sub_add_cancel] at h
  obtain ⟨t, ht⟩ := hK.elim_directed_cover U
    (fun t ↦ isOpen_interior.preimage (ϕ.continuous_toFun (-t)))
    (fun x _ ↦ mem_iUnion.mpr (hcover x)) hmono.directed_le
  exact ⟨max 0 t, le_max_left _ _, ht.trans (hmono (le_max_right _ _))⟩

/-- If a compact backward-invariant set `W` meets every orbit in its interior, then the points
with relatively compact forward orbits are exactly those whose entire orbit stays in `W`.
In particular this description is independent of the choice of such a set. -/
theorem relativelyCompactForwardOrbitSet_eq_setOf_forall_apply_mem
    (hW : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) W W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W) :
    ϕ.relativelyCompactForwardOrbitSet = {x | ∀ t : τ, ϕ t x ∈ W} := by
  ext x
  rw [mem_relativelyCompactForwardOrbitSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨K, hK, hx⟩ s
    obtain ⟨T, -, hT⟩ := ϕ.exists_mapsTo_neg_interior_of_isCompact hW hcover hK
    have h := interior_subset (hT (hx (max 0 (s + T)) (le_max_left _ _)))
    rw [← ϕ.map_add] at h
    refine ϕ.apply_mem_of_le_of_apply_mem hW ?_ h
    rw [le_neg_add_iff_add_le]
    simpa only [add_comm T s] using le_max_right 0 (s + T)
  · exact fun hx ↦ ⟨W, hK, fun t _ ↦ hx t⟩

/-- The skeleton is the intersection of the backward images of the compact set over all
nonnegative times. -/
theorem relativelyCompactForwardOrbitSet_eq_iInter_image_neg
    (hW : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) W W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W) :
    ϕ.relativelyCompactForwardOrbitSet = ⋂ (t : τ) (_ : 0 ≤ t), ϕ (-t) '' W := by
  rw [ϕ.relativelyCompactForwardOrbitSet_eq_setOf_forall_apply_mem hW hcover hK]
  ext x
  simp only [mem_ofPred_eq, Flow.image_eq_preimage_symm, neg_neg, mem_iInter, mem_preimage]
  exact ⟨fun hx t _ ↦ hx t,
    fun hx s ↦ ϕ.apply_mem_of_le_of_apply_mem hW (le_max_right 0 s) (hx _ (le_max_left 0 s))⟩

/-- The skeleton is compact when the backward-invariant set is compact and closed and its
interior meets every orbit. -/
theorem isCompact_relativelyCompactForwardOrbitSet
    (hW : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) W W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W) (hc : IsClosed W) :
    IsCompact ϕ.relativelyCompactForwardOrbitSet := by
  rw [ϕ.relativelyCompactForwardOrbitSet_eq_setOf_forall_apply_mem hW hcover hK]
  exact hK.of_isClosed_subset (Flow.isClosed_setOf_forall_apply_mem hc)
    Flow.setOf_forall_apply_mem_subset

/-- Under the compact exhaustion hypothesis, a point is outside the skeleton exactly when it
eventually leaves every compact set in forward time. -/
theorem notMem_relativelyCompactForwardOrbitSet_iff_eventually_notMem
    (hW : ∀ t : τ, 0 ≤ t → MapsTo (ϕ (-t)) W W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W)
    {x : X} : x ∉ ϕ.relativelyCompactForwardOrbitSet ↔
      ∀ K : Set X, IsCompact K → ∀ᶠ t in atTop, ϕ t x ∉ K := by
  constructor
  · intro hx K hC
    rw [ϕ.relativelyCompactForwardOrbitSet_eq_setOf_forall_apply_mem hW hcover hK,
      mem_ofPred_eq, not_forall] at hx
    obtain ⟨s, hs⟩ := hx
    obtain ⟨T, -, hT⟩ := ϕ.exists_mapsTo_neg_interior_of_isCompact hW hcover hC
    filter_upwards [eventually_ge_atTop (s + T)] with t ht hmem
    have h := interior_subset (hT hmem)
    rw [← ϕ.map_add] at h
    have hst : s ≤ -T + t := by rwa [le_neg_add_iff_add_le, add_comm]
    exact hs (ϕ.apply_mem_of_le_of_apply_mem hW hst h)
  · intro h hx
    obtain ⟨K, hC, hx⟩ := (ϕ.mem_relativelyCompactForwardOrbitSet_iff).1 hx
    obtain ⟨t, ht, htK⟩ := ((eventually_ge_atTop (0 : τ)).and (h K hC)).exists
    exact htK (hx t ht)

end Group

end Flow
