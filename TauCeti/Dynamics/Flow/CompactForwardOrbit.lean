/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# Forward orbits contained in compact sets

The skeleton of a finite-type Liouville manifold consists of the points whose forward Liouville
trajectories stay in a compact set. The compactness, invariance, independence of the choice of
Liouville domain, escape of the other trajectories, and product formula are consequences of the
underlying global flow. This file proves the flow-level results, using a compact backward-invariant
set whose interior meets every orbit for the compactness and escape statements. The application
to the Liouville flow of a Liouville manifold is left to the geometric theory.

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
def inCompactForwardOrbitSet : Set X :=
  {x | ∃ K : Set X, IsCompact K ∧ ϕ.forwardOrbit x ⊆ K}

/-- Membership means the forward orbit is contained in a compact set. -/
theorem mem_inCompactForwardOrbitSet_iff_exists_isCompact_forwardOrbit_subset {x : X} :
    x ∈ ϕ.inCompactForwardOrbitSet ↔ ∃ K : Set X, IsCompact K ∧ ϕ.forwardOrbit x ⊆ K :=
  Iff.rfl

/-- Membership in the set of forward orbits contained in compact sets, expressed using times. -/
theorem mem_inCompactForwardOrbitSet_iff {x : X} :
    x ∈ ϕ.inCompactForwardOrbitSet ↔
      ∃ K : Set X, IsCompact K ∧ ∀ t : τ, 0 ≤ t → ϕ t x ∈ K := by
  simp only [mem_inCompactForwardOrbitSet_iff_exists_isCompact_forwardOrbit_subset,
    forwardOrbit_eq_range_nonneg,
    range_subset_iff, Subtype.forall]

/-- In an R₁ space, a forward orbit lies in a compact set exactly when its closure is
compact. -/
theorem mem_inCompactForwardOrbitSet_iff_isCompact_closure [R1Space X] {x : X} :
    x ∈ ϕ.inCompactForwardOrbitSet ↔ IsCompact (closure (ϕ.forwardOrbit x)) :=
  (ϕ.mem_inCompactForwardOrbitSet_iff_exists_isCompact_forwardOrbit_subset).trans
    exists_isCompact_superset_iff

/-- All forward orbits in a compact space lie in a compact set. -/
@[simp] theorem inCompactForwardOrbitSet_eq_univ [CompactSpace X] :
    ϕ.inCompactForwardOrbitSet = univ :=
  eq_univ_of_forall fun _ ↦ ⟨univ, isCompact_univ, subset_univ _⟩

/-- A forward orbit of the product flow lies in a compact set exactly when each factor orbit
lies in a compact set. -/
@[simp] theorem inCompactForwardOrbitSet_prod (ψ : Flow τ Y) :
    (ϕ.prod ψ).inCompactForwardOrbitSet =
      ϕ.inCompactForwardOrbitSet ×ˢ ψ.inCompactForwardOrbitSet := by
  ext p
  simp only [mem_prod, mem_inCompactForwardOrbitSet_iff, prod_apply]
  constructor
  · rintro ⟨K, hK, hp⟩
    exact ⟨⟨Prod.fst '' K, hK.image continuous_fst, fun t ht ↦ mem_image_of_mem _ (hp t ht)⟩,
      ⟨Prod.snd '' K, hK.image continuous_snd, fun t ht ↦ mem_image_of_mem _ (hp t ht)⟩⟩
  · rintro ⟨⟨K, hK, hp₁⟩, L, hL, hp₂⟩
    exact ⟨K ×ˢ L, hK.prod hL, fun t ht ↦ ⟨hp₁ t ht, hp₂ t ht⟩⟩

end Monoid

/-- The set of points with forward orbits in compact sets is invariant under every time map
of a commutative flow. -/
theorem isInvariant_inCompactForwardOrbitSet [AddCommMonoid τ] [Preorder τ]
    [AddLeftMono τ] (ϕ : Flow τ X) : IsInvariant ϕ ϕ.inCompactForwardOrbitSet := by
  intro t x hx
  obtain ⟨K, hK, hx⟩ := (ϕ.mem_inCompactForwardOrbitSet_iff).1 hx
  refine (ϕ.mem_inCompactForwardOrbitSet_iff).2
    ⟨ϕ t '' K, hK.image (ϕ.continuous_toFun t), fun s hs ↦ ?_⟩
  rw [ϕ.apply_comm s t]
  exact mem_image_of_mem _ (hx s hs)

/-- If `W` is invariant under the backward flow, a trajectory in `W` at time `t` is in `W` at
any earlier time `s`. -/
theorem apply_mem_of_le_of_apply_mem [AddGroup τ] [Preorder τ] [AddRightMono τ]
    (ϕ : Flow τ X) {W : Set X} (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    {s t : τ} (hst : s ≤ t) {x : X} (hx : ϕ t x ∈ W) : ϕ s x ∈ W := by
  have h := hW (sub_nonneg.mpr hst) hx
  dsimp only at h
  rwa [← ϕ.map_add, neg_sub, sub_add_cancel] at h

section Group

variable [AddGroup τ] [Preorder τ] [AddLeftMono τ] [AddRightMono τ] [IsDirectedOrder τ]
  (ϕ : Flow τ X) {W : Set X}

omit [AddLeftMono τ] in
/-- The maximal invariant subset of a backward-invariant set is the intersection of its
backward images over all nonnegative times. -/
theorem setOf_forall_apply_mem_eq_biInter_image_neg
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W) :
    {x | ∀ t : τ, ϕ t x ∈ W} = ⋂ (t : τ) (_ : 0 ≤ t), ϕ (-t) '' W := by
  ext x
  simp only [mem_ofPred_eq, Flow.image_eq_preimage_symm, neg_neg, mem_iInter, mem_preimage]
  refine ⟨fun hx t _ ↦ hx t, fun hx s ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := exists_ge_ge (0 : τ) s
  exact ϕ.apply_mem_of_le_of_apply_mem hW hst (hx t ht)

/-- For a backward-invariant set `W` whose interior meets every orbit, each compact set is
carried into `interior W` by a single nonpositive time map. -/
theorem exists_mapsTo_neg_interior_of_isCompact
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) {K : Set X} (hK : IsCompact K) :
    ∃ t : τ, 0 ≤ t ∧ MapsTo (ϕ (-t)) K (interior W) := by
  let U : τ → Set X := fun t ↦ ϕ (-t) ⁻¹' interior W
  have hmono : Monotone U := by
    intro a b hab x hx
    have hback : IsForwardInvariant (fun t ↦ ϕ (-t)) (interior W) :=
      fun t ht ↦ (ϕ.toHomeomorph (-t)).isOpenMap.mapsTo_interior (hW ht)
    simp only [U, mem_preimage] at hx ⊢
    exact ϕ.apply_mem_of_le_of_apply_mem hback (neg_le_neg_iff.mpr hab) hx
  obtain ⟨t, ht⟩ := hK.elim_directed_cover U
    (fun t ↦ isOpen_interior.preimage (ϕ.continuous_toFun (-t)))
    (fun x _ ↦ mem_iUnion.mpr (hcover x)) hmono.directed_le
  obtain ⟨u, hu, htu⟩ := exists_ge_ge (0 : τ) t
  exact ⟨u, hu, ht.trans (hmono htu)⟩

/-- If `W` is backward-invariant and its interior meets every orbit, then a trajectory in a
compact set `K` sufficiently far after time `s` must already be in `W` at time `s`. -/
theorem exists_apply_mem_of_add_le_of_isCompact
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) {K : Set X} (hK : IsCompact K) :
    ∃ T : τ, 0 ≤ T ∧ ∀ (s t : τ) (x : X), T + s ≤ t → ϕ t x ∈ K → ϕ s x ∈ W := by
  obtain ⟨T, hT₀, hT⟩ := ϕ.exists_mapsTo_neg_interior_of_isCompact hW hcover hK
  refine ⟨T, hT₀, fun s t x hst hx ↦ ?_⟩
  have h := interior_subset (hT hx)
  rw [← ϕ.map_add] at h
  exact ϕ.apply_mem_of_le_of_apply_mem hW (le_neg_add_iff_add_le.mpr hst) h

/-- If a compact backward-invariant set `W` meets every orbit in its interior, then the points
with forward orbits contained in compact sets are exactly those whose entire orbit stays in `W`.
In particular this description is independent of the choice of such a set. -/
theorem inCompactForwardOrbitSet_eq_setOf_forall_apply_mem
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W) :
    ϕ.inCompactForwardOrbitSet = {x | ∀ t : τ, ϕ t x ∈ W} := by
  ext x
  rw [mem_inCompactForwardOrbitSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨K, hK, hx⟩ s
    obtain ⟨T, -, hT⟩ := ϕ.exists_apply_mem_of_add_le_of_isCompact hW hcover hK
    obtain ⟨t, ht, hst⟩ := exists_ge_ge (0 : τ) (T + s)
    exact hT s t x hst (hx t ht)
  · exact fun hx ↦ ⟨W, hK, fun t _ ↦ hx t⟩

/-- If `W` is compact, backward-invariant and its interior meets every orbit, the set of points
with forward orbits in compact sets is the intersection of its backward images. -/
theorem inCompactForwardOrbitSet_eq_biInter_image_neg
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W) :
    ϕ.inCompactForwardOrbitSet = ⋂ (t : τ) (_ : 0 ≤ t), ϕ (-t) '' W := by
  rw [ϕ.inCompactForwardOrbitSet_eq_setOf_forall_apply_mem hW hcover hK,
    ϕ.setOf_forall_apply_mem_eq_biInter_image_neg hW]

/-- The set of points with forward orbits in compact sets is compact if `W` is compact, closed,
backward-invariant and its interior meets every orbit. -/
theorem isCompact_inCompactForwardOrbitSet
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W) (hc : IsClosed W) :
    IsCompact ϕ.inCompactForwardOrbitSet := by
  rw [ϕ.inCompactForwardOrbitSet_eq_setOf_forall_apply_mem hW hcover hK]
  exact hK.of_isClosed_subset (Flow.isClosed_setOf_forall_apply_mem hc)
    Flow.setOf_forall_apply_mem_subset

/-- If `W` is compact, backward-invariant and its interior meets every orbit, a point lies
outside the set of points with forward orbits in compact sets exactly when it eventually
leaves every compact set in forward time. -/
theorem notMem_inCompactForwardOrbitSet_iff_eventually_notMem
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W)
    (hcover : ∀ x : X, ∃ t : τ, ϕ (-t) x ∈ interior W) (hK : IsCompact W)
    {x : X} : x ∉ ϕ.inCompactForwardOrbitSet ↔
      ∀ K : Set X, IsCompact K → ∀ᶠ t in atTop, ϕ t x ∉ K := by
  constructor
  · intro hx K hC
    rw [ϕ.inCompactForwardOrbitSet_eq_setOf_forall_apply_mem hW hcover hK,
      mem_ofPred_eq, not_forall] at hx
    obtain ⟨s, hs⟩ := hx
    obtain ⟨T, -, hT⟩ := ϕ.exists_apply_mem_of_add_le_of_isCompact hW hcover hC
    filter_upwards [eventually_ge_atTop (T + s)] with t ht hmem
    exact hs (hT s t x ht hmem)
  · intro h hx
    obtain ⟨K, hC, hx⟩ := (ϕ.mem_inCompactForwardOrbitSet_iff).1 hx
    obtain ⟨t, ht, htK⟩ := ((eventually_ge_atTop (0 : τ)).and (h K hC)).exists
    exact htK (hx t ht)

end Group

end Flow
