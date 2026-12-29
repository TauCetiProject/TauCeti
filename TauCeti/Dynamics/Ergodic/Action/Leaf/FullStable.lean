/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.RestrictedFuture

import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Return observations for the full contracting group

The group `V` consists of all elements contracted by `D`. A local mesh
controls the growth of the displacement through each return. The resulting
observations determine the contracting orbit on a set of full measure and
give a compact bound for all representatives along the leaf.
-/

public section

open MeasureTheory Set Filter MulAction
open scoped ENNReal Topology

namespace TauCeti

variable {X V G : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V]
  [MulAction V X] [Group G] [TopologicalSpace G] [MulAction G X] {μ : Measure X}
  (A : ExpandingAction μ V)

/-- An extension of a contracting leaf action to the ambient group.
The induced automorphism on the ambient group uses contracting time. -/
structure FullStableAction (A : ExpandingAction μ V) (G : Type*) [Group G]
    [TopologicalSpace G] [MulAction G X] where
  /-- The automorphism of the ambient group. -/
  D : G ≃ₜ* G
  /-- The inclusion of the contracting subgroup. -/
  ι : V →* G
  /-- This is a closed subgroup. -/
  isClosedEmbedding_ι : Topology.IsClosedEmbedding ι
  /-- The two actions agree. -/
  ι_smul : ∀ (v : V) (x : X), ι v • x = v • x
  /-- The two automorphisms agree on the subgroup. -/
  map_ι : ∀ v, D (ι v) = ι (A.D.symm v)
  /-- Every contracting element belongs to the subgroup. -/
  full : ∀ g : G, Tendsto (fun n ↦ D^[n] g) atTop (𝓝 1) → g ∈ range ι
  /-- The ambient action intertwines with the dynamics. -/
  equivariant : ∀ (g : G) (x : X), A.T.symm (g • x) = D g • A.T.symm x

namespace FullStableAction

variable {A} (F : FullStableAction A G) {B : Set X} {L : LocalBox G X}

/-- Iteration on the subgroup agrees with the ambient automorphism. -/
theorem iterate_ι (n : ℕ) (v : V) : F.D^[n] (F.ι v) = F.ι (A.D.symm^[n] v) := by
  have h : Function.Semiconj F.ι A.D.symm F.D := fun w ↦ (F.map_ι w).symm
  exact (h.iterate_right n v).symm

/-- Each element of the subgroup contracts in the ambient group. -/
theorem contracting (v : V) : Tendsto (fun n ↦ F.D^[n] (F.ι v)) atTop (𝓝 1) := by
  simp_rw [F.iterate_ι]
  have ht := (F.isClosedEmbedding_ι.continuous.tendsto 1).comp (A.contracting v)
  rw [map_one] at ht
  exact ht

variable {Z : Type*} {p : X → Z}

/-- Equal positive-time observations give the return estimates after every positive shift. -/
theorem tracks_of_futureLabel_eq
    (hp : ∀ x y, p y = p x → x ∈ B → y ∈ B ∧
      ∀ j < returnDepth A.T.symm B x, F.D^[j] (L.lift y / L.lift x) ∈ L.U)
    {x y : X} (he : futureLabel A.T.symm p y = futureLabel A.T.symm p x) {k : ℕ} (hk : 0 < k) :
    L.Tracks A.T.symm F.D B (A.T.symm^[k] x) (A.T.symm^[k] y) := by
  apply LocalBox.tracks_iff.mpr
  intro n
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
  have hn : n + k ≠ 0 := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rw [hj]
  have hobs := congrFun he j
  rw [futureLabel_apply, futureLabel_apply] at hobs
  exact hp _ _ hobs

variable [TopologicalSpace X] {x y : X}

/-- Let `B ⊆ L.domain`. Suppose that equal observations under `p` at a visit to `B`
put both points in `B` and keep their displacement in `L.U` up to the return depth.
If `x` satisfies `ReturnsOn`, the elements that preserve its future label lie in a
compact subset of `V`. -/
theorem exists_isCompact_leafSet_subset [IsTopologicalGroup G]
    (hp : ∀ x y, p y = p x → x ∈ B → y ∈ B ∧
      ∀ j < returnDepth A.T.symm B x, F.D^[j] (L.lift y / L.lift x) ∈ L.U)
    (hB : B ⊆ L.domain) (hx : ReturnsOn μ A.T.symm B x) :
    ∃ K : Set V, IsCompact K ∧ leafSet V (futureLabel A.T.symm p) x ⊆ K := by
  obtain ⟨k, hk, hmem⟩ := frequently_atTop.mp hx.often 1
  let C := (fun p : G × G ↦ p.1 / p.2) '' (L.K ×ˢ L.K)
  have hC : IsCompact C :=
    (L.isCompact_K.prod L.isCompact_K).image (continuous_fst.div' continuous_snd)
  let e := A.D.symm.toHomeomorph
  have hi (i : ℕ) : Topology.IsClosedEmbedding (A.D.symm^[i]) := by
    have he : ⇑e = ⇑A.D.symm := rfl
    simpa only [Homeomorph.coe_pow, he] using (e ^ i).isClosedEmbedding
  refine ⟨A.D.symm^[k] ⁻¹' (F.ι ⁻¹' C),
    (hi k).isCompact_preimage (F.isClosedEmbedding_ι.isCompact_preimage hC), ?_⟩
  intro v hv
  have h := F.tracks_of_futureLabel_eq hp (x := x) (y := v • x) (mem_leafSet.mp hv) hk
  have he : F.ι (A.D.symm^[k] v) • A.T.symm^[k] x = A.T.symm^[k] (v • x) := by
    rw [F.ι_smul, iterate_smul_of_equivariant A.equivariant_symm]
  have hrat := h.eq_div_lift_of_tendsto hB hmem (hx.iterate k).often F.equivariant
    F.D.injective he (F.contracting _)
  have hyn : A.T.symm^[k] (v • x) ∈ B := h.mem_of_mem 0 hmem
  exact ⟨(_, _), ⟨(L.lift_spec (hB hyn)).1, (L.lift_spec (hB hmem)).1⟩, hrat.symm⟩

variable [T2Space X] [ContinuousSMul G X]

/-- Suppose `p` satisfies the return estimates on a box `B ⊆ L.domain` and
every forward orbit of `F.D` that stays in `L.U` converges. If `x` and `y`
satisfy `ReturnsOn` and have the same future label, they lie in the same `V`-orbit. -/
theorem mem_orbit_of_futureLabel_eq
    (hp : ∀ x y, p y = p x → x ∈ B → y ∈ B ∧
      ∀ j < returnDepth A.T.symm B x, F.D^[j] (L.lift y / L.lift x) ∈ L.U)
    (hB : B ⊆ L.domain)
    (hconv : ∀ g : G, (∀ n : ℕ, F.D^[n] g ∈ L.U) →
      ∃ c, Tendsto (fun n ↦ F.D^[n] g) atTop (𝓝 c))
    (hx : ReturnsOn μ A.T.symm B x) (hy : ReturnsOn μ A.T.symm B y)
    (he : futureLabel A.T.symm p y = futureLabel A.T.symm p x) : y ∈ orbit V x := by
  obtain ⟨k, hk, hmem⟩ := frequently_atTop.mp hx.often 1
  have h := F.tracks_of_futureLabel_eq hp he hk
  have ht := h.tendsto_one hB hmem (hx.iterate k) (hy.iterate k) F.equivariant
    (hconv _ (h.iterate_div_lift_mem hB hmem (hx.iterate k).often F.equivariant))
  obtain ⟨v, hv⟩ := F.full _ ht
  obtain ⟨w, hw⟩ := A.D.symm.surjective.iterate k v
  refine ⟨w, A.T.symm.injective.iterate k ?_⟩
  -- Express membership in the orbit by the action before using equivariance.
  change A.T.symm^[k] (w • x) = A.T.symm^[k] y
  rw [iterate_smul_of_equivariant A.equivariant_symm, hw, ← F.ι_smul, hv]
  have hyk : A.T.symm^[k] y ∈ B := h.mem_of_mem 0 hmem
  exact L.div_lift_smul (hB hmem) (hB hyk)

variable {H : Type*} [Group H] [TopologicalSpace H] [MulAction H X]
  {W : Subgroup H} {A' : ExpandingAction μ W} (F' : FullStableAction A' G)
variable [SecondCountableTopology X] [BorelSpace X] [StandardBorelSpace X]
  [IsTopologicalGroup G] [IsTopologicalGroup W] [LocallyCompactSpace W]
  [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] [ContinuousSMul W X]
  [IsProbabilityMeasure μ] [MeasurableSpace Z] [Nonempty Z]
  [Countable Z] [MeasurableSingletonClass Z]

/-- Suppose the contracting map is ergodic and the box `B ⊆ L.domain` has positive
measure. Assume that every forward orbit of `F'.D` that stays in `L.U` converges.
Let `p` be a measurable observation of finite entropy that satisfies the return estimates.
If its future atoms contain an identity neighborhood along almost every leaf, then
an increasing subordinate partition computes the total entropy. -/
theorem exists_subordinate_of_tracking (hT : Ergodic A'.T.symm μ)
    (hm : NullMeasurableSet B μ) (hpos : μ B ≠ 0) (hB : B ⊆ L.domain)
    (hconv : ∀ g : G, (∀ n : ℕ, F'.D^[n] g ∈ L.U) →
      ∃ c, Tendsto (fun n ↦ F'.D^[n] g) atTop (𝓝 c))
    (hpm : Measurable p) (hfin : TauCeti.countablePartitionEntropy μ p ≠ ∞)
    (hp : ∀ x y, p y = p x → x ∈ B → y ∈ B ∧
      ∀ j < returnDepth A'.T.symm B x, F'.D^[j] (L.lift y / L.lift x) ∈ L.U)
    (hopen : ∀ᵐ x ∂μ, leafSet W (futureLabel A'.T.symm p) x ∈ 𝓝 1) :
    ∃ η : SubordinatePartition H μ W ((ℕ → Z) × (ℕ → ℝ≥0∞)), η.Increasing A'.T ∧
      conditionalLabelEntropy μ (η.label ∘ A'.T) η.label = TauCeti.measureEntropy μ A'.T.symm := by
  have hr := hT.ae_returnsOn hm hpos
  apply A'.exists_subordinate_of_restricted_future hpm hfin
    (hr.mono fun _ hx ↦ F'.exists_isCompact_leafSet_subset hp hB hx) hopen
    (u := {z | ReturnsOn μ A'.T.symm B z}) hr
  exact fun _ hx _ hy ↦ F'.mem_orbit_of_futureLabel_eq hp hB hconv hx hy

end FullStableAction

end TauCeti
