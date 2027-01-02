/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.ConvexRing
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
import TauCeti.Analysis.Convex.KuratowskiLimit
import TauCeti.Probability.RandomClosedSet.Operations

/-!
# The convex ring is Fell-measurable

In a real topological vector space `E` that is locally compact, second countable and Hausdorff,
the polyconvex sets (finite unions of compact convex sets, `TauCeti.IsPolyconvex`) form a
measurable set of closed sets for the Fell σ-algebra `TauCeti.fellMeasurableSpace`, and so do,
for each `m`, the unions of `m` compact convex sets. In a proper real normed space, so do the
*locally polyconvex* closed sets, whose intersection with every compact convex set is polyconvex
(the extended convex ring). These are the measurability statements needed to speak of random
polyconvex sets and of random closed sets that are almost surely locally polyconvex, such as the
standard random sets of stochastic geometry.

The proof follows Schneider and Weil. In a locally compact space a Fell limit of convex closed
sets is their Kuratowski limit, hence convex (`TauCeti.isClosed_fell_setOf_convex`), and the union
is continuous for the Fell topology (`TauCeti.continuousSup_fell`). So the unions of `m` compact
convex subsets of a compact set `K` form the continuous image of a closed, hence compact, set of
`m`-tuples of closed sets, and are Fell-closed
(`TauCeti.isClosed_fell_setOf_exists_fin_convex_and_subset`). Exhausting `E` by countably many
compact sets writes the unions of `m` compact convex sets as a countable union of Fell-closed sets,
which are Borel for the Fell topology (`TauCeti.fellMeasurableSpace_eq`).

## Main results

* `TauCeti.isClosed_fell_setOf_convex`: in a locally compact space, the convex closed sets form a
  closed set of the Fell topology.
* `TauCeti.isClosed_fell_setOf_exists_fin_convex_and_subset`: the unions of `m` compact convex
  subsets of a compact set form a closed set of the Fell topology.
* `TauCeti.measurableSet_fell_setOf_exists_fin_convex`: the unions of `m` compact convex sets form
  a Fell-measurable set.
* `TauCeti.measurableSet_fell_setOf_isPolyconvex`: the polyconvex closed sets form a
  Fell-measurable set.
* `TauCeti.measurableSet_fell_setOf_forall_isPolyconvex_inter`: in a proper real normed space, the
  locally polyconvex closed sets form a Fell-measurable set.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.4.2,
  p. 38.
-/

public section

open MeasureTheory Set Metric Filter Topology TopologicalSpace

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti

section Convex

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid X] [SMul 𝕜 X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]

/-- **Convexity is Fell-closed.** In a locally compact space, the convex closed sets form a closed
set of the Fell topology: a Fell limit of convex closed sets is their Kuratowski limit, which is
convex. -/
theorem isClosed_fell_setOf_convex :
    IsClosed[fellTopology X] {F : Closeds X | Convex 𝕜 (F : Set X)} := by
  let := fellTopology X
  refine isClosed_iff_forall_filter.2 fun F₀ l hl hlS hlF ↦ ?_
  exact ((tendsto_fell_iff (F := id)).1 (tendsto_id'.2 hlF)).convex (le_principal_iff.1 hlS)

end Convex

section ConvexRing

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousConstSMul ℝ E] [LocallyCompactSpace E] [T2Space E]

/-- For a compact set `K`, the closed sets that are unions of `m` compact convex subsets of `K`
form a closed set of the Fell topology. -/
theorem isClosed_fell_setOf_exists_fin_convex_and_subset (m : ℕ) {K : Set E} (hK : IsCompact K) :
    IsClosed[fellTopology E] {F : Closeds E | (∃ C : Fin m → Set E,
      (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) ∧ ⋃ i, C i = (F : Set E)) ∧ (F : Set E) ⊆ K} := by
  let := fellTopology E
  have : CompactSpace (Closeds E) := compactSpace_fell
  have : T2Space (Closeds E) := t2Space_fell
  have : ContinuousSup (Closeds E) := continuousSup_fell
  -- The `m`-tuples of convex closed subsets of `K` form a closed, hence compact, set.
  set S : Set (Fin m → Closeds E) := ⋂ i, (fun C ↦ C i) ⁻¹'
    ({F : Closeds E | Convex ℝ (F : Set E)} ∩ {F : Closeds E | (F : Set E) ⊆ K})
  have hS : IsClosed S := isClosed_iInter fun i ↦
    (isClosed_fell_setOf_convex.inter (isClosed_fell_setOf_subset hK.isClosed)).preimage
      (continuous_apply i)
  have hf : Continuous fun C : Fin m → Closeds E ↦ Finset.univ.sup C :=
    Continuous.finset_sup_apply (f := fun i (C : Fin m → Closeds E) ↦ C i) fun i _ ↦
      continuous_apply i
  -- The set in question is the image of `S` under the continuous union map.
  convert (hS.isCompact.image hf).isClosed using 1
  ext F
  simp only [S, mem_ofPred_eq, mem_image, mem_iInter, mem_preimage, mem_inter_iff]
  constructor
  · rintro ⟨⟨C, hC, hCF⟩, hFK⟩
    refine ⟨fun i ↦ ⟨C i, (hC i).1.isClosed⟩, fun i ↦ ⟨(hC i).2,
      (subset_iUnion C i).trans (hCF.trans_subset hFK)⟩, SetLike.coe_injective ?_⟩
    simp [Finset.sup_set_eq_biUnion, hCF]
  · rintro ⟨C, hC, rfl⟩
    have hsup : ((Finset.univ.sup C : Closeds E) : Set E) = ⋃ i, (C i : Set E) := by
      simp [Finset.sup_set_eq_biUnion]
    refine ⟨⟨fun i ↦ C i, fun i ↦ ⟨hK.of_isClosed_subset (C i).isClosed (hC i).2, (hC i).1⟩,
      hsup.symm⟩, hsup ▸ iUnion_subset fun i ↦ (hC i).2⟩

variable [SecondCountableTopology E]

/-- The closed sets that are unions of `m` compact convex sets form a measurable set of the Fell
σ-algebra. -/
theorem measurableSet_fell_setOf_exists_fin_convex (m : ℕ) :
    MeasurableSet {F : Closeds E | ∃ C : Fin m → Set E,
      (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) ∧ ⋃ i, C i = (F : Set E)} := by
  let := fellTopology E
  have : BorelSpace (Closeds E) := ⟨fellMeasurableSpace_eq.1⟩
  -- Such a set is compact, so it lies in a member of a compact exhaustion of `E`.
  let K := CompactExhaustion.choice E
  have : {F : Closeds E | ∃ C : Fin m → Set E,
      (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) ∧ ⋃ i, C i = (F : Set E)} =
      ⋃ n, {F : Closeds E | (∃ C : Fin m → Set E,
        (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) ∧ ⋃ i, C i = (F : Set E)) ∧ (F : Set E) ⊆ K n} := by
    ext F
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
    obtain ⟨C, hC, hCF⟩ := h
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact (hCF ▸ isCompact_iUnion fun i ↦ (hC i).1)
    exact ⟨n, ⟨C, hC, hCF⟩, hn⟩
  rw [this]
  exact .iUnion fun n ↦
    (isClosed_fell_setOf_exists_fin_convex_and_subset m (K.isCompact n)).measurableSet

end ConvexRing

/-- **The convex ring is Fell-measurable.** The polyconvex closed sets form a measurable set of
the Fell σ-algebra. -/
theorem measurableSet_fell_setOf_isPolyconvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] :
    MeasurableSet {F : Closeds E | IsPolyconvex (F : Set E)} := by
  have : {F : Closeds E | IsPolyconvex (F : Set E)} = ⋃ m : ℕ, {F : Closeds E |
      ∃ C : Fin m → Set E, (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) ∧ ⋃ i, C i = (F : Set E)} := by
    ext
    simp only [mem_ofPred_eq, mem_iUnion, isPolyconvex_iff_exists_fin]
  rw [this]
  exact .iUnion measurableSet_fell_setOf_exists_fin_convex

/-- **The extended convex ring is Fell-measurable.** In a proper real normed space, the locally
polyconvex closed sets, whose intersection with every compact convex set is polyconvex, form a
measurable set of the Fell σ-algebra. -/
theorem measurableSet_fell_setOf_forall_isPolyconvex_inter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] :
    MeasurableSet {F : Closeds E | ∀ K, IsCompact K → Convex ℝ K →
      IsPolyconvex ((F : Set E) ∩ K)} := by
  -- It suffices to test the closed balls `closedBall 0 n`, which absorb every compact set.
  let B : ℕ → Closeds E := fun n ↦ ⟨closedBall 0 n, isClosed_closedBall⟩
  have : {F : Closeds E | ∀ K, IsCompact K → Convex ℝ K → IsPolyconvex ((F : Set E) ∩ K)} =
      ⋂ n, (fun F ↦ F ⊓ B n) ⁻¹' {F : Closeds E | IsPolyconvex (F : Set E)} := by
    ext F
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Closeds.coe_inf, B, Closeds.coe_mk]
    refine ⟨fun h n ↦ h _ (isCompact_closedBall 0 n) (convex_closedBall 0 n), fun h K hK hKc ↦ ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    have hKn : K ⊆ closedBall 0 n := hr.trans (closedBall_subset_closedBall hn)
    have := (h n).inter (hK.isPolyconvex hKc)
    rwa [inter_assoc, inter_eq_right.2 hKn] at this
  rw [this]
  exact .iInter fun n ↦ (measurable_fell_inf.comp (measurable_id.prodMk measurable_const))
    measurableSet_fell_setOf_isPolyconvex

end TauCeti
