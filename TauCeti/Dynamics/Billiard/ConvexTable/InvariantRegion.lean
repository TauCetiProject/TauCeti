/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.RotationalInvariantCurve
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import TauCeti.Dynamics.Annulus.Sides
import TauCeti.Dynamics.Billiard.ConvexTable.RotationalInvariantCurve
import TauCeti.Topology.Order.RegionBetween

/-!
# The invariant regions between invariant curves of convex billiards

Let `γ` be a convex table of perimeter `ℓ` and let `T` be its billiard ball map in the phase
cylinder `A = AddCircle ℓ × (0, π)`. By Birkhoff's theorem every rotational invariant curve of `T`
in `A` is the graph `{δ = ψ(s)}` of a continuous function `ψ : AddCircle ℓ → (0, π)`
(`TauCeti.ConvexTable.exists_eq_graph_of_isRotationalInvariantCurve`). The curve cuts `A` into the
region `{0 < δ < ψ(s)}` below it and the region `{ψ(s) < δ < π}` above it, and `T` maps each of them
onto itself (`TauCeti.ConvexTable.image_billiardMap_setOf_lt_graph`,
`TauCeti.ConvexTable.image_billiardMap_setOf_graph_lt`). So `T` also maps the region
`{ψ₁(s) < δ < ψ₂(s)}` between two such curves onto itself
(`TauCeti.ConvexTable.image_billiardMap_setOf_graph_lt_lt_graph`), and the region `{0 < δ ≤ ψ(s)}`
below a curve together with the curve
(`TauCeti.ConvexTable.image_billiardMap_setOf_le_graph`).

The regions below a curve, above a curve and between two curves are open
(`TauCeti.ConvexTable.isOpen_setOf_lt_graph`, `TauCeti.ConvexTable.isOpen_setOf_graph_lt`,
`TauCeti.ConvexTable.isOpen_setOf_graph_lt_lt_graph`), and `T` is injective on `A`
(`TauCeti.ConvexTable.injOn_billiardMap`).
-/

public section

open Function Set Topology

namespace TauCeti.ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)
  {ψ ψ₁ ψ₂ : AddCircle ℓ → Ioo 0 Real.pi}

omit [Fact (0 < ℓ)] in
/-- The region `{ψ₁(s) < δ < ψ₂(s)}` between the graphs of two continuous functions is open. -/
theorem isOpen_setOf_graph_lt_lt_graph (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    IsOpen {z : AddCircle ℓ × ℝ | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} := by
  simpa [regionBetween] using isOpen_regionBetween isOpen_univ
    (continuous_subtypeVal.comp hψ₁).continuousOn (continuous_subtypeVal.comp hψ₂).continuousOn

omit [Fact (0 < ℓ)] in
/-- The region `{0 < δ < ψ(s)}` below the graph of a continuous function is open. -/
theorem isOpen_setOf_lt_graph (hψ : Continuous ψ) :
    IsOpen {z : AddCircle ℓ × ℝ | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} := by
  simpa [regionBetween] using isOpen_regionBetween isOpen_univ
    (continuousOn_const (c := (0 : ℝ))) (continuous_subtypeVal.comp hψ).continuousOn

omit [Fact (0 < ℓ)] in
/-- The region `{ψ(s) < δ < π}` above the graph of a continuous function is open. -/
theorem isOpen_setOf_graph_lt (hψ : Continuous ψ) :
    IsOpen {z : AddCircle ℓ × ℝ | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} := by
  simpa [regionBetween] using isOpen_regionBetween isOpen_univ
    (continuous_subtypeVal.comp hψ).continuousOn (continuousOn_const (c := Real.pi))

/-- The extension of the billiard ball map to the closed cylinder maps the region below an invariant
curve onto itself. -/
private theorem image_closedBilliardHomeomorph_setOf_lt_graph {ψ' : AddCircle ℓ → Icc 0 Real.pi}
    (hψ' : Continuous ψ') (hψI : ∀ θ, (ψ' θ : ℝ) ∈ Ioo 0 Real.pi)
    (hC : IsRotationalInvariantCurve T.closedBilliardHomeomorph {z | z.2 = ψ' z.1}) :
    T.closedBilliardHomeomorph '' {z | z.2 < ψ' z.1} = {z | z.2 < ψ' z.1} := by
  have hℓ : ℓ ≠ 0 := (Fact.out : 0 < ℓ).ne'
  have hlow (θ : AddCircle ℓ) : ¬ IsMin (ψ' θ) :=
    not_isMin_iff.2 ⟨⟨0, le_rfl, Real.pi_pos.le⟩, (hψI θ).1⟩
  have hup (θ : AddCircle ℓ) : ¬ IsMax (ψ' θ) :=
    not_isMax_iff.2 ⟨⟨Real.pi, Real.pi_pos.le, le_rfl⟩, (hψI θ).2⟩
  have hj : (range (OrderEmbedding.subtype (· ∈ Icc 0 Real.pi))).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe]
    exact ordConnected_Icc
  rw [← lowerSide_graph hℓ hj hψ' hlow hup]
  refine hC.image_lowerSide_eq hℓ hj (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_
  · rw [mem_ofPred_eq] at hz
    rw [hz]
    exact hlow z.1
  · rw [mem_ofPred_eq] at hz
    rw [hz]
    exact hup z.1
  · let : OrderBot (Icc 0 Real.pi) :=
      { bot := ⟨0, le_rfl, Real.pi_pos.le⟩, bot_le := fun y ↦ y.property.1 }
    rw [Filter.OrderBot.atBot_eq, Filter.comap_pure, Filter.tendsto_pure,
      Filter.eventually_principal]
    rintro ⟨θ, y⟩ rfl
    exact congrArg Prod.snd (T.closedBilliardHomeomorph_zero θ)

/-- **The region below an invariant curve is invariant.** If the graph of a function
`ψ : AddCircle ℓ → (0, π)` is a rotational invariant curve of the billiard ball map, then the
billiard ball map maps the region `{0 < δ < ψ(s)}` onto itself. Continuity of `ψ` is automatic, by
`TauCeti.ConvexTable.continuous_of_isRotationalInvariantCurve_graph`. -/
theorem image_billiardMap_setOf_lt_graph
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) :
    T.billiardMap '' {z | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} = {z | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} := by
  have hψ := T.continuous_of_isRotationalInvariantCurve_graph hC
  have hside : T.closedBilliardHomeomorph '' {z | (z.2 : ℝ) < ψ z.1} =
      {z | (z.2 : ℝ) < ψ z.1} := by
    have h := T.image_closedBilliardHomeomorph_setOf_lt_graph
      (ψ' := fun θ ↦ ⟨ψ θ, Ioo_subset_Icc_self (ψ θ).property⟩) (by fun_prop)
      (fun θ ↦ (ψ θ).property) (by
        convert T.isRotationalInvariantCurve_closedBilliardHomeomorph
          (by rintro ⟨θ, δ⟩ (rfl : δ = ψ θ); exact ⟨mem_univ _, (ψ θ).property⟩) hC using 1
        ext z
        exact Subtype.ext_iff)
    simpa only [← Subtype.coe_lt_coe] using h
  refine Subset.antisymm ?_ fun ⟨θ, δ⟩ ⟨hδ0, hδ⟩ ↦ ?_
  · rintro _ ⟨⟨θ, δ⟩, ⟨hδ0, hδ⟩, rfl⟩
    have hδI : δ ∈ Ioo 0 Real.pi := ⟨hδ0, hδ.trans (ψ θ).property.2⟩
    rw [T.billiardMap_eq_closedBilliardHomeomorph (z := (θ, ⟨δ, Ioo_subset_Icc_self hδI⟩)) hδI]
    exact ⟨(T.closedBilliardHomeomorph _).2.property.1.lt_of_ne fun h ↦
        hδ0.ne' ((T.coe_closedBilliardHomeomorph_snd_eq_zero_iff _).1 h.symm),
      hside.subset (mem_image_of_mem _ hδ)⟩
  · have hmem : ((θ, ⟨δ, hδ0.le, (hδ.trans (ψ θ).property.2).le⟩) : AddCircle ℓ × Icc 0 Real.pi) ∈
        {z | (z.2 : ℝ) < ψ z.1} := hδ
    obtain ⟨z, hz, hHz⟩ := hside.superset hmem
    have hz0 : 0 < (z.2 : ℝ) := z.2.property.1.lt_of_ne fun h ↦ hδ0.ne' <| by
      have h1 := (T.coe_closedBilliardHomeomorph_snd_eq_zero_iff z).2 h.symm
      rwa [hHz] at h1
    refine ⟨(z.1, z.2), ⟨hz0, hz⟩, ?_⟩
    rw [T.billiardMap_eq_closedBilliardHomeomorph ⟨hz0, hz.trans (ψ z.1).property.2⟩, hHz]

/-- **The region below an invariant curve, together with the curve, is invariant**: the billiard
ball map maps `{0 < δ ≤ ψ(s)}` onto itself. -/
theorem image_billiardMap_setOf_le_graph
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) :
    T.billiardMap '' {z | 0 < z.2 ∧ z.2 ≤ (ψ z.1 : ℝ)} = {z | 0 < z.2 ∧ z.2 ≤ (ψ z.1 : ℝ)} := by
  have h : {z : AddCircle ℓ × ℝ | 0 < z.2 ∧ z.2 ≤ (ψ z.1 : ℝ)} =
      {z | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} ∪ {z | z.2 = (ψ z.1 : ℝ)} := by
    ext z
    have := (ψ z.1).property.1
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq]
    constructor
    · rintro ⟨h0, h | h⟩
      exacts [.inl ⟨h0, h⟩, .inr h]
    · rintro (⟨h0, h⟩ | h)
      exacts [⟨h0, .inl h⟩, ⟨h ▸ this, .inr h⟩]
  rw [h, image_union, T.image_billiardMap_setOf_lt_graph hC, hC.image_eq]

/-- If the billiard ball map maps a subset `S` of the phase cylinder onto itself, then it maps the
part of `S` above an invariant curve onto itself. -/
private theorem image_billiardMap_inter_setOf_graph_lt {S : Set (AddCircle ℓ × ℝ)}
    (hS : S ⊆ univ ×ˢ Ioo 0 Real.pi) (hTS : T.billiardMap '' S = S)
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) :
    T.billiardMap '' (S ∩ {z | (ψ z.1 : ℝ) < z.2}) = S ∩ {z | (ψ z.1 : ℝ) < z.2} := by
  have h : S ∩ {z | (ψ z.1 : ℝ) < z.2} = S \ {z | 0 < z.2 ∧ z.2 ≤ (ψ z.1 : ℝ)} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff, not_and, not_le]
    exact and_congr_right fun hz ↦ ⟨fun h _ ↦ h, fun h ↦ h (hS hz).2.1⟩
  have ht : {z : AddCircle ℓ × ℝ | 0 < z.2 ∧ z.2 ≤ (ψ z.1 : ℝ)} ⊆ univ ×ˢ Ioo 0 Real.pi :=
    fun z hz ↦ ⟨mem_univ _, hz.1, hz.2.trans_lt (ψ z.1).property.2⟩
  rw [h, (T.injOn_billiardMap.mono hS).image_sdiff, T.injOn_billiardMap.image_inter hS ht, hTS,
    T.image_billiardMap_setOf_le_graph hC, sdiff_self_inter]

/-- **The region between two invariant curves is invariant.** If the graphs of two functions
`ψ₁, ψ₂ : AddCircle ℓ → (0, π)` are rotational invariant curves of the billiard ball map, then the
billiard ball map maps the region `{ψ₁(s) < δ < ψ₂(s)}` onto itself. Continuity of `ψ₁` and `ψ₂` is
automatic, by `TauCeti.ConvexTable.continuous_of_isRotationalInvariantCurve_graph`. -/
theorem image_billiardMap_setOf_graph_lt_lt_graph
    (hC₁ : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ₁ z.1 : ℝ)})
    (hC₂ : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ₂ z.1 : ℝ)}) :
    T.billiardMap '' {z | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} =
      {z | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} := by
  have h : {z : AddCircle ℓ × ℝ | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} =
      {z | 0 < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} ∩ {z | (ψ₁ z.1 : ℝ) < z.2} := by
    ext z
    exact ⟨fun h ↦ ⟨⟨(ψ₁ z.1).property.1.trans h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  rw [h]
  exact T.image_billiardMap_inter_setOf_graph_lt
    (fun z hz ↦ ⟨mem_univ _, hz.1, hz.2.trans (ψ₂ z.1).property.2⟩)
    (T.image_billiardMap_setOf_lt_graph hC₂) hC₁

/-- **The region above an invariant curve is invariant**: the billiard ball map maps
`{ψ(s) < δ < π}` onto itself. -/
theorem image_billiardMap_setOf_graph_lt
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) :
    T.billiardMap '' {z | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} =
      {z | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} := by
  have h : {z : AddCircle ℓ × ℝ | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} =
      univ ×ˢ Ioo 0 Real.pi ∩ {z | (ψ z.1 : ℝ) < z.2} := by
    ext z
    exact ⟨fun h ↦ ⟨⟨mem_univ _, (ψ z.1).property.1.trans h.1, h.2⟩, h.1⟩,
      fun h ↦ ⟨h.2, h.1.2.2⟩⟩
  rw [h]
  exact T.image_billiardMap_inter_setOf_graph_lt Subset.rfl T.image_billiardMap_univ_prod_Ioo hC

end TauCeti.ConvexTable
