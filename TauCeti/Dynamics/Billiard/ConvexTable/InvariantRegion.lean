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
import TauCeti.Topology.Instances.AddCircle.Annulus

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

The regions below a curve and between two curves are open
(`TauCeti.ConvexTable.isOpen_setOf_lt_graph`, `TauCeti.ConvexTable.isOpen_setOf_graph_lt_lt_graph`),
and `T` is injective on `A` (`TauCeti.ConvexTable.injOn_billiardMap`).
-/

public section

open Function Set Topology

namespace TauCeti.ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)
  {ψ ψ₁ ψ₂ : AddCircle ℓ → Ioo 0 Real.pi}

omit [Fact (0 < ℓ)] in
/-- The region `{0 < δ < ψ(s)}` below the graph of a continuous function is open. -/
theorem isOpen_setOf_lt_graph (hψ : Continuous ψ) :
    IsOpen {z : AddCircle ℓ × ℝ | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))

omit [Fact (0 < ℓ)] in
/-- The region `{ψ₁(s) < δ < ψ₂(s)}` between the graphs of two continuous functions is open. -/
theorem isOpen_setOf_graph_lt_lt_graph (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    IsOpen {z : AddCircle ℓ × ℝ | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} :=
  (isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))

/-- The billiard ball map is injective on the phase cylinder. -/
theorem injOn_billiardMap : InjOn T.billiardMap (univ ×ˢ Ioo 0 Real.pi) := by
  rintro ⟨a, δ⟩ ⟨-, hδ⟩ ⟨b, δ'⟩ ⟨-, hδ'⟩ h
  rw [← T.coe_billiardHomeomorph_apply (a, ⟨δ, hδ⟩),
    ← T.coe_billiardHomeomorph_apply (b, ⟨δ', hδ'⟩)] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h' := T.billiardHomeomorph.injective (Prod.ext h1 (Subtype.ext h2))
  simpa using h'

/-- The billiard ball map maps the phase cylinder onto itself. -/
theorem image_billiardMap_univ_prod_Ioo :
    T.billiardMap '' (univ ×ˢ Ioo 0 Real.pi) = univ ×ˢ Ioo 0 Real.pi := by
  refine Subset.antisymm T.mapsTo_billiardMap.image_subset fun ⟨a, δ⟩ ⟨_, hδ⟩ ↦ ?_
  obtain ⟨x, hx⟩ := T.billiardHomeomorph.surjective (a, ⟨δ, hδ⟩)
  exact ⟨(x.1, x.2), ⟨mem_univ _, x.2.property⟩, by rw [← T.coe_billiardHomeomorph_apply, hx]⟩

/-- The difference of two subsets of the phase cylinder which the billiard ball map maps onto
themselves is mapped onto itself. -/
private theorem image_billiardMap_sdiff {s t : Set (AddCircle ℓ × ℝ)}
    (hs : s ⊆ univ ×ˢ Ioo 0 Real.pi) (ht : t ⊆ univ ×ˢ Ioo 0 Real.pi) (hsT : T.billiardMap '' s = s)
    (htT : T.billiardMap '' t = t) : T.billiardMap '' (s \ t) = s \ t := by
  refine Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hsT.subset (mem_image_of_mem _ hx.1), fun h ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := htT.superset h
    exact hx.2 (T.injOn_billiardMap (ht hy) (hs hx.1) hyx ▸ hy)
  · obtain ⟨x, hx, rfl⟩ := hsT.superset hw.1
    exact ⟨x, ⟨hx, fun h ↦ hw.2 (htT.subset (mem_image_of_mem _ h))⟩, rfl⟩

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
  · exact (show z.2 = ψ' z.1 from hz) ▸ hlow z.1
  · exact (show z.2 = ψ' z.1 from hz) ▸ hup z.1
  · let : OrderBot (Icc 0 Real.pi) :=
      { bot := ⟨0, le_rfl, Real.pi_pos.le⟩, bot_le := fun y ↦ y.property.1 }
    rw [Filter.OrderBot.atBot_eq, Filter.comap_pure, Filter.tendsto_pure,
      Filter.eventually_principal]
    rintro ⟨θ, y⟩ rfl
    exact congrArg Prod.snd (T.closedBilliardHomeomorph_zero θ)

/-- The extension of the billiard ball map to the closed cylinder preserves the circle `δ = 0` and
its complement. -/
private theorem coe_closedBilliardHomeomorph_snd_eq_zero_iff (z : AddCircle ℓ × Icc 0 Real.pi) :
    ((T.closedBilliardHomeomorph z).2 : ℝ) = 0 ↔ (z.2 : ℝ) = 0 := by
  constructor <;> intro hz
  · have h1 : T.closedBilliardHomeomorph z = T.closedBilliardHomeomorph
        ((T.closedBilliardHomeomorph z).1, ⟨0, le_rfl, Real.pi_pos.le⟩) := by
      rw [T.closedBilliardHomeomorph_zero]
      exact Prod.ext rfl (Subtype.ext hz)
    exact congrArg (fun x ↦ (x.2 : ℝ)) (T.closedBilliardHomeomorph.injective h1)
  · have h1 : z = (z.1, ⟨0, le_rfl, Real.pi_pos.le⟩) := Prod.ext rfl (Subtype.ext hz)
    rw [h1, T.closedBilliardHomeomorph_zero]

/-- On the phase cylinder the billiard ball map agrees with its extension to the closed
cylinder. -/
private theorem billiardMap_coe_eq {z : AddCircle ℓ × Icc 0 Real.pi}
    (hz : (z.2 : ℝ) ∈ Ioo 0 Real.pi) : T.billiardMap (z.1, z.2) =
      ((T.closedBilliardHomeomorph z).1, ((T.closedBilliardHomeomorph z).2 : ℝ)) := by
  obtain ⟨θ, δ⟩ := z
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (prodMap_apply_coe_eq_of_lift (T.closedBilliardHomeomorph_coe s δ) (T.billiardMap_mk s hz)
    (T.closedBilliardLift_of_mem_Ioo s hz)).symm

/-- **The region below an invariant curve is invariant.** If the graph of a continuous function
`ψ : AddCircle ℓ → (0, π)` is a rotational invariant curve of the billiard ball map, then the
billiard ball map maps the region `{0 < δ < ψ(s)}` onto itself. -/
theorem image_billiardMap_setOf_lt_graph (hψ : Continuous ψ)
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) :
    T.billiardMap '' {z | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} = {z | 0 < z.2 ∧ z.2 < (ψ z.1 : ℝ)} := by
  let H := T.closedBilliardHomeomorph
  let ψ' : AddCircle ℓ → Icc 0 Real.pi := fun θ ↦ ⟨ψ θ, Ioo_subset_Icc_self (ψ θ).property⟩
  have hside : H '' {z | z.2 < ψ' z.1} = {z | z.2 < ψ' z.1} := by
    refine T.image_closedBilliardHomeomorph_setOf_lt_graph (by fun_prop)
      (fun θ ↦ (ψ θ).property) ?_
    convert T.isRotationalInvariantCurve_closedBilliardHomeomorph
      (by rintro ⟨θ, δ⟩ (rfl : δ = ψ θ); exact ⟨mem_univ _, (ψ θ).property⟩) hC using 1
    ext z
    exact Subtype.ext_iff
  refine Subset.antisymm ?_ fun ⟨θ, δ⟩ ⟨hδ0, hδ⟩ ↦ ?_
  · rintro _ ⟨⟨θ, δ⟩, ⟨hδ0, hδ⟩, rfl⟩
    have hδI : δ ∈ Ioo 0 Real.pi := ⟨hδ0, hδ.trans (ψ θ).property.2⟩
    let z : AddCircle ℓ × Icc 0 Real.pi := (θ, ⟨δ, Ioo_subset_Icc_self hδI⟩)
    rw [T.billiardMap_coe_eq (z := z) hδI]
    exact ⟨(H z).2.property.1.lt_of_ne fun h ↦
        hδ0.ne' ((T.coe_closedBilliardHomeomorph_snd_eq_zero_iff z).1 h.symm),
      hside.subset (mem_image_of_mem H (show z.2 < ψ' z.1 from hδ))⟩
  · obtain ⟨z, hz, hHz⟩ := hside.superset
      (show ((θ, ⟨δ, hδ0.le, (hδ.trans (ψ θ).property.2).le⟩) : AddCircle ℓ × Icc 0 Real.pi) ∈
        {z | z.2 < ψ' z.1} from hδ)
    have hz0 : 0 < (z.2 : ℝ) := z.2.property.1.lt_of_ne fun h ↦ hδ0.ne' <| by
      have h1 := (T.coe_closedBilliardHomeomorph_snd_eq_zero_iff z).2 h.symm
      rwa [show T.closedBilliardHomeomorph z = _ from hHz] at h1
    have hz1 : (z.2 : ℝ) < ψ z.1 := hz
    refine ⟨(z.1, z.2), ⟨hz0, hz1⟩, ?_⟩
    rw [T.billiardMap_coe_eq ⟨hz0, hz1.trans (ψ z.1).property.2⟩,
      show T.closedBilliardHomeomorph z = _ from hHz]

/-- **The region below an invariant curve, together with the curve, is invariant**: the billiard
ball map maps `{0 < δ ≤ ψ(s)}` onto itself. -/
theorem image_billiardMap_setOf_le_graph (hψ : Continuous ψ)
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
  rw [h, image_union, T.image_billiardMap_setOf_lt_graph hψ hC, hC.image_eq]

/-- **The region between two invariant curves is invariant.** If the graphs of two continuous
functions `ψ₁, ψ₂ : AddCircle ℓ → (0, π)` are rotational invariant curves of the billiard ball map,
then the billiard ball map maps the region `{ψ₁(s) < δ < ψ₂(s)}` onto itself. -/
theorem image_billiardMap_setOf_graph_lt_lt_graph (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    (hC₁ : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ₁ z.1 : ℝ)})
    (hC₂ : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ₂ z.1 : ℝ)}) :
    T.billiardMap '' {z | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} =
      {z | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} := by
  have h : {z : AddCircle ℓ × ℝ | (ψ₁ z.1 : ℝ) < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} =
      {z | 0 < z.2 ∧ z.2 < (ψ₂ z.1 : ℝ)} \ {z | 0 < z.2 ∧ z.2 ≤ (ψ₁ z.1 : ℝ)} := by
    ext z
    have := (ψ₁ z.1).property.1
    simp only [mem_ofPred_eq, mem_sdiff, not_and, not_le]
    exact ⟨fun h ↦ ⟨⟨this.trans h.1, h.2⟩, fun _ ↦ h.1⟩, fun h ↦ ⟨h.2 h.1.1, h.1.2⟩⟩
  rw [h]
  exact T.image_billiardMap_sdiff (fun z hz ↦ ⟨mem_univ _, hz.1, hz.2.trans (ψ₂ z.1).property.2⟩)
    (fun z hz ↦ ⟨mem_univ _, hz.1, hz.2.trans_lt (ψ₁ z.1).property.2⟩)
    (T.image_billiardMap_setOf_lt_graph hψ₂ hC₂) (T.image_billiardMap_setOf_le_graph hψ₁ hC₁)

/-- **The region above an invariant curve is invariant**: the billiard ball map maps
`{ψ(s) < δ < π}` onto itself. -/
theorem image_billiardMap_setOf_graph_lt (hψ : Continuous ψ)
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) :
    T.billiardMap '' {z | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} =
      {z | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} := by
  have h : {z : AddCircle ℓ × ℝ | (ψ z.1 : ℝ) < z.2 ∧ z.2 < Real.pi} =
      univ ×ˢ Ioo 0 Real.pi \ {z | 0 < z.2 ∧ z.2 ≤ (ψ z.1 : ℝ)} := by
    ext z
    have := (ψ z.1).property.1
    simp only [mem_ofPred_eq, mem_sdiff, mem_prod, mem_univ, true_and, mem_Ioo, not_and, not_le]
    exact ⟨fun h ↦ ⟨⟨this.trans h.1, h.2⟩, fun _ ↦ h.1⟩, fun h ↦ ⟨h.2 h.1.1, h.1.2⟩⟩
  rw [h]
  exact T.image_billiardMap_sdiff Subset.rfl
    (fun z hz ↦ ⟨mem_univ _, hz.1, hz.2.trans_lt (ψ z.1).property.2⟩)
    T.image_billiardMap_univ_prod_Ioo (T.image_billiardMap_setOf_le_graph hψ hC)

end TauCeti.ConvexTable
