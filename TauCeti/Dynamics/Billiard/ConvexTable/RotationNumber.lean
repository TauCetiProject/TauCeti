/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.RotationalInvariantCurve
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.Billiard.RotationNumber
import TauCeti.Dynamics.Billiard.ConvexTable.Comparison
import TauCeti.Dynamics.Billiard.ConvexTable.RotationalInvariantCurve

/-!
# Rotation numbers of the rotational invariant curves of a convex billiard

Let `γ` be a convex table of perimeter `ℓ` and let `χ = T.toStrictConvexBilliardTable` be the
underlying strictly convex table, whose billiard map acts in the coordinates `(s, v)`, `v = cos δ`.
The graph `{δ = ψ(s)}` of a continuous function `ψ : AddCircle ℓ → (0, π)` is mapped into itself by
the billiard ball map of `γ` exactly when `s ↦ cos ψ(s)` is an invariant graph of `χ`
(`TauCeti.ConvexTable.isInvariantGraph_cos_iff_mapsTo`). By Birkhoff's graph theorem every
rotational invariant curve of the billiard ball map is such a graph
(`TauCeti.ConvexTable.exists_isInvariantGraph_of_isRotationalInvariantCurve`), so the theory of
`TauCeti.StrictConvexBilliardTable.IsInvariantGraph` applies to it.

In particular, every rotational invariant curve `C` has a rotation number: a number `ρ ∈ (0, 1)`,
that of the invariant graph, such that the lifted orbit `(sₙ, δₙ)` of every point of `C` satisfies
`(sₙ - s₀) / (n ℓ) → ρ`
(`TauCeti.ConvexTable.exists_tendsto_of_isRotationalInvariantCurve`). As a limit, `ρ` depends only
on `C` and on the billiard lift.

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Chapitre I, 2.4.
-/

public section

open Function Set Filter Topology

namespace TauCeti.ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- **Invariant graphs in the coordinates `(s, δ)` and `(s, cos δ)`.** For a continuous function
`ψ : AddCircle ℓ → (0, π)`, the function `s ↦ cos ψ(s)` is an invariant graph of the underlying
strictly convex table exactly when the billiard ball map sends the graph `{δ = ψ(s)}` into
itself. -/
theorem isInvariantGraph_cos_iff_mapsTo {ψ : AddCircle ℓ → Ioo 0 Real.pi} (hψ : Continuous ψ) :
    T.toStrictConvexBilliardTable.IsInvariantGraph (fun s ↦ Real.cos (ψ (s : AddCircle ℓ))) ↔
      MapsTo T.billiardMap {z | z.2 = (ψ z.1 : ℝ)} {z | z.2 = (ψ z.1 : ℝ)} := by
  -- The invariance equation at `s` reads the same in both coordinates, as `cos` is injective.
  have key (s : ℝ) : T.toStrictConvexBilliardTable.nextTangential s (Real.cos (ψ s)) =
      Real.cos (ψ (T.toStrictConvexBilliardTable.nextParam s (Real.cos (ψ s)) : AddCircle ℓ)) ↔
        (T.billiardLift (s, ψ s)).2 = ψ (T.billiardLift (s, ψ s)).1 := by
    have hs := (ψ s).property
    rw [← T.exitParam_eq_nextParam hs, ← T.billiardLift_fst hs, ← T.cos_billiardLift_snd hs]
    exact Real.injOn_cos.eq_iff (Ioo_subset_Icc_self (T.billiardLift_snd_mem_Ioo hs))
      (Ioo_subset_Icc_self (ψ _).property)
  rw [T.mapsTo_billiardMap_graph_iff]
  refine ⟨fun h s ↦ (key s).1 (h.nextTangential_eq s), fun h ↦ ⟨?_, fun s ↦ ?_, fun s ↦
    Real.mapsTo_cos_Ioo (ψ s).property, fun s ↦ (key s).2 (h s)⟩⟩
  · exact Real.continuous_cos.comp
      (continuous_subtypeVal.comp (hψ.comp (AddCircle.continuous_mk' ℓ)))
  · rw [toStrictConvexBilliardTable_period, AddCircle.coe_add_period]

/-- **Rotational invariant curves are invariant graphs.** Every rotational invariant curve of the
billiard ball map of a convex table in the phase cylinder `AddCircle ℓ × (0, π)` is the graph
`{δ = ψ(s)}` of a continuous function `ψ` such that `s ↦ cos ψ(s)` is an invariant graph of the
underlying strictly convex table. -/
theorem exists_isInvariantGraph_of_isRotationalInvariantCurve {C : Set (AddCircle ℓ × ℝ)}
    (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi) (hC : IsRotationalInvariantCurve T.billiardMap C) :
    ∃ ψ : C(AddCircle ℓ, Ioo 0 Real.pi), C = {z | z.2 = (ψ z.1 : ℝ)} ∧
      T.toStrictConvexBilliardTable.IsInvariantGraph
        fun s ↦ Real.cos (ψ (s : AddCircle ℓ)) := by
  obtain ⟨ψ, rfl⟩ := T.exists_eq_graph_of_isRotationalInvariantCurve hCA hC
  exact ⟨ψ, rfl, (T.isInvariantGraph_cos_iff_mapsTo ψ.continuous).2
    (mapsTo_iff_image_subset.2 hC.image_eq.subset)⟩

/-- Let `s ↦ cos ψ(s)` be an invariant graph of the underlying strictly convex table. Then the
iterates `(sₙ, δₙ)` of a state `(s, ψ(s))` under the billiard lift satisfy
`(sₙ - s) / (n ℓ) → ρ`, where `ρ` is the rotation number of the invariant graph. -/
theorem tendsto_iterate_billiardLift_rotationNumber {ψ : AddCircle ℓ → Ioo 0 Real.pi}
    (h : T.toStrictConvexBilliardTable.IsInvariantGraph fun s ↦ Real.cos (ψ (s : AddCircle ℓ)))
    (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((T.billiardLift^[n] (s, ψ s)).1 - s) / (n * ℓ)) atTop
      (𝓝 h.rotationNumber) := by
  refine (h.tendsto_rotationNumber s).congr fun n ↦ ?_
  have hn := congrArg Prod.fst (T.prodMap_cos_iterate_billiardLift (p := (s, ψ s)) (ψ s).property n)
  rw [Prod.map_fst, id_eq, Prod.map_apply, id_eq] at hn
  rw [hn, toStrictConvexBilliardTable_period]

/-- **The rotation number of a rotational invariant curve.** For a rotational invariant curve
`C` of the billiard ball map of a convex table in the phase cylinder `AddCircle ℓ × (0, π)`, there
is a number `ρ ∈ (0, 1)` such that the iterates `(sₙ, δₙ)` of every state `(s, δ)` over `C` under
the billiard lift satisfy `(sₙ - s) / (n ℓ) → ρ`. The table may be of class `C¹` only. -/
theorem exists_tendsto_of_isRotationalInvariantCurve {C : Set (AddCircle ℓ × ℝ)}
    (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi) (hC : IsRotationalInvariantCurve T.billiardMap C) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (s δ : ℝ), ((s : AddCircle ℓ), δ) ∈ C →
      Tendsto (fun n : ℕ ↦ ((T.billiardLift^[n] (s, δ)).1 - s) / (n * ℓ)) atTop (𝓝 ρ) := by
  obtain ⟨ψ, rfl, hψ⟩ := T.exists_isInvariantGraph_of_isRotationalInvariantCurve hCA hC
  refine ⟨hψ.rotationNumber, hψ.rotationNumber_mem_Ioo, ?_⟩
  rintro s δ hδ
  obtain rfl : δ = ψ s := hδ
  exact T.tendsto_iterate_billiardLift_rotationNumber hψ s

end TauCeti.ConvexTable
