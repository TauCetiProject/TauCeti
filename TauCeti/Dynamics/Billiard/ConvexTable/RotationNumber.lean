/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.RotationalInvariantCurve
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.Billiard.ConvexTable.MonotoneTwist
public import TauCeti.Dynamics.Billiard.RotationNumber
public import TauCeti.Dynamics.TwistMap.OpenStrip.RotationNumber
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

The curve is also an invariant graph of the billiard lift, a twist lift of the open strip
`ℝ × (0, π)`, so it has a rotation number
(`TauCeti.IsOpenStripInvariantGraph.rotationNumber`): a number `ρ ∈ (0, 1)` such that the lifted
orbit `(sₙ, δₙ)` of every point of the curve satisfies `(sₙ - s₀) / (n ℓ) → ρ`
(`TauCeti.ConvexTable.exists_tendsto_of_isRotationalInvariantCurve`). The invariant graph
`s ↦ cos ψ(s)` of `χ` has the same rotation number (`TauCeti.ConvexTable.rotationNumber_cos_eq`).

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

/-- **Rotation numbers in the coordinates `(s, δ)` and `(s, cos δ)`.** If `{δ = ψ(s)}` is an
invariant graph of the billiard lift and `s ↦ cos ψ(s)` is an invariant graph of the underlying
strictly convex table, then the two graphs have the same rotation number. -/
theorem rotationNumber_cos_eq {n : WithTop ℕ∞} (hn : n + 1 ≤ k) {ψ : ℝ → ℝ}
    (h : T.toStrictConvexBilliardTable.IsInvariantGraph fun s ↦ Real.cos (ψ s))
    (h' : IsOpenStripInvariantGraph ℓ (Ioo 0 Real.pi)
      (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph ψ) :
    h.rotationNumber =
      h'.rotationNumber (T.isOpenStripTwistLift_billiardLiftPartialDiffeomorph hn) := by
  rw [h.rotationNumber_def, h'.rotationNumber_def]
  refine congrArg _ (CircleDeg1Lift.ext fun x ↦ ?_)
  rw [h.circleLift_apply, h'.circleLift_apply, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
    coe_billiardLiftPartialDiffeomorph, StrictConvexBilliardTable.graphLift_def,
    toStrictConvexBilliardTable_period, T.billiardLift_fst (h'.mem _),
    T.exitParam_eq_nextParam (h'.mem _)]

/-- **The rotation number of a rotational invariant curve.** For a rotational invariant curve
`C` of the billiard ball map of a convex table in the phase cylinder `AddCircle ℓ × (0, π)`, there
is a number `ρ ∈ (0, 1)` such that the iterates `(sₙ, δₙ)` of every state `(s, δ)` over `C` under
the billiard lift satisfy `(sₙ - s) / (n ℓ) → ρ`. The table may be of class `C¹` only. -/
theorem exists_tendsto_of_isRotationalInvariantCurve {C : Set (AddCircle ℓ × ℝ)}
    (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi) (hC : IsRotationalInvariantCurve T.billiardMap C) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (s δ : ℝ), ((s : AddCircle ℓ), δ) ∈ C →
      Tendsto (fun n : ℕ ↦ ((T.billiardLift^[n] (s, δ)).1 - s) / (n * ℓ)) atTop (𝓝 ρ) := by
  obtain ⟨ψ, rfl⟩ := T.exists_eq_graph_of_isRotationalInvariantCurve hCA hC
  -- The billiard lift is a twist lift of the open strip, also for a table of class `C¹`.
  have hn : (0 : WithTop ℕ∞) + 1 ≤ k := by simpa using WithTop.coe_le_coe.2 T.one_le
  have hF := T.isOpenStripTwistLift_billiardLiftPartialDiffeomorph hn
  have hFT : ⇑(T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph = T.billiardLift := by
    rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph]
  have h : IsOpenStripInvariantGraph ℓ (Ioo 0 Real.pi)
      (T.billiardLiftPartialDiffeomorph hn).toOpenPartialHomeomorph
      fun s ↦ ψ (s : AddCircle ℓ) :=
    (isOpenStripInvariantGraph_iff_mapsTo ψ.continuous fun s ↦ by
      rw [hFT, T.billiardMap_mk s (ψ s).property]).2
      (mapsTo_iff_image_subset.2 hC.image_eq.subset)
  refine ⟨h.rotationNumber hF, ?_, ?_⟩
  · simpa using (h.rotationNumber_mem_Ioo_iff hF (m := 0) (n := 1)).2 fun s ↦ by
      simpa [hFT] using T.billiardLift_fst_mem_Ioo (s := s) (ψ s).property
  · rintro s δ hδ
    obtain rfl : δ = ψ s := hδ
    simpa only [hFT] using h.tendsto_rotationNumber hF s

end TauCeti.ConvexTable
