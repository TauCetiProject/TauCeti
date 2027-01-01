/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Annulus.RotationalInvariantCurve
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedCylinder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Dynamics.Annulus.GraphTheorem
import TauCeti.Dynamics.Billiard.ConvexTable.MonotoneTwist
import TauCeti.Dynamics.Billiard.ConvexTable.NonwanderingSet
import TauCeti.Dynamics.Billiard.ConvexTable.TwistLift

/-!
# Rotational invariant curves of convex billiards are graphs

Let `γ` be a convex table of perimeter `ℓ`, of class `C^k` for some `k ≥ 1`, and let `C` be a
rotational invariant curve (`TauCeti.IsRotationalInvariantCurve`) of its billiard ball map
`T(s, δ) = (s₁, δ₁)` in the phase cylinder `AddCircle ℓ × (0, π)`, for example the curve of the
tangent lines of a convex caustic. Birkhoff's theorem says that `C` is the graph `{δ = ψ(s)}` of a
continuous function `ψ` (`TauCeti.ConvexTable.exists_eq_graph_of_isRotationalInvariantCurve`), which
is Lipschitz if `k ≥ 2` (`TauCeti.ConvexTable.exists_lipschitzWith_of_isRotationalInvariantCurve`).
So any function whose graph is a rotational invariant curve is continuous
(`TauCeti.ConvexTable.continuous_of_isRotationalInvariantCurve_graph`).
In the coordinates `(s, cos δ)` the curve is then the graph of a Lipschitz function too
(`TauCeti.ConvexTable.exists_lipschitzWith_image_cos_eq_graph_of_isRotationalInvariantCurve`).

The theorems follow from the graph theorem for twist maps of the closed annulus
(`TauCeti.IsRotationalInvariantCurve.exists_continuousMap_Ioo_eq_graph`), applied to the extension
of `T` to the closed cylinder `AddCircle ℓ × [0, π]`: its lift is a twist lift
(`TauCeti.ConvexTable.isTwistLift_closedBilliardLift`), it has no wandering points
(`TauCeti.ConvexTable.nonwanderingSet_closedBilliardHomeomorph`), and for `k ≥ 2` the lift is a
monotone twist map of the open strip
(`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLiftPartialDiffeomorph`).

## References

* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Vol. 1,
  Astérisque 103-104, 1983, Chapitre I, 2.2 and 5.2.
* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 3.
-/

public section

open Function Set Topology
open scoped NNReal

namespace TauCeti.ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {C : Set (AddCircle ℓ × ℝ)}

/-- A rotational invariant curve of the billiard ball map in the phase cylinder is a rotational
invariant curve of its extension to the closed cylinder
(`TauCeti.ConvexTable.closedBilliardHomeomorph`). -/
theorem isRotationalInvariantCurve_closedBilliardHomeomorph
    (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi) (hC : IsRotationalInvariantCurve T.billiardMap C) :
    IsRotationalInvariantCurve T.closedBilliardHomeomorph
      (Prod.map id ((↑) : Icc 0 Real.pi → ℝ) ⁻¹' C) := by
  have himg : Prod.map id ((↑) : Icc 0 Real.pi → ℝ) '' (Prod.map id (↑) ⁻¹' C) = C :=
    image_preimage_eq_of_subset fun z hz ↦ ⟨(z.1, ⟨z.2, Ioo_subset_Icc_self (hCA hz).2⟩), rfl⟩
  refine .of_image (.prodMap .id .subtypeVal) ?_ (himg.symm ▸ hC)
  exact fun z hz ↦ (T.billiardMap_eq_closedBilliardHomeomorph (hCA hz).2).symm

omit [Fact (0 < ℓ)] in
/-- A curve in the open cylinder is a graph if its trace in the closed cylinder is one. -/
private theorem eq_graph_of_preimage_eq_graph (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi)
    {ψ : AddCircle ℓ → Ioo 0 Real.pi}
    (h : Prod.map id ((↑) : Icc 0 Real.pi → ℝ) ⁻¹' C = {z | (z.2 : ℝ) = ψ z.1}) :
    C = {z | z.2 = (ψ z.1 : ℝ)} := by
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · exact (Set.ext_iff.1 h (z.1, ⟨z.2, Ioo_subset_Icc_self (hCA hz).2⟩)).1 hz
  · exact (Set.ext_iff.1 h (z.1, ⟨z.2, hz ▸ Ioo_subset_Icc_self (ψ z.1).property⟩)).2 hz

/-- **Birkhoff's graph theorem for billiards.** Every rotational invariant curve of the billiard
ball map of a convex table in the phase cylinder `AddCircle ℓ × (0, π)` is the graph `{δ = ψ(s)}` of
a continuous function `ψ : AddCircle ℓ → (0, π)`. The table may be of class `C¹` only. -/
theorem exists_eq_graph_of_isRotationalInvariantCurve (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi)
    (hC : IsRotationalInvariantCurve T.billiardMap C) :
    ∃ ψ : C(AddCircle ℓ, Ioo 0 Real.pi), C = {z | z.2 = (ψ z.1 : ℝ)} := by
  obtain ⟨ψ, hψ⟩ := (T.isRotationalInvariantCurve_closedBilliardHomeomorph hCA
    hC).exists_continuousMap_Ioo_eq_graph (fun _ hz ↦ (hCA hz).2) (Fact.out : 0 < ℓ).ne'
    (.inl T.isTwistLift_closedBilliardLift) T.closedBilliardHomeomorph_coe
    fun z _ ↦ T.nonwanderingSet_closedBilliardHomeomorph ▸ mem_univ z
  exact ⟨ψ, eq_graph_of_preimage_eq_graph hCA hψ⟩

/-- A function `ψ : AddCircle ℓ → (0, π)` whose graph is a rotational invariant curve of the
billiard ball map is continuous. -/
theorem continuous_of_isRotationalInvariantCurve_graph {ψ : AddCircle ℓ → Ioo 0 Real.pi}
    (hC : IsRotationalInvariantCurve T.billiardMap {z | z.2 = (ψ z.1 : ℝ)}) : Continuous ψ := by
  obtain ⟨ψ', h⟩ := T.exists_eq_graph_of_isRotationalInvariantCurve
    (by rintro ⟨θ, δ⟩ (rfl : δ = ψ θ); exact ⟨mem_univ _, (ψ θ).property⟩) hC
  have hψ : ψ = ψ' := funext fun θ ↦ Subtype.ext ((Set.ext_iff.1 h (θ, ψ θ)).1 rfl)
  exact hψ ▸ ψ'.continuous

/-- **Rotational invariant curves of billiards are Lipschitz graphs.** For a convex table of class
`C^k`, `k ≥ 2`, every rotational invariant curve of the billiard ball map in the phase cylinder
`AddCircle ℓ × (0, π)` is the graph `{δ = ψ(s)}` of a Lipschitz function `ψ : AddCircle ℓ → (0, π)`
(Bialy–Mironov, Section 3). -/
theorem exists_lipschitzWith_of_isRotationalInvariantCurve (hk : 2 ≤ k)
    (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi) (hC : IsRotationalInvariantCurve T.billiardMap C) :
    ∃ (K : ℝ≥0) (ψ : AddCircle ℓ → Ioo 0 Real.pi), LipschitzWith K ψ ∧
      C = {z | z.2 = (ψ z.1 : ℝ)} := by
  have hn : (1 : WithTop ℕ∞) + 1 ≤ k := by
    simpa [one_add_one_eq_two] using WithTop.coe_le_coe.2 hk
  obtain ⟨K, ψ, hK, hψ⟩ := (T.isRotationalInvariantCurve_closedBilliardHomeomorph hCA
    hC).exists_lipschitzWith_eq_graph (fun _ hz ↦ (hCA hz).2) T.isTwistLift_closedBilliardLift
    (T.isMonotoneTwistMap_billiardLiftPartialDiffeomorph hk hn) T.closedBilliardHomeomorph_coe
    (fun s _ hδ ↦ by
      rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, coe_billiardLiftPartialDiffeomorph]
      exact T.closedBilliardLift_of_mem_Ioo s hδ)
    fun z _ ↦ T.nonwanderingSet_closedBilliardHomeomorph ▸ mem_univ z
  exact ⟨K, ψ, hK, eq_graph_of_preimage_eq_graph hCA hψ⟩

/-- For a convex table of class `C^k`, `k ≥ 2`, every rotational invariant curve of the billiard
ball map in the phase cylinder is, in the coordinates `(s, v)` with `v = cos δ`, the graph of a
Lipschitz function `AddCircle ℓ → (-1, 1)` (Bialy–Mironov, Section 3). -/
theorem exists_lipschitzWith_image_cos_eq_graph_of_isRotationalInvariantCurve (hk : 2 ≤ k)
    (hCA : C ⊆ univ ×ˢ Ioo 0 Real.pi) (hC : IsRotationalInvariantCurve T.billiardMap C) :
    ∃ (K : ℝ≥0) (χ : AddCircle ℓ → Ioo (-1 : ℝ) 1), LipschitzWith K χ ∧
      Prod.map id Real.cos '' C = {z | z.2 = (χ z.1 : ℝ)} := by
  obtain ⟨K, ψ, hK, rfl⟩ := T.exists_lipschitzWith_of_isRotationalInvariantCurve hk hCA hC
  refine ⟨K, fun θ ↦ ⟨Real.cos (ψ θ), Real.mapsTo_cos_Ioo (ψ θ).property⟩, ?_, ?_⟩
  · have h := Real.lipschitzWith_cos.comp ((isometry_subtypeVal.lipschitzWith_iff K).2 hK)
    rw [one_mul] at h
    exact (isometry_subtypeVal.lipschitzWith_iff K).1 h
  · ext ⟨θ, v⟩
    exact ⟨by rintro ⟨⟨θ, δ⟩, hδ, h⟩; cases h; exact congrArg Real.cos hδ,
      fun h ↦ ⟨(θ, ψ θ), rfl, Prod.ext rfl h.symm⟩⟩

end TauCeti.ConvexTable
