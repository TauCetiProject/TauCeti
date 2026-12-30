/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.BranchedCover.FiberCount
public import TauCeti.Topology.Triangulable.FiniteCWType
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture.Interior
import TauCeti.Data.Set.Restrict

/-!
# Topological Riemann–Hurwitz for surfaces

Deleting the marked values and their preimages from a branched cover of surfaces with common
weighted fibre count `d` gives an ordinary `d`-sheeted cover. When both surfaces and the punctured
base have finite CW type, each deleted interior point lowers the Euler characteristic by one.
The weighted fibre count then expresses the correction as the sum of the local degree defects
over the marked fibres.

This follows Tau Ceti's Euler characteristic argument for finite holomorphic maps (Apache 2.0).
[Native proof](https://github.com/TauCetiProject/TauCeti/blob/66a97bea044698a243b69e14ccddb6eb0f52fe4e/TauCeti/Analysis/Complex/RiemannSurface/Branch/EulerCharacteristic.lean#L129-L162)

In Wu Xiaobin's calculation for a holomorphic orbit projection, the local degree is the
stabilizer order (Apache 2.0).
[Holomorphic orbit projection calculation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Lemmas/HurwitzProofChain.lean#L916-L942)

## Main results

* `TauCeti.IsBranchedCover.riemannHurwitz` proves the formula for a specified common weighted
  fibre count and finite CW type hypotheses.
* `TauCeti.IsBranchedCover.exists_degree_and_riemannHurwitz_of_isTriangulable` obtains a positive
  degree and the formula when the source is compact and the base is connected and triangulable.
-/

public section

open Set
open scoped Manifold

universe u v

namespace TauCeti.IsBranchedCover

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {p : X → Y} {B : Finset Y} {e : X → ℕ}

/-- **Topological Riemann–Hurwitz.** For a branched cover of Hausdorff surfaces, possibly with
boundary, with constant weighted fibre count `d`, the Euler characteristic of the source is `d`
times that of the base minus the sum of the local degree defects over the marked fibres. Both
surfaces and the complement of the marked values in the base must have finite CW type. -/
theorem riemannHurwitz [T2Space X] [T2Space Y] [FiniteCWType X] [FiniteCWType Y]
    [FiniteCWType ↥(B : Set Y)ᶜ] (hp : IsBranchedCover p B e) {d : ℕ}
    (hd : ∀ y, ∑ x ∈ (hp.finite_fibers y).toFinset, e x = d) :
    eulerChar X = (d : ℤ) * eulerChar Y - ∑ᶠ x ∈ p ⁻¹' (B : Set Y), ((e x : ℤ) - 1) := by
  have hfin (y : ↥(B : Set Y)ᶜ) : Finite ↥(((B : Set Y)ᶜ).restrictPreimage p ⁻¹' {y}) := by
    apply Set.Finite.to_subtype
    rw [Set.finite_preimage_restrictPreimage_iff, Set.image_singleton]
    exact hp.finite_fibers y
  have : FiniteCWType ↥(p ⁻¹' (B : Set Y))ᶜ := hp.covering_off_branch.finiteCWType hfin
  have hcover : eulerChar ↥(p ⁻¹' (B : Set Y))ᶜ = d * eulerChar ↥(B : Set Y)ᶜ :=
    eulerChar_eq_mul_of_isCoveringMap hp.covering_off_branch hfin
      fun y ↦ hp.natCard_fiber_covering_off_branch y (hd y)
  have hX := eulerChar_compl_of_finite_subset_interior (𝓡∂ 2)
    hp.finite_preimage hp.preimage_subset_interior
  have hY := eulerChar_compl_of_finite_subset_interior (𝓡∂ 2)
    B.finite_toSet hp.branch_values_interior
  simp only [finrank_euclideanSpace_fin, neg_one_sq, one_mul] at hX hY
  have hcount := hp.ncard_preimage_add_finsum_localDegree_sub_one B.finite_toSet fun y _ ↦ hd y
  linear_combination hcover + hcount - hX + (d : ℤ) * hY

/-- A branched cover from a compact Hausdorff surface of finite CW type to a connected triangulable
surface has a positive common weighted degree and satisfies topological Riemann–Hurwitz. The
surfaces may have boundary. -/
theorem exists_degree_and_riemannHurwitz_of_isTriangulable [T2Space X] [CompactSpace X]
    [FiniteCWType X] [ConnectedSpace Y] (hp : IsBranchedCover p B e)
    (htri : IsTriangulable.{v} Y) :
    let _ := hp.surjective.compactSpace hp.continuous
    let _ := htri.finiteCWType
    ∃ d : ℕ, 0 < d ∧ (∀ y, ∑ x ∈ (hp.finite_fibers y).toFinset, e x = d) ∧
      eulerChar X = (d : ℤ) * eulerChar Y - ∑ᶠ x ∈ p ⁻¹' (B : Set Y), ((e x : ℤ) - 1) := by
  have := hp.surjective.compactSpace hp.continuous
  have : T2Space Y := by
    obtain ⟨_, _, ⟨h⟩⟩ := (isTriangulable_iff Y).mp htri
    exact h.t2Space
  have := htri.finiteCWType
  have := B.finite_toSet.finiteCWType_compl_of_isTriangulable htri
  obtain ⟨d, hdpos, hd⟩ := hp.exists_degree
  exact ⟨d, hdpos, hd, hp.riemannHurwitz hd⟩

end TauCeti.IsBranchedCover
