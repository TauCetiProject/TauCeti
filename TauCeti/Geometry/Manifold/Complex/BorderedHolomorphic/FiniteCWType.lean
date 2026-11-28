/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.DefiningFunction
public import TauCeti.Geometry.Manifold.Morse.CWModel.RegularSublevel

/-!
# Finite CW type of compact bordered Riemann surfaces

The odd seam defining function on the Schottky double identifies one sheet with a closed
sublevel at a regular value. A compact bordered Riemann surface therefore has finite CW type,
by `TauCeti.FiniteCWType.of_regularSublevel` on its compact boundaryless double.
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [HasGroupoid M borderedHolomorphicGroupoid]

local notation "A" => (borderedInterior M : Set M)ᶜ

private theorem range_inr_eq_sublevel {g : SchottkyDouble M → ℝ}
    (hodd : ∀ z, g (DoubleAlong.swap A z) = -g z)
    (hzero : ∀ z, g z = 0 ↔ z ∈ DoubleAlong.inl A '' A)
    (hpos : ∀ x ∈ borderedInterior M, 0 < g (DoubleAlong.inl A x)) :
    range (DoubleAlong.inr A) = {z | g z ≤ 0} := by
  have hinr (x : M) : g (DoubleAlong.inr A x) = -g (DoubleAlong.inl A x) := by
    rw [← DoubleAlong.swap_inl, hodd]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change g (DoubleAlong.inr A x) ≤ 0
    rw [hinr]
    by_cases hx : x ∈ borderedInterior M
    · exact neg_nonpos.2 (hpos x hx).le
    · rw [(hzero _).2 ⟨x, hx, rfl⟩, neg_zero]
  · intro hz
    induction z using DoubleAlong.induction_on with
    | hl x =>
      have hx : x ∉ borderedInterior M := fun h ↦ (hpos x h).not_ge hz
      exact ⟨x, ((DoubleAlong.inl_eq_inr_iff A).2 ⟨rfl, hx⟩).symm⟩
    | hr x => exact mem_range_self x

variable [T2Space M] [CompactSpace M]

variable (M) in
/-- Every compact Hausdorff bordered Riemann surface is homotopy equivalent to a finite CW
complex. The result also covers the empty surface, empty boundary, and disconnected surfaces. -/
theorem FiniteCWType.of_borderedRiemannSurface : FiniteCWType M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact ClosedUpperHalfPlane M
  obtain ⟨g, hg, hodd, hzero, hpos, hderiv⟩ := SchottkyDouble.exists_odd_definingFunction (M := M)
  have hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0 :=
    isRegularValue_iff.2 fun z hz ↦ isRegularPoint_iff_mvfderiv_ne_zero.2
      (fun h ↦ (hderiv z ((hzero z).1 hz)).ne' (by rw [h]; rfl))
  have := FiniteCWType.of_regularSublevel hg hreg
  exact (((DoubleAlong.isEmbedding_inr A).toHomeomorph).trans
    (Homeomorph.setCongr (range_inr_eq_sublevel hodd hzero hpos))).finiteCWType

/-- Compact Hausdorff bordered Riemann surfaces have finite CW type. -/
instance (priority := 100) instFiniteCWTypeBorderedRiemannSurface : FiniteCWType M :=
  FiniteCWType.of_borderedRiemannSurface M

end TauCeti
