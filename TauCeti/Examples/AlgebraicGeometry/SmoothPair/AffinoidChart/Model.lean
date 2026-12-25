/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.SmoothPair.AffinoidChart.Model

/-!
# Coordinate boundary examples on closed polydiscs

The empty product, origin, and union of two axes test the model equations. On the bidisc
neither axis belongs to the complement, even away from their intersection.
-/

namespace TauCeti.SmoothPair

open Huber ValuationSpectrum

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

example : (modelAffinoidChart K 0 0 le_rfl).generator = 1 := by simp

example (n : ℕ) :
    (spaZeroLocus (Pair.powerBounded (restrictedMvPowerSeriesCompletion n K)).plus
      (modelBoundaryIdeal K n 0 (Nat.zero_le n)))ᶜ = Set.univ := by simp

example : (modelAffinoidChart K 1 1 le_rfl).generator = Pair.polydiscVar 1 K 0 := by simp

example : (modelAffinoidChart K 2 2 le_rfl).generator =
    Pair.polydiscVar 2 K 0 * Pair.polydiscVar 2 K 1 := by
  simp [Fin.prod_univ_two]

-- The full inverse image of the model complement is the complement in the chart.
example {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
    {S : Pair A} {I : Ideal A} (c : AffinoidChart K S I) :
    c.coord.spaComap ⁻¹' (spaZeroLocus _ (modelBoundaryIdeal K c.n c.r c.le))ᶜ =
      (spaZeroLocus S.plus I)ᶜ := by simp

variable [CompleteSpace K]

example : (Ideal.span {Pair.polydiscVar 2 K 0 * Pair.polydiscVar 2 K 1}).IsRadical := by
  simpa [modelBoundaryIdeal_def, Fin.prod_univ_two] using
    (isRadical_modelBoundaryIdeal (K := K) (n := 2) (hr := le_rfl))

example : (Pair.polydisc.closedPolydiscHomeomorph (K := K) 1).symm (normClassicalPoint ![0]) ∉
    (spaZeroLocus _ (modelBoundaryIdeal K 1 1 le_rfl))ᶜ := by
  simp

example : (Pair.polydisc.closedPolydiscHomeomorph (K := K) 1).symm (normClassicalPoint ![1]) ∈
    (spaZeroLocus _ (modelBoundaryIdeal K 1 1 le_rfl))ᶜ := by
  simp

example : (Pair.polydisc.closedPolydiscHomeomorph (K := K) 2).symm (normClassicalPoint ![0, 1]) ∉
    (spaZeroLocus _ (modelBoundaryIdeal K 2 2 le_rfl))ᶜ := by
  simp [Fin.forall_fin_two]

example : (Pair.polydisc.closedPolydiscHomeomorph (K := K) 2).symm (normClassicalPoint ![1, 0]) ∉
    (spaZeroLocus _ (modelBoundaryIdeal K 2 2 le_rfl))ᶜ := by
  simp [Fin.forall_fin_two]

example : (Pair.polydisc.closedPolydiscHomeomorph (K := K) 2).symm (normClassicalPoint ![1, 1]) ∈
    (spaZeroLocus _ (modelBoundaryIdeal K 2 2 le_rfl))ᶜ := by
  simp [Fin.forall_fin_two]

end TauCeti.SmoothPair
