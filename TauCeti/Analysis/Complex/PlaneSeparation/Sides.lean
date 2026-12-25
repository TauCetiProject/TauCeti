/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Topology.JordanCurve.Sides
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# The plane has Jordan separation

By the Jordan curve theorem, the inside `filledHull C \ C` and the outside `(filledHull C)ᶜ` of a
Jordan curve `C ⊆ ℂ` are open, cover the complement of `C`, and both have frontier `C`. So they are
a pair of sides of `C` (`TauCeti.IsJordanCurve.isSidePair_filledHull`), and `ℂ` has Jordan
separation. A linear homeomorphism carries this to every real normed space of dimension two
(`TauCeti.hasJordanSeparation_of_finrank_eq_two`), in particular to the Euclidean plane, and then
to all their open subsets (`IsOpen.hasJordanSeparation`).

## Main results

* `TauCeti.IsJordanCurve.isSidePair_filledHull`: the inside and the outside of a Jordan curve in
  `ℂ` are a pair of sides.
* `TauCeti.IsJordanCurve.natCard_connectedComponents_compl_eq_two`: **the Jordan curve theorem**,
  the complement of a Jordan curve in the plane has exactly two connected components.
* `TauCeti.instHasJordanSeparationComplex`: `ℂ` has Jordan separation.
* `TauCeti.hasJordanSeparation_of_finrank_eq_two`: every two-dimensional real normed space has
  Jordan separation.
* `TauCeti.instHasJordanSeparationEuclideanSpace`: the Euclidean plane has Jordan
  separation.
-/

public section

open Module Set

namespace TauCeti

/-- **The inside and the outside of a Jordan curve are a pair of sides.** For a Jordan curve
`C ⊆ ℂ`, the inside `filledHull C \ C` and the outside `(filledHull C)ᶜ` are disjoint open sets
covering `Cᶜ`, each with the whole curve in its closure. -/
theorem IsJordanCurve.isSidePair_filledHull {C : Set ℂ} (hC : IsJordanCurve C) :
    IsSidePair C (filledHull C \ C) (filledHull C)ᶜ where
  isOpen_left := hC.interior_filledHull ▸ isOpen_interior
  isOpen_right := (hC.closure_filledHull_sdiff ▸ isClosed_closure).isOpen_compl
  disjoint := disjoint_compl_right.mono_left sdiff_subset
  union_eq := by
    ext z
    have hz : z ∈ C → z ∈ filledHull C := fun h ↦ subset_filledHull h
    simp only [mem_union, mem_sdiff, mem_compl_iff]
    tauto
  subset_closure_left := by
    rw [hC.closure_filledHull_sdiff]
    exact subset_filledHull
  subset_closure_right := by
    rw [hC.closure_compl_filledHull]
    exact fun _ hx hx' ↦ hx'.2 hx

/-- **The Jordan curve theorem.** The complement of a Jordan curve in the plane has exactly two
connected components: by `TauCeti.IsJordanCurve.connectedComponentIn_eq_filledHull_sdiff_or_compl`
they are its inside `filledHull C \ C` and its unbounded outside `(filledHull C)ᶜ`. -/
theorem IsJordanCurve.natCard_connectedComponents_compl_eq_two {C : Set ℂ}
    (hC : IsJordanCurve C) : Nat.card (ConnectedComponents ↥Cᶜ) = 2 :=
  hC.isSidePair_filledHull.natCard_connectedComponents_compl_eq_two hC.isConnected_filledHull_sdiff
    (isConnected_compl_filledHull Complex.one_lt_rank_real_complex hC.isCompact.isBounded)

/-- **The plane `ℂ` has Jordan separation**, the sides of a Jordan curve being its inside and its
outside. -/
instance instHasJordanSeparationComplex : HasJordanSeparation ℂ where
  exists_isSidePair hC := ⟨_, _, hC.isSidePair_filledHull⟩

/-- **A real normed space of dimension two has Jordan separation**, being linearly homeomorphic
to `ℂ`. -/
theorem hasJordanSeparation_of_finrank_eq_two {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : finrank ℝ P = 2) : HasJordanSeparation P := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_eq_succ h
  exact (ContinuousLinearEquiv.ofFinrankEq (h.trans Complex.finrank_real_complex.symm)).toHomeomorph
    |>.hasJordanSeparation_iff |>.mpr inferInstance

/-- The Euclidean plane has Jordan separation. -/
instance instHasJordanSeparationEuclideanSpace :
    HasJordanSeparation (EuclideanSpace ℝ (Fin 2)) :=
  hasJordanSeparation_of_finrank_eq_two finrank_euclideanSpace_fin

end TauCeti
