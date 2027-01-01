/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Tangent spaces of sectorial intersections

At a common point of sectorial hypersurfaces let `H i` denote their tangent hyperplanes,
`C i` their characteristic vectors and `dI i` the differentials of the sectorial functions.
The diagonal pairing of the differentials with the characteristic vectors gives the expected
codimension. Orthogonality of the characteristic vectors separately gives coisotropy, even
without transversality. These are the pointwise statements behind Lemmas 12.1 and 12.4 of
Ganatra, Pardon and Shende, *Sectorial descent for wrapped Fukaya categories*.
-/

public section

open Module Submodule

namespace TauCeti.SymplecticForm

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ι → Submodule ℝ V} {C : ι → V}

/-- The sectorial differential conditions force the hyperplanes to meet transversely.
This dimension count does not require orthogonality between the characteristic lines. -/
theorem finrank_iInf_add_card_of_sectorial [Fintype ι] {dI : ι → Module.Dual ℝ V}
    (hC : ∀ i, ω.orthogonal (H i) = span ℝ {C i})
    (hdiag : ∀ i, dI i (C i) ≠ 0) (hoff : Pairwise fun i j ↦ dI i (C j) = 0) :
    finrank ℝ ↥(⨅ i, H i) + Fintype.card ι = finrank ℝ V := by
  have hlin := LinearIndependent.of_pairwise_dual_eq_zero_ne_zero C dI hoff hdiag
  rw [← finrank_span_eq_card hlin, ← orthogonal_iInf_eq_span_range hC]
  exact ω.finrank_add_finrank_orthogonal _

end TauCeti.SymplecticForm
