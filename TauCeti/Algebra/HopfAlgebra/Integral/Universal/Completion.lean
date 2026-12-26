/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.Universal.Norm
public import TauCeti.Algebra.HopfAlgebra.UniversalCompletion

/-!
# Faithfulness of the universal completion for compact-type Hopf star algebras

The universal C*-completion contains a faithful copy of the algebraic core, since the
universal seminorm bounds the faithful Haar GNS representation.
-/

public section

namespace TauCeti.AlgebraicHaar

open TauCeti.CStarAlgebra

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A]

/-- The canonical map from a compact-type algebraic core into its universal completion is
injective. -/
theorem universalCompletion_of_injective (h : AlgebraicHaar A) :
    Function.Injective (UniversalCompletion.of h.bddAbove_representationSeminorms) :=
  (injective_iff_map_eq_zero _).mpr fun a ha =>
    (h.universalSeminorm_eq_zero_iff a).mp (by
      rw [← UniversalCompletion.norm_of h.bddAbove_representationSeminorms, ha, norm_zero])

end TauCeti.AlgebraicHaar
