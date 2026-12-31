/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.Universal.Norm
import TauCeti.Algebra.HopfAlgebra.Integral.Kac
public import TauCeti.Algebra.HopfAlgebra.UniversalCompletion

/-!
# Faithfulness of the universal completion for compact-type Hopf star algebras

The universal C*-completion contains a faithful copy of the algebraic core, since the
universal seminorm bounds the faithful Haar GNS representation. Thus a star-preserving extension
of the antipode detects the Kac property already on the core.
-/

public section

namespace TauCeti.AlgebraicHaar

open TauCeti.CStarAlgebra

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A]

/-- The canonical map from a compact-type algebraic core into its universal completion is
injective. -/
theorem universalCompletionOf_injective (h : AlgebraicHaar A) :
    Function.Injective (UniversalCompletion.of h.bddAbove_representationSeminorms) :=
  (injective_iff_map_eq_zero _).mpr fun a ha =>
    (h.universalSeminorm_eq_zero_iff a).mp (by
      rw [← UniversalCompletion.norm_of h.bddAbove_representationSeminorms, ha, norm_zero])

open UniversalCompletion MulOpposite

variable (h : AlgebraicHaar A)

local notation "U" => UniversalCompletion h.bddAbove_representationSeminorms
local notation "ι" => UniversalCompletion.of h.bddAbove_representationSeminorms

/-- The Haar functional is tracial exactly when the antipode extends to a star homomorphism
from the universal completion to its opposite. Such an extension is unique. -/
theorem trace_iff_existsUnique_universalAntipode :
    (∀ a b : A, h (a * b) = h (b * a)) ↔
      ∃! S : U →⋆ₐ[ℂ] Uᵐᵒᵖ, ∀ a : A, S (ι a) = op (ι (HopfAlgebra.antipode ℂ a)) := by
  rw [haar_trace_iff_antipode_involutive]
  constructor
  · intro hS
    refine ⟨(universalAntipode _ hS).toStarAlgHom, universalAntipode_of _ hS, ?_⟩
    intro S hS'
    exact hom_ext _ fun a => (hS' a).trans (universalAntipode_of _ hS a).symm
  · rintro ⟨S, hS, -⟩
    apply HopfAlgebra.antipode_star_iff_involutive.mp
    intro a
    apply h.universalCompletionOf_injective
    apply op_injective
    rw [← hS (star a)]
    simp only [StarHomClass.map_star, hS, op_star]

end TauCeti.AlgebraicHaar
