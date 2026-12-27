/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.GNS
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Norm

/-!
# The universal C*-norm of a Hopf star algebra of compact type

Unitary coefficients span a Hopf star algebra with an algebraic Haar functional. They act
contractively in every star representation and on the algebraic Haar GNS space. The bounded
Haar GNS representation is faithful, so the universal seminorm separates points.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, Lemma 3.1.
-/

public noncomputable section

namespace TauCeti.AlgebraicHaar

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A]

/-- The universal representation seminorms are bounded above on a compact-type Hopf star
algebra, so their supremum is finite and defines the universal C*-seminorm. -/
theorem bddAbove_representationSeminorms (h : AlgebraicHaar A) :
    BddAbove (CStarAlgebra.representationSeminorms A) := by
  apply CStarAlgebra.bddAbove_representationSeminorms
  intro a
  have ha : a ∈ Submodule.span ℂ (unitaryCoefficientSet A) := by
    rw [h.span_unitaryCoefficientSet_eq_top]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    exact ⟨1, fun _ _ _ _ π => π.norm_apply_le_one_of_mem_unitaryCoefficientSet ha⟩
  | zero => exact ⟨0, fun _ _ _ _ π => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, fun H _ _ _ π => by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hc H π) (hd H π))⟩
  | smul r a _ ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨‖r‖ * c, fun H _ _ _ π => by
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hc H π) (norm_nonneg _)⟩

/-- The universal seminorm of a compact-type Hopf star algebra separates points. -/
theorem universalSeminorm_eq_zero_iff (h : AlgebraicHaar A) (a : A) :
    CStarAlgebra.universalSeminorm A a = 0 ↔ a = 0 := by
  refine ⟨fun ha => h.gnsRepresentation_injective ?_, fun ha => by simp [ha]⟩
  rw [map_zero]
  have hn := CStarAlgebra.norm_le_universalSeminorm
    h.bddAbove_representationSeminorms h.gnsRepresentation a
  exact norm_le_zero_iff.mp (hn.trans_eq ha)

end TauCeti.AlgebraicHaar
