/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Integral.CompactType
public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm
public import TauCeti.Analysis.StarAlgebra.GNS.UnitaryMatrix
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.StarAlgebra.GNS.Hopf

/-!
# The universal C*-norm of a Hopf star algebra of compact type

Unitary coefficients span a Hopf star algebra with an algebraic Haar functional. They act
contractively in every star representation and on the algebraic Haar GNS space. The bounded
Haar GNS representation is faithful, so the universal seminorm separates points.

## References

* E. Bédos, G. J. Murphy and L. Tuset, *Co-Amenability of Compact Quantum Groups*, Lemma 3.1.
-/

public noncomputable section

open TauCeti

namespace StarAlgHom

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Coalgebra ℂ A]

/-- Every unitary coefficient is a contraction under any unital star representation. -/
theorem norm_apply_le_one_of_mem_unitaryCoefficientSet {B : Type*} [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] B) {a : A} (ha : a ∈ unitaryCoefficientSet A) :
    ‖π a‖ ≤ 1 := by
  obtain ⟨n, ρ, hU, i, j, rfl⟩ := mem_unitaryCoefficientSet_iff.mp ha
  let := ρ
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  have hu := Matrix.map_mem_unitary π.toRingHom (fun a => StarHomClass.map_star π a) hU
  let U := CStarMatrix.ofMatrixStarAlgEquiv
    ((Comodule.coefficientMatrix (C := A) (Pi.basisFun ℂ (Fin n))).map π.toRingHom)
  have hv : U ∈ unitary (CStarMatrix (Fin n) (Fin n) B) :=
    Unitary.map_mem CStarMatrix.ofMatrixStarAlgEquiv hu
  have hentry : ‖U i j‖ ≤ 1 :=
    CStarMatrix.norm_entry_le_norm.trans (CStarRing.norm_le_one_of_mem_unitary hv)
  simpa [U, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv] using hentry

end StarAlgHom

namespace TauCeti.AlgebraicHaar

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [StarCoalgebra ℂ A]

/-- The universal representation seminorms are bounded above on a compact-type Hopf star
algebra. The bound comes from a finite linear combination of unitary coefficients. -/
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

variable (h : AlgebraicHaar A)

/-- Each core element acts continuously by left multiplication on the algebraic Haar GNS space. -/
theorem continuous_leftMul (a : A) :
    Continuous (h.toStarPositiveFunctional.leftMul a) := by
  let φ := h.toStarPositiveFunctional
  have hspan : Submodule.span ℂ (unitaryCoefficientSet A) ≤ φ.boundedSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨n, ρ, hU, i, j, rfl⟩ := mem_unitaryCoefficientSet_iff.mp hx
    let := ρ
    apply φ.mem_boundedSubalgebra.mpr
    apply AddMonoidHomClass.continuous_of_bound _ 1
    intro b
    simpa only [one_mul] using
      φ.norm_leftMul_matrix_apply_le (Unitary.star_mul_self_of_mem hU) i j b
  exact φ.mem_boundedSubalgebra.mp (hspan (by simp [h.span_unitaryCoefficientSet_eq_top]))

/-- The Haar GNS representation of the algebraic core by bounded operators. -/
def gnsRepresentation :
    A →⋆ₐ[ℂ] (h.toStarPositiveFunctional.HilbertGNS →L[ℂ] h.toStarPositiveFunctional.HilbertGNS) :=
  h.toStarPositiveFunctional.boundedRepresentation h.continuous_leftMul

/-- The Haar GNS representation acts by left multiplication on core vectors. -/
@[simp]
theorem gnsRepresentation_hilbertClassMap (a b : A) :
    h.gnsRepresentation a (h.toStarPositiveFunctional.hilbertClassMap b) =
      h.toStarPositiveFunctional.hilbertClassMap (a * b) :=
  h.toStarPositiveFunctional.boundedRepresentation_hilbertClassMap h.continuous_leftMul a b

/-- The bounded Haar GNS representation is faithful on the core. -/
theorem gnsRepresentation_injective : Function.Injective h.gnsRepresentation := by
  apply h.toStarPositiveFunctional.boundedRepresentation_injective_of_nullSubmodule_eq_bot
  exact h.toStarPositiveFunctional.nullSubmodule_eq_bot_of_isLeftInvariantIntegral
    (by simpa using h.isLeftInvariantIntegral) (by simpa using h.toLinearMap_ne_zero)

/-- The universal seminorm of a compact-type Hopf star algebra separates points. -/
theorem universalSeminorm_eq_zero_iff (h : AlgebraicHaar A) (a : A) :
    CStarAlgebra.universalSeminorm A a = 0 ↔ a = 0 := by
  refine ⟨fun ha => h.gnsRepresentation_injective ?_, fun ha => by simp [ha]⟩
  rw [map_zero]
  have hn := CStarAlgebra.norm_le_universalSeminorm
    h.bddAbove_representationSeminorms h.gnsRepresentation a
  exact norm_le_zero_iff.mp (hn.trans_eq ha)

end TauCeti.AlgebraicHaar
