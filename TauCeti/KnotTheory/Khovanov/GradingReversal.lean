/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Reverse
public import TauCeti.KnotTheory.Khovanov.QuantumGrading

/-!
# Opposite grading conventions for the Khovanov Frobenius algebra

The positive convention assigns degrees `0, 2` to `1, X` in the dual numbers.
Reversing it gives the unshifted Khovanov algebra, with degrees `0, -2`.
The positive-convention circle is shifted by `{-1}`; its reversal is exactly
the native quantum circle, in which `1, X` have degrees `1, -1`.

These are equalities of internal gradings on the same dual-number algebra.
Thus they retain the chosen multiplication, unit, coproduct and trace, with
their degrees negated by `LinearMap.isHomogeneous_reverse_iff`. Reversal
commutes with tensors and coefficient change. The coefficient comparison below
uses the existing algebra and coalgebra equivalence, rather than a new choice
of Frobenius structure.

Our internal `shift c` has piece `G.piece (p+c)`, and so represents the shift
`{-c}`. The two circle conventions follow D. Bar-Natan, *Khovanov's homology
for tangles and cobordisms*, arXiv:math/0410495v2, Definition 7.1 and
Proposition 7.2.
-/

public section

noncomputable section

namespace TauCeti.Khovanov

open DualNumber TrivSqZeroExt
open scoped TensorProduct

variable (R : Type*) [CommRing R]

/-- Reversing the positive degree-two algebra grading gives the algebra underlying
the quantum circle before its circle shift. -/
@[simp] theorem reverse_dualNumberIntegerInternalGrading :
    (dualNumberIntegerInternalGrading R).reverse = (quantumGrading R).shift 1 := by
  ext p x
  rw [InternalGrading.reverse_piece, dualNumberIntegerInternalGrading_piece,
    InternalGrading.shift_piece]
  by_cases h0 : p = 0
  · subst p
    simp only [neg_zero, zero_add]
    have h := dualNumberIntegerGrade_ofNat R 0
    norm_num at h
    rw [h]
    simp
  by_cases h2 : p = -2
  · subst p
    simp only [neg_neg]
    have h := dualNumberIntegerGrade_ofNat R 2
    norm_num at h
    rw [h]
    simp [mem_quantumGrading_piece_iff]
  rw [dualNumberIntegerGrade_eq_bot R (by omega) (by omega),
    quantumGrading_piece_eq_bot (by omega) (by omega)]

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The chosen scalar-extension equivalence of dual-number Frobenius algebras preserves
the quantum grading, for any coefficient homomorphism. -/
theorem isHomogeneous_baseChangeCoalgEquiv :
    LinearMap.IsHomogeneous (baseChangeCoalgEquiv R S).toLinearMap
      ((quantumGrading R).baseChange S).piece (quantumGrading S).piece 0 := by
  refine LinearMap.isHomogeneous_def.mpr fun p z hz ↦ ?_
  rw [add_zero]
  have hle : ((quantumGrading R).piece p).baseChange S ≤
      ((quantumGrading S).piece p).comap (baseChangeCoalgEquiv R S).toLinearMap := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro x hx
    simp only [Submodule.mem_comap]
    have hx' := mem_quantumGrading_piece_iff.mp hx
    -- The coalgebra equivalence and its linear map have the same underlying function.
    change (baseChangeCoalgEquiv R S) (1 ⊗ₜ[R] x) ∈ (quantumGrading S).piece p
    rw [coe_baseChangeCoalgEquiv, mem_quantumGrading_piece_iff]
    simp only [dualNumberAlgebraTensorAlgEquiv_tmul_fst,
      dualNumberAlgebraTensorAlgEquiv_tmul_snd, one_mul]
    exact ⟨fun h ↦ hx'.1 (fun hx0 ↦ h (by simp [hx0])),
      fun h ↦ hx'.2 (fun hx0 ↦ h (by simp [hx0]))⟩
  exact hle (by simpa using hz)

/-- Scalar extension of the native quantum circle is its quantum circle over the new ring.
This uses the same map that preserves all four Frobenius structure maps. -/
theorem quantumGrading_baseChange_map :
    ((quantumGrading R).baseChange S).map (baseChangeCoalgEquiv R S).toLinearEquiv =
      quantumGrading S := by
  ext p y
  rw [InternalGrading.mem_map_piece_iff]
  have he : LinearMap.IsHomogeneous (baseChangeCoalgEquiv R S).toLinearEquiv.toLinearMap
      ((quantumGrading R).baseChange S).piece (quantumGrading S).piece 0 :=
    isHomogeneous_baseChangeCoalgEquiv R S
  simpa using (he.linearEquiv_mem_piece_iff p ((baseChangeCoalgEquiv R S).symm y)).symm

/-- Reversing the positive circle convention commutes with the actual Frobenius
scalar-extension comparison, including in positive characteristic. -/
theorem reverse_circle_baseChange_map :
    ((((dualNumberIntegerInternalGrading R).shift 1).baseChange S).reverse).map
        (baseChangeCoalgEquiv R S).toLinearEquiv = quantumGrading S := by
  simpa using quantumGrading_baseChange_map R S

end BaseChange

end TauCeti.Khovanov
