/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.Algebra.Module.GradedModule.Opposite

/-!
# The integer grading and augmentation of a symmetric algebra

The total-degree grading is extended by zero to negative integers, so that shifts of free
modules can be used in the Koszul resolution. For any spanning family, its linear generators
span the positive ideal of both the algebra and its ordinary opposite. The latter is the
ideal defining the regular right augmentation module.

-/

public noncomputable section

namespace TauCeti.SymmetricAlgebra

universe uk uV

section Grading

variable (k : Type uk) (V : Type uV) [CommSemiring k] [AddCommMonoid V] [Module k V]

local notation "S" => _root_.SymmetricAlgebra k V
local notation "P" => homogeneousSubmodule k V

/-- Total degree, extended by zero in negative integer degrees. -/
abbrev integerPiece : ℤ → Submodule k S := Graded.extendByZero P

/-- In nonnegative degrees the integer grading agrees with the total-degree grading.
The generic `Graded.extendByZero_natCast` simp lemma already simplifies this abbreviation. -/
theorem integerPiece_natCast (n : ℕ) : integerPiece k V (n : ℤ) = P n :=
  Graded.extendByZero_natCast P n

/-- The total-degree decomposition with integer indices is an algebra grading. -/
instance integerGradedAlgebra : GradedAlgebra (integerPiece k V) :=
  Graded.gradedAlgebraExtendByZero P

/-- The bundled integer grading of the symmetric algebra. -/
abbrev internalGrading : InternalGrading k S ℤ :=
  ⟨integerPiece k V, DirectSum.Decomposition.isInternal _⟩

/-- A linear generator is homogeneous of integer degree one. -/
theorem ι_mem_integerPiece_one (v : V) :
    _root_.SymmetricAlgebra.ι k V v ∈ integerPiece k V 1 := by
  rw [← Nat.cast_one, integerPiece_natCast]
  exact ι_mem_homogeneousSubmodule k V v

end Grading

variable {k : Type uk} {V : Type uV} [CommRing k] [AddCommMonoid V] [Module k V]
    {I : Type*} (v : I → V) (hv : Submodule.span k (Set.range v) = ⊤)

local notation "S" => _root_.SymmetricAlgebra k V
local notation "P" => homogeneousSubmodule k V

include hv

/-- A spanning family of linear forms generates the positive ideal. -/
theorem gradedPositiveMulIdeal_integerPiece_eq_span_ι :
    gradedPositiveMulIdeal (integerPiece k V) 1 =
      Ideal.span (Set.range (_root_.SymmetricAlgebra.ι k V ∘ v)) := by
  apply le_antisymm
  · rw [gradedPositiveMulIdeal_le_iff]
    intro p hp x hx
    rw [mul_one, ← irrelevant_eq_span_ι v hv]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
    rw [integerPiece_natCast] at hx
    exact HomogeneousIdeal.mem_irrelevant_of_mem P (by exact_mod_cast hp) hx
  · apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    apply SetLike.mem_coe.mpr
    simpa only [mul_one, Function.comp_apply] using
      mul_mem_gradedPositiveMulIdeal (integerPiece k V) (e := 1) zero_lt_one
        (ι_mem_integerPiece_one k V (v i))

/-- The same generators, viewed in the ordinary opposite, generate the right augmentation ideal. -/
theorem gradedPositiveMulIdeal_opposite_eq_span_op_ι :
    gradedPositiveMulIdeal (internalGrading k V).opposite.piece 1 =
      Ideal.span (Set.range (MulOpposite.op ∘ _root_.SymmetricAlgebra.ι k V ∘ v)) := by
  let e : S ≃+* Sᵐᵒᵖ := RingEquiv.toOpposite S
  have hmap : Ideal.map e.toRingHom (gradedPositiveMulIdeal (integerPiece k V) 1) =
      Ideal.span (Set.range (MulOpposite.op ∘ _root_.SymmetricAlgebra.ι k V ∘ v)) := by
    rw [gradedPositiveMulIdeal_integerPiece_eq_span_ι v hv, Ideal.map_span, ← Set.range_comp]
    simp [e, Function.comp_def]
  apply le_antisymm
  · rw [gradedPositiveMulIdeal_le_iff]
    intro p hp x hx
    rw [mul_one, ← hmap]
    have h := mul_mem_gradedPositiveMulIdeal (integerPiece k V) (e := 1) hp
      ((internalGrading k V).mem_opposite_piece_iff p x |>.1 hx)
    have hx' : MulOpposite.unop x ∈ gradedPositiveMulIdeal (integerPiece k V) 1 := by
      simpa only [mul_one] using h
    exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).2
      ⟨MulOpposite.unop x, hx', by simp [e]⟩
  · apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    apply SetLike.mem_coe.mpr
    have hx : MulOpposite.op (_root_.SymmetricAlgebra.ι k V (v i)) ∈
        (internalGrading k V).opposite.piece 1 :=
      (internalGrading k V).op_mem_opposite_piece_iff 1 _ |>.2
        (ι_mem_integerPiece_one k V (v i))
    simpa only [mul_one, Function.comp_apply] using
      mul_mem_gradedPositiveMulIdeal (internalGrading k V).opposite.piece
        (e := 1) zero_lt_one hx

end TauCeti.SymmetricAlgebra
