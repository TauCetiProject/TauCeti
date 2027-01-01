/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.RepresentationTheory.Species.RankTwo.DivisionAlgebra

/-!
# Representation type of the complex and the quaternionic arrow

The arrow from the reals to the complex numbers has exactly four indecomposable representations.
In source–target order they have the dimensions `(1, 0)`, `(0, 1)`, `(1, 1)` and `(2, 1)`, and
their endomorphism rings are `ℝ`, `ℂ`, `ℝ` and `ℂ`. The arrow from an ordered field to its
quaternions has infinitely many.

## Reference

V. Dlab and C. M. Ringel, *Real subspaces of a quaternion vector space*, Canad. J. Math. 30 (1978),
§1, p. 1228.
-/

public section

open CategoryTheory CategoryTheory.Comma TauCeti.DimensionSequence TauCeti.Species.Arrow

namespace TauCeti.FieldSpecies

/-- The real–complex arrow has exactly four indecomposable representations. -/
theorem card_indecomposable_realComplex :
    Nat.card (((ofDivisionAlgebra ℝ ℂ).arrowAt false true).IndecomposableClasses
      ((finiteLeft_def _).mpr ((ofDivisionAlgebra ℝ ℂ).finiteLeft false true))) = 4 := by
  rw [card_indecomposable_ofDivisionAlgebra ℝ ℂ (by simp), Complex.finrank_real_complex,
    Nat.cast_ofNat, coxeterOrder_two]

/-- Every indecomposable representation of the real–complex arrow is `ℝ → 0`, `0 → ℂ`, the
inclusion `ℝ → ℂ` or the identity `ℂ → ℂ`, each read as a real-linear map into a complex space. -/
theorem nonempty_iso_realComplex {X : Comma ((ofDivisionAlgebra ℝ ℂ).tensor false true) (𝟭 _)}
    (hX : Indecomposable X) :
    Nonempty (X ≅ regularAtSource _) ∨ Nonempty (X ≅ atSink _ (FGModuleCat.of ℂ ℂ)) ∨
      Nonempty (X ≅ freeObj _) ∨ Nonempty (X ≅ mulObj ℝ ℂ) :=
  nonempty_iso_of_finrank_eq_two ℝ ℂ Complex.finrank_real_complex hX

/-- The endomorphism rings of the four indecomposable representations, in the order of
`nonempty_iso_realComplex`. Both fields are commutative, so the opposite rings can be omitted. -/
theorem nonempty_ringEquiv_end_realComplex :
    Nonempty (ℝ ≃+* End (regularAtSource ((ofDivisionAlgebra ℝ ℂ).tensor false true))) ∧
      Nonempty (ℂ ≃+* End (atSink ((ofDivisionAlgebra ℝ ℂ).tensor false true)
        (FGModuleCat.of ℂ ℂ))) ∧
      Nonempty (ℝ ≃+* End (freeObj ((ofDivisionAlgebra ℝ ℂ).tensor false true))) ∧
      Nonempty (ℂ ≃+* End (mulObj ℝ ℂ)) :=
  let S := ofDivisionAlgebra ℝ ℂ
  ⟨⟨(RingEquiv.toOpposite ℝ).trans (sourceEnd (D := S.D false) _)⟩,
    ⟨(RingEquiv.toOpposite ℂ).trans (sinkEnd (E := S.D true) _)⟩,
    ⟨(RingEquiv.toOpposite ℝ).trans (freeEnd (D := S.D false) _)⟩,
    ⟨(RingEquiv.toOpposite ℂ).trans (mulEnd ℝ ℂ)⟩⟩

/-- The arrow from an ordered field to its quaternions has infinitely many indecomposable
representations. -/
theorem infinite_indecomposable_quaternion (k : Type*) [Field k] [LinearOrder k]
    [IsStrictOrderedRing k] :
    Infinite (((ofDivisionAlgebra k (Quaternion k)).arrowAt false true).IndecomposableClasses
      ((finiteLeft_def _).mpr ((ofDivisionAlgebra k (Quaternion k)).finiteLeft false true))) := by
  rw [← not_finite_iff_infinite, finite_indecomposable_ofDivisionAlgebra_iff,
    Quaternion.finrank_eq_four]
  decide

end TauCeti.FieldSpecies
