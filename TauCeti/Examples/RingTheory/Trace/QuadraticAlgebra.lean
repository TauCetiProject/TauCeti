/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Trace.QuadraticAlgebra

/-!
# Weighted trace signatures of `R[ε]` and `R[i]`

Over a real closed field `R`, the signature of the trace form of a finite-dimensional commutative
`R`-algebra `A` twisted by `h`, the quadratic form `x ↦ Tr (h x²)`, is the number of `R`-algebra
maps `φ : A → R` with `φ h > 0` minus the number with `φ h < 0`
(`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`). This file checks that count on two small
algebras, over any ordered field `R`, by the direct computation of
`TauCeti.RingTheory.Trace.QuadraticAlgebra`.

* The dual numbers `R[ε] = QuadraticAlgebra R 0 0`: the weight `1` gives the signature `1`, and
  the nilpotent weight `ε` the signature `0`. There is exactly one algebra map `R[ε] → R`
  (`QuadraticAlgebra.natCard_algHom_dualNumber`); it is positive at `1` and vanishes at `ε`.
* `R[i] = QuadraticAlgebra R (-1) 0`: the weight `i` gives one positive and one negative square,
  hence the signature `0`. There is no algebra map `R[i] → R`
  (`QuadraticAlgebra.isEmpty_algHom_of_discr_neg`).

## References

* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, Theorem 4.100.
-/

public section

open QuadraticAlgebra

namespace TauCeti.Examples.QuadraticAlgebraTraceForm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- In the dual numbers `R[ε]`, the trace form twisted by `1` has one positive square and no
negative square, so its signature is `1`. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul_one_dualNumber :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) 1))) = 1 ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) 1))) = 0 := by
  rw [sigPos_traceForm_compl₂_lmul_dualNumber, sigNeg_traceForm_compl₂_lmul_dualNumber]
  simp

/-- In the dual numbers `R[ε]`, the trace form twisted by `ε` has no positive and no negative
square, so its signature is `0`. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul_omega_dualNumber :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) ω))) = 0 ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R 0 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R 0 0) ω))) = 0 := by
  rw [sigPos_traceForm_compl₂_lmul_dualNumber, sigNeg_traceForm_compl₂_lmul_dualNumber]
  simp

/-- In `R[i]`, the trace form twisted by `i` has one positive and one negative square, so its
signature is `0`. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul_omega_neg_one :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R (-1) 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R (-1) 0) ω))) = 1 ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R (-1) 0)).compl₂
          (Algebra.lmul R (QuadraticAlgebra R (-1) 0) ω))) = 1 := by
  have hω : (ω : QuadraticAlgebra R (-1) 0) ≠ 0 := by simp [QuadraticAlgebra.ext_iff]
  have hd : discr (-1 : R) 0 < 0 := by norm_num [discr_def]
  rw [sigPos_traceForm_compl₂_lmul_of_discr_neg hd, sigNeg_traceForm_compl₂_lmul_of_discr_neg hd]
  simp [hω]

end TauCeti.Examples.QuadraticAlgebraTraceForm
