/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.TrivSqZeroExt.Finite
import TauCeti.RingTheory.Trace.OrderedField

/-!
# Twisted trace forms of `R[ε]` and `R[i]`

Let `R` be a linearly ordered field, for instance a real closed field. Over a real closed field the
signature of the quadratic form `x ↦ Tr_{A/R} (x² h)` of a finite-dimensional commutative
`R`-algebra `A` is the number of `R`-algebra maps `φ : A → R` with `φ h > 0` minus the number with
`φ h < 0` (`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`). This file computes both sides for two
algebras of dimension `2`, without using that theorem.

* The dual numbers `R[ε] = R[X] ⧸ (X²)`: the only map `R[ε] → R` takes `u + v ε` to `u`. For
  `h = 1` the form has type `(1, 0)`, so its signature `1` counts one map and not the dimension `2`;
  for `h = ε` the form is zero and its signature is `0`.
* `R[i] = QuadraticAlgebra R (-1) 0`: there is no map `R[i] → R`. For `h = i` the form has one
  positive and one negative square, and its signature is `0`.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006, Theorem 4.100, pp. 151–152.
-/

public section

open DualNumber TrivSqZeroExt

namespace TauCeti.TraceFormExamples

variable (R : Type*) [Field R]

/-! ### The dual numbers -/

/-- The kernel of `u + v ε ↦ u` consists of nilpotent elements. -/
private theorem ker_fstHom_le_nilradical :
    RingHom.ker (fstHom R R R : R[ε] →+* R) ≤ nilradical R[ε] := fun x hx ↦ by
  rw [mem_nilradical, isNilpotent_iff_isNilpotent_fst]
  have hx : x.fst = 0 := by simpa [RingHom.mem_ker] using hx
  simp [hx]

/-- The only `R`-algebra map `R[ε] → R` is `u + v ε ↦ u`. -/
theorem algHom_dualNumber_eq_fstHom (φ : R[ε] →ₐ[R] R) : φ = fstHom R R R :=
  algHom_eq_of_ker_le_nilradical (ker_fstHom_le_nilradical R) φ

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The trace form of `R[ε]`, twisted by `1`, has one positive and no negative square. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul_one_dualNumber :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R R[ε]).compl₂ (Algebra.lmul R R[ε] 1))) = 1 ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R R[ε]).compl₂ (Algebra.lmul R R[ε] 1))) = 0 := by
  rw [sigPos_traceForm_compl₂_lmul_of_ker_le_nilradical (ker_fstHom_le_nilradical R),
    sigNeg_traceForm_compl₂_lmul_of_ker_le_nilradical (ker_fstHom_le_nilradical R)]
  simp [zero_le_one.not_gt]

/-- The trace form of `R[ε]` twisted by `ε` has no positive and no negative square. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul_eps_dualNumber :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R R[ε]).compl₂ (Algebra.lmul R R[ε] ε))) = 0 ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R R[ε]).compl₂ (Algebra.lmul R R[ε] ε))) = 0 := by
  rw [sigPos_traceForm_compl₂_lmul_of_ker_le_nilradical (ker_fstHom_le_nilradical R),
    sigNeg_traceForm_compl₂_lmul_of_ker_le_nilradical (ker_fstHom_le_nilradical R)]
  simp

/-! ### The quadratic extension `R[i]` -/

/-- There is no `R`-algebra map `R[i] → R`. -/
theorem isEmpty_algHom_quadraticAlgebra_neg_one_zero :
    IsEmpty (QuadraticAlgebra R (-1) 0 →ₐ[R] R) :=
  QuadraticAlgebra.isEmpty_algHom_of_discr_neg (by norm_num [QuadraticAlgebra.discr_def])

/-- The trace form of `R[i]` twisted by `i` has one positive and one negative square, hence
signature `0`. -/
theorem sigPos_sigNeg_traceForm_compl₂_lmul_omega_quadraticAlgebra_neg_one_zero :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R (-1) 0)).compl₂
          (Algebra.lmul R _ QuadraticAlgebra.omega))) = 1 ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        ((Algebra.traceForm R (QuadraticAlgebra R (-1) 0)).compl₂
          (Algebra.lmul R _ QuadraticAlgebra.omega))) = 1 := by
  have h : QuadraticAlgebra.discr (-1 : R) 0 *
      QuadraticAlgebra.norm (QuadraticAlgebra.omega : QuadraticAlgebra R (-1) 0) < 0 := by
    norm_num [QuadraticAlgebra.discr_def, QuadraticAlgebra.norm_def]
  exact ⟨QuadraticAlgebra.sigPos_traceForm_compl₂_lmul_of_discr_mul_norm_neg h,
    QuadraticAlgebra.sigNeg_traceForm_compl₂_lmul_of_discr_mul_norm_neg h⟩

end TauCeti.TraceFormExamples
