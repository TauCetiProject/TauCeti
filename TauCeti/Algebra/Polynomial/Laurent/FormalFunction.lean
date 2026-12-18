/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PointwiseSMul
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

/-!
# Laurent-polynomial action on arbitrary coefficient families

The `AddMonoidAlgebra` convolution action from
`Mathlib.Algebra.MonoidAlgebra.PointwiseSMul` is enabled by `open scoped MonoidAlgebra`.
Its coefficient formula is `(g • f) n = ∑ₖ g.coeff k • f (n - k)`. Read an arbitrary
family `f : ℤ → M` as the formal series `∑ᵢ f i z^i`; its derivative has coefficient
`(i + 1) • f (i + 1)`. The results provide the coefficient product rule and formal-residue
integration by parts for finite Laurent-polynomial multipliers in vertex-operator calculus.
Only the scalar polynomial has finite support. The family may have arbitrary support,
and all integer indices are retained. The coefficient ring may be noncommutative and
have arbitrary characteristic.

The finite-scalar formal-action comparison adapts Fedor K. Popov's Lean_VOA
`VOA/Maintained/Foundations/Foundations/FormalCalculus.lean`, revision
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`, declarations `VOA.lpSMul`,
`VOA.deriv_lpSMul` and `VOA.res_lpSMul_deriv`. The source uses complex formal distributions;
here the existing native Laurent carrier and scoped action are retained over a general ring.
We deeply thank Fedor K. Popov for the formalization and Leonardo Rastelli for the underlying
VOA mathematics. The source's Apache-2.0 copyright and author credit are retained above.

## References

* Fedor K. Popov, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
  fork `jcguu95/Lean_VOA`, revision `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`,
  `VOA/Maintained/Foundations/Foundations/FormalCalculus.lean`,
  `VOA.lpSMul`, `VOA.deriv_lpSMul`, `VOA.res_lpSMul_deriv` (Apache-2.0).
* Scott Carnahan, Mathlib `Mathlib/Algebra/MonoidAlgebra/PointwiseSMul.lean`,
  the scoped convolution action on arbitrary function families.
-/

public section

noncomputable section

open scoped LaurentPolynomial MonoidAlgebra

namespace LaurentPolynomial

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Read `f` as the formal family `∑ᵢ f i z^i`, with derivative coefficient
`(i + 1) • f (i + 1)`. This is `(g f)' = g' f + g f'` at coefficient `n`, where
`(g • f) n = ∑ₖ g.coeff k • f (n - k)` is the scoped convolution action. -/
theorem add_one_smul_smul_apply_add_one (g : R[T;T⁻¹]) (f : ℤ → M) (n : ℤ) :
    (n + 1) • (g • f) (n + 1) =
      (derivative g • f) n + (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) n := by
  induction g using LaurentPolynomial.induction_on' with
  | add g h hg hh =>
    simp only [map_add, AddMonoidAlgebra.add_smul_apply, smul_add, hg, hh]
    abel
  | C_mul_T k a =>
    rw [derivative_C_mul_T]
    simp only [← single_eq_C_mul_T,
      AddMonoidAlgebra.single_smul_apply, vadd_eq_add, neg_add_eq_sub]
    have hindex : n - (k - 1) = n + 1 - k := by omega
    have hindex' : n - k + 1 = n + 1 - k := by omega
    rw [hindex, hindex']
    simp only [mul_smul, Int.cast_smul_eq_zsmul]
    have hweight : k + (n + 1 - k) = n + 1 := by omega
    rw [smul_comm (n + 1) a, ← smul_add, ← add_smul, hweight]

/-- Formal residue integration by parts: `Res_z (g · f') = -Res_z (g' · f)`.
The residue is coefficient `-1`, and `f'` has coefficient `(i + 1) • f (i + 1)`.
The family `f` may have arbitrary support. -/
theorem apply_neg_one_smul_eq_neg_derivative_smul (g : R[T;T⁻¹]) (f : ℤ → M) :
    (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) (-1) = -(derivative g • f) (-1) := by
  have h := add_one_smul_smul_apply_add_one g f (-1)
  simp only [neg_add_cancel, zero_smul] at h
  calc
    (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) (-1) =
        -(derivative g • f) (-1) + ((derivative g • f) (-1) +
          (g • (fun i : ℤ ↦ (i + 1) • f (i + 1))) (-1)) := by abel
    _ = -(derivative g • f) (-1) + 0 := by rw [← h]
    _ = -(derivative g • f) (-1) := add_zero _

end LaurentPolynomial
