/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Points acting by scalars on homogeneous polynomial functions

Let `V` be a comodule with a finite basis over a commutative Hopf algebra `H`. A point `g` acts on
the polynomial functions on `V` by `(g • f)(v) = f(g⁻¹ v)`. So if `g⁻¹` acts on `V` by a scalar `c`,
then `g` acts on the homogeneous polynomial functions of degree `d` by `c ^ d`.

## Main results

* `TauCeti.Comodule.endOfPoint_polynomial_tmul_of_isHomogeneous`: this action, for points with
  values in any commutative algebra.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.
-/

public section

open Module WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H V ι A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [Fintype ι] [DecidableEq ι]
  [CommSemiring A] [Algebra R A]

/-- **Points acting by scalars on homogeneous polynomial functions.** Let `b` be a finite basis of
the comodule `V`, and let `g` be a point with values in a commutative algebra `A` whose inverse acts
on `A ⊗[R] V` by the scalar `c`. Then `g` acts on the homogeneous polynomial functions of degree `d`
on `V` by `c ^ d`. -/
theorem endOfPoint_polynomial_tmul_of_isHomogeneous (b : Basis ι R V) {g : WithConv (H →ₐ[R] A)}
    {c : A} (hg : endOfPoint V (g⁻¹).ofConv = c • LinearMap.id) {d : ℕ} {f : MvPolynomial ι R}
    (hf : f.IsHomogeneous d) :
    letI := polynomial H b
    endOfPoint (MvPolynomial ι R) g.ofConv (1 ⊗ₜ f) = c ^ d • (1 ⊗ₜ f) := by
  let _ := polynomial H b
  -- The matrix of `g⁻¹` in the basis `b` is the scalar matrix `c`.
  have hc (i j : ι) : g.ofConv (HopfAlgebra.antipode R
      (matrixCoefficient (C := H) (b.coord i) (b j))) = if j = i then c else 0 := by
    rw [← AlgHom.antipodeComp_apply, ← ofConv_toConv (AlgHom.antipodeComp g.ofConv),
      ← algHom_inv_def, ← baseChange_endOfPoint_one_tmul, hg]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  refine (MvPolynomial.algebraTensorAlgEquiv R A).injective ?_
  -- So `g` substitutes `c • X i` for the variable `X i`.
  have hX : (fun i ↦ ∑ j, MvPolynomial.C (g.ofConv (HopfAlgebra.antipode R
      (matrixCoefficient (C := H) (b.coord i) (b j)))) * MvPolynomial.X j) =
        c • (MvPolynomial.X : ι → MvPolynomial ι A) := by
    funext i
    simp [hc, MvPolynomial.smul_eq_C_mul, apply_ite MvPolynomial.C, ite_mul]
  rw [algebraTensorAlgEquiv_endOfPoint_polynomial, hX, hf.aeval_smul_of_algebra, map_smul,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, ← MvPolynomial.aeval_map_algebraMap A,
    MvPolynomial.aeval_X_left_apply]

end TauCeti.Comodule
