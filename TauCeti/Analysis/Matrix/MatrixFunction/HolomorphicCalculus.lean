/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.MatrixFunction
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Analysis.Analytic.HermiteInterpolation
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Matrix functions and the holomorphic functional calculus

For a complex square matrix `A` and a function `f` holomorphic on a neighbourhood of the spectrum
of `A`, the matrix function `f(A)` (`TauCeti.matrixFunction`) is the value at `A` of the
holomorphic functional calculus (`TauCeti.holomorphicCalculus`). Hence `f(A)` is the normalized
resolvent integral `(2πi)⁻¹ ∮_Γ f(z) (z I - A)⁻¹ dz` over every cycle `Γ` off the spectrum that
is null-homologous in an open domain of holomorphy of `f` and winds once around each eigenvalue.

The comparison is algebraic. Hermite interpolation of `f` at the eigenvalues, up to their
indices, gives a polynomial `r` and a function `q` holomorphic near the spectrum with
`f - r = m q`, where `m` is the minimal polynomial of `A`. The matrix function is `r(A)` by
definition, and every unital algebra homomorphism from holomorphic germs near the spectrum to
matrices that sends the coordinate germ to `A` sends `f` to `r(A) + m(A) Φ(q) = r(A)`.
No continuity of the homomorphism is needed. In particular the holomorphic calculus of a matrix
gives the same value `f(A)` for every norm that makes the matrices a complete normed algebra; the
statements below use the spectral norm.

## Main results

* `AlgHom.map_holomorphicGermsOfFun_eq_matrixFunction`: every unital algebra homomorphism from
  holomorphic germs near the spectrum of `A` to matrices that sends the coordinate germ to `A`
  sends the germ of `f` to `f(A)`.
* `TauCeti.holomorphicCalculus_ofFun_eq_matrixFunction`: the holomorphic germ calculus of `A`,
  for the spectral norm, sends the germ of `f` to `f(A)`.
* `TauCeti.holomorphicCalculusOn_eq_matrixFunction`,
  `TauCeti.holomorphicCalculusOn_of_eq_matrixFunction`: the same on an open neighbourhood of the
  spectrum.
* `TauCeti.matrixFunction_eq_integral`: the Cauchy integral formula for `f(A)` over any cycle
  that is null-homologous in the domain of `f` and winds once around the spectrum.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.4, p. 5, and
  Def. 1.11 with Thm. 1.12, p. 8.
-/

public section

open Matrix Polynomial Set TopologicalSpace

namespace AlgHom

open TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix functions as values of the holomorphic calculus.** Every unital complex-algebra
homomorphism `Φ` from holomorphic germs near the spectrum of a complex square matrix `A` to the
matrices that sends the coordinate germ to `A` sends the germ of a function `f` holomorphic near
the spectrum to the matrix function `f(A)`. -/
theorem map_holomorphicGermsOfFun_eq_matrixFunction {A : Matrix n n ℂ}
    (Φ : holomorphicGerms (spectrum ℂ A) →ₐ[ℂ] Matrix n n ℂ)
    (hΦ : Φ (holomorphicGerms.ofFun id analyticOnNhd_id) = A) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ A)) :
    Φ (holomorphicGerms.ofFun f hf) = matrixFunction f A := by
  classical
  have hS : spectrum ℂ A ⊆ ((minpoly ℂ A).roots.toFinset : Set ℂ) := fun μ hμ ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (minpoly.ne_zero (Matrix.isIntegral A)),
      ← rootMultiplicity_pos (minpoly.ne_zero (Matrix.isIntegral A)), ← jordanIndex_def]
    exact (jordanIndex_pos_iff A μ).2 hμ
  -- Over `ℂ` the minimal polynomial splits: it is the product of `(X - μ) ^ jordanIndex A μ`.
  have hm (z : ℂ) : (minpoly ℂ A).eval z =
      ∏ μ ∈ (minpoly ℂ A).roots.toFinset, (z - μ) ^ jordanIndex A μ := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (minpoly.monic (Matrix.isIntegral A)) IsAlgClosed.card_roots_eq_natDegree,
      Finset.prod_multiset_map_count]
    simp only [eval_prod, eval_pow, eval_sub, eval_X, eval_C, count_roots, jordanIndex_def]
  obtain ⟨r, U, q, hU, hAU, hq, hfr, hr⟩ :=
    hf.exists_polynomial_sub_eq_prod_pow_mul_and_iteratedDeriv_eq (minpoly ℂ A).roots.toFinset
      (jordanIndex A)
  have hpoly (p : ℂ[X]) : Φ (holomorphicGerms.ofFun (fun z ↦ p.eval z)
      ((AnalyticOnNhd.eval_polynomial p).mono (subset_univ _))) = aeval A p := by
    rw [holomorphicGerms.ofFun_eval_polynomial, ← aeval_algHom_apply, hΦ]
  have hgerm : holomorphicGerms.ofFun f hf =
      holomorphicGerms.ofFun (fun z ↦ r.eval z)
          ((AnalyticOnNhd.eval_polynomial r).mono (subset_univ _)) +
        holomorphicGerms.ofFun (fun z ↦ (minpoly ℂ A).eval z)
          ((AnalyticOnNhd.eval_polynomial _).mono (subset_univ _)) *
        holomorphicGerms.ofFun q (hq.mono hAU) := by
    rw [← holomorphicGerms.ofFun_mul, ← holomorphicGerms.ofFun_add]
    refine holomorphicGerms.ofFun_eq_of_eqOn _ _ hU hAU fun z hz ↦ ?_
    rw [Pi.add_apply, Pi.mul_apply, hm, ← hfr z hz, add_sub_cancel]
  rw [hgerm, map_add, map_mul, hpoly, hpoly, minpoly.aeval, zero_mul, add_zero,
    matrixFunction_def]
  refine (primaryFunction_eq_aeval (isHermiteInterpolant_iff.2 fun μ hμ j hj ↦ ?_)).symm
  rw [← hr μ (hS hμ) j hj, Polynomial.iteratedDeriv]

end AlgHom

namespace TauCeti

open Complex Contour HolomorphicFunctions
open scoped Matrix.Norms.L2Operator Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a function `f` holomorphic near the spectrum of a complex square matrix `A`, the
holomorphic germ calculus of `A` (for the spectral norm) sends the germ of `f` to the matrix
function `f(A)`. -/
theorem holomorphicCalculus_ofFun_eq_matrixFunction (A : Matrix n n ℂ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (spectrum ℂ A)) :
    holomorphicCalculus A (holomorphicGerms.ofFun f hf) = matrixFunction f A :=
  (holomorphicCalculus A).map_holomorphicGermsOfFun_eq_matrixFunction (holomorphicCalculus_id A) hf

/-- On an open neighbourhood `U` of the spectrum of a complex square matrix `A`, the holomorphic
calculus of `A` (for the spectral norm) sends a holomorphic function `f` on `U` to the matrix
function of its extension by zero. -/
theorem holomorphicCalculusOn_eq_matrixFunction (A : Matrix n n ℂ) (U : Opens ℂ)
    (hA : spectrum ℂ A ⊆ U) (f : holomorphicFunctions U) :
    holomorphicCalculusOn A U hA f = matrixFunction (extend f) A := by
  rw [← holomorphicCalculus_toGerm, toGerm_apply, holomorphicCalculus_ofFun_eq_matrixFunction]

/-- For a function `f` holomorphic on an open neighbourhood `U` of the spectrum of a complex
square matrix `A`, the holomorphic calculus of `A` on `U` (for the spectral norm) sends `f` to the
matrix function `f(A)`. -/
theorem holomorphicCalculusOn_of_eq_matrixFunction (A : Matrix n n ℂ) (U : Opens ℂ)
    (hA : spectrum ℂ A ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    holomorphicCalculusOn A U hA (of U f hf) = matrixFunction f A := by
  rw [← holomorphicCalculus_toGerm, toGerm_of, holomorphicCalculus_ofFun_eq_matrixFunction]

/-- **The Cauchy integral formula for matrix functions.** Let `f` be holomorphic on an open set
`U`, and let `Γ` be a cycle in `U` off the spectrum of a complex square matrix `A` that is
null-homologous in `U` and winds once around every eigenvalue (so the spectrum lies in `U`). Then
`f(A)` is the resolvent integral `(2πi)⁻¹ ∮_Γ f(z) (z I - A)⁻¹ dz`, for the spectral norm. -/
theorem matrixFunction_eq_integral (A : Matrix n n ℂ) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (Γ : Cycle) (hΓ : Γ.IsIn (U \ spectrum ℂ A))
    (hn : Γ.IsNullHomologous U) (hw : ∀ z ∈ spectrum ℂ A, Cycle.windingNumber z Γ = 1) :
    matrixFunction f A = (2 * π * I)⁻¹ • Cycle.integral (fun z ↦ f z • resolvent A z) Γ := by
  -- An eigenvalue outside `U` would have winding number `0` by null-homology, not `1`.
  have hA : spectrum ℂ A ⊆ U := fun z hz ↦ by_contra fun hzU ↦
    one_ne_zero ((hw z hz).symm.trans (Cycle.isNullHomologous_iff.1 hn z hzU))
  rw [← holomorphicCalculus_ofFun_eq_matrixFunction A ((hf.analyticOnNhd hU).mono hA),
    holomorphicCalculus_ofFun_eq_integral A hU hA f hf Γ hΓ hn hw]

end TauCeti
