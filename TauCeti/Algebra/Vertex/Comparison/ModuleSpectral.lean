/-
Copyright (c) 2026 Jin-Cheng Guu, Leonardo Rastelli and Fedor K. Popov.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, Leonardo Rastelli, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Module.Ordinary.BoundedSpectrum
public import TauCeti.LinearAlgebra.Eigenspace.BoundedSpectrum

/-!
# Conformal spectral comparison of weak modules

The exponent-coefficient presentation of a weak module and the native presentation share the
conformal vector, and the dictionary between them matches every Virasoro operator: the native
`L(n)` is the exponent `-n - 2` coefficient of the conformal vector, in both directions. In
particular the native `L(0)` is the exponent `-2` coefficient, so the two presentations have
the same eigenspaces, the same generalized eigenspaces of every exponent, and the same weight
spaces, rather than two independently chosen gradings.

Consequently the weak-module equivalence restricts to the subtypes cut out by a lower-bounded
spectral decomposition of exponent `k`: an equivalence between the coefficient data whose
conformal coefficient has such a decomposition and the native weak modules whose `L(0)` has
one. Exponent `1` is the ordinary case with a global real-part lower bound, and exponent `⊤`
is the generalized case.

## Main results

* `TauCeti.VertexCoefficientComparison.toNativeWeakModule_L` and
  `TauCeti.FormalVertexAxioms.WeakModule.toVertexExponentCoefficients_conformalVector`: the two
  directions of the Virasoro dictionary, for every mode.
* `TauCeti.VertexCoefficientComparison.toNativeWeakModule_L_zero` and
  `TauCeti.FormalVertexAxioms.WeakModule.toVertexExponentCoefficients_conformalVector_neg_two`:
  the `L(0)` case, which is the normal form for the eigenspace comparisons.
* `TauCeti.VertexCoefficientComparison.weightSpace_toNativeWeakModule`: the weight spaces agree.
* `TauCeti.VertexCoefficientComparison.exponentCoefficientsEquivSpectralWeakModule`: the
  weak-module equivalence restricted to lower-bounded spectral decompositions of exponent `k`,
  with `_apply_val` and `_symm_apply_val` computing both directions.

The spectral condition itself and its generic consequences are
`TauCeti.HasLowerBoundedSpectralDecomposition` in
`TauCeti/LinearAlgebra/Eigenspace/BoundedSpectrum.lean`; its comparison with ordinariness is in
`TauCeti/Algebra/Vertex/Module/Ordinary/BoundedSpectrum.lean`; and all-mode morphisms commute
with the spectral projections by
`TauCeti.FormalVertexAxioms.WeakModule.Hom.comp_homogeneousComponent_genEigenspace_L_zero`.

## References

The conventions, the two spectral classes and the finite-support argument are from Fedor Popov
and Leonardo Rastelli, *Vertex Operator Algebras in Lean*, v1.1, Definitions 12.5 and 12.8 and
Theorem 12.9(i), printed pages 574 and 577–579. The original text and page images were read at
[Fedor-Popov/Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA/blob/faedf8eb9e3fe275d3ac09e645aac694e496e965/Notes/Textbook/chapters/L12.tex#L438-L475).
The original book credits Claude (Anthropic). The Apache-2.0 formalization used here is
[jcguu95/Lean_VOA](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1),
a maintained fork of Fedor-Popov/Lean_VOA, in the pinned files
[WeakModule.lean](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Modules/Modules/WeakModule.lean),
whose `OrdVModule` is the exponent-`1` ordinary class with its global real-part bound, and
[LogVModule.lean](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Modules/Modules/LogVModule.lean),
whose `LogVModule` is the exponent-`⊤` generalized class. Apache-2.0 notices, Fedor Popov
authorship and the Leonardo Rastelli acknowledgment are preserved. We deeply thank the original
authors for their work. Tau Ceti integration aided by Muse Spark, Codex, and Claude.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

section ConformalOperator

variable {K V M : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]

/-- With the same conformal vector, the native Virasoro operator `L(n)` of the transported weak
module is the exponent `-n - 2` coefficient. -/
theorem toNativeWeakModule_L (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y) (n : ℤ) :
    (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L n =
      Y A.conformalVector (-n - 2) := by
  have h : (-1 : ℤ) + -n - 1 = -n - 2 := by ring
  simp [FormalVertexAxioms.WeakModule.L_def, toNativeWeakModule_field, h]

/-- Exponent `-2` is exactly the native `L(0)` operator. Rewriting with this identity also
turns every eigenspace, generalized eigenspace of any exponent, and weight space of the native
`L(0)` into the corresponding space of the exponent `-2` coefficient. -/
@[simp]
theorem toNativeWeakModule_L_zero (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y) :
    (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L 0 =
      Y A.conformalVector (-2) := by
  simpa using toNativeWeakModule_L A Y hR hV hJ 0

/-- The weight space of the transported weak module at `α` is the `α`-eigenspace of the
exponent `-2` coefficient. -/
@[simp]
theorem weightSpace_toNativeWeakModule (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y) (α : K) :
    (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).weightSpace α =
      (Y A.conformalVector (-2)).eigenspace α := by
  rw [FormalVertexAxioms.WeakModule.weightSpace_def, toNativeWeakModule_L_zero]

end ConformalOperator

end TauCeti.VertexCoefficientComparison

namespace TauCeti.FormalVertexAxioms.WeakModule

open scoped VertexOperator

variable {K V M : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  {A : VertexOperatorAlgebraAxioms K V}

/-- The inverse dictionary, on the original carrier: the exponent `j` coefficient of the
conformal vector is the native Virasoro operator `L(-j - 2)`. -/
theorem toVertexExponentCoefficients_conformalVector (B : A.WeakModule M) (j : ℤ) :
    B.field.toVertexExponentCoefficients A.conformalVector j = B.L (-j - 2) := by
  have h : (-j : ℤ) - 2 + 1 = -j - 1 := by ring
  simp [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff, L_def, h]

/-- The inverse dictionary recovers `L(0)` as exponent `-2`, on the original carrier. -/
theorem toVertexExponentCoefficients_conformalVector_neg_two (B : A.WeakModule M) :
    B.field.toVertexExponentCoefficients A.conformalVector (-2) = B.L 0 := by
  simpa using B.toVertexExponentCoefficients_conformalVector (-2)

end TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

section ComplexSpectrum

variable {V M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]

/-- The weak-module equivalence restricts, in both directions, to the data whose conformal
operator has a lower-bounded spectral decomposition of exponent `k`. At `k = 1` the native side
is the ordinary condition together with a global real-part lower bound; at `k = ⊤` it is the
condition on maximal generalized eigenspaces. -/
def exponentCoefficientsEquivSpectralWeakModule (A : VertexOperatorAlgebraAxioms ℂ V)
    (k : ℕ∞) :
    {Y : {Y : StateCoefficients ℂ V M // IsRegular Y ∧
        HasExponentVacuum A.toFormalVertexAxioms Y ∧
        HasExponentJacobi A.toFormalVertexAxioms Y} //
      HasLowerBoundedSpectralDecomposition (Y.val A.conformalVector (-2)) k} ≃
    {B : A.WeakModule M // HasLowerBoundedSpectralDecomposition (B.L 0) k} :=
  (exponentCoefficientsEquivWeakModule A.toFormalVertexAxioms).subtypeEquiv fun Y ↦ by
    have hEq : exponentCoefficientsEquivWeakModule A.toFormalVertexAxioms Y =
        toNativeWeakModule A.toFormalVertexAxioms Y.val Y.property.1
          Y.property.2.1 Y.property.2.2 := by
      apply FormalVertexAxioms.WeakModule.ext
      rw [exponentCoefficientsEquivWeakModule_apply_field, toNativeWeakModule_field]
    rw [hEq, toNativeWeakModule_L_zero]

/-- The restricted equivalence is the unrestricted one on the underlying coefficient data. -/
@[simp]
theorem exponentCoefficientsEquivSpectralWeakModule_apply_val
    (A : VertexOperatorAlgebraAxioms ℂ V) (k : ℕ∞)
    (Y : {Y : {Y : StateCoefficients ℂ V M // IsRegular Y ∧
        HasExponentVacuum A.toFormalVertexAxioms Y ∧
        HasExponentJacobi A.toFormalVertexAxioms Y} //
      HasLowerBoundedSpectralDecomposition (Y.val A.conformalVector (-2)) k}) :
    (exponentCoefficientsEquivSpectralWeakModule A k Y).val =
      exponentCoefficientsEquivWeakModule A.toFormalVertexAxioms Y.val := (rfl)

/-- The inverse of the restricted equivalence is the unrestricted inverse on the underlying
weak module. -/
@[simp]
theorem exponentCoefficientsEquivSpectralWeakModule_symm_apply_val
    (A : VertexOperatorAlgebraAxioms ℂ V) (k : ℕ∞)
    (B : {B : A.WeakModule M // HasLowerBoundedSpectralDecomposition (B.L 0) k}) :
    ((exponentCoefficientsEquivSpectralWeakModule A k).symm B).val =
      (exponentCoefficientsEquivWeakModule A.toFormalVertexAxioms).symm B.val := (rfl)

end ComplexSpectrum

end TauCeti.VertexCoefficientComparison
