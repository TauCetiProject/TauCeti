/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.Residual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The residual of the barotropic Euler equations

For a barotropic law `p(ρ)` the states are the pairs `U = (ρ, v)`. The residual of the system in
material form at the derivative `A` of a field is

    ℰ(U, A) = (Bρ + ρ div v, Bv + ρ⁻¹ p'(ρ) ∇ρ),        B = ∂ₜ + v · ∇.

It is the residual of the full system for the pressure law `P(ρ, s) = p(ρ)` with the entropy
component dropped, and so are the symbol and the statements about classical solutions.

## Main declarations

* `TauCeti.CompressibleEuler.BarotropicEquationOfState.residual`: the residual, a linear map in the
  derivative.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.materialSymbol`: the symbol in material form,
  with the formula `BarotropicEquationOfState.materialSymbol_apply_of_inner_eq`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.isSolution_iff_residual`: on a set of unique
  differentiability, classical solutions are the `C¹` admissible fields of zero residual.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.IsSolution.of_subset_closure`: extension of
  the equations to the boundary.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: the barotropic Euler equations.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler.BarotropicEquationOfState

variable {n : ℕ} (e : BarotropicEquationOfState)

/-- The residual `(Bρ + ρ div v, Bv + ρ⁻¹ p'(ρ) ∇ρ)` of the barotropic system in material form at a
state `U = (ρ, v)`, as a linear function of the derivative `A` of the field. It is the residual of
the full system for the law `P(ρ, s) = p(ρ)` at zero entropy, without its entropy component; see
`residual_apply` for the formula. -/
noncomputable def residual (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin n) :=
  (dropEntropy n : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) ∘ₗ
    e.toEquationOfState.residual (withZeroEntropy n U) ∘ₗ
      (ContinuousLinearMap.compL ℝ (ℝ × EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (withZeroEntropy n)).toLinearMap

/-- The formula for the barotropic residual. -/
theorem residual_apply (U : ℝ × EuclideanSpace ℝ (Fin n))
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.residual U A =
      ((A (1, U.2)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2 i,
        (A (1, U.2)).2 + ∑ i,
          (deriv e.pressure U.1 * (A (0, EuclideanSpace.single i 1)).1 / U.1) •
            EuclideanSpace.single i 1) := by
  simp [residual, EquationOfState.residual_apply, EquationOfState.pressureVariation_def]

/-- The residual of the full system for the law `P(ρ, s) = p(ρ)`, at derivatives of zero entropy
component, is the barotropic residual. -/
theorem residual_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.toEquationOfState.residual (U.1, U.2, s₀) ((withZeroEntropy n).comp A) =
      withZeroEntropy n (e.residual U A) := by
  simp only [EquationOfState.residual_apply, residual_apply,
    EquationOfState.pressureVariation_def, densityDerivative_toEquationOfState,
    entropyDerivative_toEquationOfState, ContinuousLinearMap.comp_apply, withZeroEntropy_apply,
    zero_mul, add_zero]

/-- The symbol of the barotropic system in material form at the state `U` and the covector `ζ`: the
residual of the derivative `ζ ⊗ Y`, as a linear function of `Y`. -/
noncomputable def materialSymbol (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  e.residual U ∘ₗ ζ.smulRightₗ

/-- The barotropic symbol is the residual of the derivative `ζ ⊗ Y`. -/
theorem materialSymbol_apply (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.materialSymbol U ζ Y = e.residual U (ζ.smulRight Y) := (rfl)

/-- On states of zero entropy component, the symbol of the full system for the law `P(ρ, s) = p(ρ)`
is the barotropic symbol. -/
theorem materialSymbol_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.toEquationOfState.materialSymbol (U.1, U.2, s₀) ζ (withZeroEntropy n Y) =
      withZeroEntropy n (e.materialSymbol U ζ Y) := by
  rw [EquationOfState.materialSymbol_apply, ← ContinuousLinearMap.comp_smulRight,
    residual_toEquationOfState, materialSymbol_apply]

/-- If `k` is the vector representing the spatial part of `ζ`, the barotropic symbol maps
`Y = (r, y)` to `(ζ (1, v) r + ρ ⟪k, y⟫, ζ (1, v) y + ρ⁻¹ p'(ρ) r k)`. -/
theorem materialSymbol_apply_of_inner_eq (U : ℝ × EuclideanSpace ℝ (Fin n))
    {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ} {k : EuclideanSpace ℝ (Fin n)}
    (hk : ∀ w, ⟪k, w⟫ = ζ (0, w)) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.materialSymbol U ζ Y = (ζ (1, U.2) * Y.1 + U.1 * ⟪k, Y.2⟫,
      ζ (1, U.2) • Y.2 + ((U.1)⁻¹ * (deriv e.pressure U.1 * Y.1)) • k) := by
  refine withZeroEntropy_injective ?_
  rw [← materialSymbol_toEquationOfState e 0,
    EquationOfState.materialSymbol_apply_of_inner_eq _ _ hk]
  simp [EquationOfState.pressureVariation_def]

/-! ### Classical solutions -/

variable {e} {D D₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}

/-- **Classical barotropic solutions are the fields of zero residual**, among the `C¹` fields with
admissible densities on a set of unique differentiability. -/
theorem isSolution_iff_residual (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 1 U D)
    (hmem : ∀ q ∈ D, (U q).1 ∈ e.domain) :
    e.IsSolution D U ↔ ∀ q ∈ D, e.residual (U q) (fderivWithin ℝ U D q) = 0 := by
  rw [← isSolution_toEquationOfState_iff 0, EquationOfState.isSolution_iff_residual hD
    (hU.fst.prodMk (hU.snd.prodMk contDiffOn_const)) fun q hq ↦ by simpa using hmem q hq]
  refine forall₂_congr fun q hq ↦ ?_
  rw [fderivWithin_prodMk_const_eq_withZeroEntropy_comp (hD q hq)
    (hU.differentiableOn one_ne_zero q hq), residual_toEquationOfState,
    map_eq_zero_iff _ withZeroEntropy_injective]

/-- The residual of the derivative of a classical barotropic solution vanishes. -/
theorem IsSolution.residual_eq_zero (h : e.IsSolution D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ D) : e.residual (U q) (fderivWithin ℝ U D q) = 0 :=
  (isSolution_iff_residual h.uniqueDiffOn h.contDiffOn h.mem_domain).1 h q hq

/-- **The barotropic Euler equations extend to the boundary.** Let `D` be a set of unique
differentiability. A field which is `C¹` with admissible densities on `D` and a classical solution
on a subset `D₀` dense in `D` is a classical solution on `D`. -/
theorem IsSolution.of_subset_closure (h : e.IsSolution D₀ U) (hD : UniqueDiffOn ℝ D)
    (hU : ContDiffOn ℝ 1 U D) (hmem : ∀ q ∈ D, (U q).1 ∈ e.domain)
    (hsub : D₀ ⊆ D) (hcl : D ⊆ closure D₀) : e.IsSolution D U :=
  (isSolution_toEquationOfState_iff 0).1 <|
    ((isSolution_toEquationOfState_iff 0).2 h).of_subset_closure hD
      (hU.fst.prodMk (hU.snd.prodMk contDiffOn_const)) (fun q hq ↦ by simpa using hmem q hq)
      hsub hcl

end TauCeti.CompressibleEuler.BarotropicEquationOfState
