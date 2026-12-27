/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.SymbolCone
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.SoundCone

/-!
# The symbol of the compressible Euler system and the acoustical form

Let `U = (ρ, v, s)` be an admissible state of sound speed `c`. Its acoustical form
`g = -c² dt² + |dx - v dt|²` is a Lorentzian form on spacetime `ℝ × ℝⁿ`, with material direction
`(1, v)`. The symbol `σ(U; ζ)` of the symmetric hyperbolic Euler system at a covector `ζ` is
governed by the inverse form `g⁻¹`: with `A⁰(U)` the symmetrizer,

    det σ(U; ζ) = -c² det A⁰(U) ζ (1, v)ⁿ g⁻¹(ζ, ζ).

So the characteristic variety consists of two sheets: the null cone of `g⁻¹` (the sound sheet) and
the hyperplane `ζ (1, v) = 0` of the covectors that annihilate the material direction (the material
sheet), on which `g⁻¹` is positive away from `0`. The symbol is positive definite exactly at the
future timelike covectors, and positive semidefinite exactly at the future causal ones.
The symbol is definite of one sign exactly when `ker ζ`, a hyperplane for `ζ ≠ 0`, is spacelike.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.acousticalForm`: the acoustical form of a state.
* `TauCeti.CompressibleEuler.EquationOfState.det_quasilinearSystem_symbol`: the determinant of the
  symbol.
* `det_quasilinearSystem_symbol_eq_zero_iff_isNull_or_apply_eq_zero`, in the same namespace: the
  characteristic covectors.
* `posDef_quasilinearSystem_symbol_iff_isTimelike_and_pos` and
  `posSemidef_quasilinearSystem_symbol_iff_forall_isCausal`, in the same namespace: the covectors
  with positive definite and positive semidefinite symbol.
* `posDef_or_posDef_neg_quasilinearSystem_symbol_iff_forall_isSpacelike_ker`, in the same
  namespace: the covectors with definite symbol, in terms of their kernels.

## References

* D. Christodoulou, S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9 (2014), Chapter 1.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
-/

public section

open Matrix ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

variable (e U) in
/-- The *acoustical form* `-c² dt² + |dx - v dt|²` of a state `U = (ρ, v, s)` of sound speed `c`,
a bilinear form on spacetime `ℝ × ℝⁿ`. -/
noncomputable abbrev acousticalForm : LinearMap.BilinForm ℝ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  LinearMap.BilinForm.acousticalForm (innerₗ _) (e.soundSpeed (U.1, U.2.2)) U.2.1

/-- The acoustical form of an admissible state is nondegenerate. -/
theorem nondegenerate_acousticalForm (hU : (U.1, U.2.2) ∈ e.domain) :
    (e.acousticalForm U).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_acousticalForm nondegenerate_inner (e.soundSpeed_pos hU).ne'

/-- **The determinant of the symbol.** At an admissible state `U = (ρ, v, s)` of sound speed `c`,
`det σ(U; ζ) = -c² det A⁰(U) ζ (1, v)ⁿ g⁻¹(ζ, ζ)`, where `g` is the acoustical form of `U`. -/
theorem det_quasilinearSystem_symbol (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).det =
      -(e.soundSpeed (U.1, U.2.2) ^ 2 * (e.symmetrizer U).det * ζ (1, U.2.1) ^ n *
        (e.acousticalForm U).dualForm (nondegenerate_acousticalForm hU) ζ ζ) := by
  have h := det_quasilinearSystem_symbol_sub_smul hU ζ 0
  have hc := (e.soundSpeed_pos hU).ne'
  rw [zero_smul, sub_zero, sub_zero] at h
  rw [h, LinearMap.BilinForm.dualForm_acousticalForm_apply_self hc]
  field_simp
  ring

/-- **Characteristic covectors.** At an admissible state the symbol of the Euler system at `ζ` is
singular exactly when `ζ` is null for the inverse acoustical form (the sound sheet) or annihilates
the material direction `(1, v)` (the material sheet). -/
theorem det_quasilinearSystem_symbol_eq_zero_iff_isNull_or_apply_eq_zero
    (hU : (U.1, U.2.2) ∈ e.domain) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).det = 0 ↔
      ((e.acousticalForm U).dualForm (nondegenerate_acousticalForm hU)).IsNull ζ ∨
        ζ (1, U.2.1) = 0 := by
  rw [det_quasilinearSystem_symbol_eq_zero_iff hU]
  by_cases hζ : ζ = 0
  · simp [hζ]
  · rw [LinearMap.BilinForm.isNull_dualForm_acousticalForm_iff (e.soundSpeed_pos hU) hζ]

/-- **Kernels of characteristic covectors.** At an admissible state the symbol of the Euler system
at `ζ` is singular exactly when the acoustical form is degenerate on the kernel of `ζ` or this
kernel contains the material direction `(1, v)`. For `ζ ≠ 0` the kernel is a hyperplane. -/
theorem det_quasilinearSystem_symbol_eq_zero_iff_not_nondegenerate_restrict_ker_or_apply_eq_zero
    (hU : (U.1, U.2.2) ∈ e.domain) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).det = 0 ↔
      ¬((e.acousticalForm U).restrict
          (LinearMap.ker (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ))).Nondegenerate ∨
        ζ (1, U.2.1) = 0 := by
  rw [det_quasilinearSystem_symbol_eq_zero_iff hU]
  by_cases hζ : ζ = 0
  · simp [hζ]
  · rw [LinearMap.BilinForm.not_nondegenerate_restrict_ker_acousticalForm_iff
      (e.soundSpeed_pos hU) hζ]

/-- **The covectors with positive definite symbol.** At an admissible state the symbol of the Euler
system at `ζ` is positive definite exactly when `ζ` is future timelike: timelike for the inverse
acoustical form and positive on the material direction `(1, v)`. -/
theorem posDef_quasilinearSystem_symbol_iff_isTimelike_and_pos (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).PosDef ↔
      ((e.acousticalForm U).dualForm (nondegenerate_acousticalForm hU)).IsTimelike ζ ∧
        0 < ζ (1, U.2.1) := by
  rw [posDef_quasilinearSystem_symbol_iff hU,
    LinearMap.BilinForm.isTimelike_dualForm_acousticalForm_and_pos_iff (e.soundSpeed_pos hU)]

/-- **The covectors with positive semidefinite symbol.** At an admissible state the symbol of the
Euler system at `ζ` is positive semidefinite exactly when `ζ` is future causal: nonnegative on
every causal vector of the acoustical form with positive time component. -/
theorem posSemidef_quasilinearSystem_symbol_iff_forall_isCausal (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).PosSemidef ↔
      ∀ p, (e.acousticalForm U).IsCausal p → 0 < p.1 → 0 ≤ ζ p := by
  rw [posSemidef_quasilinearSystem_symbol_iff hU,
    LinearMap.BilinForm.forall_isCausal_acousticalForm_nonneg_iff (e.soundSpeed_pos hU).le]

/-- **Spacelike kernels.** At an admissible state the symbol of the Euler system at `ζ` is positive
or negative definite exactly when every vector of the kernel of `ζ` is spacelike for the acoustical
form. For `ζ ≠ 0` the kernel is a hyperplane. -/
theorem posDef_or_posDef_neg_quasilinearSystem_symbol_iff_forall_isSpacelike_ker
    (hU : (U.1, U.2.2) ∈ e.domain) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((e.quasilinearSystem n).symbol (stateEquiv n U) ζ).PosDef ∨
        (-(e.quasilinearSystem n).symbol (stateEquiv n U) ζ).PosDef ↔
      ∀ p, ζ p = 0 → (e.acousticalForm U).IsSpacelike p := by
  have hneg : -(e.quasilinearSystem n).symbol (stateEquiv n U) ζ =
      (e.quasilinearSystem n).symbol (stateEquiv n U) (-ζ) := by
    rw [← neg_one_smul ℝ ζ, QuasilinearSystem.symbol_smul, neg_one_smul]
  rw [hneg, posDef_quasilinearSystem_symbol_iff hU, posDef_quasilinearSystem_symbol_iff hU,
    LinearMap.BilinForm.forall_isSpacelike_ker_acousticalForm_iff (e.soundSpeed_pos hU),
    ContinuousLinearMap.neg_comp, norm_neg, _root_.neg_apply, lt_abs]

end TauCeti.CompressibleEuler.EquationOfState
