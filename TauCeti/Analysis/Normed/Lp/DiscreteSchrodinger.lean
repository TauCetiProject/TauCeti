/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Reindex
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Discrete Schrödinger operators on integer sequences

The discrete Schrödinger operator with potential `V : ℤ → R` acts on sequences `u : ℤ → R` by
`(H u)_n = u_{n+1} + u_{n-1} + V_n u_n`.

For a bounded potential, `H` is a bounded operator on `ℓ^p(ℤ, 𝕜)`, `1 ≤ p ≤ ∞`, of norm at most
`2 + ‖V‖`. On `ℓ²(ℤ, 𝕜)` it is self-adjoint exactly when the potential is real. For a real
potential, its spectrum on `ℓ²(ℤ, ℂ)` lies in the real interval `[-2 - ‖V‖, 2 + ‖V‖]`.

## Main definitions

* `TauCeti.discreteSchrodinger V`: the discrete Schrödinger operator on all sequences.
* `TauCeti.discreteSchrodingerCLM p V`: the discrete Schrödinger operator with a bounded potential,
  as a bounded operator on `ℓ^p(ℤ, 𝕜)`.

## Main results

* `TauCeti.norm_discreteSchrodingerCLM_le`: the bound `‖H‖ ≤ 2 + ‖V‖`.
* `TauCeti.isSelfAdjoint_discreteSchrodingerCLM_iff`: `H` is self-adjoint on `ℓ²(ℤ, 𝕜)` if and only
  if the potential is real.
* `TauCeti.spectrum_discreteSchrodingerCLM_subset`: for a real potential, the spectrum on
  `ℓ²(ℤ, ℂ)` lies in `[-2 - ‖V‖, 2 + ‖V‖]`.

## References

* A. Avila, *Global theory of one-frequency Schrödinger operators I: stratified analyticity of the
  Lyapunov exponent and the boundary of nonuniform hyperbolicity*, arXiv:0905.3902, (2)–(3), p. 2.
-/

public section

noncomputable section

open scoped lp ENNReal

namespace TauCeti

variable {R : Type*}

/-- The **discrete Schrödinger operator** with potential `V` on all sequences:
`(H u)_n = u_{n+1} + u_{n-1} + V_n u_n`. -/
def discreteSchrodinger [Add R] [Mul R] (V u : ℤ → R) (n : ℤ) : R :=
  u (n + 1) + u (n - 1) + V n * u n

/-- The values of the discrete Schrödinger operator. -/
@[simp]
theorem discreteSchrodinger_apply [Add R] [Mul R] (V u : ℤ → R) (n : ℤ) :
    discreteSchrodinger V u n = u (n + 1) + u (n - 1) + V n * u n :=
  (rfl)

/-! ### The operator on `ℓ^p` -/

section Operator

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (p) in
/-- The **discrete Schrödinger operator** with bounded potential `V` as a bounded operator on
`ℓ^p(ℤ, 𝕜)`, `1 ≤ p ≤ ∞`: the sum of the two shifts and of the multiplication by `V`. -/
def discreteSchrodingerCLM (V : ℓ^∞(ℤ, 𝕜)) : ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜) :=
  let S : ℓ^p(ℤ, 𝕜) ≃ₗᵢ[𝕜] ℓ^p(ℤ, 𝕜) :=
    LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ))
  (S : ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) + (S.symm : ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) + lp.diagonalCLM V

/-- The discrete Schrödinger operator with bounded potential is the sum of the shift
`S : (S u)_n = u_{n-1}`, its inverse, and the multiplication by the potential. -/
theorem discreteSchrodingerCLM_def (V : ℓ^∞(ℤ, 𝕜)) :
    discreteSchrodingerCLM p V =
      (LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ)) :
        ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) +
      ((LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ))).symm :
        ℓ^p(ℤ, 𝕜) →L[𝕜] ℓ^p(ℤ, 𝕜)) + lp.diagonalCLM V :=
  (rfl)

/-- On `ℓ^p(ℤ, 𝕜)`, the bounded operator `discreteSchrodingerCLM p V` acts on sequences as
`discreteSchrodinger V`. -/
@[simp]
theorem coeFn_discreteSchrodingerCLM (V : ℓ^∞(ℤ, 𝕜)) (u : ℓ^p(ℤ, 𝕜)) :
    ⇑(discreteSchrodingerCLM p V u) = discreteSchrodinger V u := by
  ext n
  simp [discreteSchrodingerCLM_def, sub_eq_add_neg, add_comm (u (n + -1))]

/-- The discrete Schrödinger operator with bounded potential `V` has norm at most `2 + ‖V‖` on
`ℓ^p(ℤ, 𝕜)`. -/
theorem norm_discreteSchrodingerCLM_le (V : ℓ^∞(ℤ, 𝕜)) :
    ‖discreteSchrodingerCLM p V‖ ≤ 2 + ‖V‖ := by
  rw [discreteSchrodingerCLM_def, ← one_add_one_eq_two, ← lp.norm_diagonalCLM (p := p) V]
  let S : ℓ^p(ℤ, 𝕜) ≃ₗᵢ[𝕜] ℓ^p(ℤ, 𝕜) :=
    LinearIsometryEquiv.lpCongrLeft p 𝕜 𝕜 (Equiv.addRight (1 : ℤ))
  refine norm_add₃_le.trans ?_
  gcongr
  · exact S.toLinearIsometry.norm_toContinuousLinearMap_le
  · exact S.symm.toLinearIsometry.norm_toContinuousLinearMap_le

end Operator

/-! ### Self-adjointness and spectrum on `ℓ²` -/

/-- The discrete Schrödinger operator with bounded potential is self-adjoint on `ℓ²(ℤ, 𝕜)` if and
only if the potential is real, that is, fixed by conjugation. -/
@[simp]
theorem isSelfAdjoint_discreteSchrodingerCLM_iff {𝕜 : Type*} [RCLike 𝕜] (V : ℓ^∞(ℤ, 𝕜)) :
    IsSelfAdjoint (discreteSchrodingerCLM 2 V) ↔ ∀ n, star (V n) = V n := by
  have hS := IsSelfAdjoint.add_star_self
    (LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 (Equiv.addRight (1 : ℤ)) :
      ℓ^2(ℤ, 𝕜) →L[𝕜] ℓ^2(ℤ, 𝕜))
  rw [LinearIsometryEquiv.star_eq_symm] at hS
  rw [← lp.isSelfAdjoint_diagonalCLM_iff, discreteSchrodingerCLM_def]
  exact ⟨fun h ↦ by simpa using h.sub hS, hS.add⟩

/-- The spectrum of the discrete Schrödinger operator on `ℓ²(ℤ, ℂ)` with real bounded potential `V`
lies in the real interval `[-2 - ‖V‖, 2 + ‖V‖]`. -/
theorem spectrum_discreteSchrodingerCLM_subset {V : ℓ^∞(ℤ, ℂ)} (hV : ∀ n, star (V n) = V n) :
    spectrum ℂ (discreteSchrodingerCLM 2 V) ⊆
      Complex.ofReal '' Set.Icc (-2 - ‖V‖) (2 + ‖V‖) := by
  have hsa := (isSelfAdjoint_discreteSchrodingerCLM_iff V).2 hV
  rw [← neg_add']
  exact hsa.spectrum_subset_ofReal_image_Icc (norm_discreteSchrodingerCLM_le V)

end TauCeti
