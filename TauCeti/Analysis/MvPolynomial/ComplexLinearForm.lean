/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Bidegree

/-!
# Complex linear forms as polynomials in `z` and `conj z`

For a vector `η ∈ ℂ^ι`, polynomials in the variables `zⱼ = X (Sum.inl j)` and
`ζⱼ = X (Sum.inr j)`, where `ζⱼ` stands for `conj zⱼ`:

* `TauCeti.complexLinearForm η`: `w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ`, of bidegree `(1, 0)`;
* `TauCeti.conjLinearForm η`: `v = ∑ⱼ ηⱼ ζⱼ`, standing for `conj w`, of bidegree `(0, 1)`;
* `TauCeti.transverseNormSq η`: `s = |z|² - w v`, of bidegree `(1, 1)`. At `z = ξ` its value is
  `‖ξ‖² - ‖⟪η, ξ⟫‖²`, which for a unit vector `η` is the squared norm of the component of `ξ`
  orthogonal to `η`.

These are the complex counterparts of `TauCeti.linearForm`. Each comes with its partial
derivatives, its value at `(ξ, conj ξ)` and its bidegree.

## Main results

* `TauCeti.eval_complexLinearForm`, `TauCeti.eval_conjLinearForm`,
  `TauCeti.eval_transverseNormSq`: the values at `zⱼ ↦ ξⱼ`, `ζⱼ ↦ conj ξⱼ`.
* `TauCeti.isWeightedHomogeneous_complexLinearForm`,
  `TauCeti.isWeightedHomogeneous_conjLinearForm`, `TauCeti.isWeightedHomogeneous_transverseNormSq`:
  the bidegrees `(1, 0)`, `(0, 1)` and `(1, 1)`.

Adapted from lean-SFVK (B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>), file
`SFVK/Spheres/Basic/Disk.lean`.
-/

public section

noncomputable section

open MvPolynomial
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The linear form `w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ` in the variables `zⱼ = X (Sum.inl j)`. -/
def complexLinearForm (η : EuclideanSpace ℂ ι) : MvPolynomial (ι ⊕ ι) ℂ :=
  ∑ j, C (conj (η j)) * X (Sum.inl j)

/-- The linear form `v = ∑ⱼ ηⱼ ζⱼ` in the variables `ζⱼ = X (Sum.inr j)`, which stand for
`conj zⱼ`; it stands for `conj ⟪η, z⟫`. -/
def conjLinearForm (η : EuclideanSpace ℂ ι) : MvPolynomial (ι ⊕ ι) ℂ :=
  ∑ j, C (η j) * X (Sum.inr j)

/-- The polynomial `s = |z|² - w v`, with `w = complexLinearForm η` and `v = conjLinearForm η`.
At `(ξ, conj ξ)` its value is `‖ξ‖² - ‖⟪η, ξ⟫‖²` (`TauCeti.eval_transverseNormSq`). -/
def transverseNormSq (η : EuclideanSpace ℂ ι) : MvPolynomial (ι ⊕ ι) ℂ :=
  complexNormSq ι ℂ - complexLinearForm η * conjLinearForm η

/-- The linear form `w` is `∑ⱼ conj ηⱼ zⱼ`. -/
theorem complexLinearForm_def (η : EuclideanSpace ℂ ι) :
    complexLinearForm η = ∑ j, C (conj (η j)) * X (Sum.inl j) := by
  rw [complexLinearForm]

/-- The linear form `v` is `∑ⱼ ηⱼ ζⱼ`. -/
theorem conjLinearForm_def (η : EuclideanSpace ℂ ι) :
    conjLinearForm η = ∑ j, C (η j) * X (Sum.inr j) := by
  rw [conjLinearForm]

/-- The polynomial `s` is `|z|² - w v`. -/
theorem transverseNormSq_def (η : EuclideanSpace ℂ ι) :
    transverseNormSq η = complexNormSq ι ℂ - complexLinearForm η * conjLinearForm η := by
  rw [transverseNormSq]

/-- `∂w/∂zⱼ = conj ηⱼ`. -/
@[simp]
theorem pderiv_inl_complexLinearForm (η : EuclideanSpace ℂ ι) (j : ι) :
    pderiv (Sum.inl j) (complexLinearForm η) = C (conj (η j)) := by
  classical
  simp [complexLinearForm_def, pderiv_X, Pi.single_apply]

/-- `∂w/∂ζⱼ = 0`. -/
@[simp]
theorem pderiv_inr_complexLinearForm (η : EuclideanSpace ℂ ι) (j : ι) :
    pderiv (Sum.inr j) (complexLinearForm η) = 0 := by
  classical
  simp [complexLinearForm_def, pderiv_X]

/-- `∂v/∂zⱼ = 0`. -/
@[simp]
theorem pderiv_inl_conjLinearForm (η : EuclideanSpace ℂ ι) (j : ι) :
    pderiv (Sum.inl j) (conjLinearForm η) = 0 := by
  classical
  simp [conjLinearForm_def, pderiv_X]

/-- `∂v/∂ζⱼ = ηⱼ`. -/
@[simp]
theorem pderiv_inr_conjLinearForm (η : EuclideanSpace ℂ ι) (j : ι) :
    pderiv (Sum.inr j) (conjLinearForm η) = C (η j) := by
  classical
  simp [conjLinearForm_def, pderiv_X, Pi.single_apply]

/-- `∂s/∂zⱼ = ζⱼ - conj ηⱼ v`. -/
@[simp]
theorem pderiv_inl_transverseNormSq (η : EuclideanSpace ℂ ι) (j : ι) :
    pderiv (Sum.inl j) (transverseNormSq η) =
      X (Sum.inr j) - C (conj (η j)) * conjLinearForm η := by
  classical
  simp [transverseNormSq_def, complexNormSq_def, pderiv_X, Pi.single_apply, mul_comm]

/-- `∂s/∂ζⱼ = zⱼ - w ηⱼ`. -/
@[simp]
theorem pderiv_inr_transverseNormSq (η : EuclideanSpace ℂ ι) (j : ι) :
    pderiv (Sum.inr j) (transverseNormSq η) = X (Sum.inl j) - complexLinearForm η * C (η j) := by
  classical
  simp [transverseNormSq_def, complexNormSq_def, pderiv_X, Pi.single_apply]

/-- At `zⱼ ↦ ξⱼ`, the linear form `w` takes the value `⟪η, ξ⟫`. -/
@[simp]
theorem eval_complexLinearForm (η ξ : EuclideanSpace ℂ ι) :
    eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (complexLinearForm η) = ⟪η, ξ⟫_ℂ := by
  simp [complexLinearForm_def, PiLp.inner_apply, mul_comm]

/-- At `ζⱼ ↦ conj ξⱼ`, the linear form `v` takes the value `conj ⟪η, ξ⟫`. -/
@[simp]
theorem eval_conjLinearForm (η ξ : EuclideanSpace ℂ ι) :
    eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (conjLinearForm η) = conj ⟪η, ξ⟫_ℂ := by
  simp [conjLinearForm_def, PiLp.inner_apply, mul_comm]

/-- At `zⱼ ↦ ξⱼ`, `ζⱼ ↦ conj ξⱼ`, the polynomial `s` takes the value `‖ξ‖² - ‖⟪η, ξ⟫‖²`. -/
@[simp]
theorem eval_transverseNormSq (η ξ : EuclideanSpace ℂ ι) :
    eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) (transverseNormSq η) =
      ((‖ξ‖ ^ 2 - ‖⟪η, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [transverseNormSq_def, map_sub, map_mul, eval_complexLinearForm, eval_conjLinearForm,
    eval_complexNormSq, Complex.mul_conj, Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The linear form `w` has bidegree `(1, 0)`. -/
theorem isWeightedHomogeneous_complexLinearForm (η : EuclideanSpace ℂ ι) :
    (complexLinearForm η).IsWeightedHomogeneous (bidegreeWeight ι) (1, 0) := by
  rw [← mem_weightedHomogeneousSubmodule, complexLinearForm_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (by
    simpa [bidegreeWeight_inl] using isWeightedHomogeneous_X ℂ (bidegreeWeight ι) (.inl j))

/-- The linear form `v` has bidegree `(0, 1)`. -/
theorem isWeightedHomogeneous_conjLinearForm (η : EuclideanSpace ℂ ι) :
    (conjLinearForm η).IsWeightedHomogeneous (bidegreeWeight ι) (0, 1) := by
  rw [← mem_weightedHomogeneousSubmodule, conjLinearForm_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (by
    simpa [bidegreeWeight_inr] using isWeightedHomogeneous_X ℂ (bidegreeWeight ι) (.inr j))

/-- The polynomial `s = |z|² - w v` has bidegree `(1, 1)`. -/
theorem isWeightedHomogeneous_transverseNormSq (η : EuclideanSpace ℂ ι) :
    (transverseNormSq η).IsWeightedHomogeneous (bidegreeWeight ι) (1, 1) := by
  rw [← mem_weightedHomogeneousSubmodule, transverseNormSq_def]
  refine Submodule.sub_mem _ (isWeightedHomogeneous_complexNormSq ι ℂ) ?_
  simpa using (isWeightedHomogeneous_complexLinearForm η).mul
    (isWeightedHomogeneous_conjLinearForm η)

end TauCeti
