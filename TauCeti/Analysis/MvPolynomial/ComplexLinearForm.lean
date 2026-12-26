/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Bidegree
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Complex linear forms as polynomials in `z` and `conj z`

For a vector `η ∈ ℂ^ι`, polynomials in the variables `zⱼ = X (Sum.inl j)` and
`ζⱼ = X (Sum.inr j)`, where `ζⱼ` stands for `conj zⱼ`:

* `TauCeti.complexLinearForm η`: `w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ`, of bidegree `(1, 0)`;
* `TauCeti.conjLinearForm η`: `v = ∑ⱼ ηⱼ ζⱼ`, standing for `conj w`, of bidegree `(0, 1)`;
* `TauCeti.transverseNormSq η`: `s = |z|² - w v`, of bidegree `(1, 1)`. At `z = ξ` its value is
  `‖ξ‖² - ‖⟪η, ξ⟫‖²`, which for a unit vector `η` is the squared norm of the component of `ξ`
  orthogonal to `η`.

`TauCeti.evalC ξ` evaluates at `(ξ, conj ξ)` over any `RCLike` field.

These are the complex counterparts of `TauCeti.linearForm`. Each comes with its partial
derivatives, its value at `(ξ, conj ξ)` and its bidegree.

The proof of harmonicity of `TauCeti.diskHarmonic` uses the product rule to compute the
complex Laplacian of each term `s^a w^b v^c`. We give the identities it needs for
`L = MvPolynomial.complexLaplacian` and `Γ = MvPolynomial.complexGradientPairing`.

## Main results

* `TauCeti.evalC_complexLinearForm`, `TauCeti.evalC_conjLinearForm`,
  `TauCeti.evalC_transverseNormSq`: the values at `zⱼ ↦ ξⱼ`, `ζⱼ ↦ conj ξⱼ`.
* `TauCeti.isWeightedHomogeneous_complexLinearForm`,
  `TauCeti.isWeightedHomogeneous_conjLinearForm`, `TauCeti.isWeightedHomogeneous_transverseNormSq`:
  the bidegrees `(1, 0)`, `(0, 1)` and `(1, 1)`.
* `TauCeti.complexLaplacian_complexLinearForm`, `TauCeti.complexLaplacian_conjLinearForm`
  and their `_pow` variants show that `L` vanishes on `w`, `v` and their powers for any `η`.

For a unit axis `η` in dimension `n = Fintype.card ι`, we also prove

* `TauCeti.complexLaplacian_transverseNormSq` and
  `TauCeti.complexLaplacian_transverseNormSq_pow_succ` give `L(s) = n - 1` and
  `L(s^(k+1)) = (k+1)(k+n-1)s^k`.
* `TauCeti.complexGradientPairing_transverseNormSq_self` gives `Γ(s, s) = 2s`.
* `TauCeti.complexGradientPairing_transverseNormSq_complexLinearForm` and
  `TauCeti.complexGradientPairing_transverseNormSq_conjLinearForm` give
  `Γ(s, w) = Γ(s, v) = 0`.
* `TauCeti.complexGradientPairing_complexLinearForm_pow_conjLinearForm_pow` gives
  `Γ(w^b, v^c) = b c w^(b-1) v^(c-1)`.
* `TauCeti.complexLaplacian_transverseNormSq_pow_mul_complexLinearForm_pow_mul_conjLinearForm_pow`
  computes `L(s^a w^b v^c)`.

These use `EuclideanSpace.sum_conj_mul_self`: `∑ⱼ conj xⱼ xⱼ = ‖x‖²` for a Euclidean vector `x`.

Adapted from lean-SFVK (B. Braams, `lean-SFVK`, <https://github.com/bjbraams/lean-SFVK>), file
`SFVK/Spheres/Basic/Disk.lean`.
-/

public section

noncomputable section

open MvPolynomial
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- Evaluate a polynomial in two families of variables at `(ξ, conj ξ)`. -/
def evalC (ξ : EuclideanSpace 𝕜 ι) : MvPolynomial (ι ⊕ ι) 𝕜 →+* 𝕜 :=
  eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j))

theorem evalC_def (ξ : EuclideanSpace 𝕜 ι) :
    evalC ξ = eval (Sum.elim (fun j ↦ ξ j) fun j ↦ conj (ξ j)) := by
  rw [evalC]

@[simp]
theorem evalC_C (ξ : EuclideanSpace 𝕜 ι) (a : 𝕜) : evalC ξ (C a) = a := by
  simp [evalC_def]

@[simp]
theorem evalC_X_inl (ξ : EuclideanSpace 𝕜 ι) (j : ι) : evalC ξ (X (.inl j)) = ξ j := by
  simp [evalC_def]

@[simp]
theorem evalC_X_inr (ξ : EuclideanSpace 𝕜 ι) (j : ι) : evalC ξ (X (.inr j)) = conj (ξ j) := by
  simp [evalC_def]

/-- Evaluation at `(ξ, conj ξ)` turns scalar multiplication into multiplication. -/
@[simp]
theorem evalC_smul (ξ : EuclideanSpace 𝕜 ι) (a : 𝕜) (f : MvPolynomial (ι ⊕ ι) 𝕜) :
    evalC ξ (a • f) = a * evalC ξ f := by
  rw [smul_eq_C_mul, map_mul, evalC_C]

variable [Fintype ι]

/-- At `(ξ, conj ξ)`, the squared norm polynomial takes the value `‖ξ‖²`. -/
@[simp]
theorem evalC_complexNormSq (ξ : EuclideanSpace 𝕜 ι) :
    evalC ξ (complexNormSq ι 𝕜) = (‖ξ‖ : 𝕜) ^ 2 := by
  rw [evalC_def, eval_complexNormSq, ← EuclideanSpace.sum_conj_mul_self]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The linear form `w = ⟪η, z⟫ = ∑ⱼ conj ηⱼ zⱼ` in the variables `zⱼ = X (Sum.inl j)`. -/
def complexLinearForm (η : EuclideanSpace ℂ ι) : MvPolynomial (ι ⊕ ι) ℂ :=
  ∑ j, C (conj (η j)) * X (Sum.inl j)

/-- The linear form `v = ∑ⱼ ηⱼ ζⱼ` in the variables `ζⱼ = X (Sum.inr j)`, which stand for
`conj zⱼ`; it stands for `conj ⟪η, z⟫`. -/
def conjLinearForm (η : EuclideanSpace ℂ ι) : MvPolynomial (ι ⊕ ι) ℂ :=
  ∑ j, C (η j) * X (Sum.inr j)

/-- The polynomial `s = |z|² - w v`, with `w = complexLinearForm η` and `v = conjLinearForm η`.
At `(ξ, conj ξ)` its value is `‖ξ‖² - ‖⟪η, ξ⟫‖²` (`TauCeti.evalC_transverseNormSq`). -/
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
theorem evalC_complexLinearForm (η ξ : EuclideanSpace ℂ ι) :
    evalC ξ (complexLinearForm η) = ⟪η, ξ⟫_ℂ := by
  simp [complexLinearForm_def, PiLp.inner_apply, mul_comm]

/-- At `ζⱼ ↦ conj ξⱼ`, the linear form `v` takes the value `conj ⟪η, ξ⟫`. -/
@[simp]
theorem evalC_conjLinearForm (η ξ : EuclideanSpace ℂ ι) :
    evalC ξ (conjLinearForm η) = conj ⟪η, ξ⟫_ℂ := by
  simp [conjLinearForm_def, PiLp.inner_apply, mul_comm]

/-- At `zⱼ ↦ ξⱼ`, `ζⱼ ↦ conj ξⱼ`, the polynomial `s` takes the value `‖ξ‖² - ‖⟪η, ξ⟫‖²`. -/
@[simp]
theorem evalC_transverseNormSq (η ξ : EuclideanSpace ℂ ι) :
    evalC ξ (transverseNormSq η) =
      ((‖ξ‖ ^ 2 - ‖⟪η, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [transverseNormSq_def, map_sub, map_mul, evalC_complexLinearForm, evalC_conjLinearForm,
    evalC_complexNormSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp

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

/-- The complex Laplacian annihilates `complexLinearForm η`. -/
@[simp] theorem complexLaplacian_complexLinearForm (η : EuclideanSpace ℂ ι) :
    complexLaplacian (complexLinearForm η) = 0 :=
  (isWeightedHomogeneous_complexLinearForm η).complexLaplacian_eq_zero_right

/-- Every power of `complexLinearForm η` is harmonic. -/
@[simp] theorem complexLaplacian_complexLinearForm_pow (η : EuclideanSpace ℂ ι) (k : ℕ) :
    complexLaplacian (complexLinearForm η ^ k) = 0 := by
  simp [complexLaplacian_apply]

/-- The complex Laplacian annihilates `conjLinearForm η`. -/
@[simp] theorem complexLaplacian_conjLinearForm (η : EuclideanSpace ℂ ι) :
    complexLaplacian (conjLinearForm η) = 0 :=
  (isWeightedHomogeneous_conjLinearForm η).complexLaplacian_eq_zero_left

/-- Every power of `conjLinearForm η` is harmonic. -/
@[simp] theorem complexLaplacian_conjLinearForm_pow (η : EuclideanSpace ℂ ι) (k : ℕ) :
    complexLaplacian (conjLinearForm η ^ k) = 0 := by
  simp [complexLaplacian_apply]

section Unit

variable {η : EuclideanSpace ℂ ι} (hη : ‖η‖ = 1)
include hη

private theorem sum_C_conj_mul_C : ∑ j, C (conj (η j)) * C (η j) =
    (1 : MvPolynomial (ι ⊕ ι) ℂ) := by
  simp_rw [← C_mul, ← map_sum, EuclideanSpace.sum_conj_mul_self, hη]
  simp

/-- Multiplying `f` by `C (conj ηⱼ) C ηⱼ` and summing over `j` gives `f`, since `‖η‖ = 1`. -/
private theorem sum_mul_C_conj_mul_C (f : MvPolynomial (ι ⊕ ι) ℂ) :
    ∑ j, f * (C (conj (η j)) * C (η j)) = f := by
  rw [← Finset.mul_sum, sum_C_conj_mul_C hη, mul_one]

/-- For a unit axis, the gradient pairing of `w` with its conjugate `v` is one. -/
@[simp]
theorem complexGradientPairing_complexLinearForm_conjLinearForm :
    complexGradientPairing (complexLinearForm η) (conjLinearForm η) = 1 := by
  simp [complexGradientPairing_def, sum_C_conj_mul_C hη]

/-- For a unit axis, the complex Laplacian of `s` is the transverse dimension. -/
@[simp]
theorem complexLaplacian_transverseNormSq :
    complexLaplacian (transverseNormSq η) =
      (Fintype.card ι : MvPolynomial (ι ⊕ ι) ℂ) - 1 := by
  rw [transverseNormSq_def, map_sub, complexLaplacian_mul, complexLaplacian_complexNormSq]
  simp [hη]

/-- For a unit axis, the gradient pairing of `s` with itself is `2s`. -/
@[simp]
theorem complexGradientPairing_transverseNormSq_self :
    complexGradientPairing (transverseNormSq η) (transverseNormSq η) = 2 * transverseNormSq η := by
  have h1 : ∑ j, X (Sum.inr j) * X (Sum.inl j) = complexNormSq ι ℂ := by
    rw [complexNormSq_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ j, X (Sum.inr j) * (complexLinearForm η * C (η j)) =
      complexLinearForm η * conjLinearForm η := by
    rw [conjLinearForm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ j, C (conj (η j)) * conjLinearForm η * X (Sum.inl j) =
      complexLinearForm η * conjLinearForm η := by
    rw [complexLinearForm_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : ∑ j, C (conj (η j)) * conjLinearForm η * (complexLinearForm η * C (η j)) =
      complexLinearForm η * conjLinearForm η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  calc complexGradientPairing (transverseNormSq η) (transverseNormSq η) =
      2 * (∑ j, X (Sum.inr j) * X (Sum.inl j) -
        ∑ j, X (Sum.inr j) * (complexLinearForm η * C (η j)) -
        ∑ j, C (conj (η j)) * conjLinearForm η * X (Sum.inl j) +
        ∑ j, C (conj (η j)) * conjLinearForm η * (complexLinearForm η * C (η j))) := by
        simp only [complexGradientPairing_def, pderiv_inl_transverseNormSq,
          pderiv_inr_transverseNormSq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 2 * transverseNormSq η := by rw [h1, h2, h3, h4, transverseNormSq_def]; ring

/-- For a unit axis, the gradient pairing of `s` with `w` vanishes. -/
@[simp]
theorem complexGradientPairing_transverseNormSq_complexLinearForm :
    complexGradientPairing (transverseNormSq η) (complexLinearForm η) = 0 := by
  have hA : ∑ j, X (Sum.inl j) * C (conj (η j)) = complexLinearForm η := by
    rw [complexLinearForm_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB : ∑ j, complexLinearForm η * C (η j) * C (conj (η j)) = complexLinearForm η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  simp only [complexGradientPairing_def, pderiv_inl_transverseNormSq, pderiv_inr_transverseNormSq,
    pderiv_inl_complexLinearForm, pderiv_inr_complexLinearForm, mul_zero, zero_add, sub_mul,
    Finset.sum_sub_distrib, hA, hB, sub_self]

/-- For a unit axis, the gradient pairing of `s` with `v` vanishes. -/
@[simp]
theorem complexGradientPairing_transverseNormSq_conjLinearForm :
    complexGradientPairing (transverseNormSq η) (conjLinearForm η) = 0 := by
  have hA : ∑ j, X (Sum.inr j) * C (η j) = conjLinearForm η := by
    rw [conjLinearForm_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB : ∑ j, C (conj (η j)) * conjLinearForm η * C (η j) = conjLinearForm η :=
    (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)
  simp only [complexGradientPairing_def, pderiv_inl_transverseNormSq, pderiv_inr_transverseNormSq,
    pderiv_inl_conjLinearForm, pderiv_inr_conjLinearForm, mul_zero, add_zero, sub_mul,
    Finset.sum_sub_distrib, hA, hB, sub_self]

/-- For a unit axis, the gradient pairing of `w^b` and `v^c` is `bc w^(b-1) v^(c-1)`. -/
@[simp]
theorem complexGradientPairing_complexLinearForm_pow_conjLinearForm_pow (b c : ℕ) :
    complexGradientPairing (complexLinearForm η ^ b) (conjLinearForm η ^ c) =
      (b * c : MvPolynomial (ι ⊕ ι) ℂ) * complexLinearForm η ^ (b - 1) *
        conjLinearForm η ^ (c - 1) := by
  simp only [complexGradientPairing_def, pderiv_pow, pderiv_inl_complexLinearForm,
    pderiv_inr_complexLinearForm, pderiv_inl_conjLinearForm, pderiv_inr_conjLinearForm, mul_zero,
    add_zero]
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (sum_mul_C_conj_mul_C hη _)

/-- For a unit axis in dimension `n = Fintype.card ι`, `L(s^(k+1)) = (k+1)(k+n-1)s^k`. -/
@[simp]
theorem complexLaplacian_transverseNormSq_pow_succ (k : ℕ) :
    complexLaplacian (transverseNormSq η ^ (k + 1)) =
      ((k + 1) * (k + Fintype.card ι - 1) : MvPolynomial (ι ⊕ ι) ℂ) *
        transverseNormSq η ^ k := by
  induction k with
  | zero => simp [complexLaplacian_transverseNormSq hη]
  | succ k ih =>
    rw [pow_succ', complexLaplacian_mul, ih, complexLaplacian_transverseNormSq hη,
      complexGradientPairing_pow_right,
      complexGradientPairing_transverseNormSq_self hη, Nat.add_sub_cancel]
    push_cast
    ring

/-- **The complex Laplacian of `sᵃ wᵇ vᶜ`** for a unit axis in dimension
`n = Fintype.card ι` is `a(a + n - 2) sᵃ⁻¹ wᵇ vᶜ + bc sᵃ wᵇ⁻¹ vᶜ⁻¹`. -/
theorem complexLaplacian_transverseNormSq_pow_mul_complexLinearForm_pow_mul_conjLinearForm_pow
    (a b c : ℕ) :
    complexLaplacian (transverseNormSq η ^ a * (complexLinearForm η ^ b * conjLinearForm η ^ c)) =
      (a * (a + Fintype.card ι - 2) : MvPolynomial (ι ⊕ ι) ℂ) *
          (transverseNormSq η ^ (a - 1) * (complexLinearForm η ^ b * conjLinearForm η ^ c)) +
        (b * c : MvPolynomial (ι ⊕ ι) ℂ) *
          (transverseNormSq η ^ a *
            (complexLinearForm η ^ (b - 1) * conjLinearForm η ^ (c - 1))) := by
  have hs : complexLaplacian (transverseNormSq η ^ a) =
      (a * (a + Fintype.card ι - 2) : MvPolynomial (ι ⊕ ι) ℂ) *
        transverseNormSq η ^ (a - 1) := by
    rcases a with _ | k
    · rw [pow_zero, ← C_1, complexLaplacian_C]
      simp
    · rw [complexLaplacian_transverseNormSq_pow_succ hη, Nat.add_sub_cancel]
      push_cast
      ring
  -- `Γ(s, wᵇ vᶜ) = 0`, hence `Γ(sᵃ, wᵇ vᶜ) = 0`
  have hx : complexGradientPairing (transverseNormSq η)
      (complexLinearForm η ^ b * conjLinearForm η ^ c) = 0 := by
    rw [complexGradientPairing_mul_right, complexGradientPairing_pow_right,
      complexGradientPairing_pow_right,
      complexGradientPairing_transverseNormSq_complexLinearForm hη,
      complexGradientPairing_transverseNormSq_conjLinearForm hη]
    ring
  have hc : complexGradientPairing (transverseNormSq η ^ a)
      (complexLinearForm η ^ b * conjLinearForm η ^ c) = 0 := by
    rw [complexGradientPairing_comm, complexGradientPairing_pow_right,
      complexGradientPairing_comm, hx, mul_zero]
  rw [complexLaplacian_mul, complexLaplacian_mul, complexLaplacian_complexLinearForm_pow,
    complexLaplacian_conjLinearForm_pow, hs, hc,
    complexGradientPairing_complexLinearForm_pow_conjLinearForm_pow hη]
  ring

end Unit

end TauCeti
