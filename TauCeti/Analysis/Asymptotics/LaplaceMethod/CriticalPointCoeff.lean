/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.HessianMatrix

/-!
# The coefficients of Laplace's method and stationary phase at a critical point

For a complex matrix `B`, `TauCeti.quadDiffOp B` is the constant-coefficient second-order operator
`F ↦ ∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼF` on complex-valued functions on `ℝ^m = Fin m → ℝ`. With `H` the Hessian
matrix `TauCeti.hessianMatrix φ x₀` of `φ` at `x₀`, `Q = quadDiffOp (H⁻¹)` and
`g(x) = φ(x) − φ(x₀) − ½ (x − x₀)ᵀ H (x − x₀)`, the coefficients
`TauCeti.criticalPointCoeff ζ φ A x₀ j` are

`(−ζ)^{−j} ∑_{μ=0}^{2j} (−1)^μ (2^{j+μ} μ! (j+μ)!)⁻¹ · Q^{j+μ}(g^μ A)(x₀)`,

the operators `L_j` of Hörmander, Theorem 7.7.5, for the phase `−iζφ`: `ζ = −1` gives the
coefficients of Laplace's method and `ζ = i` those of stationary phase.

## Main declarations

* `TauCeti.quadDiffOp`, `TauCeti.criticalPointCoeff`: the definitions, with their defining
  formulas `TauCeti.quadDiffOp_apply` and `TauCeti.criticalPointCoeff_def`.
* `TauCeti.contDiff_quadDiffOp`: the operator `quadDiffOp B` loses two orders of differentiability.
* `TauCeti.criticalPointCoeff_zero`: the coefficient of order zero is `A(x₀)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Theorem 7.7.5, p. 220.
-/

public section

open Finset Matrix

open scoped ContDiff Nat

namespace TauCeti

variable {m : ℕ}

/-- The constant-coefficient second-order operator `F ↦ ∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼ F`, with the second
derivatives taken in the standard basis of `Fin m → ℝ`. -/
noncomputable def quadDiffOp (B : Matrix (Fin m) (Fin m) ℂ) (F : (Fin m → ℝ) → ℂ)
    (x : Fin m → ℝ) : ℂ :=
  ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1)

/-- The coefficients of Laplace's method (`ζ = −1`) and of stationary phase (`ζ = i`) at a
nondegenerate critical point `x₀` of `phi` (Hörmander's operator `L_j` of Theorem 7.7.5, with
`f = −iζphi`): with `H` the Hessian matrix, `Q = ∑ᵢⱼ (H⁻¹)ᵢⱼ ∂ᵢ∂ⱼ` and
`g x = phi x − phi x₀ − (x − x₀)ᵀ H (x − x₀) / 2`,
`c_j = (−ζ)^{−j} ∑_{μ ≤ 2j} (−1)^μ Q^{j+μ}(g^μ A)(x₀) / (2^{j+μ} μ! (j+μ)!)`. -/
noncomputable def criticalPointCoeff (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) (j : ℕ) : ℂ :=
  (-ζ)⁻¹ ^ j * ∑ μ ∈ range (2 * j + 1),
    (-1) ^ μ / ((2 : ℂ) ^ (j + μ) * (μ ! : ℂ) * ((j + μ)! : ℂ)) *
      (quadDiffOp ((hessianMatrix phi x₀)⁻¹.map ((↑) : ℝ → ℂ)))^[j + μ]
        (fun x => (((phi x - phi x₀ - (x - x₀) ⬝ᵥ (hessianMatrix phi x₀ *ᵥ (x - x₀)) / 2 : ℝ))
          : ℂ) ^ μ * A x) x₀

/-- The defining formula of `quadDiffOp`: `∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼ F (x)`. -/
theorem quadDiffOp_apply (B : Matrix (Fin m) (Fin m) ℂ) (F : (Fin m → ℝ) → ℂ) (x : Fin m → ℝ) :
    quadDiffOp B F x =
      ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) :=
  (rfl)

/-- The operator `quadDiffOp B` loses two orders of differentiability. -/
theorem contDiff_quadDiffOp (B : Matrix (Fin m) (Fin m) ℂ) {F : (Fin m → ℝ) → ℂ} {k n : ℕ∞ω}
    (hF : ContDiff ℝ n F) (hkn : k + 2 ≤ n) : ContDiff ℝ k (quadDiffOp B F) := by
  have hF2 : ContDiff ℝ k (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := k + 1) (by rwa [add_assoc, one_add_one_eq_two])).fderiv_right le_rfl
  have heq : quadDiffOp B F = fun x ↦
      ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) :=
    funext (quadDiffOp_apply B F)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul ((hF2.clm_apply contDiff_const).clm_apply contDiff_const)

/-- The defining formula of `criticalPointCoeff`. -/
theorem criticalPointCoeff_def (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) (j : ℕ) :
    criticalPointCoeff ζ phi A x₀ j = (-ζ)⁻¹ ^ j * ∑ μ ∈ range (2 * j + 1),
      (-1) ^ μ / ((2 : ℂ) ^ (j + μ) * (μ ! : ℂ) * ((j + μ)! : ℂ)) *
        (quadDiffOp ((hessianMatrix phi x₀)⁻¹.map ((↑) : ℝ → ℂ)))^[j + μ]
          (fun x => (((phi x - phi x₀ - (x - x₀) ⬝ᵥ (hessianMatrix phi x₀ *ᵥ (x - x₀)) / 2 : ℝ))
            : ℂ) ^ μ * A x) x₀ :=
  (rfl)

/-- The coefficient of order zero is the value of the amplitude at the critical point. -/
@[simp]
theorem criticalPointCoeff_zero (ζ : ℂ) (phi : (Fin m → ℝ) → ℝ) (A : (Fin m → ℝ) → ℂ)
    (x₀ : Fin m → ℝ) : criticalPointCoeff ζ phi A x₀ 0 = A x₀ := by
  simp [criticalPointCoeff]

end TauCeti
