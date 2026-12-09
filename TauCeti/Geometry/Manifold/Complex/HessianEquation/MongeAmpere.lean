/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.TopPower
public import TauCeti.Geometry.Manifold.Complex.HessianEquation

/-!
# The complex Monge–Ampère equation as a complex Hessian equation

Let `X` be a complex manifold of complex dimension `n = finrank ℂ E` with a Hermitian metric `κ`,
let `χ` be a real two-form of type (1,1) and `φ` a `C²` function, and write
`χ_φ = χ + i ∂∂bar φ` for the real two-form `χ + TauCeti.ddbarForm E φ`. The Monge–Ampère pair is
`f(μ) = (∏ᵢ μᵢ)^{1/n}` on the positive orthant `Γ_n = {μ | ∀ i, 0 < μ i}`
(`TauCeti.isAdmissiblePair_prod_rpow`). This file identifies the complex Hessian equation
`f(λ_κ[χ_φ]) = c·e^F` for this pair with the complex Monge–Ampère equation
`χ_φ^n = c^n e^{nF} κ^n`.

* `φ` is `(χ, Γ_n)`-admissible exactly when it is `C²` and `χ_φ > 0`, that is,
  `χ_φ(v, J v) > 0` for every nonzero tangent vector `v`
  (`TauCeti.isAdmissiblePotential_setOf_forall_pos_iff`).
* At every point, `χ_φ^n = (∏ᵢ λᵢ[χ_φ])·κ^n`
  (`TauCeti.SmoothTwoForm.Compatible.wedgePow_add_ddbarForm_eq_prod_smul`). So where the product
  of the eigenvalues is nonnegative, `(∏ᵢ λᵢ[χ_φ])^{1/n} = y` for `y ≥ 0` exactly when
  `χ_φ^n = yⁿ·κ^n` (`TauCeti.SmoothTwoForm.Compatible.prod_rpow_relEigenvalueFunction_eq_iff`).
* Consequently the normalized solutions for the Monge–Ampère pair are exactly the normalized
  `C²` potentials with `χ_φ > 0` and `χ_φ^n = c^n e^{nF} κ^n`
  (`TauCeti.isNormalizedSolution_prod_rpow_iff`).

These statements need `n ≥ 1`: in dimension `0` both `f` and every top power are constant `1`,
so the equation `1 = c·e^F` is not a condition on top powers.

## References

* V. Tosatti and B. Weinkove, *The complex Monge–Ampère equation on compact Hermitian manifolds*,
  J. Amer. Math. Soc. 23 (2010), [arXiv:0910.1390](https://arxiv.org/abs/0910.1390). The
  introduction writes the equation as `(ω + i ∂∂bar φ)^n = e^F ω^n` with `ω + i ∂∂bar φ > 0`.
* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1), where the
  Monge–Ampère equation is the case `f = σ_n^{1/n}` of equation (1.1).
-/

public section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ F : X → ℝ} {c : ℝ}

namespace SmoothTwoForm

variable {x : X}

/-- **The top power of `χ + i ∂∂bar φ`.** On a Hermitian manifold, where `χ` has type (1,1) and
`φ` is `C²`, the top power of `χ_φ = χ + i ∂∂bar φ` is `(∏ᵢ λᵢ[χ_φ])·κ^n`, for the eigenvalues
`λ[χ_φ] = λ_κ[χ + i ∂∂bar φ](x)`. -/
theorem Compatible.wedgePow_add_ddbarForm_eq_prod_smul
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
    ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
      (∏ i, relEigenvalueFunction E κ χ φ x i) • (κ.val x).wedgePow (finrank ℂ E) := by
  rw [← relEigenvalueFunction_add_ddbarForm κ χ hφ]
  exact hκ.wedgePow_eq_prod_relEigenvalueFunction_smul fun u v ↦ by simp [hχ]

/-- **The Monge–Ampère equation at a point.** On a Hermitian manifold of positive dimension `n`,
where `χ` has type (1,1), `φ` is `C²` and the eigenvalues `λ[χ_φ]` of `χ_φ = χ + i ∂∂bar φ` have
nonnegative product, `(∏ᵢ λᵢ[χ_φ])^{1/n} = y` for `y ≥ 0` exactly when `χ_φ^n = yⁿ·κ^n`. -/
theorem Compatible.prod_rpow_relEigenvalueFunction_eq_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x)
    (hprod : 0 ≤ ∏ i, relEigenvalueFunction E κ χ φ x i) (hn : finrank ℂ E ≠ 0) {y : ℝ}
    (hy : 0 ≤ y) :
    (∏ i, relEigenvalueFunction E κ χ φ x i) ^ (finrank ℂ E : ℝ)⁻¹ = y ↔
      ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
        y ^ finrank ℂ E • (κ.val x).wedgePow (finrank ℂ E) := by
  -- The top power `κ^n` of the Hermitian metric vanishes nowhere.
  have hκn : (κ.val x).wedgePow (finrank ℂ E) ≠ 0 := by
    have h := hκ.tames.isNondegenerate.volumeForm_apply_ne_zero (finrank_real_of_complex E) x
    rw [← SmoothForm.wedgePow_apply, wedgePow_eq_factorial_smul_volumeForm, Submodule.coe_smul,
      Pi.smul_apply]
    exact smul_ne_zero (by positivity) h
  rw [Real.rpow_inv_eq hprod hy (Nat.cast_ne_zero.2 hn), Real.rpow_natCast,
    hκ.wedgePow_add_ddbarForm_eq_prod_smul hχ hφ]
  exact (smul_left_injective ℝ hκn).eq_iff.symm

end SmoothTwoForm

/-- **Admissibility for the Monge–Ampère cone.** On a Hermitian manifold, for a background `χ` of
type (1,1), a potential `φ` is `(χ, Γ_n)`-admissible exactly when it is `C²` and
`χ_φ = χ + i ∂∂bar φ` is positive: `χ_φ(v, J v) > 0` for every nonzero tangent vector `v`. -/
theorem isAdmissiblePotential_setOf_forall_pos_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) :
    IsAdmissiblePotential κ χ {μ | ∀ i, 0 < μ i} φ ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        ∀ (x : X) (v : E), v ≠ 0 → 0 < (χ + ddbarForm E φ) x ![v, I • v] := by
  have key (x : X) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
      (∀ i, 0 < relEigenvalueFunction E κ χ φ x i) ↔
        ∀ v : E, v ≠ 0 → 0 < (χ + ddbarForm E φ) x ![v, I • v] := by
    rw [hκ.forall_relEigenvalueFunction_pos_iff (hχ x) hφ]
    refine forall₂_congr fun v _ ↦ ?_
    rw [← twoFormHermitianForm_add_ddbarForm hφ, twoFormHermitianForm_def]
  refine ⟨fun h ↦ ⟨h.contMDiff, fun x ↦ (key x h.contMDiff.contMDiffAt).1 (h.mem_cone x)⟩,
    fun h ↦ ⟨h.1, fun x ↦ (key x h.1.contMDiffAt).2 (h.2 x)⟩⟩

/-- **Normalized solutions of the complex Monge–Ampère equation.** On a Hermitian manifold of
positive dimension `n`, for a background `χ` of type (1,1), `(c, φ)` is a normalized solution for
the Monge–Ampère pair `((∏ᵢ μᵢ)^{1/n}, Γ_n)` exactly when `c > 0`, `F` is continuous, `φ` is `C²`
with `χ_φ = χ + i ∂∂bar φ > 0`, `χ_φ^n = c^n e^{nF} κ^n` at every point, and `φ ≤ 0` with a
zero. -/
theorem isNormalizedSolution_prod_rpow_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) (hn : finrank ℂ E ≠ 0) :
    IsNormalizedSolution κ χ {μ | ∀ i, 0 < μ i} (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹)
        F c φ ↔
      0 < c ∧ Continuous F ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        (∀ (x : X) (v : E), v ≠ 0 → 0 < (χ + ddbarForm E φ) x ![v, I • v]) ∧
        (∀ x, ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
          (c ^ finrank ℂ E * Real.exp (finrank ℂ E * F x)) •
            (κ.val x).wedgePow (finrank ℂ E)) ∧
        (∀ x, φ x ≤ 0) ∧ ∃ x, φ x = 0 := by
  have heq (hφ : IsAdmissiblePotential κ χ {μ | ∀ i, 0 < μ i} φ) (hc : 0 < c) (x : X) :
      (∏ i, relEigenvalueFunction E κ χ φ x i) ^ (finrank ℂ E : ℝ)⁻¹ = c * Real.exp (F x) ↔
        ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
          (c ^ finrank ℂ E * Real.exp (finrank ℂ E * F x)) •
            (κ.val x).wedgePow (finrank ℂ E) := by
    rw [Real.exp_natCast_mul, ← mul_pow]
    exact hκ.prod_rpow_relEigenvalueFunction_eq_iff (hχ x) hφ.contMDiff.contMDiffAt
      (Finset.prod_nonneg fun i _ ↦ (hφ.mem_cone x i).le) hn (by positivity)
  constructor
  · intro hs
    exact ⟨hs.constant_pos, hs.continuous_rhs, hs.admissible.contMDiff,
      ((isAdmissiblePotential_setOf_forall_pos_iff hκ hχ).1 hs.admissible).2,
      fun x ↦ (heq hs.admissible hs.constant_pos x).1 (hs.equation x), hs.nonpos,
      hs.exists_eq_zero⟩
  · rintro ⟨hc, hF, hφ, hpos, hMA, hnonpos, hzero⟩
    have hadm := (isAdmissiblePotential_setOf_forall_pos_iff hκ hχ).2 ⟨hφ, hpos⟩
    exact ⟨hc, hF, hadm, fun x ↦ (heq hadm hc x).2 (hMA x), hnonpos, hzero⟩

end TauCeti
