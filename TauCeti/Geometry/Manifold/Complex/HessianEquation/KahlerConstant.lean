/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
public import TauCeti.Geometry.Manifold.Complex.HessianEquation
public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import TauCeti.Geometry.Manifold.Complex.DdbarForm.KahlerInvariance
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.MixedPower
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.TopPower

/-!
# The constant of a complex Hessian equation in the Kähler case

Let `X` be a compact complex manifold of dimension `n` with a Hermitian metric `κ`, and let `χ` be a
real two-form of type (1,1). In the equation `f(λ_κ[χ + i∂∂bar φ]) = c·e^F` the constant `c` is part
of the unknown. When `κ` and `χ` are closed, the integrals of the elementary symmetric functions of
the eigenvalues do not depend on `φ`:

`∫ σ_k(λ_κ[χ + i∂∂bar φ]) κ^n = binom(n, k) ∫ χ^k ∧ κ^(n-k)`

(`TauCeti.SmoothTwoForm.Compatible.formPowIntegral_esymm_relEigenvalueFunction`), so for the
`σ_k`-Hessian and Monge–Ampère equations the constant is determined by the data `κ`, `χ`, `F`.

* For the Hessian pair `(σ_k^{1/k}, Γ_k)`,
  `c^k = binom(n, k) ∫ χ^k ∧ κ^(n-k) / ∫ e^{kF} κ^n`
  (`TauCeti.IsNormalizedSolution.pow_constant_eq_of_isClosed_of_esymm`).
* For the Monge–Ampère pair `((∏ᵢ μᵢ)^{1/n}, Γ_n)`, `c^n = ∫ χ^n / ∫ e^{nF} κ^n`
  (`TauCeti.IsNormalizedSolution.pow_constant_eq_of_isClosed_of_prod`). Here only `χ` needs to be
  closed. In the form `c^n ∫ e^{nF} κ^n = ∫ χ^n` it also holds in dimension zero
  (`TauCeti.IsNormalizedSolution.pow_constant_mul_formPowIntegral_exp_eq_of_isClosed_of_prod`).

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1).
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Module MvPolynomial
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {κ χ : SmoothTwoForm 𝓘(ℝ, E) X} {φ F : X → ℝ} {c : ℝ}

/-- **Kähler invariance of the integral of `σ_k`.** On a compact complex manifold of dimension `n`
with a closed Hermitian metric `κ`, a closed real two-form `χ` of type (1,1) and a `C²` function
`φ` satisfy `∫ σ_k(λ_κ[χ + i∂∂bar φ]) κ^n = binom(n, k) ∫ χ^k ∧ κ^(n-k)` for `k ≤ n`. -/
theorem SmoothTwoForm.Compatible.formPowIntegral_esymm_relEigenvalueFunction
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hχ : ∀ (x : X) (u v : E), χ.val x ![I • u, I • v] = χ.val x ![u, v]) (hdχ : χ.IsClosed)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) {k : ℕ} (hk : k ≤ finrank ℂ E) :
    formPowIntegral κ (fun x ↦ eval (relEigenvalueFunction E κ χ.val φ x)
        (esymm (Fin (finrank ℂ E)) ℝ k)) =
      (finrank ℂ E).choose k * integralTopForm ((complexManifoldOrientation E X).reindex
          (finCongr (show 2 * finrank ℂ E = 2 * k + 2 * (finrank ℂ E - k) by omega)))
        (SmoothForm.wedge (SmoothForm.wedgePow χ k)
          (SmoothForm.wedgePow κ (finrank ℂ E - k))).val := by
  have hdeg : 2 * finrank ℂ E = 2 * k + 2 * (finrank ℂ E - k) := by omega
  rw [← integralTopForm_wedgePow_add_ddbarForm_wedge _
      (SmoothForm.mem_closedForms_iff_isClosed.2 hdχ)
      (SmoothForm.wedgePow_mem_closedForms (SmoothForm.mem_closedForms_iff_isClosed.2 hdκ) _) hφ,
    integralTopForm_reindex_finCongr hdeg, formPowIntegral_def]
  refine Eq.trans ?_ (integralTopForm_smul _ _ _)
  congr 1
  funext x
  ext v
  have h := hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul (hχ x) (hφ x)
    (Nat.add_sub_cancel' hk) v
  simp only [Pi.smul_apply, _root_.smul_apply, RoughForm.cast_apply, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply]
  refine Eq.trans ?_ (congrArg ((((finrank ℂ E).choose k : ℕ) : ℝ) • ·) h.symm)
  have hC : (k.factorial * (finrank ℂ E - k).factorial / (finrank ℂ E).factorial : ℝ) =
      ((finrank ℂ E).choose k : ℝ)⁻¹ := by
    rw [Nat.cast_choose ℝ hk, inv_div]
  have hne : ((finrank ℂ E).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [hC, smul_eq_mul, smul_eq_mul]
  field_simp

omit [T2Space X] in
/-- The integral of `exp(a F)` against a Hermitian metric is positive. -/
private theorem formPowIntegral_exp_pos [NeZero (finrank ℂ E)] [Nonempty X]
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hF : Continuous F)
    (a : ℝ) : 0 < formPowIntegral κ (fun x ↦ Real.exp (a * F x)) :=
  hκ.tames.formPowIntegral_pos (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (x₀ := Classical.arbitrary X) (Real.exp_pos _)

/-- **The constant of the complex `σ_k`-Hessian equation in the Kähler case.** On a compact complex
manifold of dimension `n` with a closed Hermitian metric `κ`, for a closed background `χ` of type
(1,1) and `1 ≤ k ≤ n`, the constant of a normalized solution for the Hessian pair
`(σ_k^{1/k}, Γ_k)` is given by `c^k = binom(n, k) ∫ χ^k ∧ κ^(n-k) / ∫ e^{kF} κ^n`. -/
theorem IsNormalizedSolution.pow_constant_eq_of_isClosed_of_esymm {k : ℕ}
    (hs : IsNormalizedSolution κ χ.val (hessianCone (finrank ℂ E) k)
      (fun μ ↦ eval μ (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹) F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hχ : ∀ (x : X) (u v : E), χ.val x ![I • u, I • v] = χ.val x ![u, v]) (hdχ : χ.IsClosed)
    (hk : 1 ≤ k) (hkn : k ≤ finrank ℂ E) :
    c ^ k = (finrank ℂ E).choose k * integralTopForm ((complexManifoldOrientation E X).reindex
          (finCongr (show 2 * finrank ℂ E = 2 * k + 2 * (finrank ℂ E - k) by omega)))
        (SmoothForm.wedge (SmoothForm.wedgePow χ k)
          (SmoothForm.wedgePow κ (finrank ℂ E - k))).val /
      formPowIntegral κ (fun x ↦ Real.exp (k * F x)) := by
  have : NeZero (finrank ℂ E) := ⟨by omega⟩
  have : Nonempty X := hs.exists_eq_zero.nonempty
  rw [eq_div_iff (formPowIntegral_exp_pos hκ hs.continuous_rhs k).ne',
    ← hκ.formPowIntegral_esymm_relEigenvalueFunction hdκ hχ hdχ hs.admissible.contMDiff hkn,
    ← formPowIntegral_const_mul]
  congr 1
  funext x
  rw [Real.exp_natCast_mul, ← mul_pow, ← hs.equation x]
  exact Real.rpow_inv_natCast_pow
    (eval_esymm_pos_of_mem_hessianCone (hs.admissible.mem_cone x)).le (by omega)

/-- **The constant of the complex Monge–Ampère equation in the Kähler case.** On a compact complex
manifold of positive dimension `n` with a Hermitian metric `κ`, for a closed background `χ` of type
(1,1), the constant of a normalized solution for the Monge–Ampère pair is given by
`c^n = ∫ χ^n / ∫ e^{nF} κ^n`. -/
theorem IsNormalizedSolution.pow_constant_eq_of_isClosed_of_prod
    (hs : IsNormalizedSolution κ χ.val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ.val x ![I • u, I • v] = χ.val x ![u, v]) (hdχ : χ.IsClosed)
    (hn : finrank ℂ E ≠ 0) :
    c ^ finrank ℂ E =
      formPowIntegral χ 1 / formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) := by
  have : NeZero (finrank ℂ E) := ⟨hn⟩
  have : Nonempty X := hs.exists_eq_zero.nonempty
  rw [eq_div_iff (formPowIntegral_exp_pos hκ hs.continuous_rhs _).ne', ← hs.formPowIntegral_eq]
  have h := integralTopForm_wedgePow_add_ddbarForm (complexManifoldOrientation E X)
    (SmoothForm.mem_closedForms_iff_isClosed.2 hdχ) hs.admissible.contMDiff
  have hχ1 : (fun x ↦ (1 : X → ℝ) x • (SmoothForm.wedgePow χ (finrank ℂ E)).val x) =
      (SmoothForm.wedgePow χ (finrank ℂ E)).val := funext fun x ↦ one_smul ℝ _
  rw [formPowIntegral_def χ, hχ1, ← h, formPowIntegral_def]
  congr 1
  funext x
  refine Eq.trans ?_ (hκ.wedgePow_add_ddbarForm_eq_prod_smul (hχ x)
    (hs.admissible.contMDiff x)).symm
  rw [SmoothForm.wedgePow_apply, Real.rpow_inv_natCast_pow
    (Finset.prod_nonneg fun i _ ↦ (hs.admissible.mem_cone x i).le) hn]

/-- **The constant of the complex Monge–Ampère equation in the Kähler case, in any dimension.**
On a compact complex manifold of dimension `n` with a Hermitian metric `κ`, for a closed
background `χ` of type (1,1), a normalized solution for the Monge–Ampère pair has
`c^n ∫ e^{nF} κ^n = ∫ χ^n`. -/
theorem IsNormalizedSolution.pow_constant_mul_formPowIntegral_exp_eq_of_isClosed_of_prod
    (hs : IsNormalizedSolution κ χ.val {μ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹) F c φ)
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ.val x ![I • u, I • v] = χ.val x ![u, v]) (hdχ : χ.IsClosed) :
    c ^ finrank ℂ E * formPowIntegral κ (fun x ↦ Real.exp (finrank ℂ E * F x)) =
      formPowIntegral χ 1 := by
  rcases eq_or_ne (finrank ℂ E) 0 with h0 | hn
  · -- In dimension zero both top powers are the empty wedge power, the constant `1`.
    have hw : SmoothForm.wedgePow χ (finrank ℂ E) = SmoothForm.wedgePow κ (finrank ℂ E) := by
      generalize finrank ℂ E = m at h0 ⊢
      subst h0
      exact SmoothForm.wedgePow_zero_eq χ κ
    have he : (fun x ↦ Real.exp (finrank ℂ E * F x)) = 1 := by
      funext x
      simp [h0]
    rw [he, h0, pow_zero, one_mul, formPowIntegral_def, formPowIntegral_def, hw]
  have : NeZero (finrank ℂ E) := ⟨hn⟩
  have : Nonempty X := hs.exists_eq_zero.nonempty
  rw [hs.pow_constant_eq_of_isClosed_of_prod hκ hχ hdχ hn,
    div_mul_cancel₀ _ (formPowIntegral_exp_pos hκ hs.continuous_rhs _).ne']

end TauCeti
