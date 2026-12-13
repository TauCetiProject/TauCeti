/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.MixedPower
public import TauCeti.Geometry.Manifold.Complex.HessianEquation

/-!
# The complex `σ_k`-Hessian equation in terms of mixed wedge powers

Let `X` be a complex manifold of complex dimension `n = finrank ℂ E` with a Hermitian metric `κ`,
let `χ` be a real two-form of type (1,1) and `φ` a `C²` function, and write
`χ_φ = χ + i ∂∂bar φ` for the real two-form `χ + TauCeti.ddbarForm E φ`. For `1 ≤ k ≤ n`, the
Hessian pair is `f(μ) = σ_k(μ)^{1/k}` on the Hessian cone
`Γ_k = {μ | σ_1(μ) > 0, …, σ_k(μ) > 0}` (`TauCeti.hessianCone`,
`TauCeti.isAdmissiblePair_esymm_rpow`). This file rewrites the complex Hessian equation
`f(λ_κ[χ_φ]) = c·e^F` for this pair in terms of the mixed top-degree forms
`χ_φ^j ∧ κ^{n-j}`, as it is usually written for the complex Hessian equation.

The input is the mixed-power identity
`χ_φ^j ∧ κ^{n-j} = binom(n, j)⁻¹ σ_j(λ_κ[χ_φ]) κ^n`
(`TauCeti.SmoothTwoForm.Compatible.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul`). Since mixed
powers are forms of degree `2j + 2(n - j)`, they are compared with `κ^n` after reindexing the
tangent frame along `2j + 2(n - j) = 2n`.

* `σ_j(λ_κ[χ_φ]) > 0` exactly when `χ_φ^j ∧ κ^{n-j}` is positive on every tangent frame on which
  `κ^n` is positive (`TauCeti.SmoothTwoForm.Compatible.esymm_relEigenvalueFunction_pos_iff`).
* Where `σ_k(λ_κ[χ_φ]) ≥ 0`, `σ_k(λ_κ[χ_φ])^{1/k} = y` for `y ≥ 0` exactly when
  `χ_φ^k ∧ κ^{n-k} = binom(n, k)⁻¹ yᵏ κ^n`
  (`TauCeti.SmoothTwoForm.Compatible.esymm_rpow_relEigenvalueFunction_eq_iff`).
* So `φ` is `(χ, Γ_k)`-admissible exactly when it is `C²` and `χ_φ^j ∧ κ^{n-j} > 0` for
  `1 ≤ j ≤ k` (`TauCeti.isAdmissiblePotential_hessianCone_iff`), and the normalized solutions for
  the Hessian pair are exactly the normalized admissible potentials with
  `χ_φ^k ∧ κ^{n-k} = binom(n, k)⁻¹ cᵏ e^{kF} κ^n` (`TauCeti.isNormalizedSolution_esymm_rpow_iff`).

For `k = n` the Hessian cone is the positive orthant (`TauCeti.hessianCone_self`) and `σ_n` is the
product of the entries, so the Hessian pair is then the Monge–Ampère pair, whose equation is
written as `χ_φ^n = cⁿ e^{nF} κ^n` in
`TauCeti.Geometry.Manifold.Complex.HessianEquation.MongeAmpere`.

## References

* S. Dinew and S. Kołodziej, *A priori estimates for complex Hessian equations*,
  Anal. PDE 7 (2014), arXiv:1112.3063v1. The introduction writes the complex Hessian equation
  as `(ω + i ∂∂bar u)^k ∧ ω^{n-k} = f ω^n`, with admissibility a condition on the mixed powers
  `(ω + i ∂∂bar u)^j ∧ ω^{n-j}` for `j ≤ k`, and relates mixed powers to `σ_j` by the form
  identity.
* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1), where the
  Hessian equations are the cases `f = σ_k^{1/k}` of equation (1.1).
-/

public section

open Complex Module ContinuousAlternatingMap MvPolynomial
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ F : X → ℝ} {c : ℝ}

namespace SmoothTwoForm

variable {x : X}

/-- **Positivity of the mixed powers.** On a Hermitian manifold of dimension `n`, where `χ` has
type (1,1) and `φ` is `C²`, for `j ≤ n` the elementary symmetric function `σ_j(λ_κ[χ_φ])` of the
eigenvalues of `χ_φ = χ + i ∂∂bar φ` is positive exactly when the mixed power
`χ_φ^j ∧ κ^{n-j}` is positive on every tangent frame on which `κ^n` is positive. -/
theorem Compatible.esymm_relEigenvalueFunction_pos_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) {j : ℕ} (hj : j ≤ finrank ℂ E) :
    0 < eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ j) ↔
      ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
        0 < (κ.val x).wedgePow (finrank ℂ E) v →
          0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
            (v ∘ Fin.cast (by omega)) := by
  have hC : (0 : ℝ) < j.factorial * (finrank ℂ E - j).factorial / (finrank ℂ E).factorial := by
    positivity
  refine ⟨fun hσ v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul hχ hφ (Nat.add_sub_cancel' hj)]
    exact mul_pos (mul_pos hC hσ) hv
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  -- Evaluate on a tangent basis positively oriented for the complex orientation.
  have : Nonempty (Fin (2 * finrank ℂ E)) := ⟨⟨0, by omega⟩⟩
  let b := ((complexManifoldOrientation E X).orientationAt x).someBasis
    ((Fintype.card_fin _).trans (finrank_real_of_complex E).symm)
  have hb : 0 < (κ.val x).wedgePow (finrank ℂ E) b := by
    simpa only [SmoothForm.wedgePow_apply] using
      hκ.wedgePow_apply_pos b (Orientation.someBasis_orientation _ _)
  have hpos := h b hb
  rw [hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul hχ hφ (Nat.add_sub_cancel' hj)] at hpos
  exact (mul_pos_iff_of_pos_left hC).1 ((mul_pos_iff_of_pos_right hb).1 hpos)

/-- **The `σ_k`-Hessian equation at a point.** On a Hermitian manifold of dimension `n`, where `χ`
has type (1,1), `φ` is `C²` and `σ_k(λ_κ[χ_φ]) ≥ 0` for `χ_φ = χ + i ∂∂bar φ`, for `1 ≤ k ≤ n`
and `y ≥ 0`, `σ_k(λ_κ[χ_φ])^{1/k} = y` exactly when `χ_φ^k ∧ κ^{n-k} = binom(n, k)⁻¹ yᵏ κ^n`. -/
theorem Compatible.esymm_rpow_relEigenvalueFunction_eq_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ finrank ℂ E)
    (hσ : 0 ≤ eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ k)) {y : ℝ}
    (hy : 0 ≤ y) :
    eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹ = y ↔
      ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow (finrank ℂ E - k))
            (v ∘ Fin.cast (by omega)) =
          ((finrank ℂ E).choose k : ℝ)⁻¹ * y ^ k * (κ.val x).wedgePow (finrank ℂ E) v := by
  have hC : (k.factorial * (finrank ℂ E - k).factorial / (finrank ℂ E).factorial : ℝ) =
      ((finrank ℂ E).choose k : ℝ)⁻¹ := by
    rw [Nat.cast_choose ℝ hkn, inv_div]
  have hid := hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul hχ hφ (Nat.add_sub_cancel' hkn)
  simp only [hid, hC]
  rw [Real.rpow_inv_eq hσ hy (by positivity), Real.rpow_natCast]
  refine ⟨fun h v ↦ by rw [h], fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hκ.wedgePow_apply_ne_zero x)
  rw [zero_apply] at hv
  have hbinom : ((finrank ℂ E).choose k : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos hkn).ne')
  exact mul_left_cancel₀ hbinom (mul_right_cancel₀ hv (h v))

end SmoothTwoForm

/-- **Admissibility for the Hessian cone.** On a Hermitian manifold of dimension `n`, for a
background `χ` of type (1,1) and `k ≤ n`, a potential `φ` is `(χ, Γ_k)`-admissible exactly when it
is `C²` and, for `1 ≤ j ≤ k`, the mixed power `χ_φ^j ∧ κ^{n-j}` of `χ_φ = χ + i ∂∂bar φ` is
positive on every tangent frame on which `κ^n` is positive. -/
theorem isAdmissiblePotential_hessianCone_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) {k : ℕ}
    (hkn : k ≤ finrank ℂ E) :
    IsAdmissiblePotential κ χ (hessianCone (finrank ℂ E) k) φ ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        ∀ (x : X) (j : ℕ), 1 ≤ j → ∀ hjk : j ≤ k,
          ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
            0 < (κ.val x).wedgePow (finrank ℂ E) v →
              0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
                (v ∘ Fin.cast (by omega)) := by
  have key (x : X) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
      relEigenvalueFunction E κ χ φ x ∈ hessianCone (finrank ℂ E) k ↔
        ∀ j : ℕ, 1 ≤ j → ∀ hjk : j ≤ k,
          ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
            0 < (κ.val x).wedgePow (finrank ℂ E) v →
              0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
                (v ∘ Fin.cast (by omega)) := by
    simp only [mem_hessianCone, Finset.mem_Icc, and_imp]
    exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ forall_congr' fun hjk ↦
      hκ.esymm_relEigenvalueFunction_pos_iff (hχ x) hφ (hjk.trans hkn)
  exact ⟨fun h ↦ ⟨h.contMDiff, fun x ↦ (key x h.contMDiff.contMDiffAt).1 (h.mem_cone x)⟩,
    fun h ↦ ⟨h.1, fun x ↦ (key x h.1.contMDiffAt).2 (h.2 x)⟩⟩

/-- **Normalized solutions of the complex `σ_k`-Hessian equation.** On a Hermitian manifold of
dimension `n`, for a background `χ` of type (1,1) and `1 ≤ k ≤ n`, `(c, φ)` is a normalized
solution for the Hessian pair `(σ_k^{1/k}, Γ_k)` exactly when `c > 0`, `F` is continuous, `φ` is
`C²`, the mixed powers `χ_φ^j ∧ κ^{n-j}` of `χ_φ = χ + i ∂∂bar φ` are positive for `1 ≤ j ≤ k`
(on every tangent frame on which `κ^n` is positive),
`χ_φ^k ∧ κ^{n-k} = binom(n, k)⁻¹ cᵏ e^{kF} κ^n` at every point, and `φ ≤ 0` with a zero. -/
theorem isNormalizedSolution_esymm_rpow_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ finrank ℂ E) :
    IsNormalizedSolution κ χ (hessianCone (finrank ℂ E) k)
        (fun μ ↦ eval μ (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹) F c φ ↔
      0 < c ∧ Continuous F ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        (∀ (x : X) (j : ℕ), 1 ≤ j → ∀ hjk : j ≤ k,
          ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
            0 < (κ.val x).wedgePow (finrank ℂ E) v →
              0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
                (v ∘ Fin.cast (by omega))) ∧
        (∀ (x : X) (v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x),
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow (finrank ℂ E - k))
              (v ∘ Fin.cast (by omega)) =
            ((finrank ℂ E).choose k : ℝ)⁻¹ * (c ^ k * Real.exp (k * F x)) *
              (κ.val x).wedgePow (finrank ℂ E) v) ∧
        (∀ x, φ x ≤ 0) ∧ ∃ x, φ x = 0 := by
  have heq (hφ : IsAdmissiblePotential κ χ (hessianCone (finrank ℂ E) k) φ) (hc : 0 < c)
      (x : X) :
      eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹ =
          c * Real.exp (F x) ↔
        ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow (finrank ℂ E - k))
              (v ∘ Fin.cast (by omega)) =
            ((finrank ℂ E).choose k : ℝ)⁻¹ * (c ^ k * Real.exp (k * F x)) *
              (κ.val x).wedgePow (finrank ℂ E) v := by
    rw [Real.exp_natCast_mul, ← mul_pow]
    exact hκ.esymm_rpow_relEigenvalueFunction_eq_iff (hχ x) hφ.contMDiff.contMDiffAt hk hkn
      (eval_esymm_pos_of_mem_hessianCone (hφ.mem_cone x)).le (by positivity)
  constructor
  · intro hs
    exact ⟨hs.constant_pos, hs.continuous_rhs, hs.admissible.contMDiff,
      ((isAdmissiblePotential_hessianCone_iff hκ hχ hkn).1 hs.admissible).2,
      fun x ↦ (heq hs.admissible hs.constant_pos x).1 (hs.equation x), hs.nonpos,
      hs.exists_eq_zero⟩
  · rintro ⟨hc, hF, hφ, hpos, hHess, hnonpos, hzero⟩
    have hadm := (isAdmissiblePotential_hessianCone_iff hκ hχ hkn).2 ⟨hφ, hpos⟩
    exact ⟨hc, hF, hadm, fun x ↦ (heq hadm hc x).2 (hHess x), hnonpos, hzero⟩

end TauCeti
