/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Bounds
public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Perturbation
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Algebra.ArraySymmetry

/-!
# Perturbed matrix Harnack reaction in a tangent frame

This file gives a positive semidefiniteness criterion for the perturbed Hamilton block in a
tangent frame and a reaction estimate at its null directions. The estimates use the component
bounds from `Harnack.TwoTensor` and `Harnack.ThreeTensor`.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Matrix TauCeti.FourTensor TauCeti.Manifold TauCeti.RicciFlow.Harnack
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M
local notation "∇" => leviCivitaConnection I M
local notation "A" => cov.ricciEndomorphism g

variable {cov}

/-- For a Levi-Civita connection at a point with nonnegative curvature operator, the perturbed
Hamilton block is positive
semidefinite when `τ ≥ 0`, `ψ > 0` and `α` is at least
`harnackAbsorptionConst n K + harnackAbsorptionConst n K ^ 2 / (4 * ψ)`, where `n` is the frame
dimension and `K` bounds the curvature norm, Ricci derivative, rough Laplacian of raised Ricci
and scalar Hessian. -/
theorem IsMetricCompatible.hamiltonBlock_add_identity_posSemidef
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) {τ : ℝ} (hτ : 0 ≤ τ) (x : M)
    (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x), 0 ≤ ⟪cov.curvatureEndomorphism hcov x z, z⟫)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {K : ℝ} (hK₀ : cov.riemannCurvatureNorm x ≤ K)
    (hK₁ : ∀ i j k, |cov.derivRicciTensor x (b i) (b j) (b k)| ≤ K)
    (hK₂ : ∀ i j, |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hK₃ : ∀ i j, |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K)
    {α ψ : ℝ} (hψ : 0 < ψ)
    (hα : TauCeti.harnackAbsorptionConst (Fintype.card ι) K +
      TauCeti.harnackAbsorptionConst (Fintype.card ι) K ^ 2 / (4 * ψ) ≤ α) :
    (hamiltonBlock
      (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e] +
        ψ * twoFormIdentity a c d e)
      (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
      (fun a c ↦ cov.harnackM τ x (b a) (b c) + α * (if a = c then 1 else 0))).PosSemidef := by
  have hR := hcov.isAlgebraicCurvature_curvatureFourTensor cov ht x
  apply hamiltonBlock_posSemidef_of_skew_quadratic_nonneg
  · intro a c d e
    rw [hR.swap_pairs (b a) (b c) (b d) (b e), twoFormIdentity_swap_pairs a c d e]
  · intro a c d e
    rw [hR.antisymm_first (b a) (b c) (b d) (b e), twoFormIdentity_antisymm_first a c d e]
    ring
  · intro a c d
    exact cov.harnackP_antisymm x (b a) (b c) (b d)
  · intro a c
    have hLC : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov := ⟨hcov, ht⟩
    by_cases heq : a = c
    · subst c
      rfl
    · rw [hLC.harnackM_comm τ x (b a) (b c), ite_eq_right heq,
        ite_eq_right (fun h ↦ heq h.symm)]
  · intro U W hU
    rw [hamiltonBlockQuadratic_add_identity _ _ _ _ _ _ _ hU]
    have hlower := hcov.le_harnackMatrix_quadratic hτ x hop b hK₀ hK₁ hK₂ hK₃ U W
    simp only [cov.harnackMatrix_def, hamiltonBlock_quadratic_eq] at hlower
    have hw := Real.sq_sqrt (show 0 ≤ ∑ i, W i ^ 2 by positivity)
    rw [← hw, ← Real.sq_sqrt (show 0 ≤ ∑ i, ∑ j, U i j ^ 2 by positivity)]
    apply TauCeti.add_mul_sq_add_mul_sq_nonneg_of_quadratic_lower_bound hψ hα
    simpa only [hw] using hlower

variable (cov) in
/-- At a null direction of the positive semidefinite perturbed tangent-frame block,
the reaction minus `2 / τ` times the vector contraction is bounded below by `(2 / τ) * α`
times the squared vector norm minus the explicit curvature, three-tensor and two-tensor error. -/
theorem le_hamiltonReaction_sub_vector_contraction_of_harnackMatrix_add_identity_quadratic_eq_zero
    (ht : cov.torsion = 0) {τ : ℝ} (hτ : 0 ≤ τ) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {K : ℝ} (hK₀ : cov.riemannCurvatureNorm x ≤ K)
    (hK₁ : ∀ i j k, |cov.derivRicciTensor x (b i) (b j) (b k)| ≤ K)
    (hK₂ : ∀ i j, |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hK₃ : ∀ i j, |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K)
    {α ψ : ℝ} (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (U : ι → ι → ℝ) (W : ι → ℝ)
    (hQ : (hamiltonBlock
      (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e] + ψ * twoFormIdentity a c d e)
      (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
      (fun a c ↦ cov.harnackM τ x (b a) (b c) + α * (if a = c then 1 else 0))).PosSemidef)
    (hnull : hamiltonBlockQuadratic
      (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e] + ψ * twoFormIdentity a c d e)
      (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
      (fun a c ↦ cov.harnackM τ x (b a) (b c) + α * (if a = c then 1 else 0)) U W = 0) :
    -(2 * (Fintype.card ι : ℝ) ^ 3 * (K + 1) * α * (∑ a, W a ^ 2) +
      (2 * (Fintype.card ι : ℝ) ^ 3 *
          (3 * K / 2 + 3 * (Fintype.card ι : ℝ) ^ 2 * K ^ 2 + (Fintype.card ι : ℝ) * K / (2 * τ)) +
        6 * (Fintype.card ι : ℝ) ^ 4 * (2 * K) ^ 2) * ψ * (∑ a, W a ^ 2) +
      (6 * (Fintype.card ι : ℝ) ^ 3 + 5 * (Fintype.card ι : ℝ) ^ 4 * (2 * K + 1)) *
        ψ * (∑ a, ∑ c, U a c ^ 2)) +
      4 * (1 / (2 * τ)) * α * (∑ a, W a ^ 2) ≤
      hamiltonReaction
        (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e])
        (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
        (fun a c ↦ cov.harnackM τ x (b a) (b c)) U W - 4 * (1 / (2 * τ)) *
        ((∑ a, ∑ c, cov.harnackM τ x (b a) (b c) * W a * W c) +
          (∑ a, ∑ c, ∑ d, cov.harnackP x (b a) (b c) (b d) * U a c * W d)) := by
  apply le_hamiltonReaction_sub_vector_contraction_of_add_identity_quadratic_eq_zero
    _ _ _ U W α ψ K (2 * K) _ (1 / (2 * τ)) hα hψ hψone
  · intro a c d e
    rw [cov.curvatureFourTensor_eq_riemannCurvatureTensor]
    have hbound : |cov.riemannCurvatureTensor x (b a) (b c) (b e) (b d)| ≤
        cov.riemannCurvatureNorm x := by
      simpa only [b.orthonormal.1, mul_one] using
        cov.abs_riemannCurvatureTensor_le x (b a) (b c) (b e) (b d)
    exact hbound.trans hK₀
  · intro a c d
    exact cov.abs_harnackP_le_of_bound x (b a) (b c) (b d) (hK₁ c d a) (hK₁ a d c)
  · intro a c
    exact cov.abs_harnackM_le_of_bound hτ x b a c hK₀ (hK₂ a c) (hK₃ a c)
  · let R (a c d e : ι) := cov.curvatureFourTensor x ![b a, b c, b d, b e]
    have hpair (a c d e : ι) : R a c d e = R d e a c := by
      have h := hamiltonBlock_swap_pairs_of_isHermitian _ _ _ hQ.isHermitian a c d e
      rw [twoFormIdentity_swap_pairs a c d e] at h
      exact add_right_cancel h
    have hlast := antisymm_last_of_antisymm_first_of_swap_pairs R
      (fun a c d e ↦ cov.curvatureFourTensor_antisymm_first x (b a) (b c) (b d) (b e)) hpair
    intro a c d e
    have h := cov.riemannCurvatureTensor_cyclic_eq_zero ht x (b a) (b c) (b d) (b e)
    simp only [R, cov.curvatureFourTensor_eq_riemannCurvatureTensor] at hlast
    simp only [cov.curvatureFourTensor_eq_riemannCurvatureTensor]
    linarith only [h, hlast a c d e, hlast c d a e, hlast d a c e]
  · exact hQ
  · exact hnull

end CovariantDerivative
