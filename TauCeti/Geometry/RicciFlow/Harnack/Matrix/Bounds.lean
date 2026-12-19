/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare.Nonnegative
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Bounds for Hamilton's Harnack quadratic

The nonnegative curvature operator supplies the nonnegative curvature term and, for
nonnegative elapsed time, the nonnegative elapsed-time Ricci term.
Bounds on the remaining coefficients give a lower bound for the mixed and vector terms,
which can be absorbed by positive quadratic penalties in a barrier argument.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Matrix TauCeti.Manifold TauCeti.RicciFlow.Harnack
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

/-- The coefficient controlling the vector and mixed terms of Hamilton's quadratic
in dimension `n` under a common curvature and derivative bound `K`. -/
def harnackAbsorptionConst (n : ℕ) (K : ℝ) : ℝ :=
  (3 * K / 2 + 3 * (n : ℝ) ^ 2 * K ^ 2) * n + 4 * K * n * √(n : ℝ)

/-- The sum of the vector and mixed coefficient bounds. -/
theorem harnackAbsorptionConst_def (n : ℕ) (K : ℝ) :
    harnackAbsorptionConst n K =
      (3 * K / 2 + 3 * (n : ℝ) ^ 2 * K ^ 2) * n + 4 * K * n * √(n : ℝ) := (rfl)

/-- The Harnack absorption constant is nonnegative for a nonnegative coefficient bound. -/
theorem harnackAbsorptionConst_nonneg (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ harnackAbsorptionConst n K := by
  rw [harnackAbsorptionConst_def]
  positivity

end TauCeti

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

/-- Under a nonnegative curvature operator and nonnegative elapsed time, pointwise bounds at
`x` on curvature and on the orthonormal-basis evaluations of the first Ricci derivative, the
raised-Ricci rough Laplacian and the scalar Hessian bound the Harnack quadratic from below by
`-C ‖W‖² - C ‖U‖ ‖W‖`, where the norms are Euclidean and `C = harnackAbsorptionConst n K`
for the frame size `n`. The lower bound is independent of the inverse elapsed time. -/
theorem IsMetricCompatible.le_harnackMatrix_quadratic
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M)
    (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov x z, z⟫)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {K : ℝ} (hK₀ : cov.riemannCurvatureNorm x ≤ K)
    (hK₁ : ∀ i j k, |cov.derivRicciTensor x (b i) (b j) (b k)| ≤ K)
    (hK₂ : ∀ i j, |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hK₃ : ∀ i j, |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K)
    (U : ι → ι → ℝ) (W : ι → ℝ) :
    let z : (ι × ι) ⊕ ι → ℝ := Sum.elim (fun ij ↦ U ij.1 ij.2) W
    (-TauCeti.harnackAbsorptionConst (Fintype.card ι) K) * (∑ i, W i ^ 2) -
      TauCeti.harnackAbsorptionConst (Fintype.card ι) K *
        √(∑ i, ∑ j, U i j ^ 2) * √(∑ i, W i ^ 2) ≤
        z ⬝ᵥ (cov.harnackMatrix τ x b *ᵥ z) := by
  dsimp only
  rw [cov.harnackMatrix_def, hamiltonBlock_quadratic_eq _ _ _ U W]
  let n := (Fintype.card ι : ℝ)
  let CM := 3 * K / 2 + 3 * n ^ 2 * K ^ 2
  let CP := 2 * K
  let B (i j : ι) := cov.harnackM τ x (b i) (b j) - cov.ricciTensor x (b i) (b j) / (2 * τ)
  let u := √(∑ i, ∑ j, U i j ^ 2)
  let w := √(∑ i, W i ^ 2)
  have hK : 0 ≤ K := (cov.riemannCurvatureNorm_nonneg x).trans hK₀
  have hB (i j : ι) : |B i j| ≤ CM :=
    cov.abs_harnackM_sub_ricciTensor_div_le_of_bound τ x b i j hK₀ (hK₂ i j) (hK₃ i j)
  have hP (i j k : ι) : |cov.harnackP x (b i) (b j) (b k)| ≤ CP := by
    exact cov.abs_harnackP_le_of_bound x (b i) (b j) (b k) (hK₁ j k i) (hK₁ i k j)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hW : (∑ i, |W i|) ≤ √n * w := by
    simpa only [Finset.card_univ] using Finset.univ.sum_abs_le_sqrt_card_mul_sqrt_sum_sq W
  have hU : (∑ i, ∑ j, |U i j|) ≤ n * u := by
    rw [← Real.sqrt_mul_self hn]
    simpa only [Finset.card_univ] using
      Finset.univ.sum_sum_abs_le_sqrt_card_mul_sqrt_sum_sum_sq Finset.univ U
  have hBsum : |∑ i, ∑ j, B i j * W i * W j| ≤ CM * n * (∑ i, W i ^ 2) := by
    refine (Finset.abs_sum_sum_mul_mul_le Finset.univ Finset.univ B W W
      (fun i _ j _ ↦ hB i j) (by positivity) hW hW).trans_eq ?_
    calc
      CM * (√n * w) * (√n * w) = CM * (√n) ^ 2 * w ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hPsum : |∑ i, ∑ j, ∑ k, cov.harnackP x (b i) (b j) (b k) * U i j * W k| ≤
      CP * n * √n * u * w := by
    have h := Finset.abs_sum_sum_mul_mul_le Finset.univ Finset.univ
      (fun ij : ι × ι ↦ fun k ↦ cov.harnackP x (b ij.1) (b ij.2) (b k))
      (fun ij ↦ U ij.1 ij.2) W (fun ij _ k _ ↦ hP ij.1 ij.2 k) (by positivity)
      (by simpa only [Fintype.sum_prod_type] using hU) hW
    simp only [Fintype.sum_prod_type] at h
    exact h.trans_eq (by ring)
  have hRic := hcov.sum_ricciTensor_mul_nonneg x hop b W
  have hτ₂ : 0 ≤ 2 * τ := by positivity
  have hRicTime := div_nonneg hRic hτ₂
  have hMsplit : (∑ i, ∑ j, cov.harnackM τ x (b i) (b j) * W i * W j) =
      (∑ i, ∑ j, B i j * W i * W j) +
        (∑ i, ∑ j, cov.ricciTensor x (b i) (b j) * W i * W j) / (2 * τ) := by
    simp only [B, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, Finset.sum_div]
    ring
  have hR := hcov.sum_curvatureFourTensor_mul_nonneg x hop b U
  have hBlower := (abs_le.mp hBsum).1
  have hPlower := (abs_le.mp hPsum).1
  have hMextra : 0 ≤ CM * n * u * w := by positivity
  have hPextra : 0 ≤ 2 * CP * n * √n * (∑ i, W i ^ 2) := by positivity
  rw [hamiltonBlockQuadratic_def, TauCeti.harnackAbsorptionConst_def, hMsplit]
  dsimp only [CM, CP, n, u, w] at hBlower hPlower hMextra hPextra
  nlinarith only [hBlower, hPlower, hMextra, hPextra, hRicTime, hR]

/-- Under a nonnegative curvature operator, nonnegative elapsed time and the pointwise coefficient
bound `K`, the penalized Harnack quadratic is strictly positive for nonzero test coefficients.
The penalty `δ` on the full ordered-pair sum of squares, including its symmetric part,
is positive and the vector penalty `α` exceeds
`harnackAbsorptionConst n K + harnackAbsorptionConst n K ^ 2 / (4 * δ)`. -/
theorem IsMetricCompatible.harnackMatrix_quadratic_add_mul_sum_sq_add_mul_sum_sq_pos
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M)
    (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov x z, z⟫)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {K : ℝ} (hK₀ : cov.riemannCurvatureNorm x ≤ K)
    (hK₁ : ∀ i j k, |cov.derivRicciTensor x (b i) (b j) (b k)| ≤ K)
    (hK₂ : ∀ i j, |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hK₃ : ∀ i j, |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K)
    (U : ι → ι → ℝ) (W : ι → ℝ)
    (hU : 0 < (∑ i, ∑ j, U i j ^ 2) ∨ 0 < (∑ i, W i ^ 2))
    {α δ : ℝ} (hδ : 0 < δ)
    (hα : TauCeti.harnackAbsorptionConst (Fintype.card ι) K +
      TauCeti.harnackAbsorptionConst (Fintype.card ι) K ^ 2 / (4 * δ) < α) :
    let z : (ι × ι) ⊕ ι → ℝ := Sum.elim (fun ij ↦ U ij.1 ij.2) W
    0 < z ⬝ᵥ (cov.harnackMatrix τ x b *ᵥ z) + α * (∑ i, W i ^ 2) + δ * (∑ i, ∑ j, U i j ^ 2) := by
  let z : (ι × ι) ⊕ ι → ℝ := Sum.elim (fun ij ↦ U ij.1 ij.2) W
  dsimp only
  have hlower := hcov.le_harnackMatrix_quadratic hτ x hop b hK₀ hK₁ hK₂ hK₃ U W
  have hn : √(∑ i, ∑ j, U i j ^ 2) ≠ 0 ∨ √(∑ i, W i ^ 2) ≠ 0 := by
    rcases hU with h | h
    · exact Or.inl (Real.sqrt_pos.2 h).ne'
    · exact Or.inr (Real.sqrt_pos.2 h).ne'
  have h := TauCeti.add_mul_sq_add_mul_sq_pos_of_quadratic_lower_bound
    (q := z ⬝ᵥ (cov.harnackMatrix τ x b *ᵥ z)) hδ hα
    (by simpa only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))] using hlower) hn
  simpa only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] using h

end CovariantDerivative
