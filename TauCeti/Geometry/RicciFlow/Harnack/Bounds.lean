/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.RicciFlow.Harnack.TwoTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare.Nonnegative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Ricci
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz
import TauCeti.Algebra.Order.Field.QuadraticPenalty
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Bounds for Hamilton's Harnack quadratic

The nonnegative curvature operator supplies the nonnegative curvature and elapsed-time Ricci
terms. Bounds on the remaining coefficients give a lower bound for the mixed and vector terms,
which can be absorbed by positive quadratic penalties in a barrier argument.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

/-- The coefficient controlling the vector and mixed terms of Hamilton's quadratic
in dimension `n` under a common curvature and derivative bound `K`. -/
def harnackAbsorptionConst (n : ℕ) (K : ℝ) : ℝ :=
  (3 * K / 2 + 3 * (n : ℝ) ^ 3 * K ^ 2) * n + 4 * K * n * √(n : ℝ)

/-- The sum of the vector and mixed coefficient bounds. -/
theorem harnackAbsorptionConst_def (n : ℕ) (K : ℝ) :
    harnackAbsorptionConst n K =
      (3 * K / 2 + 3 * (n : ℝ) ^ 3 * K ^ 2) * n + 4 * K * n * √(n : ℝ) := (rfl)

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

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The antisymmetrized Ricci derivative is bounded by twice a common coefficient bound. -/
theorem abs_harnackP_le_of_bound (x : M) (u v w : TangentSpace I x) {K : ℝ}
    (h₁ : |cov.derivRicciTensor x v w u| ≤ K)
    (h₂ : |cov.derivRicciTensor x u w v| ≤ K) : |cov.harnackP x u v w| ≤ 2 * K := by
  rw [cov.harnackP_def]
  calc
    _ ≤ |cov.derivRicciTensor x v w u| + |cov.derivRicciTensor x u w v| := abs_sub _ _
    _ ≤ _ := by linarith only [h₁, h₂]

/-- Hamilton's quadratic evaluated on a vector and an ordered-pair coefficient array
in a finite family of tangent vectors. -/
def harnackQuadratic (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : ι → TangentSpace I x) (U : ι → ι → ℝ) (W : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, cov.harnackM τ x (b i) (b j) * W i * W j) +
    2 * (∑ i, ∑ j, ∑ k, cov.harnackP x (b i) (b j) (b k) * U i j * W k) +
    (∑ i, ∑ j, ∑ k, ∑ l, cov.curvatureFourTensor x ![b i, b j, b k, b l] * U i j * U k l)

/-- The vector, mixed and curvature terms of Hamilton's quadratic. -/
theorem harnackQuadratic_def (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : ι → TangentSpace I x) (U : ι → ι → ℝ) (W : ι → ℝ) :
    cov.harnackQuadratic τ x b U W =
      (∑ i, ∑ j, cov.harnackM τ x (b i) (b j) * W i * W j) +
      2 * (∑ i, ∑ j, ∑ k, cov.harnackP x (b i) (b j) (b k) * U i j * W k) +
      (∑ i, ∑ j, ∑ k, ∑ l, cov.curvatureFourTensor x ![b i, b j, b k, b l] *
        U i j * U k l) := (rfl)

variable {cov} in
/-- The curvature–Ricci reaction is controlled by the squared
full Riemann curvature norm. -/
theorem IsLeviCivitaConnection.abs_curvatureRicciTrace_le
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) (u v : TangentSpace I x) :
    |cov.curvatureRicciTrace x u v| ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * cov.riemannCurvatureNorm x ^ 2 * ‖u‖ * ‖v‖ := by
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let b : OrthonormalBasis ι ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ (TangentSpace I x)
  let K := cov.riemannCurvatureNorm x
  have hR (i j : ι) : |cov.riemannCurvatureTensor x (b i) u v (b j)| ≤
      K * ‖u‖ * ‖v‖ := by
    simpa only [K, b.orthonormal.1, mul_one] using
      cov.abs_riemannCurvatureTensor_le x (b i) u v (b j)
  have hRic (i j : ι) : |cov.ricciTensor x (b i) (b j)| ≤ Module.finrank ℝ E * K := by
    simpa only [K, b.orthonormal.1, mul_one] using
      cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x (b i) (b j)
  rw [hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x b]
  calc
    _ ≤ ∑ i, |∑ j, cov.riemannCurvatureTensor x (b i) u v (b j) *
        cov.ricciTensor x (b i) (b j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |cov.riemannCurvatureTensor x (b i) u v (b j) *
        cov.ricciTensor x (b i) (b j)| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, (K * ‖u‖ * ‖v‖) * (Module.finrank ℝ E * K) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (hR i j) (hRic i j) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (cov.riemannCurvatureNorm_nonneg x) (norm_nonneg _))
          (norm_nonneg _))
    _ = _ := by
      simp only [K, ι, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        TauCeti.finrank_tangentSpace]
      ring

variable {cov}

/-- The elapsed-time-independent part of Hamilton's two-tensor is bounded by the rough
Laplacian and Hessian evaluations and the squared curvature norm. -/
theorem IsLeviCivitaConnection.abs_harnackM_sub_ricciTensor_div_le
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (τ : ℝ) (x : M) (u v : TangentSpace I x) {K L : ℝ}
    (hL : |⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫| ≤ L)
    (hH : |hessian I cov.scalarCurvature x u v| ≤ K) :
    |cov.harnackM τ x u v - cov.ricciTensor x u v / (2 * τ)| ≤
      L + K / 2 + 3 * (Module.finrank ℝ E : ℝ) ^ 3 *
        cov.riemannCurvatureNorm x ^ 2 * ‖u‖ * ‖v‖ := by
  let d := ⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫
  let h := hessian I cov.scalarCurvature x u v
  have hR := hcov.abs_curvatureRicciTrace_le x u v
  have hA := cov.abs_inner_ricciEndomorphism_le x u v
  rw [cov.harnackM_def, add_sub_cancel_right]
  calc
    _ ≤ |(-d) - h / 2 + 2 * cov.curvatureRicciTrace x u v| +
        |⟪A x u, A x v⟫| := abs_sub _ _
    _ ≤ (|(-d) - h / 2| + |2 * cov.curvatureRicciTrace x u v|) +
        |⟪A x u, A x v⟫| := by gcongr; exact abs_add_le _ _
    _ ≤ (|(-d)| + |h / 2| + |2 * cov.curvatureRicciTrace x u v|) +
        |⟪A x u, A x v⟫| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [d, h]
      linarith only [hL, hH, hR, hA]

private theorem abs_harnackM_sub_ricciTensor_div_le_of_bound
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (i j : ι) {K : ℝ} (hK : cov.riemannCurvatureNorm x ≤ K)
    (hL : |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hH : |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K) :
    |cov.harnackM τ x (b i) (b j) - cov.ricciTensor x (b i) (b j) / (2 * τ)| ≤
      3 * K / 2 + 3 * (Fintype.card ι : ℝ) ^ 3 * K ^ 2 := by
  have hn : Module.finrank ℝ E = Fintype.card ι :=
    (TauCeti.finrank_tangentSpace x).symm.trans (Module.finrank_eq_card_basis b.toBasis)
  refine (hcov.abs_harnackM_sub_ricciTensor_div_le τ x (b i) (b j) hL hH).trans ?_
  simp only [b.orthonormal.1, mul_one, hn]
  have hsq : cov.riemannCurvatureNorm x ^ 2 ≤ K ^ 2 := by
    gcongr; exact cov.riemannCurvatureNorm_nonneg x
  have hdim : 0 ≤ 3 * (Fintype.card ι : ℝ) ^ 3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hsq hdim]

/-- Under a nonnegative curvature operator and nonnegative elapsed time, pointwise bounds at
`x` on curvature and on the orthonormal-basis evaluations of the first Ricci derivative, the
raised-Ricci rough Laplacian and the scalar Hessian control the full Harnack quadratic. The lower
bound is independent of the inverse elapsed time. -/
theorem IsLeviCivitaConnection.le_harnackQuadratic
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M)
    (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov.isMetricCompatible x z, z⟫)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {K : ℝ} (hK₀ : cov.riemannCurvatureNorm x ≤ K)
    (hK₁ : ∀ i j k, |cov.derivRicciTensor x (b i) (b j) (b k)| ≤ K)
    (hK₂ : ∀ i j, |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hK₃ : ∀ i j, |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K)
    (U : ι → ι → ℝ) (W : ι → ℝ) :
    -TauCeti.harnackAbsorptionConst (Fintype.card ι) K * (∑ i, W i ^ 2) -
      TauCeti.harnackAbsorptionConst (Fintype.card ι) K *
        √(∑ i, ∑ j, U i j ^ 2) * √(∑ i, W i ^ 2) ≤
        cov.harnackQuadratic τ x b U W := by
  let n := (Fintype.card ι : ℝ)
  let CM := 3 * K / 2 + 3 * n ^ 3 * K ^ 2
  let CP := 2 * K
  let B (i j : ι) := cov.harnackM τ x (b i) (b j) - cov.ricciTensor x (b i) (b j) / (2 * τ)
  let u := √(∑ i, ∑ j, U i j ^ 2)
  let w := √(∑ i, W i ^ 2)
  have hK : 0 ≤ K := (cov.riemannCurvatureNorm_nonneg x).trans hK₀
  have hB (i j : ι) : |B i j| ≤ CM :=
    abs_harnackM_sub_ricciTensor_div_le_of_bound hcov τ x b i j hK₀ (hK₂ i j) (hK₃ i j)
  have hP (i j k : ι) : |cov.harnackP x (b i) (b j) (b k)| ≤ CP := by
    exact cov.abs_harnackP_le_of_bound x (b i) (b j) (b k) (hK₁ j k i) (hK₁ i k j)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hW : (∑ i, |W i|) ≤ √n * w := by
    simpa only [Finset.card_univ, Real.sqrt_sq_eq_abs] using
      @Finset.sum_sqrt_le_sqrt_card_mul_sqrt_sum ι Finset.univ (fun i ↦ W i ^ 2)
        (fun _ _ ↦ sq_nonneg _)
  have hcard : √(Fintype.card (ι × ι) : ℝ) = n := by
    rw [Fintype.card_prod, Nat.cast_mul, ← pow_two, Real.sqrt_sq hn]
  have hU : (∑ i, ∑ j, |U i j|) ≤ n * u := by
    simpa only [Finset.card_univ, Real.sqrt_sq_eq_abs, hcard, Fintype.sum_prod_type] using
      @Finset.sum_sqrt_le_sqrt_card_mul_sqrt_sum (ι × ι) Finset.univ (fun ij ↦ U ij.1 ij.2 ^ 2)
        (fun _ _ ↦ sq_nonneg _)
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
  have hRic := hcov.isMetricCompatible.sum_ricciTensor_mul_nonneg x hop b W
  have hτ₂ : 0 ≤ 2 * τ := by positivity
  have hRicTime := div_nonneg hRic hτ₂
  have hMsplit : (∑ i, ∑ j, cov.harnackM τ x (b i) (b j) * W i * W j) =
      (∑ i, ∑ j, B i j * W i * W j) +
        (∑ i, ∑ j, cov.ricciTensor x (b i) (b j) * W i * W j) / (2 * τ) := by
    simp only [B, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, Finset.sum_div]
    ring
  have hR := hcov.isMetricCompatible.sum_curvatureFourTensor_mul_nonneg x hop b U
  have hBlower := (abs_le.mp hBsum).1
  have hPlower := (abs_le.mp hPsum).1
  have hMextra : 0 ≤ CM * n * u * w := by positivity
  have hPextra : 0 ≤ 2 * CP * n * √n * (∑ i, W i ^ 2) := by positivity
  rw [harnackQuadratic_def, TauCeti.harnackAbsorptionConst_def, hMsplit]
  dsimp only [CM, CP, n, u, w] at hBlower hPlower hMextra hPextra
  nlinarith only [hBlower, hPlower, hMextra, hPextra, hRicTime, hR]

/-- Under a nonnegative curvature operator, nonnegative elapsed time and the pointwise coefficient
bound `K`, the penalized Harnack quadratic is strictly positive for nonzero test coefficients.
The two-form penalty `δ` is positive and the vector penalty `α` exceeds
`harnackAbsorptionConst n K + harnackAbsorptionConst n K ^ 2 / (2 * δ)`. -/
theorem IsLeviCivitaConnection.harnackQuadratic_add_mul_sum_sq_add_mul_sum_sq_pos
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M)
    (hop : ∀ z : ⋀[ℝ]^2 (TangentSpace I x),
      0 ≤ ⟪cov.curvatureEndomorphism hcov.isMetricCompatible x z, z⟫)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {K : ℝ} (hK₀ : cov.riemannCurvatureNorm x ≤ K)
    (hK₁ : ∀ i j k, |cov.derivRicciTensor x (b i) (b j) (b k)| ≤ K)
    (hK₂ : ∀ i j, |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫| ≤ K)
    (hK₃ : ∀ i j, |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K)
    (U : ι → ι → ℝ) (W : ι → ℝ)
    (hU : 0 < (∑ i, ∑ j, U i j ^ 2) ∨ 0 < (∑ i, W i ^ 2))
    {α δ : ℝ} (hδ : 0 < δ)
    (hα : TauCeti.harnackAbsorptionConst (Fintype.card ι) K +
      TauCeti.harnackAbsorptionConst (Fintype.card ι) K ^ 2 / (2 * δ) < α) :
    0 < cov.harnackQuadratic τ x b U W + α * (∑ i, W i ^ 2) + δ * (∑ i, ∑ j, U i j ^ 2) := by
  have hlower := hcov.le_harnackQuadratic hτ x hop b hK₀ hK₁ hK₂ hK₃ U W
  have hn : √(∑ i, ∑ j, U i j ^ 2) ≠ 0 ∨ √(∑ i, W i ^ 2) ≠ 0 := by
    rcases hU with h | h
    · exact Or.inl (Real.sqrt_pos.2 h).ne'
    · exact Or.inr (Real.sqrt_pos.2 h).ne'
  have h := TauCeti.add_mul_sq_add_mul_sq_pos_of_quadratic_lower_bound
    (q := cov.harnackQuadratic τ x b U W) hδ hα
    (by simpa only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))] using hlower) hn
  simpa only [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] using h

end CovariantDerivative
