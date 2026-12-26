/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.TensorProduct
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

/-!
# The full norm of the Riemann curvature tensor

The Hilbert tensor product of four tangent spaces gives a basis-independent Hilbert–Schmidt
norm of the metric-lowered Riemann curvature tensor. Its square is the sum of all squared
coefficients in any orthonormal basis. The norm controls every four-vector evaluation and is
uniformly bounded on compact sets when the fibre metric is continuous.

The inner-product convention is `Rm(u, v, w, z) = ⟨R(u, v)w, z⟩`.
At a point with the space-form curvature identity of curvature `κ`, the squared norm
is `2 d (d - 1) κ²` in dimension `d`.

The normalization results and indexed inverse Gram formula are adapted from the formalizations in
[frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle
open scoped ContDiff InnerProductSpace Kronecker Manifold TensorProduct

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Cache the normed-space structure of the fourfold Hilbert tensor product, so that the
continuous-scalar-action search can reuse it. -/
local instance instNormedSpaceTensorFour (x : M) :
    NormedSpace ℝ ((TangentSpace I x ⊗[ℝ] TangentSpace I x) ⊗[ℝ]
      (TangentSpace I x ⊗[ℝ] TangentSpace I x)) := inferInstance

/-- The functional on the fourfold Hilbert tensor product induced by the Riemann tensor. -/
private def riemannTensorLinear (x : M) :
    ((TangentSpace I x ⊗[ℝ] TangentSpace I x) ⊗[ℝ]
      (TangentSpace I x ⊗[ℝ] TangentSpace I x)) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    ((TensorProduct.lift.equiv (RingHom.id ℝ) _ _ ℝ).toLinearMap.comp
      (TensorProduct.lift (cov.riemannCurvatureTensor x)))

/-- The tensor-product functional agrees with the original tensor on pure tensors. -/
private theorem riemannTensorLinear_tmul (x : M) (u v w z : TangentSpace I x) :
    cov.riemannTensorLinear x ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] (w ⊗ₜ[ℝ] z)) =
      cov.riemannCurvatureTensor x u v w z := by
  simp [riemannTensorLinear]

/-- The full Hilbert–Schmidt norm of the metric-lowered Riemann curvature tensor. -/
def riemannCurvatureNorm (x : M) : ℝ :=
  ‖(cov.riemannTensorLinear x).toContinuousLinearMap‖

/-- The full Riemann curvature norm is nonnegative. -/
theorem riemannCurvatureNorm_nonneg (x : M) : 0 ≤ cov.riemannCurvatureNorm x :=
  norm_nonneg _

/-- The square of the full Riemann curvature norm is the sum of all squared coefficients in any
orthonormal basis. -/
theorem riemannCurvatureNorm_sq_eq_sum {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.riemannCurvatureNorm x ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      (cov.riemannCurvatureTensor x (b i) (b j) (b k) (b l)) ^ 2 := by
  let e := (b.tensorProduct b).tensorProduct (b.tensorProduct b)
  simpa only [riemannCurvatureNorm, Fintype.sum_prod_type, e,
    OrthonormalBasis.tensorProduct_apply, LinearMap.coe_toContinuousLinearMap',
    riemannTensorLinear_tmul] using e.norm_dual (cov.riemannTensorLinear x).toContinuousLinearMap

open Module in
/-- The squared full curvature norm at a point where the curvature tensor has the space-form
identity of curvature `κ` is `2 d (d - 1) κ²` in dimension `d`. -/
theorem riemannCurvatureNorm_sq_of_curvatureTensor_eq {κ : ℝ} (x : M)
    (h : ∀ u v w : TangentSpace I x, cov.curvatureTensor x u v w =
      κ • (Inner.inner ℝ v w • u - Inner.inner ℝ u w • v)) :
    cov.riemannCurvatureNorm x ^ 2 =
      (finrank ℝ E : ℝ) * ((finrank ℝ E - 1 : ℕ) : ℝ) * (2 * κ ^ 2) := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.riemannCurvatureNorm_sq_eq_sum x b]
  simp_rw [riemannCurvatureTensor_apply, b.sum_sq_inner_left, h]
  have hpair (i j : Fin (finrank ℝ (TangentSpace I x))) :
      (∑ k, ‖κ • (Inner.inner ℝ (b j) (b k) • b i -
        Inner.inner ℝ (b i) (b k) • b j)‖ ^ 2) = if i ≠ j then 2 * κ ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp
    have hterm (k : Fin (finrank ℝ (TangentSpace I x))) :
        ‖κ • (Inner.inner ℝ (b j) (b k) • b i -
          Inner.inner ℝ (b i) (b k) • b j)‖ ^ 2 =
        (if j = k then κ ^ 2 else 0) + (if i = k then κ ^ 2 else 0) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real]
      simp only [norm_smul, b.norm_eq_one, mul_one, real_inner_smul_left, real_inner_smul_right,
        b.inner_eq_ite, ite_eq_right hij, mul_zero, sub_zero]
      by_cases hjk : j = k
      · have hik : i ≠ k := fun h ↦ hij (h.trans hjk.symm)
        simp [hjk, hik]
      · by_cases hik : i = k <;> simp [hjk, hik]
    simp [hterm, Finset.sum_add_distrib, hij, two_mul]
  simp_rw [hpair, Finset.sum_ite, Finset.filter_ne]
  simp [TauCeti.finrank_tangentSpace, mul_assoc]

/-- The squared full curvature norm in an arbitrary tangent basis is the contraction of
two copies of the lowered curvature tensor with four copies of the inverse Gram matrix. -/
theorem riemannCurvatureNorm_sq_eq_sum_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let G := (Matrix.gram ℝ b)⁻¹
    let G₄ := (G ⊗ₖ G) ⊗ₖ (G ⊗ₖ G)
    let R (p : (ι × ι) × (ι × ι)) :=
      cov.riemannCurvatureTensor x (b p.1.1) (b p.1.2) (b p.2.1) (b p.2.2)
    cov.riemannCurvatureNorm x ^ 2 = ∑ p, ∑ q, G₄ p q * (R p * R q) := by
  let e := (b.tensorProduct b).tensorProduct (b.tensorProduct b)
  have hgram : (Matrix.gram ℝ e)⁻¹ =
      ((Matrix.gram ℝ b)⁻¹ ⊗ₖ (Matrix.gram ℝ b)⁻¹) ⊗ₖ
        ((Matrix.gram ℝ b)⁻¹ ⊗ₖ (Matrix.gram ℝ b)⁻¹) := by
    simp only [e, Module.Basis.gram_tensorProduct, Matrix.inv_kronecker]
  have h := Module.Basis.norm_dual_sq_eq_sum_inv_gram
    (V := (TangentSpace I x ⊗[ℝ] TangentSpace I x) ⊗[ℝ] (TangentSpace I x ⊗[ℝ] TangentSpace I x))
    e (cov.riemannTensorLinear x).toContinuousLinearMap
  rw [hgram] at h
  simpa only [riemannCurvatureNorm, e, Module.Basis.tensorProduct_apply',
    LinearMap.coe_toContinuousLinearMap', riemannTensorLinear_tmul] using h

/-- In a fixed basis, the squared full Riemann curvature norm is the contraction
of two copies of the curvature coefficients with the four inverse metric factors. -/
theorem riemannCurvatureNorm_sq_eq_sum_prod_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    let R (a : Fin 4 → ι) := cov.riemannCurvatureTensor x
      (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3))
    cov.riemannCurvatureNorm x ^ 2 = ∑ a : Fin 4 → ι, ∑ a' : Fin 4 → ι,
      R a * R a' * ∏ j, (Matrix.gram ℝ b)⁻¹ (a j) (a' j) := by
  let e : (Fin 4 → ι) ≃ (ι × ι) × (ι × ι) :=
    (Fin.appendEquiv 2 2).symm.trans (Equiv.prodCongr (finTwoArrowEquiv ι) (finTwoArrowEquiv ι))
  rw [cov.riemannCurvatureNorm_sq_eq_sum_inv_gram x b]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a' _
  have he (a : Fin 4 → ι) : e a = ((a 0, a 1), (a 2, a 3)) := by
    calc
      e a = Equiv.prodCongr (finTwoArrowEquiv ι) (finTwoArrowEquiv ι)
          (fun i ↦ a (Fin.castAdd 2 i), fun i ↦ a (Fin.natAdd 2 i)) :=
        congrArg (Equiv.prodCongr (finTwoArrowEquiv ι) (finTwoArrowEquiv ι))
          (Fin.appendEquiv_symm_apply 2 2 a)
      _ = _ := by
        simp only [Equiv.prodCongr_apply, finTwoArrowEquiv_apply]
        congr
  simp only [Matrix.kroneckerMap_apply, Fin.prod_univ_four, he]
  ring

/-- The full Riemann curvature norm controls every four-vector evaluation. -/
theorem abs_riemannCurvatureTensor_le (x : M) (u v w z : TangentSpace I x) :
    |cov.riemannCurvatureTensor x u v w z| ≤
      cov.riemannCurvatureNorm x * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
  have h := (cov.riemannTensorLinear x).toContinuousLinearMap.le_opNorm
    ((u ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] (w ⊗ₜ[ℝ] z))
  simpa only [LinearMap.coe_toContinuousLinearMap', riemannTensorLinear_tmul,
    Real.norm_eq_abs, TensorProduct.norm_tmul, riemannCurvatureNorm, mul_assoc] using h

/-- The curvature norm bounds the inner product with any value of the curvature tensor. -/
theorem abs_inner_curvatureTensor_le (q : M) {K : ℝ}
    (hK : cov.riemannCurvatureNorm q ≤ K) (a u v z : TangentSpace I q) :
    |⟪a, cov.curvatureTensor q u v z⟫_ℝ| ≤ K * ‖a‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
  rw [real_inner_comm, ← riemannCurvatureTensor_apply]
  calc
    _ ≤ cov.riemannCurvatureNorm q * ‖u‖ * ‖v‖ * ‖z‖ * ‖a‖ :=
      cov.abs_riemannCurvatureTensor_le q u v z a
    _ ≤ K * ‖u‖ * ‖v‖ * ‖z‖ * ‖a‖ := by gcongr
    _ = _ := by ring

/-- A uniform bound `C` on orthonormal coefficients bounds the full norm by `n² C`, where
`n` is the dimension of the tangent space. -/
theorem riemannCurvatureNorm_le_of_bound {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {C : ℝ}
    (hR : ∀ i j k l,
      |cov.riemannCurvatureTensor x (b i) (b j) (b k) (b l)| ≤ C) :
    cov.riemannCurvatureNorm x ≤ (Fintype.card ι : ℝ) ^ 2 * C := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have hsq := cov.riemannCurvatureNorm_sq_eq_sum x b
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsq
    have hnorm : cov.riemannCurvatureNorm x = 0 := sq_eq_zero_iff.mp hsq
    simp [hnorm]
  | inr hι =>
    obtain ⟨i⟩ := hι
    have hC : 0 ≤ C := (abs_nonneg _).trans (hR i i i i)
    apply (sq_le_sq₀ (cov.riemannCurvatureNorm_nonneg x)
      (mul_nonneg (sq_nonneg _) hC)).mp
    rw [cov.riemannCurvatureNorm_sq_eq_sum x b]
    calc
      _ ≤ ∑ _i : ι, ∑ _j : ι, ∑ _k : ι, ∑ _l : ι, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        exact sq_le_sq.mpr ((hR i j k l).trans_eq (abs_of_nonneg hC).symm)
      _ = _ := by simp; ring

/-- A pointwise bound on `R(u,v)w` by `C` times the three input norms bounds the full curvature
norm by `n² C`, where `n` is the model dimension. No sign assumption on `C` is required. -/
theorem riemannCurvatureNorm_le_finrank_sq_mul_of_norm_curvatureTensor_le
    (x : M) {C : ℝ}
    (hR : ∀ u v w : TangentSpace I x,
      ‖cov.curvatureTensor x u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖) :
    cov.riemannCurvatureNorm x ≤ (Module.finrank ℝ E : ℝ) ^ 2 * C := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcoeff i j k l : |cov.riemannCurvatureTensor x (b i) (b j) (b k) (b l)| ≤ C := by
    rw [riemannCurvatureTensor_apply]
    calc
      _ ≤ ‖cov.curvatureTensor x (b i) (b j) (b k)‖ * ‖b l‖ := abs_real_inner_le_norm _ _
      _ ≤ C * ‖b i‖ * ‖b j‖ * ‖b k‖ * ‖b l‖ :=
        mul_le_mul_of_nonneg_right (hR _ _ _) (norm_nonneg _)
      _ = C := by simp only [b.orthonormal.1, mul_one]
  simpa only [Fintype.card_fin, VectorBundle.finrank_eq ℝ E (TangentSpace I) x] using
    cov.riemannCurvatureNorm_le_of_bound x b hcoeff

variable {cov} in
/-- In dimension at least two, the full curvature norm bounds the absolute value of a
prescribed sectional curvature at the point. -/
theorem HasSectionalCurvatureAt.abs_le_riemannCurvatureNorm
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    {hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov}
    {x : M} {k : ℝ}
    (h : cov.HasSectionalCurvatureAt hcov x k)
    (hd : 2 ≤ Module.finrank ℝ E) : |k| ≤ cov.riemannCurvatureNorm x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hdim : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rwa [VectorBundle.finrank_eq ℝ E (TangentSpace I) x]
  let i : Fin (Module.finrank ℝ (TangentSpace I x)) := Fin.castLE hdim 0
  let j : Fin (Module.finrank ℝ (TangentSpace I x)) := Fin.castLE hdim 1
  have hb : Orthonormal ℝ ![b i, b j] := by
    convert b.orthonormal.comp (Fin.castLE hdim) (Fin.castLE_injective hdim) using 1
    funext a
    fin_cases a <;> rfl
  have hk := h.sectionalCurvature_eq (b i) (b j) hb.linearIndependent
  rw [cov.sectionalCurvature_eq_of_orthonormal hcov x (b i) (b j) hb] at hk
  simpa only [riemannCurvatureTensor_apply, hk, b.norm_eq_one, mul_one] using
    cov.abs_riemannCurvatureTensor_le x (b i) (b j) (b j) (b i)

variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- The full Riemann curvature norm of a smooth connection is uniformly bounded on every compact
set when the tangent metric is continuous. -/
theorem exists_riemannCurvatureNorm_le_of_isCompact {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, cov.riemannCurvatureNorm x ≤ C := by
  obtain ⟨C, hC⟩ := cov.exists_norm_curvatureTensor_le_of_isCompact
    (I := I) (F := E) (V := TangentSpace I) hK
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * max C 0 + 1, by positivity, ?_⟩
  intro x hx
  have hbound := cov.riemannCurvatureNorm_le_finrank_sq_mul_of_norm_curvatureTensor_le x
    (hC x hx)
  have hmax : (Module.finrank ℝ E : ℝ) ^ 2 * C ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * max C 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
  linarith

end CovariantDerivative
