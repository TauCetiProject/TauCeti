/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Ricci

/-!
# Hamilton's two-tensor

The rough Laplacian, scalar Hessian, curvature reaction and elapsed-time term
define the bilinear part of Hamilton's matrix Harnack quadratic. The curvature
reaction is the trace of a curvature endomorphism composed with raised Ricci.
For a Levi-Civita connection the resulting two-tensor is symmetric for every elapsed time.

For unit arguments, the absolute value of the part independent of elapsed time is bounded by
the rough Laplacian bound, half the scalar Hessian bound and three times the squared dimension
times the squared curvature norm. In an orthonormal frame and at nonnegative elapsed time,
adding the Ricci contraction bound also controls the full two-tensor. These estimates
control the vector term in the Harnack quadratic lower bound.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Appendix F.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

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

/-- The curvature contraction in Hamilton's two-tensor, traced against raised Ricci. -/
def curvatureRicciTrace (x : M) (u v : TangentSpace I x) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((A x).toLinearMap.comp (((cov.curvatureTensor x).flip u).flip v))

/-- Evaluate the curvature contraction as a trace in an orthonormal basis. -/
theorem curvatureRicciTrace_eq_sum (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.curvatureRicciTrace x u v =
      ∑ j, cov.ricciTensor x (cov.curvatureTensor x (b j) u v) (b j) := by
  rw [curvatureRicciTrace, LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, cov.inner_ricciEndomorphism_ofRiemannianBundle]

/-- Hamilton's two-tensor as a bilinear form at a point. -/
def harnackMBilin (τ : ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let V := TangentSpace I x
  let curvatureTrace := (LinearMap.lflip.toLinearMap.comp (cov.curvatureTensor x).flip).compr₂
    (LinearMap.trace ℝ V ∘ₗ LinearMap.compRight ℝ (A x).toLinearMap)
  let rough := (innerₗ V).compl₁₂ ((cov.hom cov).roughLaplacian ∇ A x).toLinearMap LinearMap.id
  (-rough) -
    (2 : ℝ)⁻¹ • (I.hessianForm cov.scalarCurvature x).toLinearMap₁₂ +
    (2 : ℝ) • curvatureTrace - (innerₗ V).compl₁₂ (A x).toLinearMap (A x).toLinearMap +
    (2 * τ)⁻¹ • cov.ricciTensor x

/-- Hamilton's two-tensor at elapsed time `τ`. The rough Laplacian of raised Ricci
appears with a minus sign because `roughLaplacian` is the negative metric trace. -/
def harnackM (τ : ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  cov.harnackMBilin τ x u v

/-- The bundled bilinear form evaluates to Hamilton's two-tensor. -/
@[simp]
theorem harnackMBilin_apply (τ : ℝ) (x : M) (u v : TangentSpace I x) :
    cov.harnackMBilin τ x u v = cov.harnackM τ x u v := (rfl)

/-- Evaluation of Hamilton's two-tensor in terms of the native curvature operations. -/
theorem harnackM_def (τ : ℝ) (x : M) (u v : TangentSpace I x) :
    cov.harnackM τ x u v =
      -⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫_ℝ -
        hessian I cov.scalarCurvature x u v / 2 +
        2 * cov.curvatureRicciTrace x u v -
        ⟪A x u, A x v⟫_ℝ +
        cov.ricciTensor x u v / (2 * τ) := by
  simp only [harnackM, harnackMBilin, curvatureRicciTrace, LinearMap.neg_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.coe_coe, LinearMap.id_apply, innerₗ_apply_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, I.hessianForm_apply,
    LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compRight_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.lflip_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The curvature–Ricci reaction is controlled by the squared
full Riemann curvature norm. -/
theorem abs_curvatureRicciTrace_le
    (x : M) (u v : TangentSpace I x) :
    |cov.curvatureRicciTrace x u v| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * cov.riemannCurvatureNorm x ^ 2 * ‖u‖ * ‖v‖ := by
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let b : OrthonormalBasis ι ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ (TangentSpace I x)
  let K := cov.riemannCurvatureNorm x
  have hR (j : ι) : ‖cov.curvatureTensor x (b j) u v‖ ≤ K * ‖u‖ * ‖v‖ := by
    let z := cov.curvatureTensor x (b j) u v
    -- Name the curvature vector used in both the norm and the testing slot below.
    change ‖z‖ ≤ K * ‖u‖ * ‖v‖
    by_cases hz : z = 0
    · simpa only [hz, norm_zero] using
        mul_nonneg (mul_nonneg (cov.riemannCurvatureNorm_nonneg x) (norm_nonneg u)) (norm_nonneg v)
    have h := cov.abs_riemannCurvatureTensor_le x (b j) u v z
    rw [cov.riemannCurvatureTensor_apply, show cov.curvatureTensor x (b j) u v = z from rfl,
      real_inner_self_eq_norm_mul_norm,
      abs_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg z)), b.orthonormal.1 j, mul_one] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)
  rw [cov.curvatureRicciTrace_eq_sum x b]
  let B := (Module.finrank ℝ E : ℝ) * K * (K * ‖u‖ * ‖v‖)
  refine (Finset.abs_sum_le_card_nsmul (B := B) fun j _ ↦ ?_).trans_eq ?_
  · have h := cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x
        (cov.curvatureTensor x (b j) u v) (b j)
    rw [b.orthonormal.1 j, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hR j)
      (mul_nonneg (Nat.cast_nonneg _) (cov.riemannCurvatureNorm_nonneg x)))
  · simp only [B, K, ι, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      TauCeti.finrank_tangentSpace]
    ring

/-- The elapsed-time-independent part of Hamilton's two-tensor is bounded by the rough
Laplacian and Hessian evaluations and the squared curvature norm. -/
theorem abs_harnackM_sub_ricciTensor_div_le
    (τ : ℝ) (x : M) (u v : TangentSpace I x) {K L : ℝ}
    (hL : |⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫_ℝ| ≤ L)
    (hH : |hessian I cov.scalarCurvature x u v| ≤ K) :
    |cov.harnackM τ x u v - cov.ricciTensor x u v / (2 * τ)| ≤
      L + K / 2 + 3 * (Module.finrank ℝ E : ℝ) ^ 2 *
        cov.riemannCurvatureNorm x ^ 2 * ‖u‖ * ‖v‖ := by
  let d := ⟪(cov.hom cov).roughLaplacian ∇ A x u, v⟫_ℝ
  let h := hessian I cov.scalarCurvature x u v
  have hR := cov.abs_curvatureRicciTrace_le x u v
  have hA := cov.abs_inner_ricciEndomorphism_le x u v
  rw [cov.harnackM_def, add_sub_cancel_right]
  calc
    _ ≤ |(-d) - h / 2 + 2 * cov.curvatureRicciTrace x u v| +
        |⟪A x u, A x v⟫_ℝ| := abs_sub _ _
    _ ≤ (|(-d) - h / 2| + |2 * cov.curvatureRicciTrace x u v|) +
        |⟪A x u, A x v⟫_ℝ| := by gcongr; exact abs_add_le _ _
    _ ≤ (|(-d)| + |h / 2| + |2 * cov.curvatureRicciTrace x u v|) +
        |⟪A x u, A x v⟫_ℝ| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [d, h]
      linarith only [hL, hH, hR, hA]

/-- The two-tensor bound specialized to an orthonormal basis with one bound on curvature,
rough Laplacian and Hessian. -/
theorem abs_harnackM_sub_ricciTensor_div_le_of_bound
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (i j : ι) {K : ℝ} (hK : cov.riemannCurvatureNorm x ≤ K)
    (hL : |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫_ℝ| ≤ K)
    (hH : |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K) :
    |cov.harnackM τ x (b i) (b j) - cov.ricciTensor x (b i) (b j) / (2 * τ)| ≤
      3 * K / 2 + 3 * (Fintype.card ι : ℝ) ^ 2 * K ^ 2 := by
  have hn : Module.finrank ℝ E = Fintype.card ι :=
    (TauCeti.finrank_tangentSpace x).symm.trans (Module.finrank_eq_card_basis b.toBasis)
  refine (cov.abs_harnackM_sub_ricciTensor_div_le τ x (b i) (b j) hL hH).trans ?_
  simp only [b.orthonormal.1, mul_one, hn]
  have hsq : cov.riemannCurvatureNorm x ^ 2 ≤ K ^ 2 := by
    gcongr; exact cov.riemannCurvatureNorm_nonneg x
  have hdim : 0 ≤ 3 * (Fintype.card ι : ℝ) ^ 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hsq hdim]

/-- The full Harnack two-tensor in an orthonormal frame is bounded by the bound on its
time-independent part plus the explicit reciprocal-time Ricci term. -/
theorem abs_harnackM_le_of_bound
    {τ : ℝ} (hτ : 0 ≤ τ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i j : ι) {K : ℝ}
    (hK : cov.riemannCurvatureNorm x ≤ K)
    (hL : |⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b j⟫_ℝ| ≤ K)
    (hH : |hessian I cov.scalarCurvature x (b i) (b j)| ≤ K) :
    |cov.harnackM τ x (b i) (b j)| ≤ 3 * K / 2 + 3 * (Fintype.card ι : ℝ) ^ 2 * K ^ 2 +
      (Fintype.card ι : ℝ) * K / (2 * τ) := by
  have hm := cov.abs_harnackM_sub_ricciTensor_div_le_of_bound τ x b i j hK hL hH
  have hn : Module.finrank ℝ E = Fintype.card ι :=
    (TauCeti.finrank_tangentSpace x).symm.trans (Module.finrank_eq_card_basis b.toBasis)
  have hr := cov.abs_ricciTensor_le_finrank_mul_riemannCurvatureNorm x (b i) (b j)
  simp only [b.orthonormal.1, mul_one, hn] at hr
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _))
  have hbound := abs_add_le (cov.harnackM τ x (b i) (b j) - cov.ricciTensor x (b i) (b j) / (2 * τ))
    (cov.ricciTensor x (b i) (b j) / (2 * τ))
  rw [sub_add_cancel, abs_div, abs_of_nonneg (show 0 ≤ 2 * τ by positivity)] at hbound
  exact hbound.trans (add_le_add hm (div_le_div_of_nonneg_right hr' (by positivity)))

/-- The Ricci square in Hamilton's two-tensor is the squared fibre norm of raised Ricci
after tracing in an orthonormal basis. -/
theorem sum_inner_ricciEndomorphism_self (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪A x (b i), A x (b i)⟫_ℝ =
      ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, ← b.sum_sq_inner_left]
  simp only [cov.inner_ricciEndomorphism_ofRiemannianBundle]

variable {cov}

/-- The curvature contraction in Hamilton's two-tensor, in orthonormal coordinates. -/
theorem IsLeviCivitaConnection.curvatureRicciTrace_eq_sum_riemannCurvatureTensor
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.curvatureRicciTrace x u v =
      ∑ j, ∑ k, cov.riemannCurvatureTensor x (b j) u v (b k) *
        cov.ricciTensor x (b j) (b k) := by
  rw [cov.curvatureRicciTrace_eq_sum x b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcov.isMetricCompatible.ricciTensor_comm (cov := cov) hcov.torsion x,
    ← cov.inner_ricciEndomorphism_ofRiemannianBundle,
    real_inner_comm, ← b.sum_inner_mul_inner]
  simp only [cov.riemannCurvatureTensor_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (A x (b j)) (b k), cov.inner_ricciEndomorphism_ofRiemannianBundle]

/-- The curvature contraction in Hamilton's two-tensor is symmetric. -/
theorem IsLeviCivitaConnection.curvatureRicciTrace_comm
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) (u v : TangentSpace I x) :
    cov.curvatureRicciTrace x u v = cov.curvatureRicciTrace x v u := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x b u v,
    hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x b v u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hm := hcov.isMetricCompatible
  rw [hm.riemannCurvatureTensor_swap_pairs cov hcov.torsion x (b k) u v (b j),
    cov.riemannCurvatureTensor_antisymm_first x v (b j) (b k) u,
    hm.riemannCurvatureTensor_antisymm_last cov x (b j) v (b k) u, neg_neg,
    hm.ricciTensor_comm (cov := cov) hcov.torsion x (b k) (b j)]

/-- Hamilton's two-tensor for a metric-compatible, torsion-free connection is symmetric. -/
theorem IsLeviCivitaConnection.harnackM_comm
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (τ : ℝ) (x : M) (u v : TangentSpace I x) :
    cov.harnackM τ x u v = cov.harnackM τ x v u := by
  have hRic := hcov.isMetricCompatible.ricciTensor_comm (cov := cov) hcov.torsion
  have hrough := hcov.isMetricCompatible.inner_roughLaplacian_ricciEndomorphism_eq_inner
    hcov.torsion ∇ x u v
  rw [← real_inner_comm u] at hrough
  rw [cov.harnackM_def τ x u v, cov.harnackM_def τ x v u, hrough,
    hessian_symm x (cov.contMDiff_scalarCurvature (n := 2)).contMDiffAt u v,
    hcov.curvatureRicciTrace_comm x u v, real_inner_comm (A x u) (A x v), hRic x u v]

/-- The curvature reaction contracts to squared Ricci norm. -/
theorem IsLeviCivitaConnection.sum_curvatureRicciTrace_self
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, cov.curvatureRicciTrace x (b i) (b i) =
      ∑ j, ∑ k, cov.ricciTensor x (b j) (b k) ^ 2 := by
  simp_rw [hcov.curvatureRicciTrace_eq_sum_riemannCurvatureTensor x b]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, pow_two]
  congr 1
  rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.riemannCurvatureTensor_antisymm_first x (b j) (b i) (b i) (b k),
    hcov.isMetricCompatible.riemannCurvatureTensor_antisymm_last
      cov x (b i) (b j) (b i) (b k), neg_neg]

/-- The trace of Hamilton's two-tensor has the scalar Laplacian, squared Ricci norm
and elapsed-time scalar curvature term. -/
theorem IsLeviCivitaConnection.sum_harnackM_self
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov) (τ : ℝ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, cov.harnackM τ x (b i) (b i) =
      laplaceBeltrami I cov.scalarCurvature x / 2 +
        (∑ i, ∑ j, cov.ricciTensor x (b i) (b j) ^ 2) + cov.scalarCurvature x / (2 * τ) := by
  have hrough :
      ∑ i, ⟪(cov.hom cov).roughLaplacian ∇ A x (b i), b i⟫_ℝ =
        -laplaceBeltrami I cov.scalarCurvature x := by
    have h := cov.trace_roughLaplacian_ricciEndomorphism x
    simpa only [LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe,
      real_inner_comm (b _)] using h
  simp only [harnackM_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hrough, ← laplaceBeltrami_eq_sum_hessian I _ x b,
    hcov.sum_curvatureRicciTrace_self x b, cov.sum_inner_ricciEndomorphism_self x b,
    ← cov.scalarCurvature_eq_sum x b]
  ring

end CovariantDerivative
