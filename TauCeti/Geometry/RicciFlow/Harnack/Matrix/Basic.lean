/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Defs
public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.RicciFlow.Harnack.TwoTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum

/-!
# Hamilton's Harnack matrix in a tangent frame

The curvature four-tensor and Hamilton's two- and three-tensors define the matrix
in an orthonormal tangent frame. Its positive semidefiniteness gives the diagonal
nonnegativity needed by the scalar trace Harnack inequality.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Matrix TauCeti.Manifold TauCeti.RicciFlow.Harnack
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

/-- Hamilton's matrix on ordered pairs and vectors in an orthonormal tangent frame. -/
def harnackMatrix (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : Matrix ((ι × ι) ⊕ ι) ((ι × ι) ⊕ ι) ℝ :=
  hamiltonBlock (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e])
    (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
    (fun a c ↦ cov.harnackM τ x (b a) (b c))

/-- The frame matrix has the curvature, three-tensor and two-tensor blocks. -/
theorem harnackMatrix_def (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.harnackMatrix τ x b =
      hamiltonBlock (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e])
        (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
        (fun a c ↦ cov.harnackM τ x (b a) (b c)) := (rfl)

/-- Hamilton's diagonal matrix Harnack expression is
`M_τ(w,w) + 2 P(v,w,w) + Rm(w,v,v,w)`, where `v` is the tangent direction
and `w` is the vector traced over an orthonormal basis. -/
def harnackDiagonal (τ : ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  cov.harnackM τ x w w + 2 * cov.harnackP x v w w + cov.riemannCurvatureTensor x w v v w

/-- Evaluate the diagonal expression using the two Harnack tensors and curvature. -/
theorem harnackDiagonal_def (τ : ℝ) (x : M) (v w : TangentSpace I x) :
    cov.harnackDiagonal τ x v w =
      cov.harnackM τ x w w + 2 * cov.harnackP x v w w + cov.riemannCurvatureTensor x w v v w :=
  (rfl)

private theorem harnackM_eq_sum (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    cov.harnackM τ x w w =
      ∑ a, ∑ c, cov.harnackM τ x (b a) (b c) * (b.repr w) a * (b.repr w) c := by
  simpa only [b.repr_apply_apply, cov.harnackMBilin_apply] using
    (b.sum_apply_mul_inner_mul_inner b (cov.harnackMBilin τ x) w w).symm

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private theorem harnackP_eq_sum (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    cov.harnackP x v w w =
      ∑ a, ∑ d, ∑ c,
        cov.harnackP x (b a) (b d) (b c) * (-(b.repr w) a * (b.repr v) d) * (b.repr w) c := by
  classical
  have hfirstTwo : cov.harnackPTrilin x w v w =
      ∑ a, ∑ d, cov.harnackPTrilin x (b a) (b d) w * (b.repr w) a * (b.repr v) d := by
    simpa only [b.repr_apply_apply, LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply] using
      (b.sum_apply_mul_inner_mul_inner b
        ((cov.harnackPTrilin x).compr₂ (LinearMap.applyₗ (R := ℝ) w)) w v).symm
  rw [cov.harnackP_antisymm x v w w, ← cov.harnackPTrilin_apply, hfirstTwo]
  have hthird (a d : ι) : cov.harnackPTrilin x (b a) (b d) w =
      ∑ c, (b.repr w) c * cov.harnackP x (b a) (b d) (b c) := by
    simpa only [b.repr_apply_apply, cov.harnackPTrilin_apply, mul_comm] using
      (b.sum_apply_mul_inner (cov.harnackPTrilin x (b a) (b d)) w).symm
  simp only [hthird, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private theorem riemannCurvatureTensor_diagonal_eq_sum (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    cov.riemannCurvatureTensor x w v v w = ∑ a, ∑ d, ∑ c, ∑ e,
      cov.curvatureFourTensor x ![b a, b d, b c, b e] *
        (-(b.repr w) a * (b.repr v) d) * (-(b.repr w) c * (b.repr v) e) := by
  classical
  have h := DFunLike.congr_fun (TauCeti.FourTensor.sum_coordFourTensor_eq b
    (cov.curvatureFourTensor x)) ![w, v, w, v]
  simp only [sum_apply, smul_apply, TauCeti.FourTensor.coordFourTensor_apply, smul_eq_mul,
    ← b.repr_apply_apply] at h
  rw [← cov.curvatureFourTensor_eq_riemannCurvatureTensor, ← h]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Evaluate the frame-matrix quadratic at the rank-one test from two tangent vectors. -/
theorem harnackMatrix_quadratic_eq_harnackDiagonal
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    let z : (ι × ι) ⊕ ι → ℝ :=
      Sum.elim (fun ad ↦ -(b.repr w) ad.1 * (b.repr v) ad.2) (b.repr w)
    z ⬝ᵥ (cov.harnackMatrix τ x b *ᵥ z) = cov.harnackDiagonal τ x v w := by
  dsimp only
  rw [cov.harnackMatrix_def]
  refine (hamiltonBlock_quadratic_eq _ _ _
    (fun a d ↦ -(b.repr w) a * (b.repr v) d) (fun a ↦ (b.repr w) a)).trans ?_
  rw [hamiltonBlockQuadratic_def, cov.harnackDiagonal_def,
    cov.harnackM_eq_sum τ x b w, cov.harnackP_eq_sum x b v w,
    cov.riemannCurvatureTensor_diagonal_eq_sum x b v w]

/-- A positive semidefinite Harnack matrix gives the diagonal Harnack inequality for
every pair of tangent vectors. -/
theorem harnackDiagonal_nonneg_of_harnackMatrix_posSemidef
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hQ : (cov.harnackMatrix τ x b).PosSemidef) (v w : TangentSpace I x) :
    0 ≤ cov.harnackDiagonal τ x v w := by
  rw [← cov.harnackMatrix_quadratic_eq_harnackDiagonal τ x b v w]
  simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg
    (Sum.elim (fun (ad : ι × ι) ↦ -(b.repr w) ad.1 * (b.repr v) ad.2) (b.repr w))

end CovariantDerivative
