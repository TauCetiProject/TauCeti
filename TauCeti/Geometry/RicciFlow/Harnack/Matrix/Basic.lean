/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Harnack.Matrix.Reaction
public import TauCeti.Geometry.RicciFlow.Harnack.ThreeTensor
public import TauCeti.Geometry.RicciFlow.Harnack.TwoTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Hamilton's Harnack matrix in a tangent frame

The curvature four-tensor supplies the curvature block in the same convention as the
algebraic reaction. Together with Hamilton's two- and three-tensors, it gives the
pointwise reaction inequality used in the proof of the matrix Harnack estimate.
Positive semidefiniteness also gives the diagonal nonnegativity needed by the
scalar trace Harnack inequality.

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

section Frame

variable (τ : ℝ) (x : M) {ι : Type*} [Fintype ι]
  (b : OrthonormalBasis ι ℝ (TangentSpace I x))

/-- The ordered-pair block of the frame matrix is the lowered curvature tensor. -/
@[simp]
theorem harnackMatrix_inl_inl (ac de : ι × ι) :
    cov.harnackMatrix τ x b (.inl ac) (.inl de) =
      cov.curvatureFourTensor x ![b ac.1, b ac.2, b de.1, b de.2] := by
  rw [cov.harnackMatrix_def, hamiltonBlock_inl_inl]

/-- The ordered-pair-to-vector block of the frame matrix is Hamilton's three-tensor. -/
@[simp]
theorem harnackMatrix_inl_inr (ac : ι × ι) (d : ι) :
    cov.harnackMatrix τ x b (.inl ac) (.inr d) = cov.harnackP x (b ac.1) (b ac.2) (b d) := by
  rw [cov.harnackMatrix_def, hamiltonBlock_inl_inr]

/-- The vector-to-ordered-pair block is the transpose of the mixed block. -/
@[simp]
theorem harnackMatrix_inr_inl (a : ι) (cd : ι × ι) :
    cov.harnackMatrix τ x b (.inr a) (.inl cd) = cov.harnackP x (b cd.1) (b cd.2) (b a) := by
  rw [cov.harnackMatrix_def, hamiltonBlock_inr_inl]

/-- The vector block of the frame matrix is Hamilton's two-tensor. -/
@[simp]
theorem harnackMatrix_inr_inr (a c : ι) :
    cov.harnackMatrix τ x b (.inr a) (.inr c) = cov.harnackM τ x (b a) (b c) := by
  rw [cov.harnackMatrix_def, hamiltonBlock_inr_inr]

end Frame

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
  classical
  conv_lhs =>
    rw [← cov.harnackMBilin_apply]
    rw [← Matrix.toLinearMap₂_toMatrix₂ b.toBasis b.toBasis (cov.harnackMBilin τ x)]
  simp only [Matrix.toLinearMap₂_apply, LinearMap.toMatrix₂_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, cov.harnackMBilin_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private theorem harnackP_eq_sum (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    cov.harnackP x v w w =
      ∑ a, ∑ d, ∑ c,
        cov.harnackP x (b a) (b d) (b c) * (-(b.repr w) a * (b.repr v) d) * (b.repr w) c := by
  classical
  rw [cov.harnackP_antisymm x v w w, ← cov.harnackPTrilin_apply]
  conv_lhs => rw [← Matrix.toLinearMap₂_toMatrix₂ b.toBasis b.toBasis (cov.harnackPTrilin x)]
  simp only [Matrix.toLinearMap₂_apply, LinearMap.toMatrix₂_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have hthird (a d : ι) : cov.harnackPTrilin x (b a) (b d) w =
      ∑ c, (b.repr w) c * cov.harnackP x (b a) (b d) (b c) := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [cov.harnackPTrilin_apply]
  simp only [hthird, Finset.mul_sum, ← Finset.sum_neg_distrib]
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
  conv_lhs => rw [← Matrix.toLinearMap₂_toMatrix₂ b.toBasis b.toBasis
    (cov.riemannCurvatureTensor x)]
  simp only [Matrix.toLinearMap₂_apply, LinearMap.toMatrix₂_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  -- Expand the flipped last pair to put the two w coordinates first within their pairs.
  have hlast (a d : ι) : cov.riemannCurvatureTensor x (b a) (b d) v w =
      ∑ c, ∑ e, (b.repr w) c * ((b.repr v) e *
        cov.curvatureFourTensor x ![b a, b d, b c, b e]) := by
    simp_rw [cov.curvatureFourTensor_eq_riemannCurvatureTensor]
    calc
      _ = (cov.riemannCurvatureTensor x (b a) (b d)).flip w v :=
        (LinearMap.flip_apply ..).symm
      _ = _ := by
        conv_lhs => rw [← Matrix.toLinearMap₂_toMatrix₂ b.toBasis b.toBasis
          (cov.riemannCurvatureTensor x (b a) (b d)).flip]
        simp only [Matrix.toLinearMap₂_apply, LinearMap.toMatrix₂_apply, b.coe_toBasis,
          b.coe_toBasis_repr_apply, LinearMap.flip_apply, smul_eq_mul]
  simp only [hlast, Finset.mul_sum]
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

/-- At a point satisfying first Bianchi, the reaction of a positive semidefinite Harnack
matrix is nonnegative on each skew two-tensor test and arbitrary vector test. -/
theorem hamiltonReaction_nonneg_of_harnackMatrix_posSemidef
    (τ : ℝ) (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hbianchi : ∀ u v z w : TangentSpace I x, cov.curvatureFourTensor x ![u, v, z, w] +
      cov.curvatureFourTensor x ![v, z, u, w] + cov.curvatureFourTensor x ![z, u, v, w] = 0)
    (hQ : (cov.harnackMatrix τ x b).PosSemidef)
    (U : ι → ι → ℝ) (W : ι → ℝ) (hU : ∀ a c, U a c = -U c a) :
    0 ≤ hamiltonReaction
      (fun a c d e ↦ cov.curvatureFourTensor x ![b a, b c, b d, b e])
      (fun a c d ↦ cov.harnackP x (b a) (b c) (b d))
      (fun a c ↦ cov.harnackM τ x (b a) (b c)) U W :=
  hamiltonReaction_nonneg_of_posSemidef _ _ _ U W
    (fun a c d e ↦ cov.curvatureFourTensor_antisymm_first x (b a) (b c) (b d) (b e))
    (fun a c d e ↦ hbianchi (b a) (b c) (b d) (b e))
    (fun a c d ↦ cov.harnackP_antisymm x (b a) (b c) (b d)) hU
    (by rwa [← cov.harnackMatrix_def])

end CovariantDerivative
