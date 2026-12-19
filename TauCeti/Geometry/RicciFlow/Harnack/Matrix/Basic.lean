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

/-- Expand the Harnack two-tensor in an orthonormal basis. -/
theorem harnackM_frame_expansion (τ : ℝ) (x : M)
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.harnackM τ x u v = ∑ i, ∑ j,
      (b.repr u) i * cov.harnackM τ x (b i) (b j) * (b.repr v) j := by
  simpa only [b.repr_apply_apply, cov.harnackMBilin_apply, mul_left_comm, mul_comm,
    mul_assoc] using (b.sum_apply_mul_inner_mul_inner b (cov.harnackMBilin τ x) u v).symm

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Expand the Harnack three-tensor in an orthonormal basis. -/
theorem harnackP_frame_expansion (x : M)
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v w : TangentSpace I x) :
    cov.harnackP x u v w = ∑ i, ∑ j, ∑ k,
      (b.repr u) i * (b.repr v) j * cov.harnackP x (b i) (b j) (b k) * (b.repr w) k := by
  have hfirstTwo : cov.harnackPTrilin x u v w =
      ∑ i, ∑ j, cov.harnackPTrilin x (b i) (b j) w * (b.repr u) i * (b.repr v) j := by
    simpa only [b.repr_apply_apply, LinearMap.compr₂_apply, LinearMap.applyₗ_apply_apply] using
      (b.sum_apply_mul_inner_mul_inner b
        ((cov.harnackPTrilin x).compr₂ (LinearMap.applyₗ (R := ℝ) w)) u v).symm
  have hthird (i j : ι) : cov.harnackPTrilin x (b i) (b j) w =
      ∑ k, cov.harnackP x (b i) (b j) (b k) * (b.repr w) k := by
    simpa only [b.repr_apply_apply, cov.harnackPTrilin_apply] using
      (b.sum_apply_mul_inner (cov.harnackPTrilin x (b i) (b j)) w).symm
  rw [← cov.harnackPTrilin_apply, hfirstTwo]
  simp only [hthird, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- Expand the curvature four-tensor in an orthonormal basis. -/
theorem curvatureFourTensor_frame_expansion (x : M)
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v w z : TangentSpace I x) :
    cov.curvatureFourTensor x ![u, v, w, z] = ∑ i, ∑ j, ∑ k, ∑ l,
      (b.repr u) i * (b.repr v) j * cov.curvatureFourTensor x ![b i, b j, b k, b l] *
        (b.repr w) k * (b.repr z) l := by
  have h := DFunLike.congr_fun (TauCeti.FourTensor.sum_coordFourTensor_eq b
    (cov.curvatureFourTensor x)) ![u, v, w, z]
  simp only [sum_apply, smul_apply, TauCeti.FourTensor.coordFourTensor_apply, smul_eq_mul,
    ← b.repr_apply_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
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
    cov.harnackM_frame_expansion τ x b w w, cov.harnackP_antisymm x v w w,
    cov.harnackP_frame_expansion x b w v w, ← cov.curvatureFourTensor_eq_riemannCurvatureTensor,
    cov.curvatureFourTensor_frame_expansion x b w v w v]
  have hM : (∑ a, ∑ c, cov.harnackM τ x (b a) (b c) * (b.repr w) a * (b.repr w) c) =
      ∑ a, ∑ c, (b.repr w) a * cov.harnackM τ x (b a) (b c) * (b.repr w) c := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hP : (∑ a, ∑ d, ∑ c,
        cov.harnackP x (b a) (b d) (b c) * (-(b.repr w) a * (b.repr v) d) * (b.repr w) c) =
      -(∑ a, ∑ d, ∑ c,
        (b.repr w) a * (b.repr v) d * cov.harnackP x (b a) (b d) (b c) * (b.repr w) c) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have hR : (∑ a, ∑ d, ∑ c, ∑ e, cov.curvatureFourTensor x ![b a, b d, b c, b e] *
        (-(b.repr w) a * (b.repr v) d) * (-(b.repr w) c * (b.repr v) e)) =
      ∑ a, ∑ d, ∑ c, ∑ e, (b.repr w) a * (b.repr v) d *
        cov.curvatureFourTensor x ![b a, b d, b c, b e] * (b.repr w) c * (b.repr v) e := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hM, hP, hR]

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
