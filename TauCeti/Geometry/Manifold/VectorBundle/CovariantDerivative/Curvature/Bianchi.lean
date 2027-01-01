/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Algebra.ArraySymmetry
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The first Bianchi identity

For a torsion-free connection of class `C¹` on the tangent bundle, curvature satisfies
`R(X,Y)Z + R(Y,Z)X + R(Z,X)Y = 0`.

Together with the skew-adjointness of metric curvature, this identity gives the
pair-interchange symmetry of the Riemann tensor and symmetry of its Ricci contraction.

The sign convention and identity follow J. M. Lee, *Introduction to Riemannian
Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 7 (curvature symmetries).
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

section Operator

variable {n : ℕ∞ω} [ContMDiffCovariantDerivative cov n]

local notation "curvature" => cov.curvatureOperator (I := I) (M := M) (F := E)
  (V := TangentSpace I)

/-- The first Bianchi identity for vector fields of class `C^(n + 1)` and a torsion-free
connection of class `C^n`, `1 ≤ n`, on the tangent bundle. -/
theorem curvatureOperator_cyclic_eq_zero (hn : 1 ≤ n)
    (ht : cov.IsTorsionFree)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff (n + 1) (T% X)) (hY : CMDiff (n + 1) (T% Y)) (hZ : CMDiff (n + 1) (T% Z))
    (x : M) :
    curvature X Y Z x + curvature Y Z X x +
      curvature Z X Y x = 0 := by
  have ht'free : ∀ {U V : Π y : M, TangentSpace I y} {y : M},
      MDiffAt (T% U) y → MDiffAt (T% V) y →
        cov V y (U y) - cov U y (V y) = mlieBracket I U V y :=
    (isTorsionFree_iff cov).mp ht
  have : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have h2 : minSmoothness ℝ 2 ≤ n + 1 := by
    rw [minSmoothness_of_isRCLikeNormedField, ← one_add_one_eq_two]
    gcongr
  have hd {U : Π y : M, TangentSpace I y} (hU : CMDiff (n + 1) (T% U)) : MDiffAt (T% U) x :=
    hU.mdifferentiable (by simp) x
  have h2' : ((2 : ℕ∞) : ℕ∞ω) ≤ n + 1 := by
    rw [WithTop.coe_ofNat]
    simpa only [minSmoothness_of_isRCLikeNormedField] using h2
  have hdbr {U V : Π y : M, TangentSpace I y}
      (hU : CMDiff (n + 1) (T% U)) (hV : CMDiff (n + 1) (T% V)) :
      MDiffAt (T% (mlieBracket I U V)) x :=
    have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
    (ContMDiffAt.mlieBracket_vectorField (m := 1) (n := 2) ((hU x).of_le h2') ((hV x).of_le h2')
      (by simp [one_add_one_eq_two])).mdifferentiableAt (by simp)
  have ht' {U V : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
      mlieBracket I U V x = cov V x (U x) - cov U x (V x) := (ht'free hU hV).symm
  have hj := leibniz_identity_mlieBracket_apply ((hX x).of_le h2) ((hY x).of_le h2)
    ((hZ x).of_le h2)
  rw [ht' (hd hX) (hdbr hY hZ), ht' (hdbr hX hY) (hd hZ), ht' (hd hY) (hdbr hX hZ),
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free hn ht hY hZ x (X x),
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free hn ht hX hY x (Z x),
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free hn ht hX hZ x (Y x)] at hj
  simp only [curvatureOperator_apply]
  rw [mlieBracket_swap_apply (V := Z) (W := X), map_neg]
  convert sub_eq_zero.mpr hj using 1
  abel

end Operator

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov 1]

local notation "tensor" => cov.curvatureTensor

/-- The first Bianchi identity on tangent vectors. It applies in particular to the
Levi-Civita connection, which has zero torsion. -/
theorem curvatureTensor_cyclic_eq_zero (ht : cov.torsion = 0)
    (x : M) (u v w : TangentSpace I x) :
    tensor x u v w + tensor x v w u + tensor x w u v = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [curvatureTensor_apply cov x hX hY hZ,
    curvatureTensor_apply cov x hY hZ hX,
    curvatureTensor_apply cov x hZ hX hY]
  exact curvatureOperator_cyclic_eq_zero (n := 1) le_rfl
    ((isTorsionFree_iff_torsion_eq_zero cov).mpr ht) (hX.of_le (by simp)) (hY.of_le (by simp))
    (hZ.of_le (by simp)) x

section Riemannian

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- The metric-lowered curvature tensor of a metric-compatible torsion-free connection is
unchanged when its two pairs of arguments are interchanged. -/
theorem IsMetricCompatible.inner_curvatureTensor_swap_pairs
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (cov.curvatureTensor x u v w) z =
      inner ℝ (cov.curvatureTensor x w z u) v := by
  refine TauCeti.FourTensor.swap_pairs_of_antisymm_of_cyclic_eq_zero
    (nsmul_right_injective two_ne_zero) (fun a b c d ↦ inner ℝ (cov.curvatureTensor x a b c) d)
    (fun a b c d ↦ ?_) (fun a b c d ↦ ?_) (fun a b c d ↦ ?_) u v w z
  · rw [cov.curvatureTensor_antisymm x a b, LinearMap.neg_apply, inner_neg_left]
  · rw [hcov.inner_curvatureTensor_eq_neg, real_inner_comm]
  · simpa only [inner_add_left, inner_zero_left] using
      congrArg (fun q ↦ inner ℝ q d) (cov.curvatureTensor_cyclic_eq_zero ht x a b c)

/-- Contracting curvature with a symmetric bilinear form leaves a symmetric two-tensor. -/
theorem IsMetricCompatible.sum_mul_inner_curvatureTensor_comm
    (hcov : CovariantDerivative.IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov)
    (ht : cov.torsion = 0) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hB : ∀ p q, B p q = B q p) (u v : TangentSpace I x) :
    (∑ i, ∑ j, B (b i) (b j) * inner ℝ (cov.curvatureTensor x u (b i) (b j)) v) =
      ∑ i, ∑ j, B (b i) (b j) * inner ℝ (cov.curvatureTensor x v (b i) (b j)) u := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB (b j) (b i), hcov.inner_curvatureTensor_swap_pairs ht,
    cov.curvatureTensor_antisymm x (b i) v]
  simp only [LinearMap.neg_apply, inner_neg_left]
  rw [hcov.inner_curvatureTensor_eq_neg]
  simp only [neg_neg, real_inner_comm]

end Riemannian

end CovariantDerivative
