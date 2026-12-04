/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature of a metric-compatible connection

The curvature endomorphisms of a metric-compatible connection are skew-adjoint:
`⟪R(X,Y)σ, τ⟫ = -⟪σ, R(X,Y)τ⟫`. The first theorem applies to `C^n` fields and
`C^(n + 1)` sections for `1 ≤ n`, under the corresponding finite regularity hypotheses;
the second specializes it to the smooth pointwise curvature tensor on arbitrary fibre vectors.
Consequently `⟪R(u, v) w, w⟫ = 0`, and on the tangent bundle the pairing `⟪R(w, v) v, w⟫` does
not change when a multiple of `v` is subtracted from `w`.

Under these hypotheses this is antisymmetry in the last two arguments of the
metric-lowered Riemann tensor. Together with antisymmetry in the first two arguments,
it makes the sectional-curvature numerator transform by the square of the determinant
under a change of basis of a tangent plane. No torsion-free hypothesis is required:
the result holds for any metric-compatible connection on a finite-rank real bundle satisfying
the stated manifold, bundle, metric, and base-model assumptions.

The curvature action on the first input of a bilinear form can be expanded in an
orthonormal basis using this skew-adjointness.

The metric and curvature conventions are those of J. M. Lee, *Introduction to Riemannian
Manifolds*, 2nd ed., Springer GTM 176 (2018), equation (5.1) and Chapter 7, pp. 196–198:
`R(X,Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X,Y] σ`.

The predicate `Bundle.RiemannianMetric.IsConstantCurvatureTensor` records the pointwise
constant-curvature equation for an arbitrary smooth covariant derivative and a Riemannian
metric. Its specialization `Bundle.ContMDiffRiemannianMetric.IsConstantCurvatureTensor`
uses the Levi-Civita connection of a smooth metric, providing the curvature condition used by
the hyperbolic-geometry layer.
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {cov : CovariantDerivative I F V}

/-- A `C^n` metric-compatible connection has skew-adjoint curvature on `C^n` fields and
`C^(n + 1)` sections, for `1 ≤ n`. The base model may be infinite-dimensional, provided it is
complete. -/
theorem IsMetricCompatible.inner_curvatureOperator_eq_neg [CompleteSpace E]
    {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle 1 F V I]
    (hn : 1 ≤ n)
    [hmetric : let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) (by simp)
      IsContMDiffRiemannianBundle I 2 F V]
    [hreg : let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) (by simp)
      ContMDiffCovariantDerivative cov n]
    (hcov : cov.IsMetricCompatible)
    {X Y : Π x : M, TangentSpace I x} {σ τ : Π x : M, V x}
    (hX : let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) (by simp)
      CMDiff n (T% X))
    (hY : let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) (by simp)
      CMDiff n (T% Y))
    (hσ : CMDiff (n + 1) (T% σ)) (hτ : CMDiff (n + 1) (T% τ)) (x : M) :
    inner ℝ (cov.curvatureOperator X Y σ x) (τ x) =
      -inner ℝ (σ x) (cov.curvatureOperator X Y τ x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) (by simp)
  -- These hypotheses package their propositions with the order-1 manifold instance derived
  -- from `n + 1`. After installing that instance locally, the existing metric and regularity
  -- APIs require the underlying propositions with this same instance. No conversion lemma is
  -- available for these instance-dependent types, so `change` performs the needed unfolding.
  change IsContMDiffRiemannianBundle I 2 F V at hmetric
  change ContMDiffCovariantDerivative cov n at hreg
  change CMDiff n (T% X) at hX
  change CMDiff n (T% Y) at hY
  let _ : IsContMDiffRiemannianBundle I 2 F V := hmetric
  let _ : ContMDiffCovariantDerivative cov n := hreg
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := by
    calc
      2 = 1 + 1 := by norm_num
      _ ≤ n + 1 := by simpa [add_comm] using add_le_add_right hn (1 : ℕ∞ω)
  have hmin : minSmoothness ℝ 2 ≤ n + 1 := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact h2
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := n + 1) hmin
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
  have hcomm := mvfderiv_mlieBracket
    ((hσ.of_le (m := 2) h2).inner_bundle
      (hτ.of_le (m := 2) h2)).contMDiffAt (by simp)
    (hX.mdifferentiable hn0 x) (hY.mdifferentiable hn0 x)
  rw [hcov.mvfderiv_inner_eq (mlieBracket I X Y)
      (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x),
    hcov.mvfderiv_mvfderiv_inner hn hY hσ hτ x,
    hcov.mvfderiv_mvfderiv_inner hn hX hσ hτ x] at hcomm
  simp only [curvatureOperator_apply, inner_sub_left, inner_sub_right]
  linarith

/-- Every pointwise curvature endomorphism of a smooth metric-compatible connection is
skew-adjoint. For the tangent bundle, this is the last-pair antisymmetry of the Riemann
curvature tensor after lowering its output index with the metric. -/
theorem IsMetricCompatible.inner_curvatureTensor_eq_neg
    [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffCovariantDerivative cov ∞]
    [IsContMDiffRiemannianBundle I 2 F V]
    [FiniteDimensional ℝ E] [T2Space M] (hcov : cov.IsMetricCompatible)
    (x : M) (u v : TangentSpace I x) (w z : V x) :
    inner ℝ (cov.curvatureTensor x u v w) z =
      -inner ℝ w (cov.curvatureTensor x u v z) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ w
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ z
  rw [curvatureTensor_apply cov x hX hY hσ, curvatureTensor_apply cov x hX hY hτ]
  let _ : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle (∞ + 1) F V I := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ F V I)
  exact hcov.inner_curvatureOperator_eq_neg (n := ∞) (by simp) hX hY hσ hτ x

/-- For a smooth metric-compatible connection, the curvature pairing `⟪R(u, v) w, w⟫` vanishes,
by the skew-adjointness `CovariantDerivative.IsMetricCompatible.inner_curvatureTensor_eq_neg`. -/
theorem IsMetricCompatible.inner_curvatureTensor_self_eq_zero
    [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffCovariantDerivative cov ∞]
    [IsContMDiffRiemannianBundle I 2 F V]
    [FiniteDimensional ℝ E] [T2Space M] (hcov : cov.IsMetricCompatible)
    (x : M) (u v : TangentSpace I x) (w : V x) :
    inner ℝ (cov.curvatureTensor x u v w) w = 0 := by
  have h := hcov.inner_curvatureTensor_eq_neg x u v w w
  rw [real_inner_comm (cov.curvatureTensor x u v w) w] at h
  linarith

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- For a smooth metric-compatible connection on the tangent bundle, the curvature pairing
`⟪R(w, v) v, w⟫` does not change when a multiple of `v` is subtracted from `w`: `R` is
antisymmetric in its first two arguments, and `⟪R(w, v) v, v⟫ = 0`
(`CovariantDerivative.IsMetricCompatible.inner_curvatureTensor_self_eq_zero`). -/
theorem IsMetricCompatible.inner_curvatureTensor_sub_smul
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    {x : M} (w v : TangentSpace I x) (c : ℝ) :
    inner ℝ (cov.curvatureTensor x (w - c • v) v v) (w - c • v) =
      inner ℝ (cov.curvatureTensor x w v v) w := by
  simp only [map_sub, map_smul, curvatureTensor_self, smul_zero, sub_zero, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_sub_right, inner_smul_right,
    hcov.inner_curvatureTensor_self_eq_zero, mul_zero]

/-- Contracting the curvature action on the first input of a bilinear form gives the negative
curvature pairing with transposed coefficients. -/
theorem IsMetricCompatible.sum_apply_curvatureTensor_eq_neg_sum_mul_inner
    (hcov : CovariantDerivative.IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (a c : TangentSpace I x) :
    (∑ i, B (cov.curvatureTensor x a (b i) c) (b i)) =
      -(∑ i, ∑ j, B (b j) (b i) *
        inner ℝ (cov.curvatureTensor x a (b i) (b j)) c) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := b.sum_apply_mul_inner (B.flip (b i)) (cov.curvatureTensor x a (b i) c)
  simp only [LinearMap.BilinForm.flip_apply] at h
  rw [← h]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← real_inner_comm (b j), hcov.inner_curvatureTensor_eq_neg, real_inner_comm c]
  ring

end CovariantDerivative

namespace Bundle.RiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A connection has constant-curvature tensor `κ` when
`R(w,u)v = κ (⟪u,v⟫ w - ⟪w,v⟫ u)` at every point. -/
def IsConstantCurvatureTensor
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (κ : ℝ) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g⟩
  letI := hcov
    ∀ (x : M) (w u v : TangentSpace I x),
    cov.curvatureTensor x w u v = κ • (Inner.inner ℝ u v • w - Inner.inner ℝ w v • u)

/-- A connection has constant-curvature tensor `κ` precisely when it satisfies the
constant-curvature equation on every tangent triple. -/
theorem isConstantCurvatureTensor_iff
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (κ : ℝ) :
    g.IsConstantCurvatureTensor cov hcov κ ↔
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g⟩
      letI := hcov
      ∀ (x : M) (w u v : TangentSpace I x),
        cov.curvatureTensor x w u v = κ • (Inner.inner ℝ u v • w - Inner.inner ℝ w v • u) :=
  (Iff.rfl)

/-- The pointwise curvature equation carried by `h`. -/
theorem IsConstantCurvatureTensor.curvatureTensor_eq
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (κ : ℝ)
    (h : g.IsConstantCurvatureTensor cov hcov κ)
    (x : M) (w u v : TangentSpace I x) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g⟩
    letI := hcov
    cov.curvatureTensor x w u v = κ • (Inner.inner ℝ u v • w - Inner.inner ℝ w v • u) := by
  simpa only [IsConstantCurvatureTensor] using h x w u v

end Bundle.RiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The Levi-Civita connection of `g` has constant curvature `κ`. -/
def IsConstantCurvatureTensor
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (κ : ℝ) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) := inferInstance
  g.toRiemannianMetric.IsConstantCurvatureTensor
    (CovariantDerivative.leviCivitaConnection I M) inferInstance κ

/-- A smooth metric has constant-curvature tensor precisely when its Levi-Civita
connection satisfies the constant-curvature equation on every tangent triple. -/
theorem isConstantCurvatureTensor_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (κ : ℝ) :
    g.IsConstantCurvatureTensor κ ↔
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      ∀ (x : M) (w u v : TangentSpace I x),
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x w u v =
          κ • (Inner.inner ℝ u v • w - Inner.inner ℝ w v • u) :=
  (Iff.rfl)

/-- The pointwise curvature equation carried by the smooth metric predicate `h`. -/
theorem IsConstantCurvatureTensor.curvatureTensor_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (κ : ℝ)
    (h : g.IsConstantCurvatureTensor κ) (x : M) (w u v : TangentSpace I x) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x w u v =
      κ • (Inner.inner ℝ u v • w - Inner.inner ℝ w v • u) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact Bundle.RiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq
    g.toRiemannianMetric (CovariantDerivative.leviCivitaConnection I M) inferInstance κ
    (by simpa only [IsConstantCurvatureTensor] using h) x w u v

/-- If the installed fibre metric is `g`, the curvature tensor of the Levi-Civita connection is
that of `g` installed explicitly. This transports curvature along an equality of fibre metrics,
such as `Bundle.ContMDiffRiemannianMetric.rescale_one`, which cannot be rewritten inside the
instance-dependent arguments. -/
theorem curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (x : M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x) =
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x := by
  obtain ⟨_⟩ := inst
  subst hg
  rfl

/-- If the installed fibre metric is `g`, then `g` has constant-curvature tensor `κ` exactly when
the Levi-Civita connection satisfies the constant-curvature equation for the installed inner
product. This transports the predicate along an equality of fibre metrics, such as
`Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE`. -/
theorem isConstantCurvatureTensor_iff_of_riemannianBundle_eq
    [inst : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (κ : ℝ) :
    g.IsConstantCurvatureTensor κ ↔
      ∀ (x : M) (w u v : TangentSpace I x),
        (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x w u v =
          κ • (Inner.inner ℝ u v • w - Inner.inner ℝ w v • u) := by
  obtain ⟨_⟩ := inst
  subst hg
  rfl

end Bundle.ContMDiffRiemannianMetric
