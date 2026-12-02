/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Energy
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

/-!
# The rough Laplacian of a complex-linear connection

Let `E` be a smooth complex vector bundle over a manifold `M` with a smooth Riemannian metric. A
connection `∇` on `E`, a covariant derivative of its underlying real bundle, is **complex linear**
when it commutes with multiplication by `i`: `∇ (i σ) = i ∇ σ` for every smooth section `σ`. Then
its second covariant derivative commutes with `i` as well
(`CovariantDerivative.secondCovariantDerivative_I_smul`), and so does its rough Laplacian
`∇*∇ σ = -tr_g ∇²σ` (`CovariantDerivative.roughLaplacian_I_smul`), built with the Levi-Civita
connection of `M` or any other smooth connection on the tangent bundle. So `∇*∇` is a
complex-linear endomorphism of the smooth sections
(`CovariantDerivative.complexSmoothRoughLaplacian`), whose underlying real-linear map is
`CovariantDerivative.smoothRoughLaplacian`. It is a differential operator of order at most `2` for
commutators with complex-valued smooth functions
(`CovariantDerivative.complexSmoothRoughLaplacian_mem_differentialOperators_two`): as a real
operator it is one for commutators with real-valued functions, and the two notions agree for
complex-linear operators (`TauCeti.restrictScalars_mem_differentialOperators_iff`). This is the form
of the connection Laplacian of a complex bundle on which the calculus of complex differential and
pseudodifferential operators between complex bundles acts.

When `E` carries a Hermitian metric whose real part is a smooth Riemannian metric, for which `∇` is
metric, and `M` is closed, the rough Laplacian is formally self-adjoint for the Hermitian inner
products and the Riemannian volume `dV`,

`∫ ⟪∇*∇ u, v⟫ dV = ∫ ⟪u, ∇*∇ v⟫ dV`

(`CovariantDerivative.integral_inner_complexSmoothRoughLaplacian`), and nonnegative,
`0 ≤ re ∫ ⟪∇*∇ u, u⟫ dV`
(`CovariantDerivative.re_integral_inner_complexSmoothRoughLaplacian_nonneg`).
Both follow from the corresponding statements for the real parts of the Hermitian inner products
(`CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian_left_eq_right`,
`CovariantDerivative.IsMetricCompatible.integral_inner_roughLaplacian_self_nonneg`), since the
imaginary part of `⟪a, b⟫` is `-re ⟪a, i b⟫` and `∇*∇` commutes with `i`. So the positive connection
Laplacian `1 + ∇*∇` is formally self-adjoint as well
(`CovariantDerivative.integral_inner_id_add_complexSmoothRoughLaplacian`).

## References

* N. Berline, E. Getzler, M. Vergne, *Heat Kernels and Dirac Operators*, Springer, 1992, §2.1
  (connection Laplacians).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §8 (the connection Laplacian is formally self-adjoint and nonnegative).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative

/-! ### The rough Laplacian of a complex-linear connection -/

section ComplexLinear

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]
  (cov : _root_.CovariantDerivative I V E) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I EM (TangentSpace I : M → Type _))
  (hJ : ∀ (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
    cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [ContMDiffVectorBundle ∞ V E I] in
include hJ in
/-- For a complex-linear connection `∇`, the second covariant derivative commutes with
multiplication by `i`: `∇²(i σ) = i ∇²σ`. -/
theorem secondCovariantDerivative_I_smul (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (u v : TangentSpace I x) :
    cov.secondCovariantDerivative covT (Complex.I • ⇑σ) x u v =
      Complex.I • cov.secondCovariantDerivative covT σ x u v := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, V)) (∞ + 1) fun y ↦ TotalSpace.mk' V y (σ y) := by
    simpa using σ.contMDiff
  have hIσ : ContMDiff I (I.prod 𝓘(ℝ, V)) ∞ fun y ↦ TotalSpace.mk' V y ((Complex.I • ⇑σ) y) := by
    simpa using (Complex.I • σ).contMDiff
  -- The section `τ = (y ↦ ∇_{Y y} σ)` is smooth, so `∇` also commutes with `i` on it.
  let τ : Cₛ^∞⟮I; V, E⟯ := ⟨fun y ↦ cov σ y (Y y), cov.contMDiff_apply hY hσ'⟩
  have hτ : (fun y ↦ cov (Complex.I • ⇑σ) y (Y y)) = Complex.I • ⇑τ :=
    funext fun y ↦ hJ σ y (Y y)
  rw [secondCovariantDerivative_apply cov covT hIσ x hY,
    secondCovariantDerivative_apply cov covT σ.contMDiff x hY, hJ, hτ, hJ τ, smul_sub]
  simp [τ]

omit [ContMDiffVectorBundle ∞ V E I] in
include hJ in
/-- **The rough Laplacian of a complex-linear connection is complex linear:**
`∇*∇ (i σ) = i ∇*∇ σ`. -/
theorem roughLaplacian_I_smul (σ : Cₛ^∞⟮I; V, E⟯) (x : M) :
    cov.roughLaplacian covT (Complex.I • ⇑σ) x = Complex.I • cov.roughLaplacian covT σ x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp only [roughLaplacian_eq_sum cov covT _ x b, secondCovariantDerivative_I_smul cov covT hJ,
    Finset.smul_sum, smul_neg]

variable [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContMDiffCovariantDerivative covT ∞]

/-- The rough Laplacian `∇*∇` of a complex-linear connection `∇` on a complex bundle, as a
complex-linear endomorphism of the smooth sections. As a real-linear map it is
`CovariantDerivative.smoothRoughLaplacian`
(`CovariantDerivative.restrictScalars_complexSmoothRoughLaplacian`). -/
def complexSmoothRoughLaplacian : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯ where
  toFun := cov.smoothRoughLaplacian covT
  map_add' := map_add _
  map_smul' c σ := by
    -- Split `c • σ = re c • σ + im c • (i σ)` and use `∇*∇ (i σ) = i ∇*∇ σ`.
    have hc : c • σ = c.re • σ + c.im • (Complex.I • σ) := by
      ext x
      simp
    rw [hc, map_add, map_smul, map_smul]
    ext x
    simp [roughLaplacian_I_smul cov covT hJ]

@[simp]
theorem complexSmoothRoughLaplacian_apply (σ : Cₛ^∞⟮I; V, E⟯) (x : M) :
    cov.complexSmoothRoughLaplacian covT hJ σ x = cov.roughLaplacian covT σ x :=
  cov.smoothRoughLaplacian_apply covT σ x

@[simp]
theorem restrictScalars_complexSmoothRoughLaplacian :
    (cov.complexSmoothRoughLaplacian covT hJ).restrictScalars ℝ = cov.smoothRoughLaplacian covT :=
  (rfl)

/-- The rough Laplacian of a complex-linear connection is a differential operator of order at most
`2` for commutators with multiplication by complex-valued smooth functions. -/
theorem complexSmoothRoughLaplacian_mem_differentialOperators_two :
    cov.complexSmoothRoughLaplacian covT hJ ∈
      differentialOperators ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^∞⟮I; V, E⟯ Cₛ^∞⟮I; V, E⟯ 2 :=
  restrictScalars_mem_differentialOperators_iff.1 <| by
    rw [restrictScalars_complexSmoothRoughLaplacian]
    exact cov.smoothRoughLaplacian_mem_differentialOperators_two covT

end ComplexLinear

/-! ### Formal self-adjointness and positivity for a Hermitian metric -/

section Hermitian

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E I]
  (cov : _root_.CovariantDerivative I V E) [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮I; V, E⟯) (x : M) (v : TangentSpace I x),
    cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle I ∞ V E)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)

local instance instIsContinuousRiemannianBundleTangentSpaceComplexRoughLaplacian :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := EM)
    (V := fun x : M ↦ TangentSpace I x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceComplexRoughLaplacian :
    IsContMDiffRiemannianBundle I 1 EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E I] in
include hE in
/-- The pointwise Hermitian inner product of two smooth sections is integrable for the Riemannian
volume of a compact manifold. -/
private theorem integrable_inner (u v : Cₛ^∞⟮I; V, E⟯) :
    Integrable (fun x ↦ ⟪u x, v x⟫_ℂ) (riemannianVolume I M) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I)
      (n := ∞) (F := V) (V := E)
  -- The real and imaginary parts are real inner products of smooth sections.
  have hcpt (w : Cₛ^∞⟮I; V, E⟯) : IsCompact w.tsupport :=
    w.isClosed_tsupport.isCompact
  refine Integrable.re_im_iff.1 ⟨?_, ?_⟩
  · simpa [real_inner_eq_re_inner ℂ] using
      ContMDiffSection.integrable_inner (μ := riemannianVolume I M)
        (.inl (hcpt u)) (t := v)
  · simpa [real_inner_eq_re_inner ℂ, inner_smul_right] using
      (ContMDiffSection.integrable_inner (μ := riemannianVolume I M)
        (.inl (hcpt u)) (t := Complex.I • v)).neg

include hJ hE hcov in
/-- **The rough Laplacian is formally self-adjoint for the Hermitian metric.** For a complex-linear
connection `∇` on a Hermitian bundle over a closed Riemannian manifold, metric for the real part of
the Hermitian metric, `∫ ⟪∇*∇ u, v⟫ dV = ∫ ⟪u, ∇*∇ v⟫ dV` for all smooth sections `u` and `v`. -/
theorem integral_inner_complexSmoothRoughLaplacian (u v : Cₛ^∞⟮I; V, E⟯) :
    ∫ x, ⟪cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ u x, v x⟫_ℂ
        ∂riemannianVolume I M =
      ∫ x, ⟪u x, cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ v x⟫_ℂ
        ∂riemannianVolume I M := by
  set L := cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  -- The real parts of the Hermitian inner products are the real inner products, for which `∇*∇`
  -- is formally self-adjoint.
  have hre (a b : Cₛ^∞⟮I; V, E⟯) :
      ∫ x, RCLike.re ⟪L a x, b x⟫_ℂ ∂riemannianVolume I M =
        ∫ x, RCLike.re ⟪a x, L b x⟫_ℂ ∂riemannianVolume I M := by
    simp only [← real_inner_eq_re_inner ℂ, L, complexSmoothRoughLaplacian_apply]
    exact hcov.integral_inner_roughLaplacian_left_eq_right a.contMDiff b.contMDiff
      isClosed_closure.isCompact
  -- The imaginary parts are real parts after multiplying the second section by `i`.
  have him (a b : Cₛ^∞⟮I; V, E⟯) (x : M) :
      RCLike.im ⟪a x, b x⟫_ℂ = -RCLike.re ⟪a x, (Complex.I • b) x⟫_ℂ := by
    simp [inner_smul_right]
  refine RCLike.ext ?_ ?_
  · rw [← integral_re (integrable_inner hE _ _), ← integral_re (integrable_inner hE _ _)]
    exact hre u v
  · rw [← integral_im (integrable_inner hE _ _), ← integral_im (integrable_inner hE _ _)]
    simp only [him, integral_neg, ← L.map_smul]
    rw [hre]

include hJ hE hcov in
/-- **The rough Laplacian is nonnegative**: `0 ≤ re ∫ ⟪∇*∇ u, u⟫ dV` for every smooth section `u`,
for a complex-linear connection on a Hermitian bundle over a closed Riemannian manifold that is
metric for the real part of the Hermitian metric. -/
theorem re_integral_inner_complexSmoothRoughLaplacian_nonneg (u : Cₛ^∞⟮I; V, E⟯) :
    0 ≤ RCLike.re (∫ x, ⟪cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ u x, u x⟫_ℂ
      ∂riemannianVolume I M) := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  rw [← integral_re (integrable_inner hE _ _)]
  simp only [← real_inner_eq_re_inner ℂ, complexSmoothRoughLaplacian_apply]
  exact hcov.integral_inner_roughLaplacian_self_nonneg u.contMDiff isClosed_closure.isCompact

include hJ hE hcov in
/-- **The positive connection Laplacian is formally self-adjoint**:
`∫ ⟪(1 + ∇*∇) u, v⟫ dV = ∫ ⟪u, (1 + ∇*∇) v⟫ dV` for all smooth sections `u` and `v`. -/
theorem integral_inner_id_add_complexSmoothRoughLaplacian (u v : Cₛ^∞⟮I; V, E⟯) :
    ∫ x, ⟪(LinearMap.id + cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ :
        Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯) u x, v x⟫_ℂ ∂riemannianVolume I M =
      ∫ x, ⟪u x, (LinearMap.id + cov.complexSmoothRoughLaplacian (leviCivitaConnection I M) hJ :
        Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯) v x⟫_ℂ ∂riemannianVolume I M := by
  simp only [LinearMap.add_apply, LinearMap.id_apply, ContMDiffSection.coe_add, Pi.add_apply,
    inner_add_left, inner_add_right]
  rw [integral_add (integrable_inner hE _ _) (integrable_inner hE _ _),
    integral_add (integrable_inner hE _ _) (integrable_inner hE _ _),
    cov.integral_inner_complexSmoothRoughLaplacian hJ hE hcov]

end Hermitian

end CovariantDerivative
