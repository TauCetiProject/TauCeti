/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Geometry.Lie.TestFunction.L2
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The initial Laplacian on compactly supported smooth functions

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, with its
Riemannian volume `dV`. The test functions, the compactly supported smooth complex functions
(`TauCeti.LieTestFunction I M`), embed injectively into `L²(M, dV)`
(`TauCeti.LieTestFunction.toL2`), since `dV` charges every nonempty open set, and their classes
are dense (`TauCeti.LieTestFunction.denseRange_toL2`) by the fundamental lemma of the calculus of
variations on manifolds.

The **initial Laplacian** `Δ₀` (`TauCeti.Manifold.initialLaplacian`) is the partial operator on
`L²(M, dV)` with domain the classes of compactly supported smooth functions and action
`[u] ↦ [Δu]`, where `Δ = −div grad` is the nonnegative Laplacian
`TauCeti.Manifold.complexNegLaplacian`. It is densely defined, symmetric by Green's formula, and
nonnegative: `⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`. Hence it is closable, with closure the minimal
Laplacian, and contained in its adjoint, the maximal Laplacian.

## Main definitions

* `TauCeti.Manifold.testLaplacian I M`: the Laplacian as a linear endomorphism of the test
  functions `TauCeti.LieTestFunction I M`.
* `TauCeti.Manifold.initialLaplacian I M`: the initial Laplacian `Δ₀`.

## Main results

* `TauCeti.Manifold.dense_domain_initialLaplacian`: `Δ₀` is densely defined.
* `TauCeti.Manifold.isFormalAdjoint_initialLaplacian`: `Δ₀` is symmetric.
* `TauCeti.Manifold.inner_initialLaplacian_self`: `⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`, and
  `TauCeti.Manifold.re_inner_initialLaplacian_self_nonneg`: this is nonnegative.
* `TauCeti.Manifold.initialLaplacian_le_adjoint`, `TauCeti.Manifold.isClosable_initialLaplacian`:
  `Δ₀ ≤ Δ₀†`, so `Δ₀` is closable.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3.
-/

public section

noncomputable section

open Bundle MeasureTheory ComplexConjugate
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

variable {I M} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The nonnegative Laplacian `Δ = −div grad` of a smooth Riemannian manifold, as a complex-linear
map of the compactly supported smooth functions. -/
@[expose] def testLaplacian : LieTestFunction I M →ₗ[ℂ] LieTestFunction I M where
  toFun u := ⟨complexNegLaplacian I u,
    contMDiff_complexNegLaplacian (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (u.contMDiff.of_le (by simp)),
    u.hasCompactSupport.complexNegLaplacian I⟩
  map_add' u v := LieTestFunction.ext fun x ↦
    complexNegLaplacian_add I (u.contMDiff.of_le (by simp)) (v.contMDiff.of_le (by simp)) x
  map_smul' c u := LieTestFunction.ext fun x ↦
    complexNegLaplacian_smul I c (u.contMDiff.of_le (by simp)) x

/-- `testLaplacian` is the nonnegative Laplacian `complexNegLaplacian`. -/
@[simp]
theorem coe_testLaplacian (u : LieTestFunction I M) :
    (testLaplacian I M u : M → ℂ) = complexNegLaplacian I u :=
  rfl

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A smooth Riemannian metric is continuous. -/
local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable (I M) in
/-- The **initial Laplacian** `Δ₀` of a smooth Riemannian manifold without boundary: the partial
operator on `L²(M, dV)` whose domain is the space of classes of compactly supported smooth
functions and which maps the class of `u` to the class of `Δu`, where `Δ = −div grad` is the
nonnegative Laplacian. Its closure is the minimal Laplacian. -/
@[expose] def initialLaplacian :
    Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] Lp ℂ 2 (riemannianVolume I M) where
  domain := LinearMap.range (LieTestFunction.toL2 (I := I) (riemannianVolume I M))
  toFun := LieTestFunction.toL2 (riemannianVolume I M) ∘ₗ testLaplacian I M ∘ₗ
    (LinearEquiv.ofInjective _
      (LieTestFunction.toL2_injective (riemannianVolume I M))).symm.toLinearMap

/-- The domain of the initial Laplacian is the space of classes of test functions. -/
theorem domain_initialLaplacian :
    (initialLaplacian I M).domain =
      LinearMap.range (LieTestFunction.toL2 (I := I) (riemannianVolume I M)) :=
  rfl

/-- The initial Laplacian maps the class of a test function `u` to the class of `Δu`. -/
theorem initialLaplacian_apply (x : (initialLaplacian I M).domain) (u : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u = x) :
    initialLaplacian I M x =
      LieTestFunction.toL2 (riemannianVolume I M) (testLaplacian I M u) := by
  let e := LinearEquiv.ofInjective _
    (LieTestFunction.toL2_injective (I := I) (riemannianVolume I M))
  have hx : e.symm x = u := e.symm_apply_eq.2 (Subtype.ext hu.symm)
  change LieTestFunction.toL2 _ (testLaplacian I M (e.symm x)) = _
  rw [hx]

variable [T2Space M]

/-- The initial Laplacian is densely defined. -/
theorem dense_domain_initialLaplacian :
    Dense ((initialLaplacian I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) := by
  rw [domain_initialLaplacian, LinearMap.coe_range]
  exact LieTestFunction.denseRange_toL2 _

variable [I.Boundaryless]

/-- **The initial Laplacian is symmetric**, by Green's formula. -/
theorem isFormalAdjoint_initialLaplacian :
    (initialLaplacian I M).IsFormalAdjoint (initialLaplacian I M) := by
  rintro ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
  rw [initialLaplacian_apply _ u rfl, initialLaplacian_apply _ v rfl,
    LieTestFunction.inner_toL2, LieTestFunction.inner_toL2, coe_testLaplacian, coe_testLaplacian]
  exact (integral_conj_mul_complexNegLaplacian_right_eq_left I
    (v.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp)) (.inl u.hasCompactSupport)).symm

/-- The quadratic form of the initial Laplacian is the Dirichlet energy:
`⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`. -/
theorem inner_initialLaplacian_self (u : LieTestFunction I M) :
    ⟪LieTestFunction.toL2 (riemannianVolume I M) u,
        initialLaplacian I M ⟨_, LinearMap.mem_range_self _ u⟩⟫_ℂ =
      ∫ x, gradientPairing I u u x ∂riemannianVolume I M := by
  rw [initialLaplacian_apply _ u rfl, LieTestFunction.inner_toL2, coe_testLaplacian]
  exact integral_conj_mul_complexNegLaplacian I (u.contMDiff.of_le (by simp))
    (u.contMDiff.of_le (by simp)) (.inl u.hasCompactSupport)

/-- **The initial Laplacian is nonnegative.** -/
theorem re_inner_initialLaplacian_self_nonneg (x : (initialLaplacian I M).domain) :
    0 ≤ RCLike.re ⟪(x : Lp ℂ 2 (riemannianVolume I M)), initialLaplacian I M x⟫_ℂ := by
  obtain ⟨x, u, rfl⟩ := x
  rw [inner_initialLaplacian_self u]
  simp only [gradientPairing_self]
  rw [integral_complex_ofReal]
  exact integral_nonneg fun x ↦ by positivity

/-- The initial Laplacian is contained in its adjoint, the maximal Laplacian. -/
theorem initialLaplacian_le_adjoint : initialLaplacian I M ≤ (initialLaplacian I M).adjoint :=
  isFormalAdjoint_initialLaplacian.le_adjoint dense_domain_initialLaplacian

/-- The initial Laplacian is closable; its closure is the minimal Laplacian. -/
theorem isClosable_initialLaplacian : (initialLaplacian I M).IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.2
    ⟨_, LinearPMap.adjoint_isClosed dense_domain_initialLaplacian, initialLaplacian_le_adjoint⟩

end TauCeti.Manifold
