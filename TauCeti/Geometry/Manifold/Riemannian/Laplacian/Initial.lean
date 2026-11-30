/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.ContMDiff.Complex
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The initial Laplacian on compactly supported smooth functions

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, with its
Riemannian volume `dV`. The compactly supported smooth complex functions
(`TauCeti.Manifold.testFunctions`) embed injectively into `L²(M, dV)`
(`TauCeti.Manifold.testFunctions.toL2`), since `dV` charges every nonempty open set, and their
classes are dense (`TauCeti.Manifold.testFunctions.dense_range_toL2`) by the fundamental lemma of
the calculus of variations on manifolds.

The **initial Laplacian** `Δ₀` (`TauCeti.Manifold.initialLaplacian`) is the partial operator on
`L²(M, dV)` with domain the classes of compactly supported smooth functions and action
`[u] ↦ [Δu]`, where `Δ = −div grad` is the nonnegative Laplacian
`TauCeti.Manifold.complexNegLaplacian`. It is densely defined, symmetric by Green's formula, and
nonnegative: `⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`. Hence it is closable, with closure the minimal
Laplacian, and contained in its adjoint, the maximal Laplacian.

## Main definitions

* `TauCeti.Manifold.testFunctions I M`: the compactly supported smooth functions `M → ℂ`.
* `TauCeti.Manifold.testFunctions.toL2`: their classes in `L²(M, dV)`.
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

/-- The compactly supported smooth complex functions on `M`, as a complex subspace of all
functions. -/
@[expose] def testFunctions : Submodule ℂ (M → ℂ) where
  carrier := {u | ContMDiff I 𝓘(ℝ, ℂ) ∞ u ∧ HasCompactSupport u}
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ hu := ⟨(ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp hu.1, hu.2.smul_left⟩

variable {I M}

/-- A function is a test function when it is smooth and compactly supported. -/
theorem mem_testFunctions {u : M → ℂ} :
    u ∈ testFunctions I M ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ u ∧ HasCompactSupport u :=
  Iff.rfl

namespace testFunctions

/-- A test function is smooth. -/
theorem contMDiff (u : testFunctions I M) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (u : M → ℂ) :=
  u.property.1

/-- A test function has compact support. -/
theorem hasCompactSupport (u : testFunctions I M) : HasCompactSupport (u : M → ℂ) :=
  u.property.2

variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsLocallyFiniteMeasure μ]

/-- A test function is square integrable for a measure that is finite on compact sets. -/
theorem memLp (u : testFunctions I M) : MemLp (u : M → ℂ) 2 μ :=
  u.property.1.continuous.memLp_of_hasCompactSupport u.property.2

/-- The class in `L²(M, μ)` of a test function, as a complex-linear map. -/
def toL2 : testFunctions I M →ₗ[ℂ] Lp ℂ 2 μ where
  toFun u := (testFunctions.memLp μ u).toLp u
  map_add' u v := MemLp.toLp_add (testFunctions.memLp μ u) (testFunctions.memLp μ v)
  map_smul' c u := MemLp.toLp_const_smul c (testFunctions.memLp μ u)

/-- The class of a test function is almost everywhere equal to it. -/
theorem coeFn_toL2 (u : testFunctions I M) : toL2 μ u =ᵐ[μ] (u : M → ℂ) :=
  MemLp.coeFn_toLp (testFunctions.memLp μ u)

/-- The `L²` inner product of the classes of two test functions is `∫ conj(u) v dμ`. -/
theorem inner_toL2 (u v : testFunctions I M) :
    ⟪toL2 μ u, toL2 μ v⟫_ℂ = ∫ x, conj ((u : M → ℂ) x) * (v : M → ℂ) x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2 μ u, coeFn_toL2 μ v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, mul_comm]

/-- A test function is determined by its class in `L²(M, μ)` when `μ` charges every nonempty open
set. -/
theorem toL2_injective [μ.IsOpenPosMeasure] : Function.Injective (toL2 (I := I) μ) := by
  intro u v h
  have h' : (toL2 μ u : M → ℂ) =ᵐ[μ] toL2 μ v := by rw [h]
  have hae : (u : M → ℂ) =ᵐ[μ] v := (coeFn_toL2 μ u).symm.trans (h'.trans (coeFn_toL2 μ v))
  exact Subtype.ext ((u.property.1.continuous.ae_eq_iff_eq μ v.property.1.continuous).1 hae)

/-- **Test functions are dense in `L²`.** On a σ-compact Hausdorff manifold without boundary,
the classes of the compactly supported smooth functions are dense in `L²(M, μ)` for every measure
`μ` that is finite on compact sets. -/
theorem dense_range_toL2 [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] :
    Dense (LinearMap.range (toL2 (I := I) μ) : Set (Lp ℂ 2 μ)) := by
  have hK : (LinearMap.range (toL2 (I := I) μ))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ Lp.eq_zero_iff_ae_eq_zero.2 ?_
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((Lp.memLp f).locallyIntegrable one_le_two) fun g hg hgc ↦ ?_
    let g' : testFunctions I M :=
      ⟨fun x ↦ (g x : ℂ), Complex.ofRealCLM.contMDiff.comp hg, hgc.comp_left Complex.ofReal_zero⟩
    have h := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ g') hf
    rw [L2.inner_def] at h
    have hae : ∀ᵐ x ∂μ, ⟪(toL2 μ g' : M → ℂ) x, (f : M → ℂ) x⟫_ℂ = g x • (f : M → ℂ) x := by
      filter_upwards [coeFn_toL2 μ g'] with x hx
      rw [hx, RCLike.inner_apply, Complex.real_smul]
      simp [g', mul_comm]
    rwa [integral_congr_ae hae] at h
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 hK)

end testFunctions

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The nonnegative Laplacian `Δ = −div grad` of a smooth Riemannian manifold, as a complex-linear
map of the compactly supported smooth functions. -/
@[expose] def testLaplacian : testFunctions I M →ₗ[ℂ] testFunctions I M where
  toFun u := ⟨complexNegLaplacian I u,
    contMDiff_complexNegLaplacian (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (u.property.1.of_le (by simp)),
    u.property.2.complexNegLaplacian I⟩
  map_add' u v := Subtype.ext <| funext fun x ↦
    complexNegLaplacian_add I (u.property.1.of_le (by simp)) (v.property.1.of_le (by simp)) x
  map_smul' c u := Subtype.ext <| funext fun x ↦
    complexNegLaplacian_smul I c (u.property.1.of_le (by simp)) x

/-- `testLaplacian` is the nonnegative Laplacian `complexNegLaplacian`. -/
@[simp]
theorem coe_testLaplacian (u : testFunctions I M) :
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
  domain := LinearMap.range (testFunctions.toL2 (I := I) (riemannianVolume I M))
  toFun := testFunctions.toL2 (riemannianVolume I M) ∘ₗ testLaplacian I M ∘ₗ
    (LinearEquiv.ofInjective _
      (testFunctions.toL2_injective (riemannianVolume I M))).symm.toLinearMap

/-- The domain of the initial Laplacian is the space of classes of test functions. -/
theorem domain_initialLaplacian :
    (initialLaplacian I M).domain =
      LinearMap.range (testFunctions.toL2 (I := I) (riemannianVolume I M)) :=
  rfl

/-- The initial Laplacian maps the class of a test function `u` to the class of `Δu`. -/
theorem initialLaplacian_apply (x : (initialLaplacian I M).domain) (u : testFunctions I M)
    (hu : testFunctions.toL2 (riemannianVolume I M) u = x) :
    initialLaplacian I M x = testFunctions.toL2 (riemannianVolume I M) (testLaplacian I M u) := by
  let e := LinearEquiv.ofInjective _ (testFunctions.toL2_injective (I := I) (riemannianVolume I M))
  have hx : e.symm x = u := e.symm_apply_eq.2 (Subtype.ext hu.symm)
  change testFunctions.toL2 _ (testLaplacian I M (e.symm x)) = _
  rw [hx]

variable [T2Space M]

/-- The initial Laplacian is densely defined. -/
theorem dense_domain_initialLaplacian :
    Dense ((initialLaplacian I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) :=
  testFunctions.dense_range_toL2 _

variable [I.Boundaryless]

/-- **The initial Laplacian is symmetric**, by Green's formula. -/
theorem isFormalAdjoint_initialLaplacian :
    (initialLaplacian I M).IsFormalAdjoint (initialLaplacian I M) := by
  rintro ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
  rw [initialLaplacian_apply _ u rfl, initialLaplacian_apply _ v rfl, testFunctions.inner_toL2,
    testFunctions.inner_toL2, coe_testLaplacian, coe_testLaplacian]
  exact (integral_conj_mul_complexNegLaplacian_right_eq_left I
    (v.property.1.of_le (by simp)) (u.property.1.of_le (by simp)) (.inl u.property.2)).symm

/-- The quadratic form of the initial Laplacian is the Dirichlet energy:
`⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`. -/
theorem inner_initialLaplacian_self (u : testFunctions I M) :
    ⟪testFunctions.toL2 (riemannianVolume I M) u,
        initialLaplacian I M ⟨_, LinearMap.mem_range_self _ u⟩⟫_ℂ =
      ∫ x, gradientPairing I u u x ∂riemannianVolume I M := by
  rw [initialLaplacian_apply _ u rfl, testFunctions.inner_toL2, coe_testLaplacian]
  exact integral_conj_mul_complexNegLaplacian I (u.property.1.of_le (by simp))
    (u.property.1.of_le (by simp)) (.inl u.property.2)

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
