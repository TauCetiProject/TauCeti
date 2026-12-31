/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Geometry.Lie.TestFunction.L2
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Complex.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The initial Laplacian on compactly supported smooth functions

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, with its
Riemannian volume `dV`. The test functions, the compactly supported smooth complex functions
(`TauCeti.LieTestFunction I M`), embed injectively into `L²(M, dV)`
(`TauCeti.LieTestFunction.toL2`), since `dV` charges every nonempty open set, and their classes
are dense (`TauCeti.LieTestFunction.denseRange_toL2`) by the fundamental lemma of the calculus of
variations on manifolds.

The **initial Laplacian** `Δ₀` (`TauCeti.Manifold.initialNegLaplacian`) is the partial operator on
`L²(M, dV)` with domain the classes of compactly supported smooth functions and action
`[u] ↦ [Δu]` (built with `LinearMap.domainOperator`), where `Δ = −div grad` is the nonnegative
Laplacian `TauCeti.Manifold.complexNegLaplacian`. It is densely defined, symmetric by Green's
formula, and nonnegative: `⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`. Hence it is closable, with closure the
minimal Laplacian, and contained in its adjoint, the maximal Laplacian.

## Main definitions

* `TauCeti.Manifold.testNegLaplacian I M`: the Laplacian as a linear endomorphism of the test
  functions `TauCeti.LieTestFunction I M`.
* `TauCeti.Manifold.initialNegLaplacian I M`: the initial Laplacian `Δ₀`.

## Main results

* `TauCeti.Manifold.dense_domain_initialNegLaplacian`: `Δ₀` is densely defined.
* `TauCeti.Manifold.isFormalAdjoint_initialNegLaplacian`: `Δ₀` is symmetric.
* `TauCeti.Manifold.inner_initialNegLaplacian`: `⟪u, Δ₀v⟫ = ∫ ⟨du, dv⟩_g dV`,
  `TauCeti.Manifold.inner_initialNegLaplacian_self`: `⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`, and
  `TauCeti.Manifold.re_inner_initialNegLaplacian_self_nonneg`: this is nonnegative.
* `TauCeti.Manifold.initialNegLaplacian_le_adjoint`,
  `TauCeti.Manifold.isClosable_initialNegLaplacian`: `Δ₀ ≤ Δ₀†`, so `Δ₀` is closable.
* `TauCeti.Manifold.mem_graph_adjoint_initialNegLaplacian_iff`,
  `TauCeti.Manifold.mem_domain_adjoint_initialNegLaplacian_iff`: the maximal Laplacian is the weak
  Laplacian, on the `L²` functions whose weak Laplacian is in `L²`.
* `TauCeti.Manifold.testNegLaplacian_conj`: `Δ(ū) = conj(Δu)` on test functions, and
  `TauCeti.Manifold.star_mem_domain_initialNegLaplacian_iff`,
  `TauCeti.Manifold.initialNegLaplacian_star`: the domain of `Δ₀` is closed under `star` and
  `Δ₀ (star f) = star (Δ₀ f)`.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 3.
* M. Braverman, O. Milatovic, M. Shubin, *Essential self-adjointness of Schrödinger-type
  operators on manifolds*, Russian Math. Surveys 57 (2002), arXiv:math/0201231, §2.1 (the
  minimal and maximal operators).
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
def testNegLaplacian : LieTestFunction I M →ₗ[ℂ] LieTestFunction I M where
  toFun u := ⟨complexNegLaplacian I u,
    contMDiff_complexNegLaplacian (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (u.contMDiff.of_le (by simp)),
    u.hasCompactSupport.complexNegLaplacian I⟩
  map_add' u v := LieTestFunction.ext fun x ↦
    complexNegLaplacian_add I (u.contMDiff_natCast 2) (v.contMDiff_natCast 2) x
  map_smul' c u := LieTestFunction.ext fun x ↦
    complexNegLaplacian_smul I c (u.contMDiff_natCast 2) x

/-- `testNegLaplacian` is the nonnegative Laplacian `complexNegLaplacian`. -/
@[simp]
theorem coe_testNegLaplacian (u : LieTestFunction I M) :
    (testNegLaplacian I M u : M → ℂ) = complexNegLaplacian I u :=
  (rfl)

/-- A smooth Riemannian metric is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceInitial :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- The Laplacian of test functions commutes with complex conjugation: `Δ(ū) = conj(Δu)`. -/
@[simp]
theorem testNegLaplacian_conj (u : LieTestFunction I M) :
    testNegLaplacian I M (LieTestFunction.conj u) =
      LieTestFunction.conj (testNegLaplacian I M u) :=
  LieTestFunction.ext fun x ↦ by
    have hu : ⇑(LieTestFunction.conj u) = fun y ↦ conj (u y) :=
      funext (LieTestFunction.conj_apply u)
    rw [LieTestFunction.conj_apply, coe_testNegLaplacian, coe_testNegLaplacian, hu]
    exact complexNegLaplacian_conj I (u.contMDiff_natCast 2) x

section Definition

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

variable (I M) in
/-- The **initial Laplacian** `Δ₀` of a smooth Riemannian manifold without boundary: the partial
operator on `L²(M, dV)` whose domain is the space of classes of compactly supported smooth
functions and which maps the class of `u` to the class of `Δu`, where `Δ = −div grad` is the
nonnegative Laplacian. Its closure is the minimal Laplacian. -/
def initialNegLaplacian :
    Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] Lp ℂ 2 (riemannianVolume I M) :=
  (LieTestFunction.toL2 (riemannianVolume I M)).domainOperator
    (LieTestFunction.toL2 (riemannianVolume I M) ∘ₗ testNegLaplacian I M)
    (LieTestFunction.toL2_injective _)

/-- The domain of the initial Laplacian is the space of classes of test functions. -/
@[simp]
theorem domain_initialNegLaplacian :
    (initialNegLaplacian I M).domain =
      LinearMap.range (LieTestFunction.toL2 (I := I) (riemannianVolume I M)) :=
  LinearMap.domain_domainOperator _ _ _

/-- A class lies in the domain of the initial Laplacian exactly when it is the class of a test
function. -/
theorem mem_domain_initialNegLaplacian_iff {f : Lp ℂ 2 (riemannianVolume I M)} :
    f ∈ (initialNegLaplacian I M).domain ↔
      ∃ u : LieTestFunction I M, LieTestFunction.toL2 (riemannianVolume I M) u = f :=
  LinearMap.mem_domain_domainOperator_iff _ _ _

/-- The initial Laplacian maps the class of a test function `u` to the class of `Δu`. -/
theorem initialNegLaplacian_apply {x : (initialNegLaplacian I M).domain} {u : LieTestFunction I M}
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u = x) :
    initialNegLaplacian I M x =
      LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u) :=
  LinearMap.domainOperator_apply _ _ _ hu

/-- The initial Laplacian maps the class of a test function `u` to the class of `Δu`. -/
@[simp]
theorem initialNegLaplacian_toL2 (u : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u ∈ (initialNegLaplacian I M).domain) :
    initialNegLaplacian I M ⟨LieTestFunction.toL2 (riemannianVolume I M) u, hu⟩ =
      LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M u) :=
  LinearMap.domainOperator_apply_mk _ _ _ u hu

/-- The domain of the initial Laplacian is closed under complex conjugation. -/
theorem star_mem_domain_initialNegLaplacian {f : Lp ℂ 2 (riemannianVolume I M)}
    (hf : f ∈ (initialNegLaplacian I M).domain) :
    star f ∈ (initialNegLaplacian I M).domain := by
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  exact mem_domain_initialNegLaplacian_iff.2 ⟨_, LieTestFunction.toL2_conj _ u⟩

/-- A class lies in the domain of the initial Laplacian exactly when its complex conjugate does. -/
theorem star_mem_domain_initialNegLaplacian_iff {f : Lp ℂ 2 (riemannianVolume I M)} :
    star f ∈ (initialNegLaplacian I M).domain ↔ f ∈ (initialNegLaplacian I M).domain :=
  ⟨fun h ↦ star_star f ▸ star_mem_domain_initialNegLaplacian h,
    star_mem_domain_initialNegLaplacian⟩

/-- **The initial Laplacian commutes with complex conjugation:** `Δ₀ (star f) = star (Δ₀ f)`. -/
theorem initialNegLaplacian_star (f : (initialNegLaplacian I M).domain) :
    initialNegLaplacian I M ⟨star (f : Lp ℂ 2 (riemannianVolume I M)),
        star_mem_domain_initialNegLaplacian f.property⟩ =
      star (initialNegLaplacian I M f) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hf
  rw [initialNegLaplacian_toL2, initialNegLaplacian_apply (LieTestFunction.toL2_conj _ u),
    testNegLaplacian_conj, LieTestFunction.toL2_conj]

end Definition

variable [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The initial Laplacian is densely defined. -/
theorem dense_domain_initialNegLaplacian :
    Dense ((initialNegLaplacian I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) := by
  rw [domain_initialNegLaplacian, LinearMap.coe_range]
  exact LieTestFunction.denseRange_toL2 _

/-- **The maximal Laplacian is the weak Laplacian**: `(u, w)` belongs to the graph of the adjoint of
the initial Laplacian exactly when `∫ conj(Δ φ) u dV = ∫ conj(φ) w dV` for every test function
`φ`. -/
theorem mem_graph_adjoint_initialNegLaplacian_iff {u w : Lp ℂ 2 (riemannianVolume I M)} :
    (u, w) ∈ (initialNegLaplacian I M).adjoint.graph ↔
      ∀ φ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ φ → HasCompactSupport φ →
        ∫ x, conj (complexNegLaplacian I φ x) * u x ∂riemannianVolume I M =
          ∫ x, conj (φ x) * w x ∂riemannianVolume I M := by
  rw [LinearPMap.mem_graph_adjoint_iff dense_domain_initialNegLaplacian]
  constructor
  · intro h φ hφ hφc
    have hz := h ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨⟨φ, hφ, hφc⟩, rfl⟩⟩
    rw [initialNegLaplacian_toL2] at hz
    simpa only [inner_conj_symm, LieTestFunction.inner_toL2_left, coe_testNegLaplacian,
      LieTestFunction.coe_mk] using (congrArg conj hz).symm
  · rintro h ⟨z, hz⟩
    obtain ⟨φ, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hz
    rw [initialNegLaplacian_toL2, ← inner_conj_symm, ← inner_conj_symm u,
      LieTestFunction.inner_toL2_left, LieTestFunction.inner_toL2_left, coe_testNegLaplacian,
      h φ φ.contMDiff φ.hasCompactSupport]

/-- The domain of the maximal Laplacian consists of the square-integrable functions whose weak
Laplacian is square-integrable. -/
theorem mem_domain_adjoint_initialNegLaplacian_iff {u : Lp ℂ 2 (riemannianVolume I M)} :
    u ∈ (initialNegLaplacian I M).adjoint.domain ↔
      ∃ w : Lp ℂ 2 (riemannianVolume I M), ∀ φ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ φ →
        HasCompactSupport φ → ∫ x, conj (complexNegLaplacian I φ x) * u x ∂riemannianVolume I M =
          ∫ x, conj (φ x) * w x ∂riemannianVolume I M := by
  simp only [LinearPMap.mem_domain_iff, mem_graph_adjoint_initialNegLaplacian_iff]

variable [I.Boundaryless]

/-- **The initial Laplacian is symmetric**, by Green's formula. -/
theorem isFormalAdjoint_initialNegLaplacian :
    (initialNegLaplacian I M).IsFormalAdjoint (initialNegLaplacian I M) :=
  LinearMap.isFormalAdjoint_domainOperator_iff.2 fun u v ↦ by
  simp only [LinearMap.comp_apply, LieTestFunction.inner_toL2, coe_testNegLaplacian]
  exact (integral_conj_mul_complexNegLaplacian_right_eq_left I
    (v.contMDiff_natCast 2) (u.contMDiff_natCast 2) (.inl u.hasCompactSupport)).symm

/-- The sesquilinear form of the initial Laplacian is the Dirichlet form:
`⟪u, Δ₀v⟫ = ∫ ⟨du, dv⟩_g dV`. -/
theorem inner_initialNegLaplacian (u v : LieTestFunction I M) :
    ⟪LieTestFunction.toL2 (riemannianVolume I M) u,
        initialNegLaplacian I M ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨v, rfl⟩⟩⟫_ℂ =
      ∫ x, gradientPairing I u v x ∂riemannianVolume I M := by
  rw [initialNegLaplacian_toL2, LieTestFunction.inner_toL2, coe_testNegLaplacian]
  exact integral_conj_mul_complexNegLaplacian I (v.contMDiff_natCast 2) (u.contMDiff_natCast 1)
    (.inl u.hasCompactSupport)

/-- The quadratic form of the initial Laplacian is the Dirichlet energy:
`⟪u, Δ₀u⟫ = ∫ ⟨du, du⟩_g dV`. -/
theorem inner_initialNegLaplacian_self (u : LieTestFunction I M) :
    ⟪LieTestFunction.toL2 (riemannianVolume I M) u,
        initialNegLaplacian I M ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨u, rfl⟩⟩⟫_ℂ =
      ∫ x, gradientPairing I u u x ∂riemannianVolume I M :=
  inner_initialNegLaplacian u u

/-- **The initial Laplacian is nonnegative.** -/
theorem re_inner_initialNegLaplacian_self_nonneg (x : (initialNegLaplacian I M).domain) :
    0 ≤ RCLike.re ⟪(x : Lp ℂ 2 (riemannianVolume I M)), initialNegLaplacian I M x⟫_ℂ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨u, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hx
  simp only [inner_initialNegLaplacian_self, gradientPairing_self, integral_complex_ofReal,
    RCLike.re_to_complex, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ by positivity

/-- The initial Laplacian is contained in its adjoint, the maximal Laplacian. -/
theorem initialNegLaplacian_le_adjoint :
    initialNegLaplacian I M ≤ (initialNegLaplacian I M).adjoint :=
  isFormalAdjoint_initialNegLaplacian.le_adjoint dense_domain_initialNegLaplacian

/-- The initial Laplacian is closable; its closure is the minimal Laplacian. -/
theorem isClosable_initialNegLaplacian : (initialNegLaplacian I M).IsClosable :=
  LinearPMap.isClosable_of_dense_adjoint_domain dense_domain_initialNegLaplacian
    (dense_domain_initialNegLaplacian.mono initialNegLaplacian_le_adjoint.1)

end TauCeti.Manifold
