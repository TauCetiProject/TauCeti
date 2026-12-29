/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Geometry.Manifold.Riemannian.WeakGradient.Basic

/-!
# The Sobolev spaces `H¹` and `H¹₀` of a Riemannian manifold

Let `M` be a smooth Riemannian manifold without boundary, Hausdorff and σ-compact, compact or not
and complete or not. The Sobolev space `H¹(M)` consists of the `u ∈ L²(M; ℂ)` with
square-integrable weak gradient, with the squared norm `‖u‖² + ‖∇u‖²`. It is defined here as the
graph space
`TauCeti.Manifold.ComplexSobolevH1 I M` of the closed operator `TauCeti.Manifold.weakGradient I M`:
its elements are the pairs `(u, ∇u)`, and `u` is recovered by the injection
`(weakGradient I M).graphFst`. It is a Hilbert space.

The subspace `H¹₀(M)` is the closure of the test functions `C_c^∞(M)` in `H¹(M)`
(`TauCeti.Manifold.complexSobolevH1Zero I M`). Its elements are the `u` in the domain of the
*minimal gradient* `TauCeti.Manifold.minimalGradient I M`, the closure in `L²` of the gradient on
test functions.

The definitions of the weak gradient, the minimal gradient and `ComplexSobolevH1 I M` do not assume
that `M` has no boundary, but only then do they have this meaning. On a manifold with boundary the
domain of `weakGradient I M` contains only functions that vanish on the boundary, so
`ComplexSobolevH1 I M` is not the usual `H¹(M)`.

Here `Δ = -div grad` is the nonnegative Laplacian, and `Δ₀`
(`TauCeti.Manifold.initialNegLaplacian`) is its restriction to test functions.
An element `w` of `H¹(M)` is orthogonal to `H¹₀(M)` exactly when `⟪Δφ + φ, w⟫ = 0` for every test
function `φ`, that is, when `Δw = -w` weakly
(`TauCeti.Manifold.mem_orthogonal_complexSobolevH1Zero_iff`). So `H¹₀(M) = H¹(M)` when `-1` is not
an eigenvalue of the maximal Laplacian `Δ₀†`
(`TauCeti.Manifold.complexSobolevH1Zero_eq_top_of_deficiencySubspace_eq_bot`).

The space `TauCeti.Manifold.SobolevH1` of real functions on a compact manifold is a different
construction; no comparison is made here.

## Main definitions

* `TauCeti.Manifold.minimalGradient I M`: the closure of the gradient on test functions.
* `TauCeti.Manifold.ComplexSobolevH1 I M`: the Hilbert space `H¹(M)`.
* `TauCeti.Manifold.testToComplexSobolevH1`: the inclusion of test functions in `H¹(M)`.
* `TauCeti.Manifold.complexSobolevH1Zero I M`: the closed subspace `H¹₀(M)`.

## References

* A. Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47 (2009), Chapter 4.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The minimal gradient -/

/-- **The minimal gradient** on a Riemannian manifold without boundary: the closure, as an operator
from `L²(M; ℂ)` to `L²(TM ⊗ ℂ)`, of the gradient on test functions. Its domain is `H¹₀(M)`
(`TauCeti.Manifold.mem_complexSobolevH1Zero_iff`).

In general it is the closure of the restriction of `weakGradient I M` to the test functions in its
domain. These are all test functions when `M` has no boundary
(`TauCeti.Manifold.toL2_mem_domain_weakGradient`), but not when it has one: on `[0, 1]` the constant
function `1` is a test function and is not in the domain. -/
def minimalGradient : Lp ℂ 2 (riemannianVolume I M) →ₗ.[ℂ] L2ComplexVectorField I M :=
  ((weakGradient I M).domRestrict (initialNegLaplacian I M).domain).closure

/-- The minimal gradient is the closure of the restriction of the weak gradient to the test functions
in its domain. -/
theorem minimalGradient_def : minimalGradient I M =
    ((weakGradient I M).domRestrict (initialNegLaplacian I M).domain).closure :=
  (rfl)

variable {I M} [T2Space M]

private theorem isClosable_domRestrict_weakGradient :
    ((weakGradient I M).domRestrict (initialNegLaplacian I M).domain).IsClosable :=
  isClosed_weakGradient.isClosable.leIsClosable LinearPMap.domRestrict_le

/-- The minimal gradient is a closed operator. -/
theorem isClosed_minimalGradient : (minimalGradient I M).IsClosed :=
  isClosable_domRestrict_weakGradient.closure_isClosed

/-- The weak gradient extends the minimal gradient. -/
theorem minimalGradient_le_weakGradient : minimalGradient I M ≤ weakGradient I M := by
  have hle : (weakGradient I M).domRestrict (initialNegLaplacian I M).domain ≤ weakGradient I M :=
    LinearPMap.domRestrict_le
  have h := isClosed_weakGradient.isClosable.closure_mono hle
  rwa [isClosed_weakGradient.closure_eq, ← minimalGradient_def] at h

/-- The minimal gradient agrees with the weak gradient. -/
theorem minimalGradient_apply_eq_weakGradient (u : (minimalGradient I M).domain) :
    minimalGradient I M u =
      weakGradient I M ⟨u, minimalGradient_le_weakGradient.1 u.property⟩ :=
  minimalGradient_le_weakGradient.2 rfl

section Boundaryless

variable [I.Boundaryless]

/-- The test functions are a core of the minimal gradient. -/
theorem hasCore_minimalGradient :
    (minimalGradient I M).HasCore (initialNegLaplacian I M).domain := by
  have h := LinearPMap.closureHasCore
    ((weakGradient I M).domRestrict (initialNegLaplacian I M).domain)
  rwa [LinearPMap.domRestrict_domain,
    inf_eq_left.2 domain_initialNegLaplacian_le_domain_weakGradient, ← minimalGradient_def] at h

/-- The minimal gradient is densely defined. -/
theorem dense_domain_minimalGradient :
    Dense ((minimalGradient I M).domain : Set (Lp ℂ 2 (riemannianVolume I M))) :=
  dense_domain_initialNegLaplacian.mono hasCore_minimalGradient.le_domain

/-- The class of a test function lies in the domain of the minimal gradient. -/
theorem toL2_mem_domain_minimalGradient (u : LieTestFunction I M) :
    LieTestFunction.toL2 (riemannianVolume I M) u ∈ (minimalGradient I M).domain :=
  hasCore_minimalGradient.le_domain (mem_domain_initialNegLaplacian_iff.2 ⟨u, rfl⟩)

/-- The minimal gradient of a test function is its gradient. -/
@[simp]
theorem minimalGradient_toL2 (u : LieTestFunction I M)
    (hu : LieTestFunction.toL2 (riemannianVolume I M) u ∈ (minimalGradient I M).domain) :
    minimalGradient I M ⟨LieTestFunction.toL2 (riemannianVolume I M) u, hu⟩ =
      testGradient I M u := by
  rw [minimalGradient_apply_eq_weakGradient, weakGradient_toL2]

end Boundaryless

/-! ### The Sobolev spaces -/

variable (I M) in
/-- **The Sobolev space `H¹(M)`** of complex functions on a Riemannian manifold without boundary: the
pairs `(u, ∇u)` with `u ∈ L²(M; ℂ)` and `∇u` its square-integrable weak gradient, with the squared
norm `‖u‖² + ‖∇u‖²`. The function `u` is the image under the injection
`(weakGradient I M).graphFst`, and `∇u` the image under `(weakGradient I M).graphSnd`.

When `M` has a boundary, this graph space is not the usual `H¹(M)`: the domain of `weakGradient I M`
then contains only functions that vanish on the boundary, so on `[0, 1]` it excludes the nonzero
constants. -/
abbrev ComplexSobolevH1 : Type _ := (weakGradient I M).graphSpace

omit [T2Space M] in
/-- The squared norm of `H¹(M)` is `‖u‖² + ‖∇u‖²`. -/
theorem norm_sq_complexSobolevH1 (u : ComplexSobolevH1 I M) :
    ‖u‖ ^ 2 = ‖(weakGradient I M).graphFst u‖ ^ 2 + ‖(weakGradient I M).graphSnd u‖ ^ 2 := by
  simpa using (weakGradient I M).norm_graphSpace_sq u

/-- `H¹(M)` is a Hilbert space. -/
instance instCompleteSpaceComplexSobolevH1 : CompleteSpace (ComplexSobolevH1 I M) :=
  isClosed_weakGradient.completeSpace_graphSpace

variable [I.Boundaryless]

variable (I M) in
/-- The inclusion of the test functions in `H¹(M)`, sending `φ` to `(φ, ∇φ)`. -/
def testToComplexSobolevH1 : LieTestFunction I M →ₗ[ℂ] ComplexSobolevH1 I M :=
  (weakGradient I M).toGraphSpace.toLinearMap ∘ₗ
    (LieTestFunction.toL2 (riemannianVolume I M)).codRestrict (weakGradient I M).domain
      toL2_mem_domain_weakGradient

/-- A test function, as an element of `H¹(M)`, is the graph vector of its class. -/
theorem testToComplexSobolevH1_apply (φ : LieTestFunction I M) :
    testToComplexSobolevH1 I M φ =
      (weakGradient I M).toGraphSpace ⟨_, toL2_mem_domain_weakGradient φ⟩ :=
  (rfl)

/-- A test function `φ`, as an element of `H¹(M)`, is the pair `(φ, ∇φ)`. With
`LinearPMap.graphFst_apply` and `LinearPMap.graphSnd_apply`, `simp` computes both parts. -/
@[simp]
theorem coe_testToComplexSobolevH1 (φ : LieTestFunction I M) :
    (testToComplexSobolevH1 I M φ :
      WithLp 2 (Lp ℂ 2 (riemannianVolume I M) × L2ComplexVectorField I M)) =
        WithLp.toLp 2 (LieTestFunction.toL2 (riemannianVolume I M) φ, testGradient I M φ) := by
  rw [testToComplexSobolevH1_apply, LinearPMap.coe_toGraphSpace, weakGradient_toL2]

/-- The function underlying a test function in `H¹(M)`. -/
theorem graphFst_testToComplexSobolevH1 (φ : LieTestFunction I M) :
    (weakGradient I M).graphFst (testToComplexSobolevH1 I M φ) =
      LieTestFunction.toL2 (riemannianVolume I M) φ := by
  simp

/-- The gradient of a test function in `H¹(M)`. -/
theorem graphSnd_testToComplexSobolevH1 (φ : LieTestFunction I M) :
    (weakGradient I M).graphSnd (testToComplexSobolevH1 I M φ) = testGradient I M φ := by
  simp

variable (I M) in
/-- **The Sobolev space `H¹₀(M)`**: the closure of the test functions `C_c^∞(M)` in `H¹(M)`. -/
def complexSobolevH1Zero : Submodule ℂ (ComplexSobolevH1 I M) :=
  (LinearMap.range (testToComplexSobolevH1 I M)).topologicalClosure

variable (I M) in
/-- `H¹₀(M)` is the closure of the test functions in `H¹(M)`. -/
theorem complexSobolevH1Zero_def : complexSobolevH1Zero I M =
    (LinearMap.range (testToComplexSobolevH1 I M)).topologicalClosure :=
  (rfl)

/-- `H¹₀(M)` is closed in `H¹(M)`. -/
theorem isClosed_complexSobolevH1Zero :
    IsClosed (complexSobolevH1Zero I M : Set (ComplexSobolevH1 I M)) :=
  Submodule.isClosed_topologicalClosure _

/-- `H¹₀(M)` is a Hilbert space. -/
instance instCompleteSpaceComplexSobolevH1Zero : CompleteSpace (complexSobolevH1Zero I M) :=
  isClosed_complexSobolevH1Zero.completeSpace_coe

/-- Test functions lie in `H¹₀(M)`. -/
theorem testToComplexSobolevH1_mem_complexSobolevH1Zero (φ : LieTestFunction I M) :
    testToComplexSobolevH1 I M φ ∈ complexSobolevH1Zero I M :=
  Submodule.le_topologicalClosure _ ⟨φ, rfl⟩

/-- **`H¹₀(M)` is the domain of the minimal gradient**: an element `u` of `H¹(M)` lies in `H¹₀(M)`
exactly when its function lies in the domain of the closure of the gradient on test functions. -/
theorem mem_complexSobolevH1Zero_iff {u : ComplexSobolevH1 I M} :
    u ∈ complexSobolevH1Zero I M ↔
      (weakGradient I M).graphFst u ∈ (minimalGradient I M).domain := by
  rw [minimalGradient_def, ← isClosed_weakGradient.isClosable.mem_closure_range_toGraphSpace_iff
    domain_initialNegLaplacian_le_domain_weakGradient, ← SetLike.mem_coe, complexSobolevH1Zero_def,
    Submodule.topologicalClosure_coe]
  refine iff_of_eq (congrArg (u ∈ closure ·) (Set.ext fun v ↦ ?_))
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨φ, rfl⟩⟩,
      (testToComplexSobolevH1_apply φ).symm⟩
  · rintro ⟨⟨_, hx⟩, rfl⟩
    obtain ⟨φ, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hx
    exact ⟨φ, testToComplexSobolevH1_apply φ⟩

variable (I M) in
/-- As a space of square-integrable functions, `H¹₀(M)` is the domain of the minimal gradient. -/
theorem map_graphFst_complexSobolevH1Zero :
    (complexSobolevH1Zero I M).map ((weakGradient I M).graphFst : _ →ₗ[ℂ] _) =
      (minimalGradient I M).domain := by
  ext f
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact mem_complexSobolevH1Zero_iff.1 hu
  · intro hf
    have h := (weakGradient I M).graphFst_toGraphSpace
      ⟨f, minimalGradient_le_weakGradient.1 hf⟩
    exact ⟨_, mem_complexSobolevH1Zero_iff.2 (h.symm ▸ hf), h⟩

/-! ### The orthogonal complement of `H¹₀` -/

/-- The inner product of `H¹(M)` against a test function: `⟪φ, w⟫_{H¹} = ⟪φ + Δφ, w⟫_{L²}`, where
`Δ = -div grad`. -/
theorem inner_testToComplexSobolevH1 (φ : LieTestFunction I M) (w : ComplexSobolevH1 I M) :
    ⟪testToComplexSobolevH1 I M φ, w⟫_ℂ =
      ⟪LieTestFunction.toL2 (riemannianVolume I M) (φ + testNegLaplacian I M φ),
        (weakGradient I M).graphFst w⟫_ℂ := by
  rw [← LinearPMap.inner_graphFst_add_inner_graphSnd, graphFst_testToComplexSobolevH1,
    graphSnd_testToComplexSobolevH1, LinearPMap.graphSnd_apply_eq_apply_graphFst,
    inner_testGradient_weakGradient, map_add, inner_add_left]

/-- **The orthogonal complement of `H¹₀(M)` in `H¹(M)`** consists of the `w ∈ H¹(M)` with `Δw = -w`
weakly, where `Δ = -div grad`: the function of `w` lies in the deficiency subspace `ker (Δ₀† + 1)`
of the initial Laplacian `Δ₀`. -/
theorem mem_orthogonal_complexSobolevH1Zero_iff {w : ComplexSobolevH1 I M} :
    w ∈ Submodule.orthogonal (𝕜 := ℂ) (E := ComplexSobolevH1 I M) (complexSobolevH1Zero I M) ↔
      (weakGradient I M).graphFst w ∈
        (initialNegLaplacian I M).deficiencySubspace ((-1 : ℝ) : ℂ) := by
  rw [complexSobolevH1Zero_def, Submodule.orthogonal_closure, Submodule.mem_orthogonal,
    LinearPMap.mem_deficiencySubspace_iff]
  have key (φ : LieTestFunction I M) :
      ⟪testToComplexSobolevH1 I M φ, w⟫_ℂ = 0 ↔
        ⟪(weakGradient I M).graphFst w,
          (starRingEnd ℂ) ((-1 : ℝ) : ℂ) • LieTestFunction.toL2 (riemannianVolume I M) φ -
            LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M φ)⟫_ℂ = 0 := by
    have h : (starRingEnd ℂ) ((-1 : ℝ) : ℂ) • LieTestFunction.toL2 (riemannianVolume I M) φ -
        LieTestFunction.toL2 (riemannianVolume I M) (testNegLaplacian I M φ) =
          -LieTestFunction.toL2 (riemannianVolume I M) (φ + testNegLaplacian I M φ) := by
      rw [Complex.conj_ofReal, map_add, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
      abel
    rw [inner_testToComplexSobolevH1, h, inner_neg_right, neg_eq_zero, inner_eq_zero_symm]
  constructor
  · rintro h ⟨_, hx⟩
    obtain ⟨φ, rfl⟩ := mem_domain_initialNegLaplacian_iff.1 hx
    rw [initialNegLaplacian_toL2]
    exact (key φ).1 (h _ ⟨φ, rfl⟩)
  · rintro h _ ⟨φ, rfl⟩
    have hφ := h ⟨_, mem_domain_initialNegLaplacian_iff.2 ⟨φ, rfl⟩⟩
    rw [initialNegLaplacian_toL2] at hφ
    exact (key φ).2 hφ

/-- **`H¹₀(M) = H¹(M)` when `Δ₀† + 1` is injective**, where `Δ₀` is the initial Laplacian, the
operator `-div grad` on test functions. -/
theorem complexSobolevH1Zero_eq_top_of_deficiencySubspace_eq_bot
    (h : (initialNegLaplacian I M).deficiencySubspace ((-1 : ℝ) : ℂ) = ⊥) :
    complexSobolevH1Zero I M = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff (𝕜 := ℂ) (E := ComplexSobolevH1 I M),
    Submodule.eq_bot_iff]
  intro w hw
  rw [mem_orthogonal_complexSobolevH1Zero_iff, h, Submodule.mem_bot] at hw
  exact (weakGradient I M).graphFst_injective (hw.trans (map_zero _).symm)

/-- `H¹₀(M) = H¹(M)` exactly when the minimal gradient is the whole weak gradient. -/
theorem complexSobolevH1Zero_eq_top_iff :
    complexSobolevH1Zero I M = ⊤ ↔ minimalGradient I M = weakGradient I M := by
  constructor
  · intro h
    refine LinearPMap.eq_of_le_of_domain_eq minimalGradient_le_weakGradient ?_
    rw [← map_graphFst_complexSobolevH1Zero, h, Submodule.map_top]
    exact (weakGradient I M).range_graphFst
  · intro h
    refine Submodule.eq_top_iff'.2 fun u ↦ mem_complexSobolevH1Zero_iff.2 ?_
    rw [h, ← (weakGradient I M).range_graphFst]
    exact ⟨u, rfl⟩

end TauCeti.Manifold
