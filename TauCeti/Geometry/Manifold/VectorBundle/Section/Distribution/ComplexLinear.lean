/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# Complex scalars on bundle tests and on distributional sections

Let `V → M` be a complex vector bundle over a real manifold. Its bundle tests
`TauCeti.BundleTest I F V` are complex sections, so they form a complex vector space
(`TauCeti.BundleTest.instModuleOfNormedAlgebra`), and one can ask whether a complex-valued
functional `T` on them is complex-linear, `T (i s) = i T s`.

The distributional sections of `V` (`TauCeti.BundleDistribution`) are *real* functionals `u`, on
the tests `τ` with values in the dual densities `Hom_ℝ(V, |Λ|)`. A complex number `c` acts on them
through the bundle map `v ↦ c v` (`TauCeti.BundleDistribution.constSMulCLM`): `c u` is the
functional `τ ↦ u (τ ∘ c)`. The tests carry the complex structure `τ ↦ τ ∘ i`, and `u` is the real
part of exactly one functional which is complex-linear for it,

`u_ℂ τ = u τ - i u (τ ∘ i)`

(`TauCeti.BundleDistribution.extendComplexCLM`, `TauCeti.BundleDistribution.eq_extendComplexCLM`).
This is the formula of `Module.Dual.extendRCLike`, here for the complex structure `τ ↦ τ ∘ i` on
tests and the topology of compact convergence on functionals.
For the trivial line bundle this is the passage from the real part of a complex distribution to the
distribution itself. The functional `u_ℂ` carries more microlocal information than `u`: the wave
front set of a real functional is symmetric under `ξ ↦ -ξ`, and that of `u_ℂ` need not be.

## Main declarations

* `TauCeti.BundleTest.instModuleOfNormedAlgebra`: the scalar action on bundle tests of a normed
  field extension of `ℝ` acting on the bundle.
* `TauCeti.BundleTest.smulLeftCLM_smul_of_normedAlgebra`,
  `TauCeti.BundleTest.chartTestCLM_toSpanSingleton_smul`: multiplication by smooth functions and
  extension of test functions through a chart and a frame commute with this action.
* `TauCeti.contMDiff_fiberSMulCLM`: multiplication by a constant is a smooth bundle map.
* `TauCeti.BundleDistribution.constSMulCLM`: complex multiples of distributional sections.
* `TauCeti.BundleDistribution.extendComplexCLM`: the complex-linear functional with real part `u`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold CompactConvergenceCLM Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Scalar extensions acting on bundle tests -/

namespace BundleTest

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]

/-- Low-priority `SMul 𝕜` instance on the bundle tests of a `𝕜`-linear bundle, for a normed field
extension `𝕜` of `ℝ`: the pointwise action, as for smooth sections
(`ContMDiffSection.instSMulOfNormedAlgebra`). -/
instance (priority := low) instSMulOfNormedAlgebra : SMul 𝕜 (BundleTest I F V) :=
  ⟨fun c s ↦ ofCompactlySupported I F V ⟨c • ((ofCompactlySupported I F V).symm s).val, by
    rw [ContMDiffSection.mem_compactlySupported, ContMDiffSection.tsupport_def]
    refine s.isCompact_tsupport.of_isClosed_subset isClosed_closure
      (closure_mono fun x hx h ↦ hx ?_)
    rw [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, h, smul_zero]⟩⟩

@[simp]
theorem smul_apply_of_normedAlgebra (c : 𝕜) (s : BundleTest I F V) (x : M) :
    (c • s) x = c • s x :=
  (rfl)

/-- Low-priority `Module 𝕜` instance on the bundle tests of a bundle carrying compatible `ℝ`- and
`𝕜`-vector-bundle structures, in particular for `𝕜 = ℂ`. -/
instance (priority := low) instModuleOfNormedAlgebra : Module 𝕜 (BundleTest I F V) where
  one_smul s := ext fun x ↦ by simp
  mul_smul a b s := ext fun x ↦ by simp [mul_smul]
  smul_zero a := ext fun x ↦ by simp
  smul_add a s t := ext fun x ↦ by simp
  add_smul a b s := ext fun x ↦ by simp [add_smul]
  zero_smul s := ext fun x ↦ by simp

instance [∀ x, IsScalarTower ℝ 𝕜 (V x)] : IsScalarTower ℝ 𝕜 (BundleTest I F V) where
  smul_assoc r c s := ext fun x ↦ by simp

section Operations

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]

/-- Multiplying tests by a smooth real function commutes with the scalars of `𝕜`. -/
theorem smulLeftCLM_smul_of_normedAlgebra [∀ x, IsScalarTower ℝ 𝕜 (V x)] (ρ : C^∞⟮I, M; ℝ⟯) (a : 𝕜)
    (s : BundleTest I F V) : smulLeftCLM ρ (a • s) = a • smulLeftCLM ρ s :=
  BundleTest.ext fun x ↦ by simp [smul_comm (ρ x) a]

/-- The chart extension of `φ • (a v)` through a `𝕜`-linear frame is `a` times that of `φ • v`. -/
theorem chartTestCLM_toSpanSingleton_smul [LocallyCompactSpace E] [T2Space M]
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hct : c.source ⊆ t.baseSet)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (a : 𝕜) (v : F) :
    t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (a • v)) φ) =
      a • t.chartTestCLM c hc hct
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) := by
  refine BundleTest.ext fun x ↦ ?_
  rw [smul_apply_of_normedAlgebra]
  by_cases hx : x ∈ c.source
  · simp only [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx,
      TestFunction.postcompCLM_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    rw [smul_comm (φ (c x)) a v, t.symmL_apply_smul (hct hx)]
  · simp [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx]

end Operations

end BundleTest

/-! ### Constant multiples as bundle maps -/

section FiberSMul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]

/-- Multiplication by a constant `c` of a normed field extension `𝕜` of `ℝ` on the fibres of a
`𝕜`-linear bundle, as continuous real-linear maps. -/
def fiberSMulCLM (c : 𝕜) (x : M) : V x →L[ℝ] V x :=
  have := VectorBundle.continuousSMul 𝕜 F V x
  c • ContinuousLinearMap.id ℝ (V x)

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V] in
@[simp]
theorem fiberSMulCLM_apply (c : 𝕜) (x : M) (v : V x) : fiberSMulCLM F V c x v = c • v :=
  (rfl)

/-- Multiplication by a constant is a smooth section of the endomorphism bundle. -/
theorem contMDiff_fiberSMulCLM (c : 𝕜) {n : ℕ∞ω} :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n (fun x ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) x (fiberSMulCLM F V c x)) := by
  have (x : M) := VectorBundle.continuousSMul 𝕜 F V x
  exact contMDiffOn_univ.1 (Manifold.contMDiffOn_hom_const_smul c
    (contMDiff_id_endomorphism (𝕜 := ℝ) (I := I) (F₁ := F) (V := V)).contMDiffOn)

end FiberSMul

/-! ### Complex multiples of distributional sections -/

namespace BundleDistribution

open BundleTest ContinuousLinearMap

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The multiple `c u` of a distributional section `u` of a complex bundle by a complex number `c`:
the functional `τ ↦ u (τ ∘ c)` on dual-density tests, the action of the bundle map `v ↦ c v`. -/
def constSMulCLM (c : ℂ) : BundleDistribution I M F V →L[ℝ] BundleDistribution I M F V :=
  mapCLM (contMDiff_fiberSMulCLM F V c)

theorem constSMulCLM_eq_mapCLM (c : ℂ) :
    constSMulCLM c = mapCLM (I := I) (contMDiff_fiberSMulCLM F V c) :=
  (rfl)

@[simp]
theorem constSMulCLM_apply (c : ℂ) (u : BundleDistribution I M F V) (τ : DualDensityTest I M F V) :
    constSMulCLM c u τ = u (precompCLM (contMDiff_fiberSMulCLM F V c) τ) := by
  rw [constSMulCLM_eq_mapCLM, mapCLM_apply]

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] [FiniteDimensional ℂ F] in
/-- Precomposing a test twice with multiplication by `i` changes its sign. -/
theorem precompCLM_I_precompCLM_I (τ : DualDensityTest I M F V) :
    precompCLM (contMDiff_fiberSMulCLM F V Complex.I)
      (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) = -τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_smul]

/-- **The complex-linear functional with real part `u`.** For a distributional section `u` of a
complex bundle, this is the functional `u_ℂ τ = u τ - i u (τ ∘ i)` on dual-density tests. It is
complex-linear for the complex structure `τ ↦ τ ∘ i` on tests
(`TauCeti.BundleDistribution.extendComplexCLM_precompCLM_I`), and the only such functional with
real part `u` (`TauCeti.BundleDistribution.eq_extendComplexCLM`). -/
def extendComplexCLM :
    BundleDistribution I M F V →L[ℝ] DualDensityTest I M F V →L_c[ℝ] ℂ :=
  Complex.ofRealCLM.postcompCompactConvergenceCLM _ -
    Complex.I • (Complex.ofRealCLM.postcompCompactConvergenceCLM _ ∘L constSMulCLM Complex.I)

@[simp]
theorem extendComplexCLM_apply (u : BundleDistribution I M F V) (τ : DualDensityTest I M F V) :
    extendComplexCLM u τ =
      u τ - Complex.I * u (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) := by
  rw [extendComplexCLM, _root_.sub_apply, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, postcompCompactConvergenceCLM_apply_apply,
    postcompCompactConvergenceCLM_apply_apply, constSMulCLM_apply, smul_eq_mul]
  rfl

/-- The functional `u_ℂ` is complex-linear: `u_ℂ (τ ∘ i) = i u_ℂ τ`. -/
theorem extendComplexCLM_precompCLM_I (u : BundleDistribution I M F V)
    (τ : DualDensityTest I M F V) :
    extendComplexCLM u (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) =
      Complex.I * extendComplexCLM u τ := by
  rw [extendComplexCLM_apply, extendComplexCLM_apply, precompCLM_I_precompCLM_I, map_neg, mul_sub,
    ← mul_assoc, Complex.I_mul_I]
  push_cast
  ring

/-- The real part of `u_ℂ` is `u`. -/
theorem re_postcomp_extendComplexCLM (u : BundleDistribution I M F V) :
    Complex.reCLM.postcompCompactConvergenceCLM _ (extendComplexCLM u) = u := by
  ext τ
  rw [postcompCompactConvergenceCLM_apply_apply, extendComplexCLM_apply]
  simp

/-- The imaginary part of `u_ℂ` is `(-i) u`. -/
theorem im_postcomp_extendComplexCLM (u : BundleDistribution I M F V) :
    Complex.imCLM.postcompCompactConvergenceCLM _ (extendComplexCLM u) =
      constSMulCLM (-Complex.I) u := by
  ext τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (-Complex.I)) τ =
      -precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp
  rw [postcompCompactConvergenceCLM_apply_apply, extendComplexCLM_apply, constSMulCLM_apply, h]
  simp

/-- **Uniqueness of the complex-linear extension.** A functional `S` on dual-density tests which is
complex-linear, `S (τ ∘ i) = i S τ`, is `u_ℂ` for its real part `u`. -/
theorem eq_extendComplexCLM {S : DualDensityTest I M F V →L_c[ℝ] ℂ}
    (hS : ∀ τ, S (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) = Complex.I * S τ) :
    S = extendComplexCLM (Complex.reCLM.postcompCompactConvergenceCLM _ S) := by
  ext τ
  rw [extendComplexCLM_apply, postcompCompactConvergenceCLM_apply_apply,
    postcompCompactConvergenceCLM_apply_apply, hS]
  apply Complex.ext <;> simp

/-- The passage from `u` to `u_ℂ` is complex-linear: `(i u)_ℂ = i u_ℂ`. -/
theorem extendComplexCLM_constSMulCLM_I (u : BundleDistribution I M F V) :
    extendComplexCLM (constSMulCLM Complex.I u) = Complex.I • extendComplexCLM u := by
  ext τ
  rw [_root_.smul_apply, smul_eq_mul, ← extendComplexCLM_precompCLM_I]
  simp

end BundleDistribution

end TauCeti
