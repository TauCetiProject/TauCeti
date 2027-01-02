/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.ConstSMul
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM.Complex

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
tests and the topology of compact convergence on functionals: the extension
`CompactConvergenceCLM.extendComplexCLMOf` for this complex structure.
For the trivial line bundle this is the passage from the real part of a complex distribution to the
distribution itself. The functional `u_ℂ` carries more microlocal information than `u`: the wave
front set of a real functional is symmetric under `ξ ↦ -ξ`, and that of `u_ℂ` need not be.

## Main declarations

* `TauCeti.BundleDistribution.constSMulCLM`: complex multiples of distributional sections, with
  their scalar laws (`TauCeti.BundleDistribution.constSMulCLM_add`,
  `TauCeti.BundleDistribution.constSMulCLM_mul`, ...), and
  `TauCeti.BundleDistribution.ofSection_complex_smul`: the distribution of the section `c u` is the
  multiple by `c` of the distribution of `u`.
* `TauCeti.BundleDistribution.extendComplexCLM`: the complex-linear functional with real part `u`,
  and `TauCeti.BundleDistribution.extendComplexCLM_constSMulCLM`: `(c u)_ℂ = c u_ℂ`.
* `TauCeti.BundleDistribution.mapCLM_fiberSMulCLM_extendComplexCLM`: the bundle map `v ↦ c v` acts
  on `u_ℂ` as multiplication of its values by `c`.
* `TauCeti.BundleDistribution.mem_range_extendComplexCLM_iff`: the functionals `u_ℂ` are those on
  which this action of `i` is multiplication of the values by `i`.
* `TauCeti.BundleDistribution.extendComplexCLM_mapCLM`: `(A u)_ℂ = A u_ℂ` for complex-linear bundle
  maps `A`.
* `TauCeti.BundleDistribution.mapCLM_ofReal_mapCLM_re_extendComplexCLM_add` and
  `TauCeti.BundleDistribution.mapCLM_re_mapCLM_ofReal_add`: on the trivial complex line bundle,
  `u_ℂ` is recovered from its contraction `w` with the real part as `w - i (i w)`, and every scalar
  complex distribution `w` arises in this way.
* `TauCeti.BundleTest.mapCLM_I_smul_eq_neg`: a conjugate-linear bundle map from a bundle to its
  dual-density bundle turns multiplication of tests by `i` into minus the complex structure of
  dual-density tests.
* `TauCeti.BundleTest.restrictCLM_inner_eq_of_re_eq`: the chart components of a conjugate-linear
  functional are determined by those of its real part, and
  `TauCeti.BundleTest.restrictCLM_inner_eq_smulLeftDualCLM_of_re_eq`: the same for its products
  with smooth real functions.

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

/-! ### Complex multiples of distributional sections -/

namespace BundleDistribution

open BundleTest ContinuousLinearMap

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The multiple `c u` of a distributional section `u` of a complex bundle by a complex number `c`:
the functional `τ ↦ u (τ ∘ c)` on dual-density tests, the transpose of precomposing tests with the
bundle map `v ↦ c v` (`TauCeti.BundleDistribution.constSMulCLM_eq_mapCLM`). -/
def constSMulCLM (c : ℂ) : BundleDistribution I M F V →L[ℝ] BundleDistribution I M F V :=
  (precompCLM (contMDiff_fiberSMulCLM F V c)).precompCompactConvergenceCLM ℝ

@[simp]
theorem constSMulCLM_apply (c : ℂ) (u : BundleDistribution I M F V) (τ : DualDensityTest I M F V) :
    constSMulCLM c u τ = u (precompCLM (contMDiff_fiberSMulCLM F V c) τ) :=
  (rfl)

/-- The multiple `c u` is the action of the bundle map `v ↦ c v` on distributional sections. -/
theorem constSMulCLM_eq_mapCLM [I.Boundaryless] [T2Space M] [LindelofSpace M]
    [FiniteDimensional ℂ F] (c : ℂ) :
    constSMulCLM c = mapCLM (I := I) (contMDiff_fiberSMulCLM F V c) := by
  ext u τ
  rw [constSMulCLM_apply, mapCLM_apply]

/-- The distributional section of the multiple `c u` of a section `u` by a complex number `c` is the
multiple by `c` of the distributional section of `u`. -/
@[simp]
theorem ofSection_complex_smul [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (c : ℂ) (u : (x : M) → V x) :
    ofSection I F (c • u) = constSMulCLM c (ofSection I F u) := by
  have hsmul (a : ℂ) {v : (x : M) → V x} (hv : LocallyIntegrableSection I F v) :
      LocallyIntegrableSection I F (a • v) := by
    simpa only [Pi.smul_def, fiberSMulCLM_apply] using
      hv.clm_bundle_apply (contMDiff_fiberSMulCLM (I := I) (n := ∞) F V a).continuous
  by_cases hu : LocallyIntegrableSection I F u
  · ext τ
    rw [constSMulCLM_apply, ofSection_apply (hsmul c hu), ofSection_apply hu]
    simp
  · rw [ofSection_eq_zero_of_not_locallyIntegrableSection hu, map_zero]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]
      exact ofSection_zero
    · refine ofSection_eq_zero_of_not_locallyIntegrableSection fun h ↦ hu ?_
      simpa only [inv_smul_smul₀ hc] using hsmul c⁻¹ h

/-- The distributional section of the multiple `c s` of a test `s` is the multiple by `c` of the
distributional section of `s`. -/
@[simp]
theorem ofSection_coe_smul [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (c : ℂ) (s : BundleTest I F V) :
    ofSection I F (⇑(c • s)) = constSMulCLM c (ofSection I F (⇑s)) := by
  rw [← ofSection_complex_smul]
  exact congrArg _ (funext fun x ↦ smul_apply_of_normedAlgebra c s x)

/-- The zero multiple of a distributional section is zero. -/
@[simp]
theorem constSMulCLM_zero : constSMulCLM (0 : ℂ) = (0 : BundleDistribution I M F V →L[ℝ] _) := by
  ext u τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (0 : ℂ)) τ = 0 :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp
  rw [constSMulCLM_apply, h, map_zero, _root_.zero_apply, _root_.zero_apply]

/-- Multiplying a distributional section by `1` does nothing. -/
@[simp]
theorem constSMulCLM_one :
    constSMulCLM (1 : ℂ) = ContinuousLinearMap.id ℝ (BundleDistribution I M F V) := by
  ext u τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (1 : ℂ)) τ = τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp
  rw [constSMulCLM_apply, h, ContinuousLinearMap.id_apply]

/-- Complex multiples of distributional sections are additive in the scalar. -/
theorem constSMulCLM_add (a b : ℂ) :
    constSMulCLM (a + b) = (constSMulCLM a + constSMulCLM b :
      BundleDistribution I M F V →L[ℝ] _) := by
  ext u τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (a + b)) τ =
      precompCLM (contMDiff_fiberSMulCLM F V a) τ + precompCLM (contMDiff_fiberSMulCLM F V b) τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp [add_smul]
  rw [constSMulCLM_apply, h, map_add, _root_.add_apply, _root_.add_apply,
    constSMulCLM_apply, constSMulCLM_apply]

/-- Complex multiples of distributional sections compose as the scalars multiply. -/
theorem constSMulCLM_mul (a b : ℂ) :
    constSMulCLM (a * b) = (constSMulCLM a ∘L constSMulCLM b :
      BundleDistribution I M F V →L[ℝ] _) := by
  ext u τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (a * b)) τ =
      precompCLM (contMDiff_fiberSMulCLM F V b) (precompCLM (contMDiff_fiberSMulCLM F V a) τ) :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp [mul_smul]
  rw [constSMulCLM_apply, h, ContinuousLinearMap.comp_apply, constSMulCLM_apply, constSMulCLM_apply]

/-- A real multiple of a distributional section is the multiple by the real scalar. -/
theorem constSMulCLM_ofReal (r : ℝ) :
    constSMulCLM (r : ℂ) = r • ContinuousLinearMap.id ℝ (BundleDistribution I M F V) := by
  ext u τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (r : ℂ)) τ = r • τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [precompCLM_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply,
        ← Complex.coe_algebraMap, algebraMap_smul, map_smul, BundleTest.smul_apply,
        _root_.smul_apply]
  rw [constSMulCLM_apply, h, map_smul, _root_.smul_apply,
    ContinuousLinearMap.id_apply, _root_.smul_apply]

/-- Precomposing a test twice with multiplication by `i` changes its sign. -/
@[simp]
theorem precompCLM_I_precompCLM_I (τ : DualDensityTest I M F V) :
    precompCLM (contMDiff_fiberSMulCLM F V Complex.I)
      (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) = -τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_smul]

/-- **The complex-linear functional with real part `u`.** For a distributional section `u` of a
complex bundle, this is the functional `u_ℂ τ = u τ - i u (τ ∘ i)` on dual-density tests. It is
complex-linear for the complex structure `τ ↦ τ ∘ i` on tests
(`TauCeti.BundleDistribution.extendComplexCLM_precompCLM_I`), and the only such functional with
real part `u` (`TauCeti.BundleDistribution.eq_extendComplexCLM`). It is the extension
`CompactConvergenceCLM.extendComplexCLMOf` for the complex structure `τ ↦ τ ∘ i`. -/
def extendComplexCLM :
    BundleDistribution I M F V →L[ℝ] DualDensityTest I M F V →L_c[ℝ] ℂ :=
  CompactConvergenceCLM.extendComplexCLMOf (precompCLM (contMDiff_fiberSMulCLM F V Complex.I))

@[simp]
theorem extendComplexCLM_apply (u : BundleDistribution I M F V) (τ : DualDensityTest I M F V) :
    extendComplexCLM u τ =
      u τ - Complex.I * u (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) := by
  rw [extendComplexCLM, CompactConvergenceCLM.extendComplexCLMOf_apply]

/-- The functional `u_ℂ` is complex-linear: `u_ℂ (τ ∘ i) = i u_ℂ τ`. -/
theorem extendComplexCLM_precompCLM_I (u : BundleDistribution I M F V)
    (τ : DualDensityTest I M F V) :
    extendComplexCLM u (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) =
      Complex.I * extendComplexCLM u τ :=
  CompactConvergenceCLM.extendComplexCLMOf_apply_J precompCLM_I_precompCLM_I u τ

/-- The real part of `u_ℂ` is `u`. -/
theorem re_postcomp_extendComplexCLM (u : BundleDistribution I M F V) :
    Complex.reCLM.postcompCompactConvergenceCLM _ (extendComplexCLM u) = u :=
  CompactConvergenceCLM.re_postcomp_extendComplexCLMOf _ u

/-- A distributional section is determined by its complex-linear extension. -/
theorem extendComplexCLM_injective :
    Function.Injective (extendComplexCLM : BundleDistribution I M F V →L[ℝ] _) :=
  CompactConvergenceCLM.extendComplexCLMOf_injective _

/-- The imaginary part of `u_ℂ` is `(-i) u`. -/
theorem im_postcomp_extendComplexCLM (u : BundleDistribution I M F V) :
    Complex.imCLM.postcompCompactConvergenceCLM _ (extendComplexCLM u) =
      constSMulCLM (-Complex.I) u := by
  rw [extendComplexCLM, CompactConvergenceCLM.im_postcomp_extendComplexCLMOf]
  ext τ
  have h : precompCLM (contMDiff_fiberSMulCLM F V (-Complex.I)) τ =
      -precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp
  rw [_root_.neg_apply, precompCompactConvergenceCLM_apply_apply, constSMulCLM_apply, h, map_neg]

/-- **Uniqueness of the complex-linear extension.** A functional `S` on dual-density tests which is
complex-linear, `S (τ ∘ i) = i S τ`, is `u_ℂ` for its real part `u`. -/
theorem eq_extendComplexCLM {S : DualDensityTest I M F V →L_c[ℝ] ℂ}
    (hS : ∀ τ, S (precompCLM (contMDiff_fiberSMulCLM F V Complex.I) τ) = Complex.I * S τ) :
    S = extendComplexCLM (Complex.reCLM.postcompCompactConvergenceCLM _ S) :=
  CompactConvergenceCLM.eq_extendComplexCLMOf hS

/-- The passage from `u` to `u_ℂ` is complex-linear: `(c u)_ℂ = c u_ℂ`. -/
@[simp]
theorem extendComplexCLM_constSMulCLM (c : ℂ) (u : BundleDistribution I M F V) :
    extendComplexCLM (constSMulCLM c u) = c • extendComplexCLM u := by
  have hI : extendComplexCLM (constSMulCLM Complex.I u) = Complex.I • extendComplexCLM u := by
    ext τ
    rw [_root_.smul_apply, smul_eq_mul, ← extendComplexCLM_precompCLM_I, extendComplexCLM_apply,
      extendComplexCLM_apply, constSMulCLM_apply, constSMulCLM_apply]
  have hc : constSMulCLM c u = c.re • u + c.im • constSMulCLM Complex.I u := by
    conv_lhs => rw [← Complex.re_add_im c, constSMulCLM_add, constSMulCLM_mul,
      constSMulCLM_ofReal, constSMulCLM_ofReal]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply]
  rw [hc, map_add, map_smul, map_smul, hI]
  conv_rhs => rw [← Complex.re_add_im c]
  ext τ
  simp only [_root_.add_apply, _root_.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

section MapCLM

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
/-- **Complex-linear bundle maps and complex-linear extensions**: a smooth bundle map `A : V → W`
with `A (i v) = i A v` satisfies `(A u)_ℂ = A u_ℂ`. -/
theorem extendComplexCLM_mapCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W I]
    {A : ∀ x, V x →L[ℝ] W x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
    (hAI : ∀ x v, A x (Complex.I • v) = Complex.I • A x v) (u : BundleDistribution I M F V) :
    extendComplexCLM (mapCLM hA u) = mapCLM hA (extendComplexCLM u) := by
  ext τ
  have h : precompCLM hA (precompCLM (contMDiff_fiberSMulCLM G W Complex.I) τ) =
      precompCLM (contMDiff_fiberSMulCLM F V Complex.I) (precompCLM hA τ) :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp [hAI]
  rw [mapCLM_apply, extendComplexCLM_apply, extendComplexCLM_apply, mapCLM_apply, mapCLM_apply, h]

/-- The bundle map `v ↦ c v` acts on `u_ℂ` as multiplication of its values by `c`. -/
@[simp]
theorem mapCLM_fiberSMulCLM_extendComplexCLM (c : ℂ) (u : BundleDistribution I M F V) :
    mapCLM (contMDiff_fiberSMulCLM F V c) (extendComplexCLM u) = c • extendComplexCLM u := by
  rw [← extendComplexCLM_mapCLM (contMDiff_fiberSMulCLM F V c)
    (fun x v ↦ by simp [smul_smul, mul_comm]) u, ← constSMulCLM_eq_mapCLM,
    extendComplexCLM_constSMulCLM]

/-- **The complex-linear functionals are the `u_ℂ`.** A complex-valued distributional section `S` of
a complex bundle is the complex-linear extension `u_ℂ` of some distributional section `u` exactly
when multiplication by `i` on the fibres acts on it as multiplication of its values by `i`. -/
theorem mem_range_extendComplexCLM_iff {S : BundleDistribution I M F V ℂ} :
    S ∈ Set.range (extendComplexCLM : BundleDistribution I M F V →L[ℝ] _) ↔
      mapCLM (contMDiff_fiberSMulCLM F V Complex.I) S = Complex.I • S := by
  have h : mapCLM (contMDiff_fiberSMulCLM F V Complex.I) S =
      (precompCLM (contMDiff_fiberSMulCLM F V Complex.I)).precompCompactConvergenceCLM ℂ S := by
    ext τ
    rw [mapCLM_apply, precompCompactConvergenceCLM_apply_apply]
  rw [h]
  exact CompactConvergenceCLM.mem_range_extendComplexCLMOf_iff precompCLM_I_precompCLM_I

/-- **The complex-linear extension through the bundle map `v ↦ i v`**: `u_ℂ = u - i (i u)`, where
`u` is read with complex values, the inner `i` acts on the fibres and the outer one on the
values. -/
theorem extendComplexCLM_eq_add_smul_mapCLM (u : BundleDistribution I M F V) :
    extendComplexCLM u =
      ((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ u +
        (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM F V Complex.I)
          (((algebraMapCLM ℝ ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ u) := by
  ext τ
  rw [extendComplexCLM_apply, _root_.add_apply, _root_.smul_apply, mapCLM_apply,
    postcompCompactConvergenceCLM_apply_apply, postcompCompactConvergenceCLM_apply_apply]
  simp [sub_eq_add_neg]

/-- For a complex-linear functional `R = u_ℂ`, multiplication by `i` on the fibres is multiplication
of the values by `i`, so `R - i (i R) = 2 R`. -/
theorem extendComplexCLM_add_smul_mapCLM (u : BundleDistribution I M F V) :
    extendComplexCLM u + (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM F V Complex.I)
      (extendComplexCLM u) = (2 : ℂ) • extendComplexCLM u := by
  rw [mapCLM_fiberSMulCLM_extendComplexCLM, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    ← two_smul ℂ]

/-- For a complex-linear functional `R = u_ℂ`, `½ (R - i (i R)) = R`, where the inner `i` acts on
the fibres and the outer one on the values. -/
theorem two_inv_smul_extendComplexCLM_add_smul_mapCLM (u : BundleDistribution I M F V) :
    (2⁻¹ : ℂ) • (extendComplexCLM u + (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM F V Complex.I)
      (extendComplexCLM u)) = extendComplexCLM u := by
  rw [extendComplexCLM_add_smul_mapCLM, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **Complex-linear functionals on the trivial complex line bundle.** The functional `u_ℂ` is
recovered from its contraction `w = ⟨u_ℂ, Re⟩` with the real part as `w - i (i w)`, where `w` is
read on the trivial complex line bundle through `ℝ ⊆ ℂ`, the inner `i` acts on the fibres and the
outer one on the values. -/
theorem mapCLM_ofReal_mapCLM_re_extendComplexCLM_add
    (u : BundleDistribution I M ℂ (Trivial M ℂ)) :
    mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
        (mapCLM (contMDiff_const_trivialHom Complex.reCLM) (extendComplexCLM u)) +
      (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
        (mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
          (mapCLM (contMDiff_const_trivialHom Complex.reCLM) (extendComplexCLM u))) =
      extendComplexCLM u := by
  ext τ
  -- Write `z = Re z - i Re (i z)`.
  have h : τ = precompCLM (contMDiff_const_trivialHom Complex.reCLM)
        (precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM) τ) -
      precompCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
        (precompCLM (contMDiff_const_trivialHom Complex.reCLM)
          (precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
            (precompCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I) τ))) := by
    refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun z ↦ ?_
    simp only [BundleTest.sub_apply, precompCLM_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, fiberSMulCLM_apply, ← map_sub]
    congr 1
    apply Complex.ext <;> simp
  conv_rhs => rw [h, map_sub, extendComplexCLM_precompCLM_I]
  simp only [_root_.add_apply, _root_.smul_apply, mapCLM_apply, smul_eq_mul, sub_eq_add_neg,
    neg_mul]

/-- Reading a scalar complex distribution `w` on the trivial complex line bundle as `w - i (i w)`
and contracting with the real part gives back `w`. Here `w` is read on the trivial complex line
bundle through `ℝ ⊆ ℂ`, the inner `i` acts on the fibres and the outer one on the values. -/
theorem mapCLM_re_mapCLM_ofReal_add (w : BundleDistribution I M ℝ (Trivial M ℝ) ℂ) :
    mapCLM (contMDiff_const_trivialHom Complex.reCLM)
      (mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) w +
        (-Complex.I) • mapCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
          (mapCLM (contMDiff_const_trivialHom Complex.ofRealCLM) w)) = w := by
  ext τ
  have h₁ : precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
      (precompCLM (contMDiff_const_trivialHom Complex.reCLM) τ) = τ :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun (r : ℝ) ↦ by
      have hr : Complex.reCLM (Complex.ofRealCLM r) = r := by simp
      simp only [precompCLM_apply, ContinuousLinearMap.comp_apply, hr]
  have h₂ : precompCLM (contMDiff_const_trivialHom Complex.ofRealCLM)
      (precompCLM (contMDiff_fiberSMulCLM ℂ (Trivial M ℂ) Complex.I)
        (precompCLM (contMDiff_const_trivialHom Complex.reCLM) τ)) = 0 :=
    BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun (r : ℝ) ↦ by
      have hr : Complex.reCLM (Complex.I • Complex.ofRealCLM r) = 0 := by simp
      rw [BundleTest.zero_apply, _root_.zero_apply]
      simp only [precompCLM_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply, hr,
        map_zero]
  simp only [map_add, mapCLM_smul, _root_.add_apply, _root_.smul_apply, mapCLM_apply, h₁, h₂,
    map_zero, smul_zero, add_zero]

end MapCLM

end BundleDistribution

/-! ### Conjugate-linear identifications with dual densities -/

namespace BundleTest

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A conjugate-linear bundle map `ϕ` from `V` to its dual-density bundle turns multiplication of
tests by `i` into minus the complex structure `τ ↦ τ ∘ i` of dual-density tests. -/
theorem mapCLM_I_smul_eq_neg
    {ϕ : ∀ x, V x →ₗ[ℝ] (V x →L[ℝ] DensityBundle I M x)}
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun p : TotalSpace F V ↦
        TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] DensityBundle I M x) p.proj
          (ϕ p.proj p.snd))
    (hϕI : ∀ x v w, ϕ x (Complex.I • v) w = -ϕ x v (Complex.I • w))
    (s : BundleTest I F V) :
    mapCLM ϕ hϕ (Complex.I • s) =
      -precompCLM (contMDiff_fiberSMulCLM F V Complex.I) (mapCLM ϕ hϕ s) := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [mapCLM_apply, smul_apply_of_normedAlgebra, BundleTest.neg_apply, precompCLM_apply,
    mapCLM_apply]
  refine (hϕI x (s x) w).trans ?_
  rw [_root_.neg_apply, ContinuousLinearMap.comp_apply, fiberSMulCLM_apply]

end BundleTest

end TauCeti

/-! ### Chart components of conjugate-linear functionals -/

namespace TauCeti.BundleTest

open Bundle.Trivialization ContinuousLinearMap Complex InnerProductSpace TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Real parts determine the reading of a conjugate-linear functional.** Let `T` be a
conjugate-linear functional and `S` a distribution on the model space with values in a complex inner
product space `F'`, mapped to the model fibre by a complex-linear `L`. If over an open set `B` of
the chart target the real parts `Re ⟪w, S⟫` are the chart components of `Re T` along `L w`, then
the components `⟪w, S⟫` themselves are the chart components of `T`. -/
theorem restrictCLM_inner_eq_of_re_eq {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace ℂ F'] (L : F' →ₗ[ℂ] F) {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] (hct : c.source ⊆ t.baseSet)
    {T : BundleTest I F V →L_c[ℝ] ℂ}
    (hT : ∀ s, T (Complex.I • s) = -(Complex.I * T s)) {B : Opens E}
    {S : 𝓓'((⊤ : Opens E), F')}
    (h : ∀ w, (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
        (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) S)) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (t.chartComponent c hc hct
        (reCLM.postcompCompactConvergenceCLM _ T) (L w))) (w : F') :
    (Distribution.restrictCLM (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) S) :
        𝓓'(B, ℂ)) =
      Distribution.restrictCLM (t.chartComponent c hc hct T (L w)) := by
  ext φ
  have h₁ := congr($(h w) φ)
  have h₂ := congr($(h (Complex.I • w)) φ)
  simp only [Distribution.restrictCLM_apply, Distribution.mapCLM_apply, chartComponent_apply,
    ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply, map_smul,
    chartTestCLM_toSpanSingleton_smul, hT, coe_algebraMap, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, reCLM_apply, ofReal_inj, ContinuousLinearMap.coe_restrictScalars',
    innerSL_apply_apply, inner_smul_left] at h₁ h₂ ⊢
  exact Complex.ext h₁ (by simpa using h₂)

/-- **Real parts determine the reading of `ρ T` for a conjugate-linear `T`.** Let `T` be a
conjugate-linear functional, `ρ` a smooth real function and `S` a distribution on the model space
with values in a complex inner product space `F'`, mapped to the model fibre by a complex-linear
`L`. If over an open set `B` of the chart target the real parts `Re ⟪w, S⟫` are the chart components
of `ρ Re T` along `L w`, then the components `⟪w, S⟫` themselves are the chart components of
`ρ T`. -/
theorem restrictCLM_inner_eq_smulLeftDualCLM_of_re_eq [∀ x, IsScalarTower ℝ ℂ (V x)]
    {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] (L : F' →ₗ[ℂ] F)
    {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    {t : Trivialization F (π F V)} [MemTrivializationAtlas t] (hct : c.source ⊆ t.baseSet)
    {T : BundleTest I F V →L_c[ℝ] ℂ}
    (hT : ∀ s, T (Complex.I • s) = -(Complex.I * T s)) (ρ : C^∞⟮I, M; ℝ⟯) {B : Opens E}
    {S : 𝓓'((⊤ : Opens E), F')}
    (h : ∀ w, (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
        (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) S)) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (t.chartComponent c hc hct
        (smulLeftDualCLM ρ (reCLM.postcompCompactConvergenceCLM _ T)) (L w))) (w : F') :
    (Distribution.restrictCLM (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) S) :
        𝓓'(B, ℂ)) =
      Distribution.restrictCLM (t.chartComponent c hc hct (smulLeftDualCLM ρ T) (L w)) := by
  refine restrictCLM_inner_eq_of_re_eq L hc hct (fun s ↦ ?_)
    (fun w ↦ smulLeftDualCLM_postcomp ρ reCLM T ▸ h w) w
  rw [smulLeftDualCLM_apply, smulLeftDualCLM_apply, smulLeftCLM_smul_of_normedAlgebra, hT]

end TauCeti.BundleTest
