/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# Conjugation of distributional sections of complexified bundles

Let `V → M` be a smooth real vector bundle over a manifold without boundary. The smooth bundle maps
relating `V` to its complexification `ℂ ⊗ V` act on distributional sections
(`TauCeti.BundleDistribution.mapCLM`): fibrewise conjugation gives the conjugate `ū` of a
distributional section `u` of `ℂ ⊗ V`, the real and imaginary parts give distributional sections
`Re u` and `Im u` of `V`, and the inclusion `v ↦ 1 ⊗ v` gives a distributional section `1 ⊗ v` of
`ℂ ⊗ V` for each distributional section `v` of `V`. On the distributional sections of locally
integrable sections these are the pointwise operations.

As for smooth sections, `u = 1 ⊗ Re u + i (1 ⊗ Im u)` and `u + ū = 2 (1 ⊗ Re u)`, so the
distributional sections of the real bundle `V` are the distributional sections of `ℂ ⊗ V` fixed by
conjugation (`TauCeti.BundleDistribution.conjCLM_eq_self_iff`). Here a complex number acts on
distributional sections through the fibres (`TauCeti.BundleDistribution.constSMulCLM`), and
conjugation is conjugate-linear for this action.

None of these operations enlarges the wave front set, the `H^s` wave front set or the singular
support. So conjugation preserves them, and so does `v ↦ 1 ⊗ v`, whose left inverse is the real
part. This is how regularity statements for complex bundles are applied to real ones.

The same bundle maps act on bundle tests (`TauCeti.BundleTest.conjCLM`,
`TauCeti.BundleTest.realPartCLM`, `TauCeti.BundleTest.imaginaryPartCLM`,
`TauCeti.BundleTest.oneTmulCLM`), and the operations on distributional sections extend these actions
through their density transposes. This is the form in which conjugation is compared with operators
which act on distributional sections through a density transpose.

## Main definitions

* `TauCeti.BundleDistribution.conjCLM`: conjugation of distributional sections of `ℂ ⊗ V`.
* `TauCeti.BundleDistribution.realPartCLM`, `TauCeti.BundleDistribution.imaginaryPartCLM`: the
  real and imaginary parts of a distributional section of `ℂ ⊗ V`.
* `TauCeti.BundleDistribution.oneTmulCLM`: the inclusion of the distributional sections of `V` into
  those of `ℂ ⊗ V`.
* `TauCeti.BundleTest.conjCLM`, `TauCeti.BundleTest.realPartCLM`,
  `TauCeti.BundleTest.imaginaryPartCLM`, `TauCeti.BundleTest.oneTmulCLM`: the same operations on
  bundle tests.

## Main results

* `TauCeti.BundleDistribution.oneTmulCLM_realPartCLM_add_constSMulCLM_I`: the decomposition
  `u = 1 ⊗ Re u + i (1 ⊗ Im u)`.
* `TauCeti.BundleDistribution.ext_realPartCLM_imaginaryPartCLM`: `u` is determined by `Re u` and
  `Im u`.
* `TauCeti.BundleDistribution.conjCLM_eq_self_iff`,
  `TauCeti.BundleDistribution.conjCLM_eq_self_iff_imaginaryPartCLM_eq_zero`: `ū = u` exactly when
  `u = 1 ⊗ v` for some `v`, and exactly when `Im u = 0`.
* `TauCeti.BundleDistribution.waveFrontSet_oneTmulCLM`,
  `TauCeti.BundleDistribution.sobolevWaveFrontSet_oneTmulCLM`,
  `TauCeti.BundleDistribution.singularSupport_oneTmulCLM`: `1 ⊗ v` is as regular as `v`.
* `TauCeti.BundleTest.extendBundleDistributionCLM_conjCLM`,
  `TauCeti.BundleTest.extendBundleDistributionCLM_realPartCLM`,
  `TauCeti.BundleTest.extendBundleDistributionCLM_imaginaryPartCLM`,
  `TauCeti.BundleTest.extendBundleDistributionCLM_oneTmulCLM`: the operations on bundle tests extend
  to those on distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributional sections of vector bundles) and §8.2 (their wave front
  sets).
-/

public section

noncomputable section

open Bundle TauCeti.BundleTest
open scoped ContDiff Manifold TensorProduct CompactConvergenceCLM ComplexConjugate

namespace TauCeti.BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {U : Type} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℝ U]

/-! ### Conjugation, real and imaginary parts, and the inclusion of the real bundle -/

/-- **Conjugation of distributional sections** of the complexification `ℂ ⊗ V` of a real bundle:
the action of fibrewise conjugation. -/
def conjCLM : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U →L[ℝ]
    BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U :=
  mapCLM (contMDiff_tmulConjCLM_bundle (IB := I) (F := F) (E := V))

/-- The **real part** of a distributional section of `ℂ ⊗ V`, a distributional section of `V`: the
action of the fibrewise real part. -/
def realPartCLM : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U →L[ℝ]
    BundleDistribution I M F V U :=
  mapCLM (contMDiff_realPartCLM_bundle (IB := I) (F := F) (E := V))

/-- The **imaginary part** of a distributional section of `ℂ ⊗ V`, a distributional section of `V`:
the action of the fibrewise imaginary part. -/
def imaginaryPartCLM : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U →L[ℝ]
    BundleDistribution I M F V U :=
  mapCLM (contMDiff_imaginaryPartCLM_bundle (IB := I) (F := F) (E := V))

/-- The distributional section `1 ⊗ v` of `ℂ ⊗ V` for a distributional section `v` of the real
bundle `V`: the action of the fibrewise inclusion `w ↦ 1 ⊗ w`. -/
def oneTmulCLM : BundleDistribution I M F V U →L[ℝ]
    BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U :=
  mapCLM (contMDiff_oneTmulCLM_bundle (IB := I) (F := F) (E := V))

/-- Conjugation of distributional sections is the action of the bundle map `tmulConjCLM`. -/
theorem conjCLM_eq_mapCLM : conjCLM (I := I) (F := F) (V := V) (U := U) =
    mapCLM (contMDiff_tmulConjCLM_bundle (IB := I) (F := F) (E := V)) := (rfl)

/-- The real part of distributional sections is the action of the bundle map `realPartCLM`. -/
theorem realPartCLM_eq_mapCLM : realPartCLM (I := I) (F := F) (V := V) (U := U) =
    mapCLM (contMDiff_realPartCLM_bundle (IB := I) (F := F) (E := V)) := (rfl)

/-- The imaginary part of distributional sections is the action of the bundle map
`imaginaryPartCLM`. -/
theorem imaginaryPartCLM_eq_mapCLM : imaginaryPartCLM (I := I) (F := F) (V := V) (U := U) =
    mapCLM (contMDiff_imaginaryPartCLM_bundle (IB := I) (F := F) (E := V)) := (rfl)

/-- The inclusion of distributional sections is the action of the bundle map `oneTmulCLM`. -/
theorem oneTmulCLM_eq_mapCLM : oneTmulCLM (I := I) (F := F) (V := V) (U := U) =
    mapCLM (contMDiff_oneTmulCLM_bundle (IB := I) (F := F) (E := V)) := (rfl)

@[simp]
theorem conjCLM_apply (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U)
    (τ : DualDensityTest I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    conjCLM u τ = u (precompCLM contMDiff_tmulConjCLM_bundle τ) :=
  mapCLM_apply _ u τ

@[simp]
theorem realPartCLM_apply (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U)
    (τ : DualDensityTest I M F V) :
    realPartCLM u τ = u (precompCLM contMDiff_realPartCLM_bundle τ) :=
  mapCLM_apply _ u τ

@[simp]
theorem imaginaryPartCLM_apply
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U)
    (τ : DualDensityTest I M F V) :
    imaginaryPartCLM u τ = u (precompCLM contMDiff_imaginaryPartCLM_bundle τ) :=
  mapCLM_apply _ u τ

@[simp]
theorem oneTmulCLM_apply (v : BundleDistribution I M F V U)
    (τ : DualDensityTest I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    oneTmulCLM v τ = v (precompCLM contMDiff_oneTmulCLM_bundle τ) :=
  mapCLM_apply _ v τ

/-! ### Algebra -/

/-- Conjugation of distributional sections is an involution. -/
@[simp]
theorem conjCLM_conjCLM (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U) :
    conjCLM (conjCLM u) = u :=
  mapCLM_mapCLM_of_leftInverse _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) u

/-- The real part of `1 ⊗ v` is `v`. -/
@[simp]
theorem realPartCLM_oneTmulCLM (v : BundleDistribution I M F V U) :
    realPartCLM (oneTmulCLM v) = v :=
  mapCLM_mapCLM_of_leftInverse _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) v

/-- The imaginary part of `1 ⊗ v` vanishes. -/
@[simp]
theorem imaginaryPartCLM_oneTmulCLM (v : BundleDistribution I M F V U) :
    imaginaryPartCLM (oneTmulCLM v) = 0 := by
  ext τ
  rw [imaginaryPartCLM_apply, oneTmulCLM_apply, _root_.zero_apply, ← map_zero v]
  congr 1
  ext x : 2
  simp

/-- A distributional section of `V` is determined by its inclusion into those of `ℂ ⊗ V`. -/
theorem oneTmulCLM_injective : Function.Injective
    (oneTmulCLM : BundleDistribution I M F V U →L[ℝ] _) :=
  Function.LeftInverse.injective realPartCLM_oneTmulCLM

/-- The distributional sections `1 ⊗ v` are fixed by conjugation. -/
@[simp]
theorem conjCLM_oneTmulCLM (v : BundleDistribution I M F V U) :
    conjCLM (oneTmulCLM v) = oneTmulCLM v := by
  ext τ
  rw [conjCLM_apply, oneTmulCLM_apply, oneTmulCLM_apply]
  congr 1
  ext x : 2
  simp

/-- Conjugation does not change the real part. -/
@[simp]
theorem realPartCLM_conjCLM
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U) :
    realPartCLM (conjCLM u) = realPartCLM u := by
  ext τ
  rw [realPartCLM_apply, realPartCLM_apply, conjCLM_apply]
  congr 1
  ext x : 2
  simp

/-- Conjugation changes the sign of the imaginary part. -/
@[simp]
theorem imaginaryPartCLM_conjCLM
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U) :
    imaginaryPartCLM (conjCLM u) = -imaginaryPartCLM u := by
  ext τ
  rw [_root_.neg_apply, imaginaryPartCLM_apply, imaginaryPartCLM_apply, conjCLM_apply, ← map_neg]
  congr 1
  ext x : 2
  simp

/-- `u + ū = 2 (1 ⊗ Re u)`. -/
theorem add_conjCLM (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U) :
    u + conjCLM u = (2 : ℝ) • oneTmulCLM (realPartCLM u) := by
  ext τ
  rw [_root_.add_apply, _root_.smul_apply, conjCLM_apply, oneTmulCLM_apply, realPartCLM_apply,
    ← map_add, ← map_smul]
  congr 1
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [BundleTest.add_apply, BundleTest.smul_apply, _root_.add_apply, _root_.smul_apply,
    precompCLM_apply, ContinuousLinearMap.comp_apply, tmulConjCLM_apply,
    TauCeti.realPartCLM_apply, TauCeti.oneTmulCLM_apply, ← map_add, ← map_smul]
  exact congrArg (τ x) (complexification_ext (by simp [two_smul]) (by simp))

/-- **Real distributional sections.** A distributional section of `ℂ ⊗ V` is fixed by conjugation
exactly when it is `1 ⊗ v` for a distributional section `v` of the real bundle `V`. -/
theorem conjCLM_eq_self_iff
    {u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) U} :
    conjCLM u = u ↔ ∃ v, oneTmulCLM v = u := by
  refine ⟨fun h ↦ ⟨realPartCLM u, ?_⟩, ?_⟩
  · have h2 := add_conjCLM u
    rw [h, ← two_smul ℝ] at h2
    exact (smul_right_injective _ (two_ne_zero (α := ℝ)) h2).symm
  · rintro ⟨v, rfl⟩
    exact conjCLM_oneTmulCLM v

section Real

/-- **Conjugation of distributional sections is conjugate-linear**: `(c u)‾ = conj c • ū`, for
the action of the complex numbers on distributional sections through the fibres. -/
@[simp]
theorem conjCLM_constSMulCLM (c : ℂ)
    (u : BundleDistribution I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    conjCLM (constSMulCLM c u) = constSMulCLM (conj c) (conjCLM u) := by
  ext τ
  rw [conjCLM_apply, constSMulCLM_apply, constSMulCLM_apply, conjCLM_apply]
  congr 1
  ext x : 2
  simp

/-- **Real and imaginary parts.** `u = 1 ⊗ Re u + i (1 ⊗ Im u)` for every distributional section `u`
of `ℂ ⊗ V`. -/
@[simp]
theorem oneTmulCLM_realPartCLM_add_constSMulCLM_I
    (u : BundleDistribution I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    oneTmulCLM (realPartCLM u) + constSMulCLM Complex.I (oneTmulCLM (imaginaryPartCLM u)) = u := by
  ext τ
  rw [_root_.add_apply, constSMulCLM_apply, oneTmulCLM_apply, oneTmulCLM_apply, realPartCLM_apply,
    imaginaryPartCLM_apply, ← map_add]
  congr 1
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [BundleTest.add_apply, _root_.add_apply, precompCLM_apply,
    ContinuousLinearMap.comp_apply, fiberSMulCLM_apply, TauCeti.realPartCLM_apply,
    TauCeti.imaginaryPartCLM_apply, TauCeti.oneTmulCLM_apply, ← map_add]
  exact congrArg (τ x) (complexification_ext (by simp) (by simp))

/-- The real part of `c u` is `re c • Re u - im c • Im u`. -/
@[simp]
theorem realPartCLM_constSMulCLM (c : ℂ)
    (u : BundleDistribution I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    realPartCLM (constSMulCLM c u) = c.re • realPartCLM u - c.im • imaginaryPartCLM u := by
  ext τ
  rw [realPartCLM_apply, constSMulCLM_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.smul_apply, realPartCLM_apply, imaginaryPartCLM_apply, ← map_smul u, ← map_smul u,
    ← map_sub u]
  congr 1
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp [fiberSMulCLM_apply]

/-- The imaginary part of `c u` is `re c • Im u + im c • Re u`. -/
@[simp]
theorem imaginaryPartCLM_constSMulCLM (c : ℂ)
    (u : BundleDistribution I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    imaginaryPartCLM (constSMulCLM c u) = c.re • imaginaryPartCLM u + c.im • realPartCLM u := by
  ext τ
  rw [imaginaryPartCLM_apply, constSMulCLM_apply, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, realPartCLM_apply, imaginaryPartCLM_apply, ← map_smul u, ← map_smul u,
    ← map_add u]
  congr 1
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp [fiberSMulCLM_apply]

/-- A distributional section of `ℂ ⊗ V` is determined by its real and imaginary parts. -/
theorem ext_realPartCLM_imaginaryPartCLM
    {u u' : BundleDistribution I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x}
    (hre : realPartCLM u = realPartCLM u') (him : imaginaryPartCLM u = imaginaryPartCLM u') :
    u = u' := by
  rw [← oneTmulCLM_realPartCLM_add_constSMulCLM_I u,
    ← oneTmulCLM_realPartCLM_add_constSMulCLM_I u', hre, him]

/-- A distributional section of `ℂ ⊗ V` is fixed by conjugation exactly when its imaginary part
vanishes. -/
theorem conjCLM_eq_self_iff_imaginaryPartCLM_eq_zero
    {u : BundleDistribution I M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x} :
    conjCLM u = u ↔ imaginaryPartCLM u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ext_realPartCLM_imaginaryPartCLM (realPartCLM_conjCLM u)
    (by rw [imaginaryPartCLM_conjCLM, h, neg_zero])⟩
  have h' := imaginaryPartCLM_conjCLM u
  rw [h, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h'
  exact (smul_eq_zero.1 h').resolve_left two_ne_zero

/-! ### Locally integrable and smooth sections -/

variable [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]

/-- The conjugate of the distributional section of a locally integrable section `u` of `ℂ ⊗ V` is
the distributional section of the pointwise conjugate of `u`. -/
theorem conjCLM_ofSection_of_locallyIntegrableSection {u : (x : M) → ℂ ⊗[ℝ] V x}
    (hu : LocallyIntegrableSection I (Complexification F) u) :
    conjCLM (ofSection I (Complexification F) u) =
      ofSection I (Complexification F) fun x ↦ tmulConj (V x) (u x) := by
  rw [conjCLM_eq_mapCLM, mapCLM_ofSection _ hu]
  congr 1
  ext x
  simp

/-- The real part of the distributional section of a locally integrable section `u` of `ℂ ⊗ V` is
the distributional section of the pointwise real part of `u`. -/
theorem realPartCLM_ofSection_of_locallyIntegrableSection {u : (x : M) → ℂ ⊗[ℝ] V x}
    (hu : LocallyIntegrableSection I (Complexification F) u) :
    realPartCLM (ofSection I (Complexification F) u) =
      ofSection I F fun x ↦ realPart (V x) (u x) := by
  rw [realPartCLM_eq_mapCLM, mapCLM_ofSection _ hu]
  congr 1
  ext x
  simp

/-- The imaginary part of the distributional section of a locally integrable section `u` of
`ℂ ⊗ V` is the distributional section of the pointwise imaginary part of `u`. -/
theorem imaginaryPartCLM_ofSection_of_locallyIntegrableSection {u : (x : M) → ℂ ⊗[ℝ] V x}
    (hu : LocallyIntegrableSection I (Complexification F) u) :
    imaginaryPartCLM (ofSection I (Complexification F) u) =
      ofSection I F fun x ↦ imaginaryPart (V x) (u x) := by
  rw [imaginaryPartCLM_eq_mapCLM, mapCLM_ofSection _ hu]
  congr 1
  ext x
  simp

/-- The inclusion of the distributional section of a locally integrable section `u` of `V` is the
distributional section of `x ↦ 1 ⊗ u x`. -/
theorem oneTmulCLM_ofSection_of_locallyIntegrableSection {u : (x : M) → V x}
    (hu : LocallyIntegrableSection I F u) :
    oneTmulCLM (ofSection I F u) =
      ofSection I (Complexification F) fun x ↦ (1 : ℂ) ⊗ₜ[ℝ] u x := by
  rw [oneTmulCLM_eq_mapCLM, mapCLM_ofSection _ hu]
  congr 1
  ext x
  simp

/-- The conjugate of the distributional section of a smooth section `s` of `ℂ ⊗ V` is the
distributional section of the conjugate of `s`. -/
@[simp]
theorem conjCLM_ofSection (s : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    conjCLM (ofSection I (Complexification F) s) =
      ofSection I (Complexification F) (ContMDiffSection.conjEquiv I F ∞ V s) := by
  rw [conjCLM_ofSection_of_locallyIntegrableSection
    (s.contMDiff.continuous.locallyIntegrableSection I)]
  congr 1
  ext x
  simp

/-- The real part of the distributional section of a smooth section `s` of `ℂ ⊗ V` is the
distributional section of the real part of `s`. -/
@[simp]
theorem realPartCLM_ofSection (s : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    realPartCLM (ofSection I (Complexification F) s) =
      ofSection I F (ContMDiffSection.realPartLinearMap I F ∞ V s) := by
  rw [realPartCLM_ofSection_of_locallyIntegrableSection
    (s.contMDiff.continuous.locallyIntegrableSection I)]
  congr 1
  ext x
  simp

/-- The imaginary part of the distributional section of a smooth section `s` of `ℂ ⊗ V` is the
distributional section of the imaginary part of `s`. -/
@[simp]
theorem imaginaryPartCLM_ofSection (s : Cₛ^∞⟮I; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    imaginaryPartCLM (ofSection I (Complexification F) s) =
      ofSection I F (ContMDiffSection.imaginaryPartLinearMap I F ∞ V s) := by
  rw [imaginaryPartCLM_ofSection_of_locallyIntegrableSection
    (s.contMDiff.continuous.locallyIntegrableSection I)]
  congr 1
  ext x
  simp

/-- The inclusion of the distributional section of a smooth section `s` of `V` is the
distributional section of `1 ⊗ s`. -/
@[simp]
theorem oneTmulCLM_ofSection (s : Cₛ^∞⟮I; F, V⟯) :
    oneTmulCLM (ofSection I F s) =
      ofSection I (Complexification F) (ContMDiffSection.oneTmulLinearMap I F ∞ V s) := by
  rw [oneTmulCLM_ofSection_of_locallyIntegrableSection
    (s.contMDiff.continuous.locallyIntegrableSection I)]
  congr 1
  ext x
  simp

end Real

end TauCeti.BundleDistribution

/-! ### Wave front sets and singular supports -/

namespace TauCeti.BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- **Conjugation of the fibres preserves the wave front set** of a distributional section. -/
@[simp]
theorem waveFrontSet_conjCLM
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    waveFrontSet I (conjCLM u) = waveFrontSet I u :=
  waveFrontSet_mapCLM _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) u

/-- The distributional section `1 ⊗ v` has the wave front set of `v`. -/
@[simp]
theorem waveFrontSet_oneTmulCLM (v : BundleDistribution I M F V 𝕜) :
    waveFrontSet I (oneTmulCLM v) = waveFrontSet I v :=
  waveFrontSet_mapCLM _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) v

/-- Taking the real part does not enlarge the wave front set of a distributional section. -/
theorem waveFrontSet_realPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    waveFrontSet I (realPartCLM u) ⊆ waveFrontSet I u :=
  waveFrontSet_mapCLM_subset _ u

/-- Taking the imaginary part does not enlarge the wave front set of a distributional section. -/
theorem waveFrontSet_imaginaryPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    waveFrontSet I (imaginaryPartCLM u) ⊆ waveFrontSet I u :=
  waveFrontSet_mapCLM_subset _ u

variable [MeasurableSpace E] [BorelSpace E]

/-- Conjugation of the fibres preserves the `H^s` wave front set of a distributional section. -/
@[simp]
theorem sobolevWaveFrontSet_conjCLM (s : ℝ)
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    sobolevWaveFrontSet I s (conjCLM u) = sobolevWaveFrontSet I s u :=
  sobolevWaveFrontSet_mapCLM _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) s u

/-- The distributional section `1 ⊗ v` has the `H^s` wave front set of `v`. -/
@[simp]
theorem sobolevWaveFrontSet_oneTmulCLM (s : ℝ) (v : BundleDistribution I M F V 𝕜) :
    sobolevWaveFrontSet I s (oneTmulCLM v) = sobolevWaveFrontSet I s v :=
  sobolevWaveFrontSet_mapCLM _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) s v

/-- Taking the real part does not enlarge the `H^s` wave front set of a distributional section. -/
theorem sobolevWaveFrontSet_realPartCLM_subset (s : ℝ)
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    sobolevWaveFrontSet I s (realPartCLM u) ⊆ sobolevWaveFrontSet I s u :=
  sobolevWaveFrontSet_mapCLM_subset _ s u

/-- Taking the imaginary part does not enlarge the `H^s` wave front set of a distributional
section. -/
theorem sobolevWaveFrontSet_imaginaryPartCLM_subset (s : ℝ)
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    sobolevWaveFrontSet I s (imaginaryPartCLM u) ⊆ sobolevWaveFrontSet I s u :=
  sobolevWaveFrontSet_mapCLM_subset _ s u

/-- Conjugation of the fibres preserves the singular support of a distributional section. -/
@[simp]
theorem singularSupport_conjCLM
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    singularSupport I (conjCLM u) = singularSupport I u :=
  singularSupport_mapCLM _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) u

/-- The distributional section `1 ⊗ v` has the singular support of `v`. -/
@[simp]
theorem singularSupport_oneTmulCLM (v : BundleDistribution I M F V 𝕜) :
    singularSupport I (oneTmulCLM v) = singularSupport I v :=
  singularSupport_mapCLM _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) v

/-- Taking the real part does not enlarge the singular support of a distributional section. -/
theorem singularSupport_realPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    singularSupport I (realPartCLM u) ⊆ singularSupport I u :=
  singularSupport_mapCLM_subset _ u

/-- Taking the imaginary part does not enlarge the singular support of a distributional section. -/
theorem singularSupport_imaginaryPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    singularSupport I (imaginaryPartCLM u) ⊆ singularSupport I u :=
  singularSupport_mapCLM_subset _ u

end TauCeti.BundleDistribution

/-! ### Bundle tests -/

namespace TauCeti.BundleTest

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

/-- **Conjugation of bundle tests** of the complexification `ℂ ⊗ V` of a real bundle. -/
def conjCLM : BundleTest I (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) →L[ℝ]
    BundleTest I (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
  mapCLM (fun x ↦ (tmulConjCLM (V x)).toLinearMap)
    ((contMDiff_hom_bundle_iff fun x ↦ tmulConjCLM (V x)).1 contMDiff_tmulConjCLM_bundle)

/-- The **real part** of a bundle test of `ℂ ⊗ V`, a bundle test of `V`. -/
def realPartCLM : BundleTest I (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) →L[ℝ] BundleTest I F V :=
  mapCLM (fun x ↦ (TauCeti.realPartCLM (V x)).toLinearMap)
    ((contMDiff_hom_bundle_iff fun x ↦ TauCeti.realPartCLM (V x)).1 contMDiff_realPartCLM_bundle)

/-- The **imaginary part** of a bundle test of `ℂ ⊗ V`, a bundle test of `V`. -/
def imaginaryPartCLM :
    BundleTest I (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) →L[ℝ] BundleTest I F V :=
  mapCLM (fun x ↦ (TauCeti.imaginaryPartCLM (V x)).toLinearMap)
    ((contMDiff_hom_bundle_iff fun x ↦ TauCeti.imaginaryPartCLM (V x)).1
      contMDiff_imaginaryPartCLM_bundle)

/-- The bundle test `1 ⊗ s` of `ℂ ⊗ V` for a bundle test `s` of the real bundle `V`. -/
def oneTmulCLM : BundleTest I F V →L[ℝ] BundleTest I (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
  mapCLM (fun x ↦ (TauCeti.oneTmulCLM (V x)).toLinearMap)
    ((contMDiff_hom_bundle_iff fun x ↦ TauCeti.oneTmulCLM (V x)).1 contMDiff_oneTmulCLM_bundle)

/-- The conjugate of a bundle test is its pointwise conjugate. -/
theorem conjCLM_apply (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) (x : M) :
    conjCLM s x = tmulConj (V x) (s x) :=
  (mapCLM_apply _ _ s x).trans (tmulConjCLM_apply _)

/-- The real part of a bundle test is its pointwise real part. -/
theorem realPartCLM_apply (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) (x : M) :
    realPartCLM s x = realPart (V x) (s x) :=
  (mapCLM_apply _ _ s x).trans (TauCeti.realPartCLM_apply _)

/-- The imaginary part of a bundle test is its pointwise imaginary part. -/
theorem imaginaryPartCLM_apply (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)
    (x : M) : imaginaryPartCLM s x = imaginaryPart (V x) (s x) :=
  (mapCLM_apply _ _ s x).trans (TauCeti.imaginaryPartCLM_apply _)

/-- The bundle test `1 ⊗ s` has the value `1 ⊗ s x` at `x`. -/
theorem oneTmulCLM_apply (s : BundleTest I F V) (x : M) :
    oneTmulCLM s x = 1 ⊗ₜ[ℝ] s x :=
  (mapCLM_apply _ _ s x).trans (TauCeti.oneTmulCLM_apply _)

/-- Conjugation of bundle tests is an involution. -/
@[simp]
theorem conjCLM_conjCLM (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    conjCLM (conjCLM s) = s := by
  ext x
  simp [conjCLM_apply]

/-- The real part of `1 ⊗ s` is `s`. -/
@[simp]
theorem realPartCLM_oneTmulCLM (s : BundleTest I F V) : realPartCLM (oneTmulCLM s) = s := by
  ext x
  simp [realPartCLM_apply, oneTmulCLM_apply]

/-- The imaginary part of `1 ⊗ s` vanishes. -/
@[simp]
theorem imaginaryPartCLM_oneTmulCLM (s : BundleTest I F V) :
    imaginaryPartCLM (oneTmulCLM s) = 0 := by
  ext x
  simp [imaginaryPartCLM_apply, oneTmulCLM_apply]

/-- A bundle test of `V` is determined by its inclusion into those of `ℂ ⊗ V`. -/
theorem oneTmulCLM_injective :
    Function.Injective (oneTmulCLM (I := I) (F := F) (V := V)) :=
  Function.LeftInverse.injective realPartCLM_oneTmulCLM

/-- The bundle tests `1 ⊗ s` are fixed by conjugation. -/
@[simp]
theorem conjCLM_oneTmulCLM (s : BundleTest I F V) : conjCLM (oneTmulCLM s) = oneTmulCLM s := by
  ext x
  simp [conjCLM_apply, oneTmulCLM_apply]

/-- Conjugation does not change the real part. -/
@[simp]
theorem realPartCLM_conjCLM (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    realPartCLM (conjCLM s) = realPartCLM s := by
  ext x
  simp [realPartCLM_apply, conjCLM_apply]

/-- Conjugation changes the sign of the imaginary part. -/
@[simp]
theorem imaginaryPartCLM_conjCLM (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    imaginaryPartCLM (conjCLM s) = -imaginaryPartCLM s := by
  ext x
  simp [imaginaryPartCLM_apply, conjCLM_apply]

/-- The section underlying the conjugate of a bundle test is the conjugate section. -/
@[simp]
theorem coe_ofCompactlySupported_symm_conjCLM
    (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    ((ofCompactlySupported I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x).symm (conjCLM s)).val =
      ContMDiffSection.conjEquiv I F ∞ V
        ((ofCompactlySupported I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x).symm s).val :=
  ContMDiffSection.ext fun x ↦
    (conjCLM_apply s x).trans (ContMDiffSection.conjEquiv_apply _ x).symm

/-- The section underlying the real part of a bundle test is the real part of its section. -/
@[simp]
theorem coe_ofCompactlySupported_symm_realPartCLM
    (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    ((ofCompactlySupported I F V).symm (realPartCLM s)).val =
      ContMDiffSection.realPartLinearMap I F ∞ V
        ((ofCompactlySupported I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x).symm s).val :=
  ContMDiffSection.ext fun x ↦
    (realPartCLM_apply s x).trans (ContMDiffSection.realPartLinearMap_apply _ x).symm

/-- The section underlying the imaginary part of a bundle test is the imaginary part of its
section. -/
@[simp]
theorem coe_ofCompactlySupported_symm_imaginaryPartCLM
    (s : BundleTest I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x) :
    ((ofCompactlySupported I F V).symm (imaginaryPartCLM s)).val =
      ContMDiffSection.imaginaryPartLinearMap I F ∞ V
        ((ofCompactlySupported I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x).symm s).val :=
  ContMDiffSection.ext fun x ↦
    (imaginaryPartCLM_apply s x).trans (ContMDiffSection.imaginaryPartLinearMap_apply _ x).symm

/-- The section underlying the bundle test `1 ⊗ s` is `1 ⊗ s`. -/
@[simp]
theorem coe_ofCompactlySupported_symm_oneTmulCLM (s : BundleTest I F V) :
    ((ofCompactlySupported I (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x).symm (oneTmulCLM s)).val =
      ContMDiffSection.oneTmulLinearMap I F ∞ V ((ofCompactlySupported I F V).symm s).val :=
  ContMDiffSection.ext fun x ↦
    (oneTmulCLM_apply s x).trans (ContMDiffSection.oneTmulLinearMap_apply _ x).symm

/-- Conjugation of bundle tests has a density transpose. -/
theorem isDensityTranspose_conjCLM : (conjCLM (I := I) (F := F) (V := V)).IsDensityTranspose
    (precompCLM contMDiff_tmulConjCLM_bundle) :=
  isDensityTranspose_mapCLM _

/-- The real part of bundle tests has a density transpose. -/
theorem isDensityTranspose_realPartCLM :
    (realPartCLM (I := I) (F := F) (V := V)).IsDensityTranspose
      (precompCLM contMDiff_realPartCLM_bundle) :=
  isDensityTranspose_mapCLM _

/-- The imaginary part of bundle tests has a density transpose. -/
theorem isDensityTranspose_imaginaryPartCLM :
    (imaginaryPartCLM (I := I) (F := F) (V := V)).IsDensityTranspose
      (precompCLM contMDiff_imaginaryPartCLM_bundle) :=
  isDensityTranspose_mapCLM _

/-- The inclusion of bundle tests of `V` into those of `ℂ ⊗ V` has a density transpose. -/
theorem isDensityTranspose_oneTmulCLM :
    (oneTmulCLM (I := I) (F := F) (V := V)).IsDensityTranspose
      (precompCLM contMDiff_oneTmulCLM_bundle) :=
  isDensityTranspose_mapCLM _

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

/-- Conjugation of bundle tests extends to conjugation of distributional sections. -/
@[simp]
theorem extendBundleDistributionCLM_conjCLM :
    (conjCLM (I := I) (F := F) (V := V)).extendBundleDistributionCLM =
      BundleDistribution.conjCLM :=
  extendBundleDistributionCLM_mapCLM _

/-- The real part of bundle tests extends to the real part of distributional sections. -/
@[simp]
theorem extendBundleDistributionCLM_realPartCLM :
    (realPartCLM (I := I) (F := F) (V := V)).extendBundleDistributionCLM =
      BundleDistribution.realPartCLM :=
  extendBundleDistributionCLM_mapCLM _

/-- The imaginary part of bundle tests extends to the imaginary part of distributional sections. -/
@[simp]
theorem extendBundleDistributionCLM_imaginaryPartCLM :
    (imaginaryPartCLM (I := I) (F := F) (V := V)).extendBundleDistributionCLM =
      BundleDistribution.imaginaryPartCLM :=
  extendBundleDistributionCLM_mapCLM _

/-- The inclusion `s ↦ 1 ⊗ s` of bundle tests extends to that of distributional sections. -/
@[simp]
theorem extendBundleDistributionCLM_oneTmulCLM :
    (oneTmulCLM (I := I) (F := F) (V := V)).extendBundleDistributionCLM =
      BundleDistribution.oneTmulCLM :=
  extendBundleDistributionCLM_mapCLM _

end TauCeti.BundleTest
