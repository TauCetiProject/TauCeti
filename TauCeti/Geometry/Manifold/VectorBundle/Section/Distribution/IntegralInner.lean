/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfFun
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The `L²` pairing of a smooth section with bundle tests

Let `V → M` be a smooth real vector bundle with a smooth fibre metric over a manifold `M`, and `μ`
a measure on `M`, finite on compact sets. A smooth section `κ` of `V` defines a continuous linear
functional on the bundle tests of `V`, the compactly supported smooth sections,

`φ ↦ ∫ ⟪κ x, φ x⟫ dμ`

(`TauCeti.BundleTest.integralInnerL`, `TauCeti.BundleTest.integralInnerL_apply`), linear in `κ`.
Through `μ` and the fibre metric, smooth sections of `V` are thereby read as functionals on the
tests of `V`, the carrier on which pseudodifferential operators act by transposition and on which
the Bessel-potential spaces `H^{s,p}` of square chart partitions are defined. The functional is the
scalar density `1 · μ` (`TauCeti.BundleTest.ofFun`) applied to the scalar test `x ↦ ⟪κ x, φ x⟫`,
the image of `φ` under contraction with `κ`, a smooth bundle map (`TauCeti.BundleTest.mapCLM`).

On a compact manifold every smooth section is a test (`TauCeti.BundleTest.ofCompactSpace`), so the
functional of `κ` can be evaluated at smooth sections `v`, giving the `L²` pairing `∫ ⟪κ, v⟫ dμ`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- Contraction with a smooth section through the fibre metric, `x ↦ ⟪κ x, ·⟫`, is a smooth
bundle map to the trivial line bundle. -/
private theorem contMDiff_innerSL (κ : Cₛ^∞⟮I; F, V⟯) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : TotalSpace F V ↦
        (⟨p.proj, (innerSL ℝ (κ p.proj) : V p.proj →L[ℝ] ℝ).toLinearMap p.snd⟩ :
          TotalSpace ℝ (Trivial M ℝ))) := by
  -- The hom-bundle section `x ↦ ⟪κ x, ·⟫` is smooth: its values on smooth sections are smooth.
  have hκ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x
        (innerSL ℝ (κ x))) := by
    refine (Manifold.contMDiff_hom_iff fun x ↦ innerSL ℝ (κ x)).2 fun t ht ↦ ?_
    exact Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ContMDiff.inner_bundle κ.contMDiff ht⟩
  have hid : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F (E := V) p.proj p.snd) :=
    contMDiff_id
  exact (hκ.comp (contMDiff_proj _)).clm_bundle_apply hid

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
variable (I F V) in
/-- On a compact manifold every smooth section is a bundle test. -/
def ofCompactSpace [CompactSpace M] : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] BundleTest I F V :=
  (ofCompactlySupported I F V).toLinearMap ∘ₗ
    LinearMap.codRestrict _ LinearMap.id fun s ↦
      ContMDiffSection.mem_compactlySupported.2 s.isClosed_tsupport.isCompact

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The test of a smooth section on a compact manifold has the values of the section. -/
theorem ofCompactSpace_apply [CompactSpace M] (s : Cₛ^∞⟮I; F, V⟯) (x : M) :
    ofCompactSpace I F V s x = s x := by
  simp [ofCompactSpace]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The section underlying the test of a smooth section on a compact manifold is that section. -/
@[simp]
theorem coe_ofCompactlySupported_symm_ofCompactSpace [CompactSpace M] (s : Cₛ^∞⟮I; F, V⟯) :
    ((ofCompactlySupported I F V).symm (ofCompactSpace I F V s) : Cₛ^∞⟮I; F, V⟯) = s := by
  simp [ofCompactSpace]

variable [I.Boundaryless] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsLocallyFiniteMeasure μ]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless] [LindelofSpace M] in
/-- The pointwise inner product of a smooth section with a bundle test is integrable. -/
private theorem integrable_inner (κ : Cₛ^∞⟮I; F, V⟯) (φ : BundleTest I F V) :
    Integrable (fun x ↦ ⟪κ x, φ x⟫) μ := by
  -- The inner product is continuous and vanishes off the compact support of the test.
  refine (ContMDiff.inner_bundle κ.contMDiff φ.contMDiff).continuous.integrable_of_hasCompactSupport
    ((isCompact_tsupport φ).of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦ ?_))
  by_contra h
  simp only [Set.mem_ofPred_eq, not_not] at h
  simp [h] at hx

/-- **The `L²` pairing with a smooth section**: for a smooth section `κ` of a bundle with a smooth
fibre metric and a measure `μ` finite on compact sets, the continuous linear functional
`φ ↦ ∫ ⟪κ x, φ x⟫ dμ` on the bundle tests (`TauCeti.BundleTest.integralInnerL_apply`). -/
def integralInnerL (κ : Cₛ^∞⟮I; F, V⟯) : BundleTest I F V →L_c[ℝ] ℝ :=
  (mapCLM (fun x ↦ (innerSL ℝ (κ x) : V x →L[ℝ] ℝ).toLinearMap) (contMDiff_innerSL κ)
    ).precompCompactConvergenceCLM ℝ (ofFun I (fun _ : M ↦ (1 : ℝ)) μ)

/-- The values of the `L²` pairing with a smooth section. -/
@[simp]
theorem integralInnerL_apply (κ : Cₛ^∞⟮I; F, V⟯) (φ : BundleTest I F V) :
    integralInnerL μ κ φ = ∫ x, ⟪κ x, φ x⟫ ∂μ := by
  rw [integralInnerL, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    ofFun_apply (locallyIntegrable_const 1)]
  simp [mapCLM_apply]

/-- The `L²` pairing with the zero section is zero. -/
@[simp]
theorem integralInnerL_zero : integralInnerL μ (0 : Cₛ^∞⟮I; F, V⟯) = 0 := by
  ext φ
  simp [integralInnerL_apply]

/-- The `L²` pairing is additive in the section. -/
theorem integralInnerL_add (κ κ' : Cₛ^∞⟮I; F, V⟯) :
    integralInnerL μ (κ + κ') = integralInnerL μ κ + integralInnerL μ κ' := by
  ext φ
  simp only [integralInnerL_apply, ContMDiffSection.coe_add, Pi.add_apply, inner_add_left,
    _root_.add_apply]
  exact integral_add (integrable_inner μ κ φ) (integrable_inner μ κ' φ)

/-- The `L²` pairing is linear in the section. -/
theorem integralInnerL_smul (c : ℝ) (κ : Cₛ^∞⟮I; F, V⟯) :
    integralInnerL μ (c • κ) = c • integralInnerL μ κ := by
  ext φ
  simp [integralInnerL_apply, inner_smul_left, integral_const_mul]

end TauCeti.BundleTest
