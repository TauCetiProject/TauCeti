/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfFun
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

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

variable [I.Boundaryless] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsLocallyFiniteMeasure μ]

/-- The functional `φ ↦ ∫ ⟪κ x, φ x⟫ dμ` of a single smooth section `κ`: the scalar density `1 · μ`
applied to the contraction of the test with `κ`. -/
private def integralInner (κ : Cₛ^∞⟮I; F, V⟯) : BundleTest I F V →L_c[ℝ] ℝ :=
  (mapCLM (fun x ↦ (innerSL ℝ (κ x) : V x →L[ℝ] ℝ).toLinearMap)
    κ.contMDiff.innerSL_bundle_totalSpace).precompCompactConvergenceCLM ℝ
      (ofFun I (fun _ : M ↦ (1 : ℝ)) μ)

private theorem integralInner_apply (κ : Cₛ^∞⟮I; F, V⟯) (φ : BundleTest I F V) :
    integralInner μ κ φ = ∫ x, ⟪κ x, φ x⟫ ∂μ := by
  rw [integralInner, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    ofFun_apply (locallyIntegrable_const 1)]
  simp [mapCLM_apply]

/-- **The `L²` pairing with smooth sections**: for a bundle with a smooth fibre metric and a measure
`μ` finite on compact sets, a smooth section `κ` gives the continuous linear functional
`φ ↦ ∫ ⟪κ x, φ x⟫ dμ` on the bundle tests (`TauCeti.BundleTest.integralInnerL_apply`), linearly in
`κ`. -/
def integralInnerL : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] BundleTest I F V →L_c[ℝ] ℝ where
  toFun := integralInner μ
  map_add' κ κ' := by
    have : IsContinuousRiemannianBundle F V :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    ext φ
    simp only [integralInner_apply, ContMDiffSection.coe_add, Pi.add_apply, inner_add_left,
      _root_.add_apply]
    exact integral_add
      (ContMDiff.integrable_inner_bundle κ.contMDiff φ.contMDiff (.inr (isCompact_tsupport φ)))
      (ContMDiff.integrable_inner_bundle κ'.contMDiff φ.contMDiff (.inr (isCompact_tsupport φ)))
  map_smul' c κ := by
    ext φ
    simp [integralInner_apply, inner_smul_left, integral_const_mul]

/-- The values of the `L²` pairing with a smooth section. -/
@[simp]
theorem integralInnerL_apply (κ : Cₛ^∞⟮I; F, V⟯) (φ : BundleTest I F V) :
    integralInnerL μ κ φ = ∫ x, ⟪κ x, φ x⟫ ∂μ :=
  integralInner_apply μ κ φ

end TauCeti.BundleTest
