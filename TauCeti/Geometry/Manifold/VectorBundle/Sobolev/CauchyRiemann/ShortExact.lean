/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Snake
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ShortExact
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
public import TauCeti.LinearAlgebra.Determinant.Snake
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Exact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Atlas

/-!
# Short exact sequences of real Cauchy–Riemann operators

Let `0 → V₁ -j→ V₂ -q→ V₃ → 0` be a short exact sequence of smooth complex vector bundles over a
closed Riemann surface, and let `D₁`, `D₂`, `D₃` be smooth real Cauchy–Riemann operators on them
with `D₂ (j s) = j ∘ D₁ s` and `D₃ (q s) = q ∘ D₂ s` for `C¹` sections `s`, so that
`0 → D₁ → D₂ → D₃ → 0` is a short exact sequence of operators. No holomorphic structure is assumed:
the operators may have antilinear zeroth-order terms. The structure
`TauCeti.CauchyRiemannShortExact` records the bundle maps and the intertwining relations; that the
operators are smooth real Cauchy–Riemann operators is a separate hypothesis of the results that
need it.

For every order `k` and every finite `p ≥ 1`, the realizations of the three operators form a
commutative diagram of Banach spaces
```
0 → W^{k+1,p}(V₁) → W^{k+1,p}(V₂) → W^{k+1,p}(V₃) → 0
         |               |               |
         D₁              D₂              D₃
         ↓               ↓               ↓
0 → W^{k,p}(Λ⁰¹⊗V₁) → W^{k,p}(Λ⁰¹⊗V₂) → W^{k,p}(Λ⁰¹⊗V₃) → 0
```
with exact rows. The rows are exact because the sequence of bundles has a smooth complex linear
splitting (`TauCeti.CauchyRiemannShortExact.exists_splitting`); the splitting need not be
compatible with the operators. The snake lemma gives the exact sequence

`0 → ker D₁ → ker D₂ → ker D₃ -δ→ coker D₁ → coker D₂ → coker D₃ → 0`,

the additivity of the index, and an isomorphism of determinant lines
`det D₂ ≃ det D₁ ⊗ det D₃` that does not depend on a splitting.

The Sobolev spaces of the three bundles use one family of charts: `A` is a finite bundle atlas of
`V₁` whose chart domains lie in the base sets of the preferred trivializations of `V₂` and `V₃`
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet₂`). The index formula
`TauCeti.CauchyRiemannShortExact.index_eq_add` is stated for arbitrary atlases of the three
bundles.

## Main definitions

* `TauCeti.CauchyRiemannShortExact.connectingMap`: the connecting map `δ : ker D₃ → coker D₁`.
* `TauCeti.CauchyRiemannShortExact.detLineEquiv`: the isomorphism `det D₂ ≃ det D₁ ⊗ det D₃`.

## Main results

* `TauCeti.CauchyRiemannShortExact.exact_bundleMapL`,
  `TauCeti.CauchyRiemannShortExact.exact_zeroOneBundleMapL`: the rows of the diagram are exact.
* `TauCeti.CauchyRiemannShortExact.connectingMap_apply`: `δ` sends `ζ` with `D₃ ζ = 0` to the
  class of `η`, where `ζ = q ξ` and `D₂ ξ = j η`.
* `TauCeti.CauchyRiemannShortExact.exact_ker`,
  `TauCeti.CauchyRiemannShortExact.exact_ker_connectingMap`,
  `TauCeti.CauchyRiemannShortExact.exact_connectingMap_coker` and
  `TauCeti.CauchyRiemannShortExact.exact_coker`: exactness of the six-term sequence at its four
  inner terms.
* `TauCeti.CauchyRiemannShortExact.index_eq_add`: `index D₂ = index D₁ + index D₃`.
* `TauCeti.CauchyRiemannShortExact.detLineEquiv_eq_detLineEquivOfExact`: the isomorphism of
  determinant lines is `LinearMap.detLineEquivOfExact`, whose values are given by
  `LinearMap.detLineEquivOfExact_tmul`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Function
open scoped Manifold ENNReal ContDiff TensorProduct TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℂ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace ℂ F₃]
  [IsScalarTower ℝ ℂ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)]
  [∀ x, Module ℝ (V₃ x)] [∀ x, Module ℂ (V₃ x)] [∀ x, IsScalarTower ℝ ℂ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℂ F₃ V₃]

attribute [local instance] instVectorBundleRealShortExact₁ instVectorBundleRealShortExact₂
  instVectorBundleRealShortExact₃

namespace CauchyRiemannShortExact

variable [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, ℂ)]
  [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, ℂ)]
  {j : ∀ x, V₁ x →L[ℂ] V₂ x} {q : ∀ x, V₂ x →L[ℂ] V₃ x}
  {D₁ : (Π x : M, V₁ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₁ x}
  {D₂ : (Π x : M, V₂ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₂ x}
  {D₃ : (Π x : M, V₃ x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V₃ x}
  (hS : CauchyRiemannShortExact F₁ F₂ F₃ j q D₁ D₂ D₃)
  (A : FiniteBundleAtlas ℂ M F₁ V₁)
  (h₂ : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)
  (h₃ : ∀ i, closure ((A.ofBaseSet h₂).dom i) ⊆
    (trivializationAt F₃ V₃ ((A.ofBaseSet h₂).center i)).baseSet)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-! ### Exactness of the rows -/

include hS

/-- `W^{k,p}(V₁) → W^{k,p}(V₂)` is injective. -/
theorem bundleMapL_injective :
    Injective (SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p k) := by
  have := A.compactSpace
  obtain ⟨r, _, hr, _, hrj, _, _⟩ := hS.exists_splitting
  rw [SobolevSection.bundleMapL_eq_mapL]
  exact ((A.isCoeffMap_bundleMap h₂ hS.contMDiff_left).leftInverse_mapL μ p k
    (A.isCoeffMap_ofBaseSet_bundleMap h₂ hr) fun t ↦ funext fun x ↦ hrj x (t x)).injective

/-- `W^{k,p}(V₁) → W^{k,p}(V₂) → W^{k,p}(V₃)` is exact. -/
theorem exact_bundleMapL :
    Exact (SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p k)
      (SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  obtain ⟨r, s, hr, hs, _, _, hrs⟩ := hS.exists_splitting
  rw [SobolevSection.bundleMapL_eq_mapL, SobolevSection.bundleMapL_eq_mapL]
  exact (A.isCoeffMap_bundleMap h₂ hS.contMDiff_left).exact_mapL
    ((A.ofBaseSet h₂).isCoeffMap_bundleMap h₃ hS.contMDiff_right) μ p k
    (A.isCoeffMap_ofBaseSet_bundleMap h₂ hr)
    ((A.ofBaseSet h₂).isCoeffMap_ofBaseSet_bundleMap h₃ hs)
    (fun t ↦ funext fun x ↦ (hS.exact x).apply_apply_eq_zero (t x))
    fun t ↦ funext fun x ↦ hrs x (t x)

/-- `W^{k,p}(V₂) → W^{k,p}(V₃)` is surjective. -/
theorem bundleMapL_surjective :
    Surjective (SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  obtain ⟨_, s, _, hs, _, hqs, _⟩ := hS.exists_splitting
  rw [SobolevSection.bundleMapL_eq_mapL]
  exact (((A.ofBaseSet h₂).isCoeffMap_ofBaseSet_bundleMap h₃ hs).leftInverse_mapL μ p k
    ((A.ofBaseSet h₂).isCoeffMap_bundleMap h₃ hS.contMDiff_right)
      fun t ↦ funext fun x ↦ hqs x (t x)).surjective

/-- `W^{k,p}(Λ⁰¹ ⊗ V₁) → W^{k,p}(Λ⁰¹ ⊗ V₂)` is injective. -/
theorem zeroOneBundleMapL_injective :
    Injective (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k) := by
  have := A.compactSpace
  obtain ⟨r, _, hr, _, hrj, _, _⟩ := hS.exists_splitting
  have := ((A.isCoeffMap_tangentHomMap h₂ hS.contMDiff_left).leftInverse_mapL μ p k
    (A.isCoeffMap_ofBaseSet_tangentHomMap h₂ hr)
      fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ hrj x (θ x v)).injective
  rw [← SobolevSection.tangentHomMapL_eq_mapL] at this
  exact fun v w h ↦ Subtype.ext (this (by simpa using congrArg Subtype.val h))

/-- `W^{k,p}(Λ⁰¹ ⊗ V₁) → W^{k,p}(Λ⁰¹ ⊗ V₂) → W^{k,p}(Λ⁰¹ ⊗ V₃)` is exact. -/
theorem exact_zeroOneBundleMapL :
    Exact (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k)
      (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  obtain ⟨r, s, hr, hs, _, _, hrs⟩ := hS.exists_splitting
  have hr' := A.isCoeffMap_ofBaseSet_tangentHomMap h₂ hr
  have hs' := (A.ofBaseSet h₂).isCoeffMap_ofBaseSet_tangentHomMap h₃ hs
  have hj := A.isCoeffMap_tangentHomMap h₂ hS.contMDiff_left
  have hq := (A.ofBaseSet h₂).isCoeffMap_tangentHomMap h₃ hS.contMDiff_right
  intro w
  refine ⟨fun hw ↦ ⟨⟨hr'.mapL μ p k w,
    ofBaseSet_tangentHomMapL_mem_zeroOneSobolevSections A h₂ μ p k hr w.property⟩, Subtype.ext ?_⟩, ?_⟩
  · have hw' := congrArg Subtype.val hw
    simp only [coe_zeroOneBundleMapL_apply, SobolevSection.tangentHomMapL_eq_mapL,
      ZeroMemClass.coe_zero] at hw'
    rw [coe_zeroOneBundleMapL_apply, SobolevSection.tangentHomMapL_eq_mapL]
    simpa [hw'] using hj.mapL_mapL_add_mapL_mapL hq μ p k hr' hs'
      (fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ hrs x (θ x v)) w
  · rintro ⟨v, rfl⟩
    refine Subtype.ext ?_
    rw [coe_zeroOneBundleMapL_apply, coe_zeroOneBundleMapL_apply,
      SobolevSection.tangentHomMapL_eq_mapL, SobolevSection.tangentHomMapL_eq_mapL]
    exact hj.mapL_mapL_eq_zero hq μ p k (fun θ ↦ funext fun x ↦
      ContinuousLinearMap.ext fun v ↦ (hS.exact x).apply_apply_eq_zero (θ x v)) v

/-- `W^{k,p}(Λ⁰¹ ⊗ V₂) → W^{k,p}(Λ⁰¹ ⊗ V₃)` is surjective. -/
theorem zeroOneBundleMapL_surjective :
    Surjective (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  obtain ⟨_, s, _, hs, _, hqs, _⟩ := hS.exists_splitting
  have hs' := (A.ofBaseSet h₂).isCoeffMap_ofBaseSet_tangentHomMap h₃ hs
  have := hs'.leftInverse_mapL μ p k
    ((A.ofBaseSet h₂).isCoeffMap_tangentHomMap h₃ hS.contMDiff_right)
      fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ hqs x (θ x v)
  exact fun w ↦ ⟨⟨hs'.mapL μ p k w,
    ofBaseSet_tangentHomMapL_mem_zeroOneSobolevSections (A.ofBaseSet h₂) h₃ μ p k hs w.property⟩,
    Subtype.ext (by
      rw [coe_zeroOneBundleMapL_apply, SobolevSection.tangentHomMapL_eq_mapL]
      exact this w)⟩

/-! ### The six-term exact sequence -/

variable (hD₁ : IsRealCauchyRiemannOperator F₁ (ofComplexManifold ℂ M) D₁)
  (hD₁s : ContMDiffCovariantDerivativeOn F₁ ∞ D₁ univ)
  (hD₂ : IsRealCauchyRiemannOperator F₂ (ofComplexManifold ℂ M) D₂)
  (hD₂s : ContMDiffCovariantDerivativeOn F₂ ∞ D₂ univ)
  (hD₃ : IsRealCauchyRiemannOperator F₃ (ofComplexManifold ℂ M) D₃)
  (hD₃s : ContMDiffCovariantDerivativeOn F₃ ∞ D₃ univ)

omit [FiniteDimensional ℝ F₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, ℂ)] in
/-- The left square of the diagram of realizations commutes. -/
theorem zeroOneBundleMapL_comp_sobolevSuccL_left (hp : p ≠ ⊤) :
    (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k).comp (hD₁.sobolevSuccL A hD₁s μ p k) =
      (hD₂.sobolevSuccL (A.ofBaseSet h₂) hD₂s μ p k).comp
        (SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p (k + 1)) :=
  hD₁.zeroOneBundleMapL_comp_sobolevSuccL A h₂ hS.contMDiff_left μ p k hD₁s hD₂ hD₂s
    hS.map_left hp

omit [FiniteDimensional ℝ F₁] [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, ℂ)] in
/-- The right square of the diagram of realizations commutes. -/
theorem zeroOneBundleMapL_comp_sobolevSuccL_right (hp : p ≠ ⊤) :
    (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k).comp
        (hD₂.sobolevSuccL (A.ofBaseSet h₂) hD₂s μ p k) =
      (hD₃.sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s μ p k).comp
        (SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p (k + 1)) :=
  hD₂.zeroOneBundleMapL_comp_sobolevSuccL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k hD₂s hD₃
    hD₃s hS.map_right hp

omit [FiniteDimensional ℝ F₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, ℂ)] in
/-- The left square of the diagram, for the underlying linear maps. -/
theorem toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left (hp : p ≠ ⊤) :
    (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k).toLinearMap ∘ₗ
        (hD₁.sobolevSuccL A hD₁s μ p k).toLinearMap =
      (hD₂.sobolevSuccL (A.ofBaseSet h₂) hD₂s μ p k).toLinearMap ∘ₗ
        (SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p (k + 1)).toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap
    (hS.zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s hp)

omit [FiniteDimensional ℝ F₁] [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, ℂ)] in
/-- The right square of the diagram, for the underlying linear maps. -/
theorem toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right (hp : p ≠ ⊤) :
    (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k).toLinearMap ∘ₗ
        (hD₂.sobolevSuccL (A.ofBaseSet h₂) hD₂s μ p k).toLinearMap =
      (hD₃.sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s μ p k).toLinearMap ∘ₗ
        (SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p
          (k + 1)).toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap
    (hS.zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃ hD₃s hp)

/-- **Exactness at `ker D₂`**: the sequence `ker D₁ → ker D₂ → ker D₃` is exact. The first map is
injective, as a restriction of `TauCeti.CauchyRiemannShortExact.bundleMapL_injective`. -/
theorem exact_ker (hp : p ≠ ⊤) :
    Exact
      ((SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p (k + 1)).toLinearMap.restrict
        fun _ ↦ LinearMap.map_mem_ker_of_comp_eq _
          (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s hp))
      ((SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p
        (k + 1)).toLinearMap.restrict fun _ ↦ LinearMap.map_mem_ker_of_comp_eq _
          (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃
            hD₃s hp)) :=
  Exact.restrict_ker (hS.exact_bundleMapL A h₂ h₃ μ p (k + 1))
    (hS.zeroOneBundleMapL_injective A h₂ μ p k)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s hp)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃ hD₃s hp)

/-- **The connecting map** `δ : ker D₃ → coker D₁` of a short exact sequence of real
Cauchy–Riemann operators, for the realizations `W^{k+1,p} → W^{k,p}`, `1 ≤ p < ∞`. It sends `ζ` to
the class of `η`, where `ζ` is the image of `ξ` and `D₂ ξ` is the image of `η`
(`TauCeti.CauchyRiemannShortExact.connectingMap_apply`). -/
def connectingMap (hp : p ≠ ⊤) :
    LinearMap.ker (hD₃.sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s μ p k).toLinearMap →ₗ[ℝ]
      zeroOneSobolevSections A μ p k ⧸
        LinearMap.range (hD₁.sobolevSuccL A hD₁s μ p k).toLinearMap :=
  Exact.snakeδ (hS.exact_bundleMapL A h₂ h₃ μ p (k + 1))
    (hS.exact_zeroOneBundleMapL A h₂ h₃ μ p k) (hS.bundleMapL_surjective A h₂ h₃ μ p (k + 1))
    (hS.zeroOneBundleMapL_injective A h₂ μ p k)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s hp)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃ hD₃s hp)

/-- The connecting map is the snake map `Function.Exact.snakeδ` of the diagram of realizations. -/
theorem connectingMap_eq_snakeδ (hp : p ≠ ⊤) :
    hS.connectingMap A h₂ h₃ μ p k hD₁ hD₁s hD₂ hD₂s hD₃ hD₃s hp =
      Exact.snakeδ (hS.exact_bundleMapL A h₂ h₃ μ p (k + 1))
        (hS.exact_zeroOneBundleMapL A h₂ h₃ μ p k)
        (hS.bundleMapL_surjective A h₂ h₃ μ p (k + 1))
        (hS.zeroOneBundleMapL_injective A h₂ μ p k)
        (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s hp)
        (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃ hD₃s
          hp) :=
  (rfl)

/-- The connecting map sends `ζ ∈ ker D₃` to the class of `η`, for any `ξ` and `η` such that `ζ`
is the image of `ξ` and `D₂ ξ` is the image of `η`. -/
theorem connectingMap_apply (hp : p ≠ ⊤)
    (ζ : LinearMap.ker (hD₃.sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s μ p k).toLinearMap)
    (ξ : SobolevSection (A.ofBaseSet h₂) μ p (k + 1))
    (hξ : SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p (k + 1) ξ = ζ)
    (η : zeroOneSobolevSections A μ p k)
    (hη : zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k η =
      hD₂.sobolevSuccL (A.ofBaseSet h₂) hD₂s μ p k ξ) :
    hS.connectingMap A h₂ h₃ μ p k hD₁ hD₁s hD₂ hD₂s hD₃ hD₃s hp ζ = Submodule.Quotient.mk η :=
  Exact.snakeδ_apply _ _ _ _ _ _ ζ ξ hξ η hη

/-- **Exactness at `ker D₃`**: the sequence `ker D₂ → ker D₃ → coker D₁` is exact. -/
theorem exact_ker_connectingMap (hp : p ≠ ⊤) :
    Exact
      ((SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p
        (k + 1)).toLinearMap.restrict fun _ ↦ LinearMap.map_mem_ker_of_comp_eq _
          (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃
            hD₃s hp))
      (hS.connectingMap A h₂ h₃ μ p k hD₁ hD₁s hD₂ hD₂s hD₃ hD₃s hp) :=
  Exact.restrict_ker_snakeδ _ _ _ _ _ _

/-- **Exactness at `coker D₁`**: the sequence `ker D₃ → coker D₁ → coker D₂` is exact. -/
theorem exact_connectingMap_coker (hp : p ≠ ⊤) :
    Exact (hS.connectingMap A h₂ h₃ μ p k hD₁ hD₁s hD₂ hD₂s hD₃ hD₃s hp)
      (Submodule.mapQ _ _ (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k).toLinearMap
        (LinearMap.range_le_comap_range_of_comp_eq
          (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s
            hp))) :=
  Exact.snakeδ_mapQ_range _ _ _ _ _ _

/-- **Exactness at `coker D₂`**: the sequence `coker D₁ → coker D₂ → coker D₃` is exact. The last
map is surjective, as it is induced by the map of
`TauCeti.CauchyRiemannShortExact.zeroOneBundleMapL_surjective`. -/
theorem exact_coker (hp : p ≠ ⊤) :
    Exact
      (Submodule.mapQ _ _ (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k).toLinearMap
        (LinearMap.range_le_comap_range_of_comp_eq
          (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s
            hp)))
      (Submodule.mapQ _ _
        (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k).toLinearMap
        (LinearMap.range_le_comap_range_of_comp_eq
          (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃
            hD₃s hp))) :=
  Exact.mapQ_range (hS.exact_zeroOneBundleMapL A h₂ h₃ μ p k)
    (hS.bundleMapL_surjective A h₂ h₃ μ p (k + 1))
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ μ p k hD₁ hD₁s hD₂ hD₂s hp)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ μ p k hD₂ hD₂s hD₃ hD₃s hp)

/-! ### The index and the determinant line -/

/-- **The index is additive in short exact sequences of real Cauchy–Riemann operators.** On a
closed Riemann surface, `index D₂ = index D₁ + index D₃`, for the realizations
`W^{k+1,p} → W^{k,p}` with `1 < p < ∞`, built on any finite bundle atlases of the three bundles. -/
theorem index_eq_add (A₁ : FiniteBundleAtlas ℂ M F₁ V₁) (A₂ : FiniteBundleAtlas ℂ M F₂ V₂)
    (A₃ : FiniteBundleAtlas ℂ M F₃ V₃) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD₂.sobolevSuccL A₂ hD₂s volume p k).index =
      (hD₁.sobolevSuccL A₁ hD₁s volume p k).index +
        (hD₃.sobolevSuccL A₃ hD₃s volume p k).index := by
  have := A₁.compactSpace
  obtain ⟨A, h₂, h₃⟩ := exists_closure_dom_subset_baseSet₂ (E := ℂ) (F := F₁) (V := V₁) F₂ V₂ F₃ V₃
  rw [hD₂.index_sobolevSuccL A₂ hD₂s hp hp_top, hD₁.index_sobolevSuccL A₁ hD₁s hp hp_top,
    hD₃.index_sobolevSuccL A₃ hD₃s hp hp_top,
    hD₁.index_sobolevL_eq_of_atlas A A₁ hD₁s volume hp_top,
    hD₂.index_sobolevL_eq_of_atlas (A.ofBaseSet h₂) A₂ hD₂s volume hp_top,
    hD₃.index_sobolevL_eq_of_atlas ((A.ofBaseSet h₂).ofBaseSet h₃) A₃ hD₃s volume hp_top,
    ← hD₂.index_sobolevSuccL _ hD₂s hp hp_top k, ← hD₁.index_sobolevSuccL _ hD₁s hp hp_top k,
    ← hD₃.index_sobolevSuccL _ hD₃s hp hp_top k]
  exact (hD₁.isFredholm_sobolevSuccL A hD₁s hp hp_top k).index_eq_add_of_exact
    (hD₃.isFredholm_sobolevSuccL _ hD₃s hp hp_top k)
    (hS.exact_bundleMapL A h₂ h₃ volume p (k + 1))
    (hS.exact_zeroOneBundleMapL A h₂ h₃ volume p k)
    (hS.bundleMapL_injective A h₂ volume p (k + 1))
    (hS.bundleMapL_surjective A h₂ h₃ volume p (k + 1))
    (hS.zeroOneBundleMapL_injective A h₂ volume p k)
    (hS.zeroOneBundleMapL_surjective A h₂ h₃ volume p k)
    (hS.zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ volume p k hD₁ hD₁s hD₂ hD₂s hp_top)
    (hS.zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ volume p k hD₂ hD₂s hD₃ hD₃s hp_top)

/-- **Determinant lines of a short exact sequence of real Cauchy–Riemann operators.** The
isomorphism `det D₂ ≃ det D₁ ⊗ det D₃` of determinant lines
`det D = det (ker D) ⊗ (det (coker D))^*`, for the realizations `W^{k+1,p} → W^{k,p}`,
`1 < p < ∞`. It is `LinearMap.detLineEquivOfExact` for the diagram of realizations, so it is given
by the six-term exact sequence and depends on no splitting. In particular orientations of `det D₁`
and `det D₃` give an orientation of `det D₂`. -/
def detLineEquiv (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD₂.sobolevSuccL (A.ofBaseSet h₂) hD₂s volume p k).toLinearMap.detLine ≃ₗ[ℝ]
      (hD₁.sobolevSuccL A hD₁s volume p k).toLinearMap.detLine ⊗[ℝ]
        (hD₃.sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s volume p k).toLinearMap.detLine :=
  have h₁F := hD₁.isFredholm_sobolevSuccL A hD₁s hp hp_top k
  have h₃F := hD₃.isFredholm_sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s hp hp_top k
  have := h₁F.finite_ker
  have := h₁F.finite_coker
  have := h₃F.finite_ker
  have := h₃F.finite_coker
  LinearMap.detLineEquivOfExact (hS.exact_bundleMapL A h₂ h₃ volume p (k + 1))
    (hS.exact_zeroOneBundleMapL A h₂ h₃ volume p k)
    (hS.bundleMapL_injective A h₂ volume p (k + 1))
    (hS.bundleMapL_surjective A h₂ h₃ volume p (k + 1))
    (hS.zeroOneBundleMapL_injective A h₂ volume p k)
    (hS.zeroOneBundleMapL_surjective A h₂ h₃ volume p k)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ volume p k hD₁ hD₁s hD₂ hD₂s
      hp_top)
    (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ volume p k hD₂ hD₂s hD₃ hD₃s
      hp_top)

/-- The isomorphism of determinant lines is `LinearMap.detLineEquivOfExact` for the diagram of
realizations. So `LinearMap.detLineEquivOfExact_tmul` computes its values on exterior products,
with the connecting map in the form of
`TauCeti.CauchyRiemannShortExact.connectingMap_eq_snakeδ`. -/
theorem detLineEquiv_eq_detLineEquivOfExact (hp : 1 < p) (hp_top : p ≠ ⊤) :
    haveI := (hD₁.isFredholm_sobolevSuccL A hD₁s hp hp_top k).finite_ker
    haveI := (hD₁.isFredholm_sobolevSuccL A hD₁s hp hp_top k).finite_coker
    haveI := (hD₃.isFredholm_sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s hp hp_top
      k).finite_ker
    haveI := (hD₃.isFredholm_sobolevSuccL ((A.ofBaseSet h₂).ofBaseSet h₃) hD₃s hp hp_top
      k).finite_coker
    hS.detLineEquiv A h₂ h₃ p k hD₁ hD₁s hD₂ hD₂s hD₃ hD₃s hp hp_top =
      LinearMap.detLineEquivOfExact (hS.exact_bundleMapL A h₂ h₃ volume p (k + 1))
        (hS.exact_zeroOneBundleMapL A h₂ h₃ volume p k)
        (hS.bundleMapL_injective A h₂ volume p (k + 1))
        (hS.bundleMapL_surjective A h₂ h₃ volume p (k + 1))
        (hS.zeroOneBundleMapL_injective A h₂ volume p k)
        (hS.zeroOneBundleMapL_surjective A h₂ h₃ volume p k)
        (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_left A h₂ volume p k hD₁ hD₁s hD₂ hD₂s
          hp_top)
        (hS.toLinearMap_zeroOneBundleMapL_comp_sobolevSuccL_right A h₂ h₃ volume p k hD₂ hD₂s hD₃
          hD₃s hp_top) :=
  (rfl)

end CauchyRiemannShortExact

end TauCeti
