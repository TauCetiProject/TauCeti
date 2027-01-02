/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Variation
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Family
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Universal
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Fredholm.LevelSet.Parametric.Slice
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MapChart.Linearization
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# The universal moduli space of pseudoholomorphic curves near a curve

Let `S` be a closed Riemann surface, `J_a`, `a ∈ P`, a smooth family of almost complex structures on
a manifold `N` with parameters in a Banach space, and `u : S → N` a `J_{a₀}`-holomorphic curve. The
*universal moduli space* consists of the pairs `(v, a)` of a parameter `a` and a `J_a`-holomorphic
curve `v`. Near `(u, a₀)` the maps are written as `x ↦ φ_x (ξ x)` for sections `ξ` of `u^*TN` of
class `W^{1,p}`, `2 < p < ∞`, in a fibrewise chart `Φ (x, v) = (x, φ_x v)` such as the exponential
map along `u`, and the universal moduli space becomes a subset
`TauCeti.SobolevSection.universalModuliSpace` of `W^{1,p}(S, u^*TN) × P`. The chart is normalized
along the zero section: `φ_x 0 = u x`, and the derivative of `φ_x` at `0` is the identity of
`T_{u x} N`.

It is, near `(0, a₀)`, the zero set of the universal Cauchy–Riemann section
`(ξ, a) ↦ ∂bar_{J_a}(φ(ξ))` with values in the `(0,1)`-forms of class `L^p` along `u`. The
derivative of this section at `(0, a₀)` is computed here: it is the universal linearized operator

`(w, b) ↦ D_u w + ½ Y_b(u) ∘ du ∘ j`,

where `D_u` is the linearized Cauchy–Riemann operator and `Y_b` is the derivative of `J_a` at `a₀`
in the direction `b`. If this operator is onto, then the universal moduli space is a submanifold
near `(0, a₀)`, and for parameters `a` near `a₀` outside a nowhere dense set the `J_a`-holomorphic
curves near `u` form a manifold whose dimension is the Fredholm index of `D_u`. The second statement
is the local form of the Sard–Smale argument, in which such parameters are the regular values of the
projection of the universal moduli space to `P`, a Fredholm map.

If `S` is connected and `u` is a somewhere injective curve whose image meets an open set `U`, the
range of `D_u` and the variation forms of the variations of `J₀ = J_{a₀}` supported in `U` together
span all `(0,1)`-forms. As the range of `D_u` has finite codimension, finitely many variations
`Y₁, …, Yₙ` suffice. The structures `J_t = exp(½ J₀ Y_t) J₀ exp(-½ J₀ Y_t)`, `Y_t = ∑ᵢ tᵢ Yᵢ`,
are then a family with finitely many parameters to which the previous results apply. If `J₀` is
compatible with a two-form `σ`, all the `J_t` can be taken compatible with `σ`.

The results are local: they describe the curves near one curve, in the `W^{1,p}` topology.

## Main definitions

* `TauCeti.SobolevSection.universalModuliSpace`: the pairs `(ξ, a)` for which `x ↦ φ (ξ x)` is a
  smooth `J_a`-holomorphic curve.

## Main results

All in the namespace `TauCeti.SobolevSection`:

* `hasFDerivAt_cauchyRiemannZeroOneMapChart_freezeSmooth_zero`,
  `coe_fderiv_cauchyRiemannZeroOneMapChart_freezeSmooth_zero`: the derivative of the universal
  Cauchy–Riemann section.
* `zero_mem_universalModuliSpace`: the pair `(0, a₀)`, that is the curve `u` itself, lies in the
  universal moduli space.
* `exists_isSliceChart_universalModuliSpace`: if the universal linearized operator is onto, a chart
  flattens the universal moduli space onto the kernel of this operator.
* `exists_isEmbeddedSubmanifoldAt_universalModuliSpace`: for a finite-dimensional parameter space it
  is a submanifold of dimension `index D_u + dim P`.
* `exists_isNowhereDense_eventually_isEmbeddedSubmanifoldAt_universalModuliSpace`: for generic `a`
  near `a₀` the `J_a`-holomorphic curves near `u` form a manifold of dimension `index D_u`.
* `exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace`: finitely many variations of the
  almost complex structure suffice.
* `exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace_of_isSomewhereInjective`,
  `exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace_of_compatible`: the universal
  moduli space near a somewhere injective curve, for general almost complex
  structures and for those compatible with a two-form.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space, Proposition 3.2.1) and
  Appendix A.5 (the Sard–Smale theorem).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open TauCeti.Manifold SmoothAlmostComplexStructure

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I', N⟯}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- `u^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealUniversalModuli {J : SmoothAlmostComplexStructure I' N} :
    VectorBundle ℝ G (J.pullbackComplexStructure u).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

namespace SobolevSection

variable {J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤} {a₀ : P}
  {A : FiniteBundleAtlas ℂ S G ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
    (TotalSpace G ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber) (S × N) ∞}

section Derivative

variable (cov : CovariantDerivative 𝓘(ℝ, ℂ) G
    ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber)
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
  (h0 : ∀ x, TotalSpace.mk' G x
    (0 : ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber x) ∈ Φ.source)
  (hΦu : ∀ x, (Φ (TotalSpace.mk' G x
    (0 : ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber x))).2 = u x)
  (hΦL : ∀ x (v : ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber x),
    (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
      ((J.freezeSmooth a₀).pullbackComplexStructure u).fiberEquiv x v)
  {b : P} {Y : Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯}

include hproj h0 hΦu hΦL in
omit [CompleteSpace P] in
/-- The derivative of the coefficients in the direction of a variation `Y`, applied to the
transported differential of `u`, is the variation form `½ Y(u) ∘ du ∘ j`. -/
private theorem fiberwiseChartVertical_comp_eq_structureVariationForm (x : S)
    {w : ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber x} (hw : w = 0)
    {u' : S → N} (hu' : u' = u)
    {Df : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I' (Φ ⟨x, w⟩).2}
    (hDf : ∀ v, (Df v : E') = mfderiv 𝓘(ℝ, ℂ) I' u' x v) :
    (2⁻¹ : ℝ) • (cov.fiberwiseChartVertical I' Φ ⟨x, w⟩).comp
      ((Y (Φ ⟨x, w⟩).2).comp ((fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ ⟨x, w⟩).comp
        (((cov.fiberwiseChartVertical I' Φ ⟨x, w⟩).comp Df).comp
          ((ofComplexManifold ℂ S).toEndomorphism x)))) =
      structureVariationForm u (J.freezeSmooth a₀) x (Y (u x)) := by
  subst hw hu'
  ext v
  let d : E' := mfderiv 𝓘(ℝ, ℂ) I' u x (ofComplexManifold ℂ S x v)
  let e : E' := Y (u x) d
  let w := (((J.freezeSmooth a₀).pullbackComplexStructure u).fiberEquiv x).symm e
  -- The tangent spaces of `N` at `(Φ (x, 0)).2` and at `u x` are both `E'` by definition.
  have hY {y y' : N} (hy : y = y') {c c' : E'} (hc : c = c') : (Y y c : E') = Y y' c' := by
    rw [hy, hc]
  have h₁ : (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ ⟨x, 0⟩ (cov.fiberwiseChartVertical I' Φ ⟨x, 0⟩
      (Df (ofComplexManifold ℂ S x v))) : E') = d :=
    (cov.fiberwiseDeriv_fiberwiseChartVertical (by simp) hproj (h0 x) _).trans (hDf _)
  have h₂ : (Y (Φ ⟨x, 0⟩).2 (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ ⟨x, 0⟩
      (cov.fiberwiseChartVertical I' Φ ⟨x, 0⟩ (Df (ofComplexManifold ℂ S x v)))) : E') =
        fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ ⟨x, 0⟩ w :=
    (hY (hΦu x) h₁).trans ((hΦL x w).trans
      ((((J.freezeSmooth a₀).pullbackComplexStructure u).fiberEquiv x).apply_symm_apply e)).symm
  rw [structureVariationForm_apply]
  exact congrArg ((2⁻¹ : ℝ) • ·)
    ((congrArg (cov.fiberwiseChartVertical I' Φ ⟨x, 0⟩) h₂).trans
      (cov.fiberwiseChartVertical_fiberwiseDeriv (by simp) hproj (h0 x) w))

variable [I'.Boundaryless] [T2Space S] [cov.ContMDiffCovariantDerivative ∞]
  (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)

include hproj h0 hΦu hΦL in
omit [T2Space S] in
/-- **The derivative of the Cauchy–Riemann section in the almost complex structure.** Let `Y` be the
derivative at `s = 0` of the almost complex structures `J_{a₀ + s b}`. Then the derivative in the
direction `b` of the Cauchy–Riemann section of `J_a` at the curve `u` is the class of the variation
form `½ Y(u) ∘ du ∘ j`. This uses the normalization of the chart along the zero section,
`φ_x 0 = u x` with the identity as the derivative of `φ_x` at `0`. -/
theorem fderiv_cauchyRiemannMapChart_freezeSmooth_zero
    (hY : ∀ (y : N) (v : TangentSpace I' y),
      HasDerivAt (F := E') (fun s : ℝ ↦ J.tangentEndomorphism (a₀ + s • b, y) v) (Y y v) 0) :
    fderiv ℝ (fun a ↦ cauchyRiemannMapChart (A := A) (μ := volume) (ofComplexManifold ℂ S)
      (J.freezeSmooth a) cov hp Φ 0) a₀ b =
        ofContMDiffSection A.tangentHom volume p 0
          (structureVariationSection u (J.freezeSmooth a₀) G Y) := by
  have hc : HasContinuousRepresentatives A volume p 1 := .of_finrank_lt hp
  have hz (x : S) : toSection (0 : SobolevSection A volume p 1) x = 0 := by
    rw [toSection_zero hc, Pi.zero_apply]
  have hz' (x : S) : TotalSpace.mk' G x (toSection (0 : SobolevSection A volume p 1) x) ∈
      Φ.source := by rw [hz]; exact h0 x
  have hu' : (fun x ↦ (Φ (TotalSpace.mk' G x
      (toSection (0 : SobolevSection A volume p 1) x))).2) = u := by
    funext x
    rw [hz, hΦu]
  have hN : IsManifold I' 1 N := .of_le (n := ∞) (by simp)
  have ht := represents_mapChartDeriv cov hc hproj hz' (ContMDiff.hasWeakMFDerivMap_mfderiv
    (by rw [hu']; exact u.contMDiff.of_le (by simp)))
  have hd : DifferentiableAt ℝ (fun a ↦ cauchyRiemannMapChartCoeffL (A := A) (μ := volume)
      (ofComplexManifold ℂ S) (J.freezeSmooth a) cov hp Φ 0) a₀ :=
    ((contDiffAt_cauchyRiemannMapChartCoeffL_freezeSmooth (ofComplexManifold ℂ S) cov hp J hproj
      hz' a₀).comp a₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  simp only [cauchyRiemannMapChart_def]
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  have h := represents_fderiv_cauchyRiemannMapChartCoeffL_freezeSmooth (ofComplexManifold ℂ S) J
    cov hp hproj hz' a₀ hY ht
  rw [funext fun x ↦ fiberwiseChartVertical_comp_eq_structureVariationForm cov hproj h0 hΦu hΦL
    (Y := Y) x (hz x) hu' fun _ ↦ rfl,
    ← funext (structureVariationSection_apply (G := G) u (J.freezeSmooth a₀) Y)] at h
  exact SobolevSection.eq_of_ae_eq_coord h fun i ↦
    chartValueL_ofContMDiffSection_ae A.tangentHom volume p 0
      (structureVariationSection u (J.freezeSmooth a₀) G Y) i

variable (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth a₀) u)

include hproj h0 hΦu hΦL in
/-- **The derivative of the universal section.** Let `u` be a `J_{a₀}`-holomorphic curve on a closed
Riemann surface. The derivative at `(0, a₀)` of the universal Cauchy–Riemann section
`(ξ, a) ↦ ∂bar_{J_a}(φ(ξ))`, with values in the `(0,1)`-forms, is `(w, b) ↦ D_u w + T b`, where
`D_u` is the linearized Cauchy–Riemann operator of `u` and `T` is the partial derivative in the
almost complex structure. The chart is normalized along the zero section: `φ_x 0 = u x`, and the
derivative of `φ_x` at `0` is the identity. -/
theorem hasFDerivAt_cauchyRiemannZeroOneMapChart_freezeSmooth_zero (hp_top : p ≠ ⊤) :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    HasFDerivAt (fun q : SobolevSection A volume p 1 × P ↦
        cauchyRiemannZeroOneMapChart (J.freezeSmooth q.2) cov hp Φ q.1)
      (((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u (J.freezeSmooth a₀) G
        hu).sobolevL A (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u
          (J.freezeSmooth a₀) G hu) volume p).coprod
        (fderiv ℝ (fun a ↦ cauchyRiemannZeroOneMapChart (J.freezeSmooth a) cov hp Φ
          (0 : SobolevSection A volume p 1)) a₀)) (0, a₀) := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  have hz' (x : S) : TotalSpace.mk' G x (toSection (0 : SobolevSection A volume p 1) x) ∈
      Φ.source := by rw [toSection_zero (.of_finrank_lt hp)]; exact h0 x
  have hd := ((contDiffAt_cauchyRiemannZeroOneMapChart_freezeSmooth cov hp J hproj hz'
    a₀).differentiableAt (by simp))
  -- The derivative is the sum of the derivatives of the two slices, the first of which is `D_u`.
  have hs := hasFDerivAt_cauchyRiemannZeroOneMapChart_zero (A := A) hu cov hproj h0 hΦu hΦL hp
    hp_top
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  rw [ContinuousLinearMap.coprod_apply, ← hs.fderiv]
  exact fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd q

include hproj h0 hΦu hΦL hu in
omit [T2Space S] in
/-- The partial derivative of the universal section in the almost complex structure, with values in
the `(0,1)`-forms: in a direction `b` in which the almost complex structures have velocity `Y` it is
the class of the variation form `½ Y(u) ∘ du ∘ j`, for a chart normalized along the zero section,
`φ_x 0 = u x` with the identity as the derivative of `φ_x` at `0`. -/
theorem coe_fderiv_cauchyRiemannZeroOneMapChart_freezeSmooth_zero
    (hY : ∀ (y : N) (v : TangentSpace I' y),
      HasDerivAt (F := E') (fun s : ℝ ↦ J.tangentEndomorphism (a₀ + s • b, y) v) (Y y v) 0) :
    (fderiv ℝ (fun a ↦ cauchyRiemannZeroOneMapChart (J.freezeSmooth a) cov hp Φ
      (0 : SobolevSection A volume p 1)) a₀ b : SobolevSection A.tangentHom volume p 0) =
        ofContMDiffSection A.tangentHom volume p 0
          (structureVariationSection u (J.freezeSmooth a₀) G Y) := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  have hz' (x : S) : TotalSpace.mk' G x (toSection (0 : SobolevSection A volume p 1) x) ∈
      Φ.source := by rw [toSection_zero (.of_finrank_lt hp)]; exact h0 x
  have hd : DifferentiableAt ℝ (fun a ↦ cauchyRiemannMapChart (A := A) (μ := volume)
      (ofComplexManifold ℂ S) (J.freezeSmooth a) cov hp Φ 0) a₀ :=
    ((contDiffAt_cauchyRiemannMapChart_freezeSmooth (ofComplexManifold ℂ S) cov hp J hproj
      hz' a₀).comp a₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hYJ (y : N) : (Y y : Module.End ℝ (TangentSpace I' y)) ∈
      ((J.freezeSmooth a₀).almostComplexStructureAt y).tangentSpace := by
    have h := ContMDiffAlmostComplexStructureFamily.mem_tangentSpace_of_hasDerivAt (hY y)
    rwa [zero_smul, add_zero, ← J.almostComplexStructureAt_freezeSmooth] at h
  have hmem := ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections (A := A)
    (p := p) hu hYJ
  have hcomp := ((zeroOnePartSobolevL A volume p 0).hasFDerivAt.comp a₀ hd.hasFDerivAt).fderiv
  simp only [cauchyRiemannZeroOneMapChart_def]
  refine (congrArg Subtype.val (DFunLike.congr_fun hcomp b)).trans ?_
  rw [ContinuousLinearMap.comp_apply,
    fderiv_cauchyRiemannMapChart_freezeSmooth_zero cov hproj h0 hΦu hΦL hp hY]
  exact congrArg Subtype.val (zeroOnePartSobolevL_coe
    (⟨_, hmem⟩ : zeroOneSobolevSections A volume p 0))

end Derivative

/-! ### The universal moduli space -/

/-- **The universal moduli space of pseudoholomorphic curves written in `φ`**, for a family `J_a`,
`a ∈ P`, of almost complex structures on `N` and a map `φ` from the total space of a vector bundle
over the Riemann surface `S` to `N`: the pairs `(ξ, a)` of a section `ξ` of class `W^{1,p}` and a
parameter `a` for which `x ↦ φ (ξ x)` is a smooth `J_a`-holomorphic curve. Here `ξ x` is the value
of the continuous representative `TauCeti.SobolevSection.toSection ξ`, so the set has its intended
meaning when the sections of class `W^{1,p}` have continuous representatives, for instance for
`p > 2`.

If `φ` sends the zero section to a smooth `J_{a₀}`-holomorphic curve `u`, then `(0, a₀)` lies in the
set (`TauCeti.SobolevSection.zero_mem_universalModuliSpace`). -/
def universalModuliSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {V : S → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (A : FiniteBundleAtlas ℂ S F V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : TotalSpace F V → N)
    (J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤) :
    Set (SobolevSection A volume p 1 × P) :=
  {q | ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ φ (TotalSpace.mk' F x (toSection q.1 x))) ∧
    IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth q.2)
      fun x ↦ φ (TotalSpace.mk' F x (toSection q.1 x))}

omit [FiniteDimensional ℝ E'] [CompleteSpace P] in
/-- Membership in the universal moduli space. -/
@[simp]
theorem mem_universalModuliSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : S → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {A : FiniteBundleAtlas ℂ S F V} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {φ : TotalSpace F V → N}
    {J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤}
    {q : SobolevSection A volume p 1 × P} :
    q ∈ universalModuliSpace A p φ J ↔
      ContMDiff 𝓘(ℝ, ℂ) I' ∞ (fun x ↦ φ (TotalSpace.mk' F x (toSection q.1 x))) ∧
        IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth q.2)
          fun x ↦ φ (TotalSpace.mk' F x (toSection q.1 x)) :=
  Iff.rfl

omit [FiniteDimensional ℝ E'] [CompleteSpace P] in
/-- **The base point of the universal moduli space.** If `φ` sends the zero section to a smooth
`J_{a₀}`-holomorphic curve `f` and the sections of class `W^{1,p}` have continuous representatives,
then `(0, a₀)` lies in the universal moduli space. -/
theorem zero_mem_universalModuliSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : S → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {A : FiniteBundleAtlas ℂ S F V} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hc : HasContinuousRepresentatives A volume p 1) {φ : TotalSpace F V → N}
    {J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤} {a₀ : P} {f : S → N}
    (hφ : ∀ x, φ (TotalSpace.mk' F x 0) = f x) (hf : ContMDiff 𝓘(ℝ, ℂ) I' ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold ℂ S) (J.freezeSmooth a₀) f) :
    ((0 : SobolevSection A volume p 1), a₀) ∈ universalModuliSpace A p φ J := by
  have h :
      (fun x ↦ φ (TotalSpace.mk' F x (toSection (0 : SobolevSection A volume p 1) x))) = f := by
    funext x
    rw [toSection_zero hc, Pi.zero_apply, hφ]
  rw [mem_universalModuliSpace, h]
  exact ⟨hf, hJ⟩

section Moduli

variable [I'.Boundaryless] [T2Space S] {J₀ : SmoothAlmostComplexStructure I' N}
  (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) J₀ u)
  {J : ContMDiffAlmostComplexStructureFamily I' N 𝓘(ℝ, P) P ⊤} {a₀ : P}
  (hJ : J.freezeSmooth a₀ = J₀)
  {A : FiniteBundleAtlas ℂ S G (J₀.pullbackComplexStructure u).Fiber}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
    (TotalSpace G (J₀.pullbackComplexStructure u).Fiber) (S × N) ∞}
  (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
  (h0 : ∀ x, TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x) ∈ Φ.source)
  (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x))).2 = u x)
  (hΦL : ∀ x (v : (J₀.pullbackComplexStructure u).Fiber x),
    (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
      (J₀.pullbackComplexStructure u).fiberEquiv x v)
  (hp : 2 < p) (hp_top : p ≠ ⊤)
  {Y : P → Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯}
  (hY : ∀ (b : P) (y : N) (v : TangentSpace I' y),
    HasDerivAt (F := E') (fun s : ℝ ↦ J.tangentEndomorphism (a₀ + s • b, y) v) (Y b y v) 0)

include hu hJ hproj h0 hΦu hΦL hp hp_top hY in
/-- The universal Cauchy–Riemann section, with the properties used below: it is smooth near
`(0, a₀)`, its zeros there are the points of the universal moduli space, and its derivative is
`D_u.coprod T` for the operator `T` which sends `b` to the class of the variation form of `Y b`. -/
private theorem exists_universalSection :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ (f : SobolevSection A volume p 1 × P → zeroOneSobolevSections A volume p 0)
      (T : P →L[ℝ] zeroOneSobolevSections A volume p 0),
      (∀ b, (T b : SobolevSection A.tangentHom volume p 0) =
        ofContMDiffSection A.tangentHom volume p 0 (structureVariationSection u J₀ G (Y b))) ∧
      HasFDerivAt f (((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G
        hu).sobolevL A (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
          volume p).coprod T) (0, a₀) ∧
      (∀ᶠ q in 𝓝 (0, a₀), ContDiffAt ℝ ∞ f q) ∧
      ∀ᶠ q in 𝓝 (0, a₀), f q = 0 ↔ q ∈ universalModuliSpace A p (fun z ↦ (Φ z).2) J := by
  subst hJ
  have := A.compactSpace
  have hp' : (finrank ℝ ℂ : ℝ≥0∞) < p := by simpa using hp
  -- The section and its zeros do not depend on a connection on `u^*TN`; choose one.
  obtain ⟨cov, hcov⟩ := CovariantDerivative.exists_contMDiffCovariantDerivative (I := 𝓘(ℝ, ℂ))
    (F := G) (V := ((J.freezeSmooth a₀).pullbackComplexStructure u).Fiber) (n := ⊤) (k := ∞)
    (by simp)
  have hO := setOfPred_forall_mk_toSection_mem_mem_nhds_zero (A := A) (μ := volume)
    (.of_finrank_lt hp') Φ.open_source h0
  refine ⟨fun q ↦ cauchyRiemannZeroOneMapChart (J.freezeSmooth q.2) cov hp' Φ q.1,
    fderiv ℝ (fun a ↦ cauchyRiemannZeroOneMapChart (J.freezeSmooth a) cov hp' Φ
      (0 : SobolevSection A volume p 1)) a₀, fun b ↦ ?_, ?_, ?_, ?_⟩
  · exact coe_fderiv_cauchyRiemannZeroOneMapChart_freezeSmooth_zero cov hproj h0 hΦu hΦL hp' hu
      (hY b)
  · exact hasFDerivAt_cauchyRiemannZeroOneMapChart_freezeSmooth_zero cov hproj h0 hΦu hΦL hp' hu
      hp_top
  · filter_upwards [(continuous_fst.tendsto
      ((0 : SobolevSection A volume p 1), a₀)).eventually hO] with q hq
    exact contDiffAt_cauchyRiemannZeroOneMapChart_freezeSmooth cov hp' J hproj hq q.2
  · exact eventually_cauchyRiemannZeroOneMapChart_freezeSmooth_eq_zero_iff_isPseudoholomorphic J cov
      hp' hproj h0 a₀ (fiberwiseDeriv_I_smul_of_eq_fiberEquiv hΦu hΦL)

variable (hT :
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu) volume p).range ⊔
      Submodule.span ℝ {w : zeroOneSobolevSections A volume p 0 | ∃ b,
        (w : SobolevSection A.tangentHom volume p 0) = ofContMDiffSection A.tangentHom volume p 0
          (structureVariationSection u J₀ G (Y b))} = ⊤)

include hJ hproj h0 hΦu hΦL hp hp_top hY hT in
/-- **The universal moduli space is a submanifold.** Let `u` be a pseudoholomorphic curve on a
closed Riemann surface `S` for the structure `J₀ = J_{a₀}` of a smooth family `J_a`, `a ∈ P`, of
almost complex structures on `N`, whose derivative at `a₀` in the direction `b` is `Y b`. Let
`2 < p < ∞`, and suppose that the universal linearized operator is onto: every `(0,1)`-form of class
`L^p` along `u` is `D_u w` plus a variation form `½ Y b(u) ∘ du ∘ j`. Let `Φ (x, v) = (x, φ_x v)` be
a fibrewise chart from `u^*(TN, J₀)` to `S × N` with `φ_x 0 = u x` and `dφ_x(0) = id`.

Then a chart of the Banach space `W^{1,p}(S, u^*TN) × P` around `(0, a₀)`, smooth together with its
inverse, flattens the set of the pairs `(ξ, a)` for which `x ↦ φ_x (ξ x)` is a smooth
`J_a`-holomorphic curve onto the kernel of the universal linearized operator
`(w, b) ↦ D_u w + ½ Y b(u) ∘ du ∘ j`. -/
theorem exists_isSliceChart_universalModuliSpace :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ T : P →L[ℝ] zeroOneSobolevSections A volume p 0,
      (∀ b, (T b : SobolevSection A.tangentHom volume p 0) =
        ofContMDiffSection A.tangentHom volume p 0 (structureVariationSection u J₀ G (Y b))) ∧
      ∃ e : OpenPartialHomeomorph (SobolevSection A volume p 1 × P)
          (SobolevSection A volume p 1 × P),
        (0, a₀) ∈ e.source ∧
        (∀ q ∈ e.source, ∀ x, TotalSpace.mk' G x (toSection q.1 x) ∈ Φ.source) ∧
        ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
        IsSliceChart e ((((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G
          hu).sobolevL A (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
            volume p).coprod T).ker : Set (SobolevSection A volume p 1 × P))
          (universalModuliSpace A p (fun z ↦ (Φ z).2) J) := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  have hp' : (finrank ℝ ℂ : ℝ≥0∞) < p := by simpa using hp
  obtain ⟨f, T, hTY, hf, hfs, hf0⟩ :=
    exists_universalSection (A := A) hu hJ hproj h0 hΦu hΦL hp hp_top hY
  refine ⟨T, hTY, (IsRealCauchyRiemannOperator.isFredholm_sobolevL A _ _
    (ENNReal.one_lt_two.trans hp) hp_top).exists_isSliceChart_ker_coprod (by simp) hf hfs
      (Submodule.sup_range_eq_top_of_sup_span_eq_top (h := hT) (by
        rintro _ ⟨b, hb⟩
        exact ⟨b, Subtype.ext ((hTY b).trans hb.symm)⟩)) ((continuous_fst.tendsto
        ((0 : SobolevSection A volume p 1), a₀)).eventually
          (setOfPred_forall_mk_toSection_mem_mem_nhds_zero (.of_finrank_lt hp') Φ.open_source h0))
      hf0⟩

include hJ hproj h0 hΦu hΦL hp hp_top hY hT in
omit [CompleteSpace P] in
/-- **The universal moduli space of a finite-dimensional family.** In the setting of
`TauCeti.SobolevSection.exists_isSliceChart_universalModuliSpace`, let the parameter space `P` be
finite-dimensional. Then the universal moduli space is near `(0, a₀)` a smooth embedded
submanifold of `W^{1,p}(S, u^*TN) × P` of dimension `index D_u + dim P`. -/
theorem exists_isEmbeddedSubmanifoldAt_universalModuliSpace [FiniteDimensional ℝ P] :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ k : ℕ, (k : ℤ) =
        ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
          (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
            volume p).index +
        finrank ℝ P ∧
      IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1 × P) ∞ k
        (universalModuliSpace A p (fun z ↦ (Φ z).2) J) (0, a₀) := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  obtain ⟨f, T, hTY, hf, hfs, hf0⟩ :=
    exists_universalSection (A := A) hu hJ hproj h0 hΦu hΦL hp hp_top hY
  exact (IsRealCauchyRiemannOperator.isFredholm_sobolevL A _ _ (ENNReal.one_lt_two.trans hp)
    hp_top).exists_isEmbeddedSubmanifoldAt_of_finiteDimensional (by simp) hf hfs
      (Submodule.sup_range_eq_top_of_sup_span_eq_top (h := hT) (by
        rintro _ ⟨b, hb⟩
        exact ⟨b, Subtype.ext ((hTY b).trans hb.symm)⟩)) hf0

include hJ hproj h0 hΦu hΦL hp hp_top hY hT in
/-- **Generic regularity near a curve.** In the setting of
`TauCeti.SobolevSection.exists_isSliceChart_universalModuliSpace`, there is a nowhere dense set
`Θ ⊆ P` of parameters such that the following holds for all pairs `(ξ, a)` close enough to
`(0, a₀)` for which `x ↦ φ_x (ξ x)` is a smooth `J_a`-holomorphic curve and `a ∉ Θ`. The set of
all the sections `η` giving smooth `J_a`-holomorphic curves, for this same `a`, is near `ξ` a smooth
embedded submanifold of `W^{1,p}(S, u^*TN)` of dimension the Fredholm index of `D_u`. So for
generic `a` near `a₀` the `J_a`-holomorphic curves near `u` form a manifold of the expected
dimension. -/
theorem exists_isNowhereDense_eventually_isEmbeddedSubmanifoldAt_universalModuliSpace :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ Θ : Set P, IsNowhereDense Θ ∧ ∀ᶠ q in 𝓝 ((0 : SobolevSection A volume p 1), a₀),
      q ∈ universalModuliSpace A p (fun z ↦ (Φ z).2) J → q.2 ∉ Θ →
        ∃ k : ℕ, (k : ℤ) =
            ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
              (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
                volume p).index ∧
          IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1) ∞ k
            {η | (η, q.2) ∈ universalModuliSpace A p (fun z ↦ (Φ z).2) J} q.1 := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  obtain ⟨f, T, hTY, hf, hfs, hf0⟩ :=
    exists_universalSection (A := A) hu hJ hproj h0 hΦu hΦL hp hp_top hY
  have hmem := zero_mem_universalModuliSpace (A := A) (.of_finrank_lt (by simpa using hp))
    (φ := fun z ↦ (Φ z).2) (J := J) hΦu u.contMDiff (hJ ▸ hu)
  exact (IsRealCauchyRiemannOperator.isFredholm_sobolevL A _ _ (ENNReal.one_lt_two.trans hp)
    hp_top).exists_isNowhereDense_eventually_isEmbeddedSubmanifoldAt (by exact_mod_cast le_top) hf
      hfs (Submodule.sup_range_eq_top_of_sup_span_eq_top (h := hT) (by
        rintro _ ⟨b, hb⟩
        exact ⟨b, Subtype.ext ((hTY b).trans hb.symm)⟩)) hmem hf0

end Moduli

/-! ### Finitely many variations of the almost complex structure -/

section Variations

variable [I'.Boundaryless] [T2Space S] {J₀ : SmoothAlmostComplexStructure I' N}
  (hu : IsPseudoholomorphic (ofComplexManifold ℂ S) J₀ u)
  {A : FiniteBundleAtlas ℂ S G (J₀.pullbackComplexStructure u).Fiber}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp_top : p ≠ ⊤)

include hp hp_top in
/-- If the variation forms of `J₀` with values in `C` supported in `U` and the range of `D_u` span
the `(0,1)`-forms, then finitely many of these variations suffice. -/
private theorem exists_variations_range_sup_span_eq_top
    {C : (y : N) → Submodule ℝ (Module.End ℝ (TangentSpace I' y))} {U : Set N}
    (hC : ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu) volume p).range ⊔
        Submodule.span ℝ (structureVariationsIn u J₀ A p C U) = ⊤) :
    ∃ (n : ℕ)
      (Y : Fin n → Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧
        ∀ y, (Y i y : Module.End ℝ (TangentSpace I' y)) ∈ C y) ∧
      ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu) volume p).range ⊔
        Submodule.span ℝ {w : zeroOneSobolevSections A volume p 0 | ∃ b : Fin n → ℝ,
          (w : SobolevSection A.tangentHom volume p 0) = ofContMDiffSection A.tangentHom volume p 0
            (structureVariationSection u J₀ G (∑ i, b i • Y i))} = ⊤ := by
  let : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
  have := (IsRealCauchyRiemannOperator.isFredholm_sobolevL (p := p) A
    (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu)
    (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
    (ENNReal.one_lt_two.trans hp) hp_top).finite_coker
  obtain ⟨n, v, hvC, hv⟩ := Submodule.exists_fin_sup_span_range_eq_top hC
  choose Z hZc hZU hZC hZ using fun i ↦ mem_structureVariationsIn.1 (hvC i)
  refine ⟨n, Z, fun i ↦ ⟨hZc i, hZU i, hZC i⟩, ?_⟩
  refine top_le_iff.1 (hv.ge.trans (sup_le_sup_left (Submodule.span_mono
    (Set.range_subset_iff.2 fun i ↦ ?_)) _))
  refine ⟨Pi.single i 1, (hZ i).trans ?_⟩
  have h : ∑ l, (Pi.single i 1 : Fin n → ℝ) l • Z l = Z i :=
    (Fintype.linearCombination_apply_single ℝ (v := Z) i 1).trans (one_smul ℝ _)
  exact congrArg (fun Y ↦ ofContMDiffSection A.tangentHom volume p 0
    (structureVariationSection u J₀ G Y)) h.symm

include hp hp_top in
/-- **Generic regularity after varying `J` in finitely many directions.** Let `u` be a
`J₀`-holomorphic curve on a closed Riemann surface and `2 < p < ∞`. Suppose that the `(0,1)`-forms
of class `L^p` along `u` are spanned by the range of `D_u` and the variation forms `½ Y(u) ∘ du ∘ j`
of the smooth variations `Y` of `J₀` with compact support in `U` and with values in subspaces `C y`
of the tangent spaces to the complex structures.

Then there are finitely many such variations `Y₁, …, Yₙ` with the following properties. Let
`J_t = exp(½ J₀ Y_t) J₀ exp(-½ J₀ Y_t)`, `Y_t = ∑ᵢ tᵢ Yᵢ`, `t ∈ ℝⁿ`, be the family through `J₀` in
the directions `Yᵢ` (`TauCeti.SmoothAlmostComplexStructure.expVariationFamily`), and let
`Φ (x, v) = (x, φ_x v)` be a fibrewise chart from `u^*(TN, J₀)` to `S × N` with `φ_x 0 = u x` and
`dφ_x(0) = id`.

* The set of the pairs `(ξ, t)` for which `x ↦ φ_x (ξ x)` is a smooth `J_t`-holomorphic curve is
  near `(0, 0)` a smooth submanifold of `W^{1,p}(S, u^*TN) × ℝⁿ` of dimension `index D_u + n`.
* For `t` outside a nowhere dense subset of `ℝⁿ`, the set of the `ξ` giving smooth
  `J_t`-holomorphic curves is a smooth submanifold of `W^{1,p}(S, u^*TN)` of dimension `index D_u`
  near each of its points `ξ` for which `(ξ, t)` is close enough to `(0, 0)`. -/
theorem exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace
    {C : (y : N) → Submodule ℝ (Module.End ℝ (TangentSpace I' y))} {U : Set N}
    (hCJ : ∀ y, C y ≤ (J₀.almostComplexStructureAt y).tangentSpace)
    (hC : ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
      (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu) volume p).range ⊔
        Submodule.span ℝ (structureVariationsIn u J₀ A p C U) = ⊤)
    {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
      (TotalSpace G (J₀.pullbackComplexStructure u).Fiber) (S × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x) ∈ Φ.source)
    (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x))).2 = u x)
    (hΦL : ∀ x (v : (J₀.pullbackComplexStructure u).Fiber x),
      (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
        (J₀.pullbackComplexStructure u).fiberEquiv x v) :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ (n : ℕ)
      (Y : Fin n → Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧
        ∀ y, (Y i y : Module.End ℝ (TangentSpace I' y)) ∈ C y) ∧
      (∃ k : ℕ, (k : ℤ) =
          ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
            (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
              volume p).index + n ∧
        IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1 × (Fin n → ℝ)) ∞ k
          (universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y)) (0, 0)) ∧
      ∃ Θ : Set (Fin n → ℝ), IsNowhereDense Θ ∧
        ∀ᶠ q in 𝓝 ((0 : SobolevSection A volume p 1), (0 : Fin n → ℝ)),
          q ∈ universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y) → q.2 ∉ Θ →
            ∃ k : ℕ, (k : ℤ) =
                ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
                  (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
                    volume p).index ∧
              IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1) ∞ k
                {η | (η, q.2) ∈
                  universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y)}
                q.1 := by
  obtain ⟨n, Y, hYU, hY⟩ := exists_variations_range_sup_span_eq_top hu hp hp_top hC
  have hd (b : Fin n → ℝ) (y : N) (v : TangentSpace I' y) :
      HasDerivAt (F := E') (fun s : ℝ ↦ (J₀.expVariationFamily Y).tangentEndomorphism
        (0 + s • b, y) v) ((∑ i, b i • Y i : Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦
          TangentSpace I' y →L[ℝ] TangentSpace I' y⟯) y v) 0 := by
    have h := hasDerivAt_expVariationFamily (fun i x ↦ hCJ x ((hYU i).2.2 x)) b y v
    have hsum : (∑ i, b i • Y i : Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦
        TangentSpace I' y →L[ℝ] TangentSpace I' y⟯) y = ∑ i, b i • Y i y := by
      simp [ContMDiffSection.coe_sum]
    rw [hsum]
    refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    beta_reduce
    rw [zero_add]
  refine ⟨n, Y, hYU, ?_,
    exists_isNowhereDense_eventually_isEmbeddedSubmanifoldAt_universalModuliSpace hu
      (J₀.freezeSmooth_expVariationFamily_zero Y) hproj h0 hΦu hΦL hp hp_top hd hY⟩
  simpa only [finrank_fin_fun] using exists_isEmbeddedSubmanifoldAt_universalModuliSpace hu
    (J₀.freezeSmooth_expVariationFamily_zero Y) hproj h0 hΦu hΦL hp hp_top hd hY

section Simple

omit [T2Space S] in
/-- A compact Riemann surface carries a smooth Riemannian metric for which its complex structure is
an isometry. Installed together with the Borel σ-algebra, it supplies the auxiliary data on `S` of
the spanning theorems for the variation forms, none of which appear in the conclusions below. -/
private theorem of_forall_compatibleMetric [T2Space S] [CompactSpace S] {Q : Prop}
    (h : ∀ [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
      [MeasurableSpace S] [BorelSpace S],
      (∀ z (v w : TangentSpace 𝓘(ℝ, ℂ) z),
        ⟪ofComplexManifold ℂ S z v, ofComplexManifold ℂ S z w⟫ = ⟪v, w⟫) → Q) : Q := by
  obtain ⟨g, hg⟩ := (ofComplexManifold ℂ S).exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let _ : RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    instIsContMDiffRiemannianBundle g
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  exact h hg

variable [T2Space N] [ConnectedSpace S]
  (hui : IsSomewhereInjective 𝓘(ℝ, ℂ) I' u) {U : Set N} (hU : IsOpen U) {z₀ : S} (hz₀ : u z₀ ∈ U)

section Metric

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]

include hp hp_top hui hU hz₀ in
/-- **The universal moduli space near a simple curve.** Let `u` be a somewhere injective
`J₀`-holomorphic curve on a closed connected Riemann surface `S`, let `U ⊆ N` be an open set meeting
the image of `u`, and let `2 < p < ∞`. Then there are finitely many smooth variations `Y₁, …, Yₙ` of
`J₀` with compact support in `U` such that, for the family `J_t`, `t ∈ ℝⁿ`, of almost complex
structures through `J₀` in the directions `Yᵢ`, all of which agree with `J₀` off `U`
(`TauCeti.SmoothAlmostComplexStructure.freezeSmooth_expVariationFamily_apply_of_sum_eq_zero`):

* near `(u, 0)`, the pairs of a parameter `t` and a smooth `J_t`-holomorphic curve form a smooth
  manifold of dimension `index D_u + n`;
* for `t` close to `0` and outside a nowhere dense subset of `ℝⁿ`, the smooth `J_t`-holomorphic
  curves near `u` form a smooth manifold of dimension `index D_u`.

The curves are written as `x ↦ φ_x (ξ x)` for sections `ξ` of `u^*TN` of class `W^{1,p}`, in any
fibrewise chart `Φ (x, v) = (x, φ_x v)` with `φ_x 0 = u x` and `dφ_x(0) = id`, for instance the
exponential map along `u` (`TauCeti.SmoothAlmostComplexStructure.pullbackExpGraphTube`). The smooth
metric on `N` is auxiliary: the conclusion does not involve it. -/
theorem exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace_of_isSomewhereInjective
    {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
      (TotalSpace G (J₀.pullbackComplexStructure u).Fiber) (S × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x) ∈ Φ.source)
    (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x))).2 = u x)
    (hΦL : ∀ x (v : (J₀.pullbackComplexStructure u).Fiber x),
      (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
        (J₀.pullbackComplexStructure u).fiberEquiv x v) :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ (n : ℕ)
      (Y : Fin n → Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧
        ∀ y, (Y i y : Module.End ℝ (TangentSpace I' y)) ∈
          (J₀.almostComplexStructureAt y).tangentSpace) ∧
      (∃ k : ℕ, (k : ℤ) =
          ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
            (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
              volume p).index + n ∧
        IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1 × (Fin n → ℝ)) ∞ k
          (universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y)) (0, 0)) ∧
      ∃ Θ : Set (Fin n → ℝ), IsNowhereDense Θ ∧
        ∀ᶠ q in 𝓝 ((0 : SobolevSection A volume p 1), (0 : Fin n → ℝ)),
          q ∈ universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y) → q.2 ∉ Θ →
            ∃ k : ℕ, (k : ℤ) =
                ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
                  (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
                    volume p).index ∧
              IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1) ∞ k
                {η | (η, q.2) ∈
                  universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y)}
                q.1 := by
  have := A.compactSpace
  exact of_forall_compatibleMetric fun hj ↦
    exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace hu hp hp_top (fun _ ↦ le_rfl)
      (by
        rw [← structureVariations_eq_structureVariationsIn]
        exact range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top
          (ENNReal.one_lt_two.trans hp) hp_top hj hu hui hU hz₀)
      hproj h0 hΦu hΦL

end Metric

include hp hp_top hui hU hz₀ in
/-- **The universal moduli space near a simple curve, for compatible almost complex structures.** In
the setting of
`exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace_of_isSomewhereInjective`, let `J₀`
be compatible with a two-form `σ`. Then the variations `Yᵢ` can be chosen compatible with `σ` at
every point, so that all the structures `J_t` of the family are compatible with `σ`. No metric on
`N` is needed: `σ` and `J₀` define one. -/
theorem exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace_of_compatible
    {σ : SmoothTwoForm I' N} (hσ : σ.Compatible J₀)
    {Φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod I')
      (TotalSpace G (J₀.pullbackComplexStructure u).Fiber) (S × N) ∞}
    (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj)
    (h0 : ∀ x, TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x) ∈ Φ.source)
    (hΦu : ∀ x, (Φ (TotalSpace.mk' G x (0 : (J₀.pullbackComplexStructure u).Fiber x))).2 = u x)
    (hΦL : ∀ x (v : (J₀.pullbackComplexStructure u).Fiber x),
      (fiberwiseDeriv 𝓘(ℝ, ℂ) I' Φ (TotalSpace.mk' G x 0) v : E') =
        (J₀.pullbackComplexStructure u).fiberEquiv x v) :
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ∃ (n : ℕ)
      (Y : Fin n → Cₛ^∞⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧
        ∀ y, (Y i y : Module.End ℝ (TangentSpace I' y)) ∈
          (hσ.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
            (J₀.almostComplexStructureAt y)) ∧
      (∀ t, σ.Compatible ((J₀.expVariationFamily Y).freezeSmooth t)) ∧
      (∃ k : ℕ, (k : ℤ) =
          ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
            (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
              volume p).index + n ∧
        IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1 × (Fin n → ℝ)) ∞ k
          (universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y)) (0, 0)) ∧
      ∃ Θ : Set (Fin n → ℝ), IsNowhereDense Θ ∧
        ∀ᶠ q in 𝓝 ((0 : SobolevSection A volume p 1), (0 : Fin n → ℝ)),
          q ∈ universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y) → q.2 ∉ Θ →
            ∃ k : ℕ, (k : ℤ) =
                ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator u J₀ G hu).sobolevL A
                  (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator u J₀ G hu)
                    volume p).index ∧
              IsEmbeddedSubmanifoldAt 𝓘(ℝ, SobolevSection A volume p 1) ∞ k
                {η | (η, q.2) ∈
                  universalModuliSpace A p (fun z ↦ (Φ z).2) (J₀.expVariationFamily Y)}
                q.1 := by
  have := A.compactSpace
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨hσ.metric.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.metric
  obtain ⟨n, Y, hY, h⟩ := of_forall_compatibleMetric fun hj ↦
    exists_variations_isEmbeddedSubmanifoldAt_universalModuliSpace (A := A) hu hp hp_top
      (fun _ ↦ SymplecticForm.compatibleTangentSpace_le_tangentSpace)
      (by
        rw [← compatibleStructureVariations_eq_structureVariationsIn (hσ := hσ.isNondegenerate)]
        exact
        range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_eq_top
          hσ.isNondegenerate hσ.invariant (ENNReal.one_lt_two.trans hp) hp_top hj hu hui hU
          (fun z _ ↦ (hσ.isNondegenerate.compatible_iff.1 hσ (u z)).tames) hz₀)
      hproj h0 hΦu hΦL
  exact ⟨n, Y, hY, fun t ↦ hσ.freezeSmooth_expVariationFamily (fun i x ↦ (hY i).2.2 x) t, h⟩

end Simple

end Variations

end SobolevSection

end TauCeti
