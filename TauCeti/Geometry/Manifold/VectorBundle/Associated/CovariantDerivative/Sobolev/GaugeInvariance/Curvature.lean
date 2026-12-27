/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CoulombGauge
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.GaugeExponential
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.InfinitesimalAction
import TauCeti.Analysis.Normed.Operator.AffineExponential
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff.Section
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.SobolevCoefficient
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# The curvature of a Sobolev connection under Sobolev gauge transformations

Let `P` be a principal `G`-bundle over a compact manifold `M` of dimension `n`, `Θ` a smooth
connection form on `P` and `n < 2 s`. The connections of class `H^s` on `P` are the `Θ + a` for `a`
in the `H^s` one-forms with values in `ad P`. Their curvature
`F_Θ + d_Θ a + ½ [a ∧ a]` is `TauCeti.AssociatedBundle.sobolevCurvature`, and `ξ ∈ H^(s + 1)(ad P)`
acts on them by the gauge transformation `CovariantDerivative.sobolevGaugeExp`, the time-one flow
of `a ↦ ∇_a ξ`.

This file proves that vanishing of the curvature is invariant under these gauge transformations.
More generally, so is the equation that the curvature is a given smooth tensorial two-form `ζ` with
central values, as satisfied by the projectively flat connections.

## Main results

* `TauCeti.AssociatedBundle.sobolevCurvature_sobolevGaugeExp_eq_iff`: `Θ + exp(ξ) · a` has the
  central curvature `ζ` if and only if `Θ + a` does.
* `TauCeti.AssociatedBundle.sobolevCurvature_sobolevGaugeExp_eq_zero_iff`: `Θ + exp(ξ) · a` is
  weakly flat if and only if `Θ + a` is.
* `TauCeti.AssociatedBundle.inclusion_sobolevCurvature`: the curvature does not depend on the
  Sobolev order in which it is taken.
* `TauCeti.AssociatedBundle.sobolevCurvature_sub_ofContMDiffSection`: nor does it depend on the
  smooth connection form `Θ` relative to which connections of class `H^s` are described.

## Implementation notes

The gauge transformation is not available as a Sobolev section of the bundle of groups, so the
curvature of `Θ + exp(ξ) · a` is not computed as `Ad(exp ξ) F`. The infinitesimal covariance
`d_a (∇_a ξ) = [F_a, ξ]` holds on smooth data
(`TauCeti.PrincipalBundle.adCovariantExtDeriv_adCovariantDeriv`). The bracket of `F_a ∈ H^(s - 1)`
with `ξ` is moved to the test section, on which the adjoint of `ad ξ` acts boundedly in
`H^(s + 1)`, so that the identity extends to `H^s` by density. Along the flow, the functional
`w ↦ ⟨F_a - ζ, w⟩` then solves a linear differential equation in the dual of `H^(s + 1)`, so it
vanishes at all times if it does so once.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 and §4.2 (gauge transformations of Sobolev connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm
  SmoothBundleForm.normedAddCommGroupFormToForm SmoothBundleForm.normedSpaceFormToForm

/-- Addition of continuous linear maps is continuous. This shortcut is needed for the module
structure on fibrewise bilinear maps, the search for which otherwise exceeds its limit. -/
local instance continuousAddContinuousLinearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] : ContinuousAdd (V →L[ℝ] W) :=
  IsTopologicalAddGroup.toContinuousAdd

/-! ### The curvature along a flow -/

section Abstract

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : Z →L[ℝ] W →L[ℝ] ℝ} {d : Y →L[ℝ] Z} {q : Y →L[ℝ] Y →L[ℝ] Z} {Ω ζ : Z}

/-- The derivative of a quadratic map is half the difference of its values at `a + v` and
`a - v`. -/
private theorem two_smul_deriv_eq (a v : Y) :
    (2 : ℝ) • (d v + q v a + q a v) =
      (Ω + d (a + v) + q (a + v) (a + v)) - (Ω + d (a - v) + q (a - v) (a - v)) := by
  simp only [map_add, map_sub, add_apply, sub_apply]
  module

/-- The infinitesimal gauge covariance of the curvature extends from dense sets. -/
private theorem covariance_of_denseRange {N : Y → X →L[ℝ] Y} (hN : Continuous N)
    {R : X →L[ℝ] W →L[ℝ] W} {σ τ υ : Type*} {iX : σ → X} {iY : τ → Y} {iW : υ → W}
    (hiX : DenseRange iX) (hiY : DenseRange iY) (hiW : DenseRange iW)
    (h : ∀ α φ ψ, p (d (N (iY α) (iX φ)) + q (N (iY α) (iX φ)) (iY α) +
        q (iY α) (N (iY α) (iX φ))) (iW ψ) =
      -p (Ω + d (iY α) + q (iY α) (iY α)) (R (iX φ) (iW ψ))) (a : Y) (ξ : X) (w : W) :
    p (d (N a ξ) + q (N a ξ) a + q a (N a ξ)) w = -p (Ω + d a + q a a) (R ξ w) := by
  refine hiY.induction_on (p := fun a ↦ p (d (N a ξ) + q (N a ξ) a + q a (N a ξ)) w =
    -p (Ω + d a + q a a) (R ξ w)) a (isClosed_eq (by fun_prop) (by fun_prop)) fun α ↦ ?_
  refine hiX.induction_on (p := fun ξ ↦ p (d (N (iY α) ξ) + q (N (iY α) ξ) (iY α) +
    q (iY α) (N (iY α) ξ)) w = -p (Ω + d (iY α) + q (iY α) (iY α)) (R ξ w)) ξ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  exact hiW.induction_on (p := fun w ↦ p (d (N (iY α) (iX φ)) + q (N (iY α) (iX φ)) (iY α) +
    q (iY α) (N (iY α) (iX φ))) w = -p (Ω + d (iY α) + q (iY α) (iY α)) (R (iX φ) w)) w
    (isClosed_eq (by fun_prop) (by fun_prop)) (h α φ)

/-- Let `F(a) = Ω + d a + q (a, a)` and let `a` be a curve along which `F(a)' = -R* F(a)` in the
weak sense. If `R* ζ = 0` and `F(a) = ζ` weakly at one time, then so it is at all times. -/
private theorem curvature_sub_eq_zero_of_hasDerivAt {a a' : ℝ → Y}
    (ha : ∀ t, HasDerivAt a (a' t) t) {R : W →L[ℝ] W}
    (hR : ∀ t w, p (d (a' t) + q (a' t) (a t) + q (a t) (a' t)) w =
      -p (Ω + d (a t) + q (a t) (a t)) (R w))
    (hζ : ∀ w, p ζ (R w) = 0) {t₀ : ℝ} (h₀ : p (Ω + d (a t₀) + q (a t₀) (a t₀) - ζ) = 0) (t : ℝ) :
    p (Ω + d (a t) + q (a t) (a t) - ζ) = 0 := by
  refine ContinuousLinearMap.eq_zero_of_hasDerivAt
    (T := -(ContinuousLinearMap.compL ℝ W W ℝ).flip R)
    (y := fun t ↦ p (Ω + d (a t) + q (a t) (a t) - ζ)) (fun t ↦ ?_) h₀ t
  have hq : HasDerivAt (fun t ↦ q (a t) (a t)) (q (a' t) (a t) + q (a t) (a' t)) t :=
    (q.hasFDerivAt.comp_hasDerivAt t (ha t)).clm_apply (ha t)
  have hF := (((d.hasFDerivAt.comp_hasDerivAt t (ha t)).const_add Ω).add hq).sub_const ζ
  refine (p.hasFDerivAt.comp_hasDerivAt t hF).congr_deriv (ContinuousLinearMap.ext fun w ↦ ?_)
  -- Unfold the applications of the composites of bounded operators.
  change p (d (a' t) + (q (a' t) (a t) + q (a t) (a' t))) w =
    -p (Ω + d (a t) + q (a t) (a t) - ζ) (R w)
  rw [← add_assoc, hR, map_sub, sub_apply, hζ, sub_zero]

private theorem apply_apply_eq_zero_of_denseRange {p₀ : W →L[ℝ] ℝ} {R : X →L[ℝ] W →L[ℝ] W}
    {σ υ : Type*} {iX : σ → X} {iW : υ → W} (hiX : DenseRange iX) (hiW : DenseRange iW)
    (h : ∀ φ ψ, p₀ (R (iX φ) (iW ψ)) = 0) (ξ : X) (w : W) : p₀ (R ξ w) = 0 :=
  hiX.induction_on (p := fun ξ ↦ p₀ (R ξ w) = 0) ξ (isClosed_eq (by fun_prop) (by fun_prop))
    fun φ ↦ hiW.induction_on (p := fun w ↦ p₀ (R (iX φ) w) = 0) w
      (isClosed_eq (by fun_prop) (by fun_prop)) (h φ)

private theorem denseRange_comp_of_surjective {X : Type*} [TopologicalSpace X] {σ τ : Type*}
    {i : σ → X} {j : τ → σ} (hi : DenseRange i) (hj : Function.Surjective j) :
    DenseRange fun x ↦ i (j x) := by
  rw [DenseRange, show Set.range (fun x ↦ i (j x)) = Set.range i from hj.range_comp i]
  exact hi

end Abstract

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Smooth data -/

omit [T2Space M] in
/-- The curvature of `Θ + (η + v)` expanded at the connection form `Θ + η`. -/
private theorem adCurvature_add_add (hΘ : IsConnectionForm Θ) (η v : adTensorialForms G P I₀ IG 1) :
    adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (η + v).property)) =
      adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) +
        adCovariantExtDeriv hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) v +
          (2⁻¹ : ℝ) • adBracket hβ v v := by
  have h := adCurvature_add_smul hβ
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) v 1
  simp only [one_smul, one_pow, one_div] at h
  refine Eq.trans (Subtype.ext ?_) h
  simp only [coe_adCurvature, Submodule.coe_add, add_assoc]

omit [T2Space M] in
/-- The difference of the curvatures of `Θ + (η + v)` and `Θ + (η - v)` is `2 d_{Θ + η} v`. -/
private theorem adCurvature_add_sub_adCurvature_sub (hΘ : IsConnectionForm Θ)
    (η v : adTensorialForms G P I₀ IG 1) :
    adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (η + v).property)) -
        adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 (η - v).property)) =
      (2 : ℝ) • adCovariantExtDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) v := by
  have h := adCurvature_add_add hβ hΘ η (-v)
  simp only [← sub_eq_add_neg] at h
  rw [h, adCurvature_add_add hβ hΘ η v]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  module

variable [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P)
  𝓘(ℝ, CoordinateSpace n)]

omit [IG.Boundaryless] in
/-- The `ad P`-valued form of the bracket `[F ∧ -ξ]` with a zero-form has the values `⁅ξ, F⁆`. -/
private theorem adTensorialFormsEquivAdjointBundleForms_adBracket_neg
    (F : adTensorialForms G P I₀ IG 2) (ξ : adTensorialForms G P I₀ IG 0) (x : M) :
    (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2
        (adBracket hβ F (-ξ))).toContMDiffSection x =
      mapCoeffSection 2 (AdjointBundle.lieSection IG G P I₀) x
        (adTensorialZeroFormsEquivSection ξ x)
        ((adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 F).toContMDiffSection x) := by
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  rw [mapCoeffSection_apply_apply, AdjointBundle.lieSection_apply_apply, toContMDiffSection_apply,
    toContMDiffSection_apply, coe_adTensorialFormsEquivAdjointBundleForms,
    coe_adTensorialFormsEquivAdjointBundleForms, adjointBundleForm_apply, adjointBundleForm_apply,
    adTensorialZeroFormsEquivSection_apply_eq_mk ξ ((trivializationAt G P x).symm x 1),
    AdjointBundle.lie_mk, coe_adBracket]
  refine congrArg (mk G _) <| (congrArg AdjointModule.of <|
    (SmoothForm.wedgeWith_apply_zero_right β _ _ _ _).trans ?_).trans (AdjointModule.of_lie _ _)
  exact (map_neg (β _) _).trans <| (Lie.skew_of_eq_lie hβ _ _).symm.trans (hβ _ _)

omit [IG.Boundaryless] [T2Space M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
private theorem adBracket_eq_zero {ζ : adTensorialForms G P I₀ IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0)
    (ξ : adTensorialForms G P I₀ IG 0) :
    adBracket hβ ζ ξ = 0 := by
  refine Subtype.ext (SmoothBundleForm.ext fun x v ↦ ?_)
  rw [coe_adBracket]
  exact (SmoothForm.wedgeWith_apply_zero_right β _ _ x v).trans (hζ x v _)

/-! ### Sobolev data -/

variable [CompactSpace M] (hΘ : IsConnectionForm Θ)
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
      →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ}

/-- The linear part `a ↦ d_Θ a` of the curvature. -/
private def curvLin (ht : t + 1 ≤ s) : B.sobolevSpace s →L[ℝ] C.sobolevSpace t :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  (covariantDerivative (F := AdjointModule IG G) Θ).sobolevExteriorCovDerivCLM B C ht

/-- The quadratic part `(a, b) ↦ ½ [a ∧ b]` of the curvature. -/
private def curvQuad (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t ≤ s) :
    B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] C.sobolevSpace t :=
  (ContinuousLinearMap.compL ℝ _ _ _ (C.inclusion ht)) ∘L B.sobolevBilinOfFinrankLtTwoMulL B C
    (wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P I₀)) hs

/-- The Sobolev class of the `ad P`-valued one-form of a tensorial one-form. -/
private def oneFormL (s : ℝ) : adTensorialForms G P I₀ IG 1 →ₗ[ℝ] B.sobolevSpace s :=
  B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap

/-- The Sobolev class of the `ad P`-valued two-form of a tensorial two-form. -/
private def twoFormL (t : ℝ) : adTensorialForms G P I₀ IG 2 →ₗ[ℝ] C.sobolevSpace t :=
  C.ofContMDiffSection t ∘ₗ
    (toContMDiffSectionEquiv I₀ (AdjointModule IG G) (AdjointBundle IG G P) 2).toLinearMap ∘ₗ
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2).toLinearMap

omit [IG.Boundaryless] in
private theorem twoFormL_apply (t : ℝ) (ζ : adTensorialForms G P I₀ IG 2) :
    twoFormL C t ζ = C.ofContMDiffSection t
      (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection :=
  congrArg (C.ofContMDiffSection t) (toContMDiffSectionEquiv_apply _)

private theorem sobolevCurvature_eq (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s)
    (ht' : t ≤ s) (a : B.sobolevSpace s) :
    sobolevCurvature hβ hΘ B C hs ht a =
      twoFormL C t (adCurvature hβ hΘ) + curvLin hΘ B C ht a + curvQuad B C hs ht' a a := by
  rw [sobolevCurvature_def, CovariantDerivative.sobolevCurvature_def, twoFormL_apply]
  rfl

private theorem sobolevCurvature_oneFormL (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) (η : adTensorialForms G P I₀ IG 1) :
    sobolevCurvature hβ hΘ B C hs ht (oneFormL B s η) = twoFormL C t
      (adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))) :=
  (sobolevCurvature_ofContMDiffSection hβ hΘ B C hs ht η).trans (twoFormL_apply C t _).symm

/-- The derivative of the curvature at a smooth connection form `Θ + η` is `d_{Θ + η}`. -/
private theorem curvLin_add_curvQuad_oneFormL
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) (ht' : t ≤ s)
    (η v : adTensorialForms G P I₀ IG 1) :
    curvLin hΘ B C ht (oneFormL B s v) + curvQuad B C hs ht' (oneFormL B s v) (oneFormL B s η) +
        curvQuad B C hs ht' (oneFormL B s η) (oneFormL B s v) =
      twoFormL C t (adCovariantExtDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) v) := by
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  refine (two_smul_deriv_eq (Ω := twoFormL C t (adCurvature hβ hΘ)) _ _).trans ?_
  rw [← sobolevCurvature_eq hβ hΘ, ← sobolevCurvature_eq hβ hΘ, ← LinearMap.map_add,
    ← LinearMap.map_sub,
    sobolevCurvature_oneFormL, sobolevCurvature_oneFormL, ← LinearMap.map_sub,
    adCurvature_add_sub_adCurvature_sub hβ hΘ, LinearMap.map_smul]

/-- The operator `ξ ↦ ∇_a ξ` giving the velocity of the gauge action of `ξ` at `a`. -/
private def velocity (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (a : B.sobolevSpace s) :
    A.sobolevSpace (s + 1) →L[ℝ] B.sobolevSpace s :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  (covariantDerivative (F := AdjointModule IG G) Θ).sobolevCovariantDerivativeAddCLM A B B
    (oneFormAction I₀ IG P (AdjointModule IG G)) (le_refl (s + 1)) hs (lt_add_one s).le le_rfl a

omit [IG.Boundaryless] in
private theorem continuous_velocity (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    Continuous (velocity hΘ A B hs) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  unfold velocity
  fun_prop

include hβ in
private theorem velocity_oneFormL (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (η : adTensorialForms G P I₀ IG 1) (ξ : adTensorialForms G P I₀ IG 0) :
    velocity hΘ A B hs (oneFormL B s η)
        (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ)) =
      oneFormL B s (adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ) := by
  refine (sobolevCovariantDerivativeAddCLM_ofContMDiffSection_eq_covariantDerivative A B B hΘ
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) _ (fun x X ↦ ?_) _ hs _ _
    _).trans ?_
  · rw [LinearEquiv.coe_toLinearMap, adTensorialOneFormsEquivSection_apply_apply,
      add_sub_cancel_left, coe_adTensorialFormsEquivAdjointBundleForms]
  · rw [smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ]
    rfl

omit [IG.Boundaryless] in
private theorem hasDerivAt_sobolevGaugeExp (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) (τ : ℝ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    HasDerivAt (fun τ : ℝ ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs (τ • ξ) a)
      (velocity hΘ A B hs ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs (τ • ξ) a) ξ) τ :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  CovariantDerivative.hasDerivAt_sobolevGaugeExp_smul _ A B _ hs ξ a τ

/-! ### The adjoint of the bracket -/

section Pairing

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞
    (CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x))

/-- The operator `(ξ, w) ↦ ad(ξ)* w` on two-forms of class `H^r`, for a fibre metric `g`. -/
private def bracketAdj {r : ℝ} (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    A.sobolevSpace r →L[ℝ] C.sobolevSpace r →L[ℝ] C.sobolevSpace r :=
  A.sobolevBilinOfFinrankLtTwoMulL C C
    (g.adjointSection g (mapCoeffSection 2 (AdjointBundle.lieSection IG G P I₀))) hr

omit [IG.Boundaryless] in
private theorem pairing_adBracket {r : ℝ} (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : 0 ≤ t + r) (F : adTensorialForms G P I₀ IG 2) (ξ : adTensorialForms G P I₀ IG 0)
    (ψ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x⟯) :
    C.sobolevMetricPairing C g h (twoFormL C t (adBracket hβ F ξ))
        (C.ofContMDiffSection r ψ) =
      -C.sobolevMetricPairing C g h (twoFormL C t F)
        (bracketAdj A C g hr (A.ofContMDiffSection r (adTensorialZeroFormsEquivSection ξ))
          (C.ofContMDiffSection r ψ)) := by
  rw [← neg_neg ξ, LinearMap.map_neg, LinearMap.map_neg, map_neg, neg_apply, neg_neg]
  refine congrArg Neg.neg ?_
  rw [bracketAdj, SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    twoFormL_apply, twoFormL_apply, SquareChartPartition.sobolevMetricPairing_ofContMDiffSection,
    SquareChartPartition.sobolevMetricPairing_ofContMDiffSection]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [adTensorialFormsEquivAdjointBundleForms_adBracket_neg, ContMDiffSection.clmApply_apply,
    ContMDiffSection.clmApply_apply, g.symm x _ (ψ x),
    g.symm x ((adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 F).toContMDiffSection x),
    ContMDiffRiemannianMetric.inner_adjointSection_apply]

/-! ### Gauge covariance of the curvature -/

private theorem pairing_curvature_velocity_oneFormL (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1)) (ht : t + 1 ≤ s) (ht' : t ≤ s)
    (h : 0 ≤ t + (s + 1)) (η : adTensorialForms G P I₀ IG 1) (ξ : adTensorialForms G P I₀ IG 0)
    (ψ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x⟯) :
    C.sobolevMetricPairing C g h (curvLin hΘ B C ht (velocity hΘ A B hs (oneFormL B s η)
          (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))) +
        curvQuad B C hs ht' (velocity hΘ A B hs (oneFormL B s η)
          (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))) (oneFormL B s η) +
        curvQuad B C hs ht' (oneFormL B s η) (velocity hΘ A B hs (oneFormL B s η)
          (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))))
        (C.ofContMDiffSection (s + 1) ψ) =
      -C.sobolevMetricPairing C g h (twoFormL C t (adCurvature hβ hΘ) +
          curvLin hΘ B C ht (oneFormL B s η) +
            curvQuad B C hs ht' (oneFormL B s η) (oneFormL B s η))
        (bracketAdj A C g hs' (A.ofContMDiffSection (s + 1) (adTensorialZeroFormsEquivSection ξ))
          (C.ofContMDiffSection (s + 1) ψ)) := by
  rw [velocity_oneFormL hβ, curvLin_add_curvQuad_oneFormL hβ, ← sobolevCurvature_eq hβ hΘ,
    sobolevCurvature_oneFormL, adCovariantExtDeriv_adCovariantDeriv]
  exact pairing_adBracket hβ A C g hs' h _ ξ ψ

/-- The infinitesimal gauge covariance `d_a (∇_a ξ) = [F_a, ξ]` of the curvature of connections of
class `H^s`, in the weak form. -/
private theorem pairing_curvature_velocity (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1)) (ht : t + 1 ≤ s) (ht' : t ≤ s)
    (h : 0 ≤ t + (s + 1)) (a : B.sobolevSpace s) (ξ : A.sobolevSpace (s + 1))
    (w : C.sobolevSpace (s + 1)) :
    C.sobolevMetricPairing C g h (curvLin hΘ B C ht (velocity hΘ A B hs a ξ) +
        curvQuad B C hs ht' (velocity hΘ A B hs a ξ) a +
          curvQuad B C hs ht' a (velocity hΘ A B hs a ξ)) w =
      -C.sobolevMetricPairing C g h (twoFormL C t (adCurvature hβ hΘ) + curvLin hΘ B C ht a +
        curvQuad B C hs ht' a a) (bracketAdj A C g hs' ξ w) := by
  refine covariance_of_denseRange (continuous_velocity hΘ A B hs)
    (denseRange_comp_of_surjective (A.denseRange_ofContMDiffSection (s + 1))
      adTensorialZeroFormsEquivSection.surjective)
    (denseRange_comp_of_surjective (B.denseRange_ofContMDiffSection s)
      adTensorialOneFormsEquivSection.surjective) (C.denseRange_ofContMDiffSection (s + 1))
    (fun η ξ ψ ↦ pairing_curvature_velocity_oneFormL hβ hΘ A B C g hs hs' ht ht' h η ξ ψ) a ξ w

include hβ in
omit [IG.Boundaryless] in
private theorem pairing_bracketAdj_eq_zero (hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1))
    (h : 0 ≤ t + (s + 1)) {ζ : adTensorialForms G P I₀ IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0) (ξ : A.sobolevSpace (s + 1))
    (w : C.sobolevSpace (s + 1)) :
    C.sobolevMetricPairing C g h (twoFormL C t ζ) (bracketAdj A C g hs' ξ w) = 0 := by
  refine apply_apply_eq_zero_of_denseRange
    (denseRange_comp_of_surjective (A.denseRange_ofContMDiffSection (s + 1))
      adTensorialZeroFormsEquivSection.surjective) (C.denseRange_ofContMDiffSection (s + 1))
    (fun ξ ψ ↦ ?_) ξ w
  have := pairing_adBracket hβ A C g hs' h ζ ξ ψ
  rw [adBracket_eq_zero hβ hζ, LinearMap.map_zero] at this
  exact neg_eq_zero.1 (this.symm.trans (ContinuousLinearMap.map_zero₂ _ _))

/-- The curvature minus a central form pairs to zero along an integral curve of `a ↦ ∇_a ξ` if it
does at one time. -/
private theorem pairing_flow (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1)) (ht : t + 1 ≤ s) (ht' : t ≤ s)
    (h : 0 ≤ t + (s + 1)) {ζ : adTensorialForms G P I₀ IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0)
    (ξ : A.sobolevSpace (s + 1)) {a : ℝ → B.sobolevSpace s}
    (ha : ∀ τ, HasDerivAt a (velocity hΘ A B hs (a τ) ξ) τ) {τ₀ : ℝ}
    (h₀ : C.sobolevMetricPairing C g h (twoFormL C t (adCurvature hβ hΘ) +
      curvLin hΘ B C ht (a τ₀) + curvQuad B C hs ht' (a τ₀) (a τ₀) - twoFormL C t ζ) = 0) (τ : ℝ) :
    C.sobolevMetricPairing C g h (twoFormL C t (adCurvature hβ hΘ) +
      curvLin hΘ B C ht (a τ) + curvQuad B C hs ht' (a τ) (a τ) - twoFormL C t ζ) = 0 :=
  curvature_sub_eq_zero_of_hasDerivAt (R := bracketAdj A C g hs' ξ) ha
    (fun τ w ↦ pairing_curvature_velocity hβ hΘ A B C g hs hs' ht ht' h (a τ) ξ w)
    (pairing_bracketAdj_eq_zero hβ A C g hs' h hζ ξ) h₀ τ

include g in
/-- If the curvature of the connection `Θ + exp(τ ξ) · a` is the central form `ζ` at one time, then
it is `ζ` at all times. -/
private theorem sobolevCurvature_sobolevGaugeExp_smul (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) (h : 0 ≤ t + (s + 1)) {ζ : adTensorialForms G P I₀ IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0)
    (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) {τ₀ : ℝ}
    (h₀ : haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
      sobolevCurvature hβ hΘ B C hs ht ((covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs (τ₀ • ξ) a) =
          twoFormL C t ζ) (τ : ℝ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevCurvature hβ hΘ B C hs ht ((covariantDerivative (F := AdjointModule IG G)
      Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs (τ • ξ) a) =
        twoFormL C t ζ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have ht' : t ≤ s := by linarith
  have hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1) := by linarith
  have key := pairing_flow hβ hΘ A B C g hs hs' ht ht' h hζ ξ
    (hasDerivAt_sobolevGaugeExp hΘ A B hs ξ a) (τ₀ := τ₀)
    (by rw [← sobolevCurvature_eq hβ hΘ, h₀, sub_self, map_zero]) τ
  rw [← sobolevCurvature_eq hβ hΘ] at key
  refine sub_eq_zero.1 (C.eq_zero_of_forall_sobolevMetricPairing_eq_zero C g h fun ψ ↦ ?_)
  rw [key, zero_apply]

end Pairing

/-- Lowering the order in which the curvature is taken does not change it. -/
@[simp]
theorem inclusion_sobolevCurvature {r : ℝ} (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) (hrt : r ≤ t) (a : B.sobolevSpace s) :
    C.inclusion hrt (sobolevCurvature hβ hΘ B C hs ht a) =
      sobolevCurvature hβ hΘ B C hs ((add_le_add_left hrt 1).trans ht) a := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [sobolevCurvature_def, sobolevCurvature_def, CovariantDerivative.sobolevCurvature_def,
    CovariantDerivative.sobolevCurvature_def, map_add, map_add,
    SquareChartPartition.inclusion_ofContMDiffSection,
    CovariantDerivative.inclusion_sobolevExteriorCovDerivCLM,
    SquareChartPartition.inclusion_inclusion]

/-- The curvature `H^s → H^t` of connections of class `H^s` is continuous. -/
theorem continuous_sobolevCurvature (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) :
    Continuous (sobolevCurvature hβ hΘ B C hs ht) := by
  rw [show sobolevCurvature hβ hΘ B C hs ht = _ from
    funext (sobolevCurvature_eq hβ hΘ B C hs ht (by linarith))]
  fun_prop

/-- **Change of the base point.** The curvature of the connection `Θ + a` of class `H^s` does not
depend on the smooth connection form from which it is computed: with `Θ + η₀` in place of `Θ`, it is
the curvature of `(Θ + η₀) + (a - η₀)`. -/
theorem sobolevCurvature_sub_ofContMDiffSection (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) (η₀ : adTensorialForms G P I₀ IG 1) (a : B.sobolevSpace s) :
    sobolevCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) B C hs ht
        (a - B.ofContMDiffSection s (adTensorialOneFormsEquivSection η₀)) =
      sobolevCurvature hβ hΘ B C hs ht a := by
  have hd : DenseRange fun η : adTensorialForms G P I₀ IG 1 ↦ oneFormL B s η :=
    denseRange_comp_of_surjective (i := B.ofContMDiffSection s)
      (j := fun η : adTensorialForms G P I₀ IG 1 ↦ adTensorialOneFormsEquivSection η)
      (B.denseRange_ofContMDiffSection s) adTensorialOneFormsEquivSection.surjective
  refine hd.induction_on (p := fun a ↦ sobolevCurvature hβ
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η₀.property)) B C hs ht
        (a - oneFormL B s η₀) = sobolevCurvature hβ hΘ B C hs ht a) a
    (isClosed_eq ((continuous_sobolevCurvature hβ _ B C hs ht).comp
      (continuous_id.sub continuous_const)) (continuous_sobolevCurvature hβ hΘ B C hs ht))
    fun η ↦ ?_
  rw [← LinearMap.map_sub, sobolevCurvature_oneFormL, sobolevCurvature_oneFormL]
  refine congrArg (twoFormL C t) (Subtype.ext ?_)
  simp only [coe_adCurvature, Submodule.coe_sub, add_add_sub_cancel]

/-- For a smooth tensorial one-form `η`, the curvature of `Θ + η` is `ζ` as an element of `H^t` if
and only if it is so as a form on the total space. -/
theorem sobolevCurvature_ofContMDiffSection_eq_iff (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) (η : adTensorialForms G P I₀ IG 1)
    (ζ : adTensorialForms G P I₀ IG 2) :
    sobolevCurvature hβ hΘ B C hs ht (B.ofContMDiffSection s (adTensorialOneFormsEquivSection η)) =
        C.ofContMDiffSection t
          (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection ↔
      gaugeCurvature β (Θ + (η : SmoothForm _ _ EG 1)) = ζ := by
  rw [sobolevCurvature_ofContMDiffSection, (C.ofContMDiffSection_injective t).eq_iff,
    toContMDiffSection_injective.eq_iff,
    (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2).injective.eq_iff, Subtype.ext_iff,
    coe_adCurvature]

private theorem sobolevCurvature_sobolevGaugeExp_iff_aux
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) (h : 0 ≤ t + (s + 1))
    {ζ : adTensorialForms G P I₀ IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0)
    (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevCurvature hβ hΘ B C hs ht ((covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a) =
          twoFormL C t ζ ↔ sobolevCurvature hβ hΘ B C hs ht a = twoFormL C t ζ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine of_forall_riemannianBundle (I := I₀) (M := M) fun {_ _} ↦ ?_
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤)
    (F := CoordinateSpace n [⋀^Fin 2]→L[ℝ] AdjointModule IG G)
    (E := fun x : M ↦ TangentSpace I₀ x [⋀^Fin 2]→L[ℝ] AdjointBundle IG G P x)
  have key := fun τ₀ h₀ τ ↦
    sobolevCurvature_sobolevGaugeExp_smul hβ hΘ A B C g hs ht h hζ ξ a (τ₀ := τ₀) h₀ τ
  refine ⟨fun h₁ ↦ ?_, fun h₀ ↦ ?_⟩
  · have := key 1 (by rw [one_smul, h₁]) 0
    rwa [zero_smul, CovariantDerivative.sobolevGaugeExp_zero] at this
  · have := key 0 (by rw [zero_smul, CovariantDerivative.sobolevGaugeExp_zero, h₀]) 1
    rwa [one_smul] at this

/-- **Prescribed central curvature is gauge invariant.** Let `P` be a principal `G`-bundle over a
compact manifold, `Θ` a smooth connection form on `P`, `dim M < 2 s`, and `ζ` a smooth tensorial
two-form with central values. For `ξ ∈ H^(s + 1)(ad P)` and `a ∈ H^s`, the connection
`Θ + exp(ξ) · a` has curvature `ζ` if and only if `Θ + a` does. -/
theorem sobolevCurvature_sobolevGaugeExp_eq_iff (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ht : t + 1 ≤ s) {ζ : adTensorialForms G P I₀ IG 2}
    (hζ : ∀ x v z,
      β ((ζ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 2).val
        x v) z = 0)
    (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevCurvature hβ hΘ B C hs ht ((covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a) =
          C.ofContMDiffSection t
            (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection ↔
      sobolevCurvature hβ hΘ B C hs ht a = C.ofContMDiffSection t
        (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2 ζ).toContMDiffSection := by
  -- The pairing used in the proof needs the order `s - 1`, to which the orders below inject.
  have h : 0 ≤ s - 1 + (s + 1) := by
    have : (0 : ℝ) ≤ finrank ℝ (CoordinateSpace n) := Nat.cast_nonneg _
    linarith
  have hts : t ≤ s - 1 := by linarith
  have key := sobolevCurvature_sobolevGaugeExp_iff_aux hβ hΘ A B C hs (sub_add_cancel s 1).le h hζ
    ξ a
  rw [twoFormL_apply] at key
  rw [← inclusion_sobolevCurvature hβ hΘ B C hs (sub_add_cancel s 1).le hts,
    ← inclusion_sobolevCurvature hβ hΘ B C hs (sub_add_cancel s 1).le hts a,
    ← C.inclusion_ofContMDiffSection hts, (C.inclusion_injective hts).eq_iff,
    (C.inclusion_injective hts).eq_iff]
  exact key

/-- **Weak flatness is gauge invariant**: for `ξ ∈ H^(s + 1)(ad P)` and `a ∈ H^s`, `dim M < 2 s`,
the connection `Θ + exp(ξ) · a` is weakly flat if and only if `Θ + a` is. -/
@[simp]
theorem sobolevCurvature_sobolevGaugeExp_eq_zero_iff
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ht : t + 1 ≤ s) (ξ : A.sobolevSpace (s + 1))
    (a : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    sobolevCurvature hβ hΘ B C hs ht ((covariantDerivative (F := AdjointModule IG G)
        Θ).sobolevGaugeExp A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a) = 0 ↔
      sobolevCurvature hβ hΘ B C hs ht a = 0 := by
  have h₀ : C.ofContMDiffSection t (adTensorialFormsEquivAdjointBundleForms G P I₀ IG 2
      0).toContMDiffSection = 0 := by
    rw [← twoFormL_apply, LinearMap.map_zero]
  rw [← h₀]
  exact sobolevCurvature_sobolevGaugeExp_eq_iff hβ hΘ A B C hs ht
    (fun x v z ↦ by change β 0 z = 0; rw [map_zero, zero_apply]) ξ a

end TauCeti.AssociatedBundle
