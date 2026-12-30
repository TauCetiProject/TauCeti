/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Exact
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
import TauCeti.Geometry.Symplectic.JHolomorphic.Naturality
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# The linearized Cauchy–Riemann operator and target maps

Let `f : S → N` be a smooth curve from a Riemann surface, pseudoholomorphic at `x`, and
`g : N → N'` a smooth map which is pseudoholomorphic near `f x`. Then `g` transports the
linearization `D_f` of the Cauchy–Riemann equation at `f` to the linearization at `g ∘ f`:

`D_(g ∘ f) (dg ξ) = dg (D_f ξ)` at `x`

for every section `ξ` of `f^*TN` differentiable at `x`
(`Filter.Eventually.normalizedManifoldCauchyRiemannLinearization_comp`). In the preferred charts
this is `cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero`,
whose second derivative term vanishes because `f` solves the equation at `x`. For a diffeomorphism
`g` intertwining the almost complex structures this is the naturality of the linearized operator
in the target.

For a pseudoholomorphic map `g : (N, J) → (N', J')` and a pseudoholomorphic curve `f`, the
differential of `g` along `f` is a smooth bundle map `f^*(TN, J) → (g ∘ f)^*(TN', J')`
(`TauCeti.targetDifferentialSection`), complex linear on the fibres. It is injective, surjective
or exact on a fibre when the manifold derivatives are
(`TauCeti.targetDifferentialSection_injective`, `TauCeti.targetDifferentialSection_surjective`,
`TauCeti.exact_targetDifferentialSection`); an injective fibre map has a continuous left inverse
(`TauCeti.targetDifferentialSection_hasLeftInverse`), and fibrewise surjectivity gives surjectivity
on smooth sections (`TauCeti.clmApplyLinearMap_targetDifferentialSection_surjective`). It
intertwines the linearized Cauchy–Riemann operators, pointwise
(`TauCeti.linearizedCauchyRiemannOperator_targetDifferentialSection`) and on smooth sections
(`TauCeti.smoothZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL`). If it is onto on the
fibres, for instance when `g` is a submersion, and `f` is regular, that is `D_f` is onto, then
`g ∘ f` is regular (`TauCeti.linearizedCauchyRiemannSmoothL_comp_surjective`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (the linearized operator).
-/

public section

noncomputable section

open Bundle Filter Module Set ContinuousLinearMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  {J : SmoothAlmostComplexStructure I N} {J' : SmoothAlmostComplexStructure I' N'}
  {g : C^∞⟮I, N; I', N'⟯} {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} {x : S}

/-- The normalized linearization in the preferred charts at `x`, `f x` and `g (f x)` is natural in
the target: `dg` carries the linearization at the reading of `f` to that at the composite of the
readings of `g` and `f`. -/
private theorem normalizedCauchyRiemannLinearization_writtenInExtChartAt_comp
    (hg : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J J' g y)
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f x)
    {ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace I)) y}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) y (ξ y)) x)
    (v : ℂ) :
    let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f
    let η := sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
    let Φ := writtenInExtChartAt I I' (f x) g
    let T : E →L[ℝ] E' := mfderiv I I' g (f x)
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
        (J'.inChart (g (f x))) (Φ ∘ w) (fun z ↦ fderiv ℝ Φ (w z) (η z))
        (extChartAt 𝓘(ℝ, ℂ) x x) v =
      T (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
        (J.inChart (f x)) w η (extChartAt 𝓘(ℝ, ℂ) x x) v) := by
  intro w η Φ T
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  have hwa : w a = extChartAt I (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hΦa : Φ (w a) = extChartAt I' (g (f x)) (g (f x)) := by
    rw [hwa]
    exact writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source (f x))
  have hw : DifferentiableAt ℝ w a :=
    (f.contMDiff.contMDiffAt.contDiffAt_writtenInExtChartAt).differentiableAt (by simp)
  have hη : DifferentiableAt ℝ η a := by
    refine differentiableAt_sectionCoord_comp_extChartAt_symm_of_mdifferentiableAt_pullback
      (I := I) (F₀ := E) (B := TangentSpace I) f (mem_extChartAt_target x) ?_ ?_ ?_ <;>
      rw [extChartAt_to_inv]
    exacts [hf.mdifferentiableAt, hξ, FiberBundle.mem_baseSet_trivializationAt' (f x)]
  have hhol : cauchyRiemannOperator (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
      (J.inChart (f x)) w a = 0 := by
    have h := hf.cauchyRiemannOperator_writtenInExtChartAt_eq_zero
    rwa [inChart_ofComplexManifold (mem_extChartAt_target x)] at h
  -- The unnormalized linearization is natural in charts, and `dg` intertwines `J` and `J'`.
  have hlin := cauchyRiemannLinearization_writtenInExtChartAt_comp_of_cauchyRiemannOperator_eq_zero
    (g.contMDiff.contMDiffAt.of_le (by simp)) hg (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ) hwa hw hη hhol
  have hdg : fderiv ℝ Φ (w a) = T := by
    rw [hwa]
    exact (g.contMDiff.mdifferentiableAt (by simp)).fderiv_writtenInExtChartAt
  have hcomm (e : E) : J'.toEndomorphism (g (f x)) (T e) = T (J.toEndomorphism (f x) e) :=
    (hg.self_of_nhds.mfderiv_apply_commute e).symm
  rw [normalizedCauchyRiemannLinearization_apply, normalizedCauchyRiemannLinearization_apply,
    hlin, ContinuousLinearMap.comp_apply, hdg, Function.comp_apply, hΦa, hwa,
    inChart_extChartAt_self, inChart_extChartAt_self]
  -- `J'` acts on `T_(g (f x)) N'`, which is the model space `E'` by definition, while `T` is the
  -- differential of `g` as a map `E → E'`; `rw` does not identify the two types, so `hcomm` is
  -- applied as a term.
  exact (congrArg (fun e : E' ↦ (2⁻¹ : ℝ) • e) (hcomm _)).trans (map_smul T _ _).symm

/-- **Naturality of the linearized Cauchy–Riemann operator in the target.** Let `f` be a smooth
curve on a Riemann surface, pseudoholomorphic at `x`, and `g` a smooth map between almost complex
manifolds, pseudoholomorphic near `f x`. Then `D_(g ∘ f) (dg ξ) = dg (D_f ξ)` at `x` for every
section `ξ` of `f^*TN` differentiable at `x`. -/
theorem _root_.Filter.Eventually.normalizedManifoldCauchyRiemannLinearization_comp
    (hg : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J J' g y)
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f x)
    {ξ : ∀ y : S, ((f : S → N) *ᵖ (TangentSpace I)) y}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) y (ξ y)) x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    normalizedManifoldCauchyRiemannLinearization (g.comp f) J'
        (fun y ↦ mfderiv I I' g (f y) (ξ y)) x v =
      mfderiv I I' g (f x) (normalizedManifoldCauchyRiemannLinearization f J ξ x v) := by
  let a := extChartAt 𝓘(ℝ, ℂ) x x
  let w := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f
  let η := sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm
  let Φ := writtenInExtChartAt I I' (f x) g
  -- Near `a`, the reading of `g ∘ f` is the composite of the readings of `g` and `f`.
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) I' x (g ∘ f) =ᶠ[𝓝 a] Φ ∘ w :=
    f.contMDiff.continuous.continuousAt.writtenInExtChartAt_comp
  -- Near `a`, the reading of `dg ξ` is the derivative of `Φ` along `w` applied to `η`; here
  -- `w z` is by definition the chart at `f x` applied to `f` at the point with coordinate `z`.
  have hsym : Tendsto (extChartAt 𝓘(ℝ, ℂ) x).symm (𝓝 a) (𝓝 x) := by
    simpa only [a, extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  have hη : sectionCoord ℝ (F := E') (g ∘ f) (fun y ↦ mfderiv I I' g (f y) (ξ y)) (g (f x)) ∘
      (extChartAt 𝓘(ℝ, ℂ) x).symm =ᶠ[𝓝 a] fun z ↦ fderiv ℝ Φ (w z) (η z) :=
    ((g.contMDiff.contMDiffAt.of_le (by simp)).sectionCoord_mfderiv_comp_eventuallyEq
      (V := ξ) f.contMDiff.continuous.continuousAt).comp_tendsto hsym
  -- Rewrite the coercion of the bundled composite, then replace both readings by their germs.
  have hread : normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
      (J'.inChart (g.comp f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I' x (g.comp f))
      (sectionCoord ℝ (F := E') (g.comp f) (fun y ↦ mfderiv I I' g (f y) (ξ y)) (g.comp f x) ∘
        (extChartAt 𝓘(ℝ, ℂ) x).symm) a =
      normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)
        (J'.inChart (g (f x))) (Φ ∘ w) (fun z ↦ fderiv ℝ Φ (w z) (η z)) a := by
    rw [ContMDiffMap.coe_comp, Function.comp_apply, hη.normalizedCauchyRiemannLinearization_eq hw]
  -- The operators take values in tangent spaces, which are the model spaces by definition; so the
  -- evaluations in charts are composed as terms.
  exact (normalizedManifoldCauchyRiemannLinearization_apply (g.comp f) J' _ x v).trans <|
    (DFunLike.congr_fun hread v).trans <|
    (normalizedCauchyRiemannLinearization_writtenInExtChartAt_comp hg hf hξ v).trans <|
    congrArg (mfderiv I I' g (f x))
      (normalizedManifoldCauchyRiemannLinearization_apply f J ξ x v).symm

/-! ### The differential of a target map on the linearized operators -/

section Operator

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
  (g : C^∞⟮I, N; I', N'⟯) (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)
  (J : SmoothAlmostComplexStructure I N) (J' : SmoothAlmostComplexStructure I' N')

/-- The complex structure `x ↦ J (f x)` on `f *ᵖ TN`. -/
local notation "Jf" => (pullbackComplexStructure J f)

/-- The complex structure `x ↦ J' (g (f x))` on `(g ∘ f) *ᵖ TN'`. -/
local notation "Jgf" => (pullbackComplexStructure J' (ContMDiffMap.comp g f))

local instance instVectorBundleRealPullbackNaturality : VectorBundle ℝ G (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

local instance instVectorBundleRealPullbackNaturalityComp : VectorBundle ℝ G' (Jgf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' _

variable {J J'}

/-- The differential of `g` along `f`, as a family of maps between the fibres of the real pullback
bundles `f^*TN` and `(g ∘ f)^*TN'`. -/
private abbrev mfderivAlong (x : S) :
    ((f : S → N) *ᵖ (TangentSpace I)) x →L[ℝ] ((g.comp f : S → N') *ᵖ (TangentSpace I')) x :=
  mfderiv I I' g (f x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The differential of `g` along `f` intertwines the complex structures of `f^*TN` and
`(g ∘ f)^*TN'` if `g` is pseudoholomorphic at the points of the image of `f`. -/
private theorem mfderivAlong_pullbackComplexStructure_apply
    (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) (x : S)
    (v : ((f : S → N) *ᵖ (TangentSpace I)) x) :
    mfderivAlong g f x (Jf x v) = Jgf x (mfderivAlong g f x v) :=
  (congrArg (mfderiv I I' g (f x)) (pullbackComplexStructure_apply_apply J f x v)).trans <|
    ((hg x).mfderiv_apply_commute v).trans
      (pullbackComplexStructure_apply_apply J' (g.comp f) x _).symm

/-- The **differential of a target map** `g : N → N'` along a curve `f : S → N`, as a smooth
bundle map from `f^*(TN, J)` to `(g ∘ f)^*(TN', J')`, for `g` pseudoholomorphic at the points of the
image of `f`. It is complex linear on the fibres
(`TauCeti.targetDifferentialSection_I_smul`). -/
def targetDifferentialSection (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) :
    Cₛ^∞⟮𝓘(ℝ, ℂ); G →L[ℝ] G', fun x : S ↦ (Jf).Fiber x →L[ℝ] (Jgf).Fiber x⟯ where
  toFun x := ((Jf).fiberMapOfIntertwines (f := id) Jgf (mfderivAlong g f)
    (mfderivAlong_pullbackComplexStructure_apply g f hg) x).restrictScalars ℝ
  contMDiff_toFun := by
    refine (Jf).contMDiff_hom_fiberMapOfIntertwines_id G
      (fun x ↦ J.contMDiffAt_pullbackComplexStructure (f.contMDiff x)) G'
      (fun x ↦ J'.contMDiffAt_pullbackComplexStructure ((g.comp f).contMDiff x)) _
      ((contMDiff_hom_bundle_iff _).2 ?_)
    exact (Bundle.Pullback.contMDiff_iff (E := (TangentSpace I' : N' → Type _)) (g.comp f)
      (g.comp f).contMDiff (q := fun p : TotalSpace E ((f : S → N) *ᵖ (TangentSpace I)) ↦
        TotalSpace.mk' E' (E := (g.comp f : S → N') *ᵖ (TangentSpace I')) p.proj
          (mfderiv I I' g (f p.proj) p.snd))).2
      ⟨contMDiff_proj ((f : S → N) *ᵖ (TangentSpace I)),
        (g.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
          (Bundle.Pullback.contMDiff_lift (E := (TangentSpace I : N → Type _)) f f.contMDiff)⟩

/-- Read in the real pullback bundles, `TauCeti.targetDifferentialSection` is the manifold
derivative of `g`. -/
@[simp]
theorem fiberEquiv_targetDifferentialSection_apply
    (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) (x : S) (v : (Jf).Fiber x) :
    (Jgf).fiberEquiv x (targetDifferentialSection G G' g f hg x v) =
      mfderiv I I' g (f x) ((Jf).fiberEquiv x v) :=
  (Jf).fiberEquiv_fiberMapOfIntertwines (f := id) Jgf (mfderivAlong g f)
    (mfderivAlong_pullbackComplexStructure_apply g f hg) x v

variable {g f}

/-- The differential `f^*(TN, J) → (g ∘ f)^*(TN', J')` of a target map is complex linear. -/
theorem targetDifferentialSection_I_smul (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) (x : S)
    (v : (Jf).Fiber x) :
    targetDifferentialSection G G' g f hg x (Complex.I • v) =
      Complex.I • targetDifferentialSection G G' g f hg x v :=
  map_smul ((Jf).fiberMapOfIntertwines (f := id) Jgf (mfderivAlong g f)
    (mfderivAlong_pullbackComplexStructure_apply g f hg) x) Complex.I v

/-- Read in the real pullback bundles, `TauCeti.targetDifferentialSection` sends the vector of the
fibre of `f^*(TN, J)` with real reading `v` to the vector with real reading `dg v`. -/
theorem targetDifferentialSection_fiberEquiv_symm (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x))
    (x : S) (v : ((f : S → N) *ᵖ (TangentSpace I)) x) :
    targetDifferentialSection G G' g f hg x (((Jf).fiberEquiv x).symm v) =
      ((Jgf).fiberEquiv x).symm (mfderiv I I' g (f x) v) := by
  refine ((Jgf).fiberEquiv x).injective ?_
  -- `v` is a vector of `T_(f x) N` only by unfolding the pullback bundle, so the evaluation lemmas
  -- are applied as terms.
  exact (fiberEquiv_targetDifferentialSection_apply G G' g f hg x _).trans <|
    (congrArg (mfderiv I I' g (f x)) (((Jf).fiberEquiv x).apply_symm_apply v)).trans
      (((Jgf).fiberEquiv x).apply_symm_apply _).symm

/-- The differential of a target map along a curve is injective at `x` if the manifold derivative
of the map at `f x` is. -/
theorem targetDifferentialSection_injective (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x))
    {x : S} (h : Function.Injective (mfderiv I I' g (f x))) :
    Function.Injective (targetDifferentialSection G G' g f hg x) := fun v w hvw ↦
  ((Jf).fiberEquiv x).injective <| h <| by
    rw [← fiberEquiv_targetDifferentialSection_apply G G' g f hg,
      ← fiberEquiv_targetDifferentialSection_apply G G' g f hg, hvw]

/-- The differential of a target map along a curve is surjective at `x` if the manifold derivative
of the map at `f x` is. -/
theorem targetDifferentialSection_surjective (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x))
    {x : S} (h : Function.Surjective (mfderiv I I' g (f x))) :
    Function.Surjective (targetDifferentialSection G G' g f hg x) := fun w ↦ by
  obtain ⟨v, hv⟩ := h ((Jgf).fiberEquiv x w)
  exact ⟨_, (targetDifferentialSection_fiberEquiv_symm G G' hg x v).trans
    ((ContinuousLinearEquiv.symm_apply_eq _).2 hv)⟩

/-- The differential of a target map along a curve has a continuous left inverse at `x` if the
manifold derivative of the map at `f x` is injective. -/
theorem targetDifferentialSection_hasLeftInverse (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x))
    {x : S} (h : Function.Injective (mfderiv I I' g (f x))) :
    (targetDifferentialSection G G' g f hg x).HasLeftInverse := by
  have := VectorBundle.finiteDimensional ℝ G' (Jgf).Fiber x
  have := FiberBundle.t2Space G' (Jgf).Fiber x
  have := FiberBundle.t2Space G (Jf).Fiber x
  exact .of_injective_of_finiteDimensional (targetDifferentialSection_injective G G' hg h)

/-- For maps `ι : N₀ → N` and `g : N → N'` pseudoholomorphic along a curve `f` in `N₀`, the
differentials of `ι` and `g` along `f` form an exact sequence of bundle maps at `x` if the manifold
derivatives of `ι` at `f x` and of `g` at `ι (f x)` do. -/
theorem exact_targetDifferentialSection {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
    [IsManifold I₀ ∞ N₀] (G₀ : Type*) [NormedAddCommGroup G₀] [NormedSpace ℂ G₀]
    [FiniteDimensional ℂ G₀] [Fact (finrank ℝ E₀ = 2 * finrank ℂ G₀)]
    {J₀ : SmoothAlmostComplexStructure I₀ N₀} {ι : C^∞⟮I₀, N₀; I, N⟯}
    {f : C^∞⟮𝓘(ℝ, ℂ), S; I₀, N₀⟯} (hι : ∀ x, IsPseudoholomorphicAt J₀ J ι (f x))
    (hg : ∀ x, IsPseudoholomorphicAt J J' g (ι (f x))) {x : S}
    (h : Function.Exact (mfderiv I₀ I ι (f x)) (mfderiv I I' g (ι (f x)))) :
    Function.Exact (targetDifferentialSection G₀ G ι f hι x)
      (targetDifferentialSection G G' g (ι.comp f) hg x) := by
  intro v
  -- The vectors of the pullback fibres are tangent vectors of `N` and `N'` only by unfolding the
  -- pullback bundles, so the evaluation lemmas are applied as terms.
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := (h ((pullbackComplexStructure J (ι.comp f)).fiberEquiv x v)).1 <|
      (fiberEquiv_targetDifferentialSection_apply G G' g (ι.comp f) hg x v).symm.trans <|
        (congrArg _ hv).trans (map_zero _)
    exact ⟨_, (targetDifferentialSection_fiberEquiv_symm G₀ G hι x w).trans
      ((ContinuousLinearEquiv.symm_apply_eq _).2 hw)⟩
  · rintro ⟨w, rfl⟩
    refine ((pullbackComplexStructure J' (g.comp (ι.comp f))).fiberEquiv x).injective ?_
    refine (fiberEquiv_targetDifferentialSection_apply G G' g (ι.comp f) hg x _).trans ?_
    refine (congrArg _ (fiberEquiv_targetDifferentialSection_apply G₀ G ι f hι x w)).trans ?_
    exact (h.apply_apply_eq_zero _).trans (map_zero _).symm

variable [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless]

omit [I.Boundaryless] [I'.Boundaryless] in
/-- If the differential of a target map along a curve is onto on every fibre, then it is onto on
smooth sections: every smooth section of `(g ∘ f)^*(TN', J')` is `dg ξ` for a smooth section `ξ`
of `f^*(TN, J)`. -/
theorem clmApplyLinearMap_targetDifferentialSection_surjective [T2Space S] [SigmaCompactSpace S]
    (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x))
    (h : ∀ x, Function.Surjective (mfderiv I I' g (f x))) :
    Function.Surjective (targetDifferentialSection G G' g f hg).clmApplyLinearMap := by
  have (x : S) := VectorBundle.finiteDimensional ℝ G' (Jgf).Fiber x
  have (x : S) := FiberBundle.t2Space G' (Jgf).Fiber x
  obtain ⟨s, hs, hψs⟩ :=
    (targetDifferentialSection G G' g f hg).contMDiff.exists_contMDiff_clm_bundle_rightInverse
      fun x ↦ ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
        (targetDifferentialSection_surjective G G' hg (h x))
  exact ContMDiffSection.clmApplyLinearMap_surjective _ ⟨s, hs⟩ fun x v ↦
    DFunLike.congr_fun (hψs x) v

/-- **The differential of a pseudoholomorphic target map intertwines the linearized operators.** For
a curve `f` pseudoholomorphic at `x` and a map `g : (N, J) → (N', J')` pseudoholomorphic near `f x`,
`D_(g ∘ f) (dg ξ) = dg (D_f ξ)` at `x` for every section `ξ` of `f^*(TN, J)` differentiable at `x`.
The hypothesis `hg` along the whole of `f` is only used to define the bundle map `dg`. -/
theorem linearizedCauchyRiemannOperator_targetDifferentialSection
    (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) {x : S}
    (hgx : ∀ᶠ y in 𝓝 (f x), IsPseudoholomorphicAt J J' g y)
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f x) {ξ : Π x : S, (Jf).Fiber x}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ξ y)) x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    linearizedCauchyRiemannOperator (g.comp f) J'
        (fun y ↦ targetDifferentialSection G G' g f hg y (ξ y)) x v =
      targetDifferentialSection G G' g f hg x (linearizedCauchyRiemannOperator f J ξ x v) := by
  apply ((Jgf).fiberEquiv x).injective
  rw [fiberEquiv_linearizedCauchyRiemannOperator_apply,
    fiberEquiv_targetDifferentialSection_apply, fiberEquiv_linearizedCauchyRiemannOperator_apply]
  simp only [fiberEquiv_targetDifferentialSection_apply]
  exact hgx.normalizedManifoldCauchyRiemannLinearization_comp hf
    (J.mdifferentiableAt_pullbackComplexStructure_section_fiberEquiv G
      ((f.contMDiff x).of_le (by simp)) hξ) v

/-- **The differential of a target map intertwines the linearized operators on smooth sections.**
For a pseudoholomorphic map `g : (N, J) → (N', J')` and a pseudoholomorphic curve `f`,
`dg ∘ D_f = D_(g ∘ f) ∘ dg` as maps from the smooth sections of `f^*(TN, J)` to the smooth
`(0,1)`-forms with values in `(g ∘ f)^*(TN', J')`. -/
theorem smoothZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL
    (hg : IsPseudoholomorphic J J' g) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) :
    smoothZeroOneSectionsMap (targetDifferentialSection G G' g f fun _ ↦ hg.isPseudoholomorphicAt _)
        (targetDifferentialSection_I_smul G G' _) ∘ₗ linearizedCauchyRiemannSmoothL G hf =
      linearizedCauchyRiemannSmoothL G' (hg.contMDiffMap_comp hf) ∘ₗ
        (targetDifferentialSection G G' g f
          fun _ ↦ hg.isPseudoholomorphicAt _).clmApplyLinearMap.restrictScalars ℝ := by
  ext ξ x v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothZeroOneSectionsMap_apply,
    linearizedCauchyRiemannSmoothL_apply, linearizedCauchyRiemannSmoothL_apply,
    LinearMap.restrictScalars_apply]
  have h : ⇑((targetDifferentialSection G G' g f
      fun _ ↦ hg.isPseudoholomorphicAt _).clmApplyLinearMap ξ) = fun y ↦
        targetDifferentialSection G G' g f (fun _ ↦ hg.isPseudoholomorphicAt _) y (ξ y) :=
    funext fun y ↦ by rw [ContMDiffSection.clmApplyLinearMap_apply, ContMDiffSection.clmApply_apply]
  rw [h]
  exact (linearizedCauchyRiemannOperator_targetDifferentialSection G G' _
    (.of_forall hg.isPseudoholomorphicAt) (hf.isPseudoholomorphicAt x)
    ((ξ.contMDiff x).mdifferentiableAt (by simp)) v).symm

/-- **Regularity descends along pseudoholomorphic submersions.** Let `f` be a pseudoholomorphic
curve in `(N, J)` and `g : (N, J) → (N', J')` a pseudoholomorphic map whose differential is onto at
the points of the image of `f`. If the linearized operator `D_f` is onto on smooth sections, then so
is `D_(g ∘ f)`. -/
theorem linearizedCauchyRiemannSmoothL_comp_surjective [T2Space S] [SigmaCompactSpace S]
    (hg : IsPseudoholomorphic J J' g) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hsub : ∀ x, Function.Surjective (mfderiv I I' g (f x)))
    (h : Function.Surjective (linearizedCauchyRiemannSmoothL G hf)) :
    Function.Surjective (linearizedCauchyRiemannSmoothL G' (hg.contMDiffMap_comp hf)) := by
  rw [linearizedCauchyRiemannSmoothL_def] at h ⊢
  have hg' (x : S) : IsPseudoholomorphicAt J J' g (f x) := hg.isPseudoholomorphicAt _
  exact IsRealCauchyRiemannOperator.smoothL_surjective_of_bundleMap
    (targetDifferentialSection G G' g f hg') (targetDifferentialSection_I_smul G G' hg') _ _ _ _
    (fun x ↦ targetDifferentialSection_surjective G G' hg' (hsub x))
    (fun σ x v ↦ linearizedCauchyRiemannOperator_targetDifferentialSection G G' hg'
      (.of_forall hg.isPseudoholomorphicAt) (hf.isPseudoholomorphicAt x)
      ((σ.contMDiff x).mdifferentiableAt (by simp)) v) h

end Operator

end TauCeti
