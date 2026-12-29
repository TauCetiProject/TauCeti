/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.BundleMap
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Naturality
import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Exact

/-!
# Regularity of curves in the fibres of a pseudoholomorphic map

Let `ι : (N₀, J₀) → (N, J)` and `g : (N, J) → (N', J')` be pseudoholomorphic maps of almost complex
manifolds and `f : S → N₀` a pseudoholomorphic curve. Suppose that along `f`

`0 → T N₀ --dι--> T N --dg--> T N' → 0`

is exact, as it is when `ι` is the inclusion of a fibre of a submersion `g`. The differentials carry
the linearized Cauchy–Riemann operators into each other, so there is a commutative diagram with
exact rows

```text
0 → Γ(f^*TN₀)       --dι-->  Γ((ι ∘ f)^*TN)       --dg-->  Γ((g ∘ ι ∘ f)^*TN')       → 0
      | D_f                   | D_(ι ∘ f)                   | D_(g ∘ ι ∘ f)
0 → Ω^{0,1}(f^*TN₀) --dι-->  Ω^{0,1}((ι ∘ f)^*TN) --dg-->  Ω^{0,1}((g ∘ ι ∘ f)^*TN') → 0
```

Hence if `f` is regular in the fibre, that is `D_f` is onto, then every solution of the linearized
equation at `g ∘ ι ∘ f` lifts to a solution at `ι ∘ f`
(`TauCeti.exists_mem_ker_linearizedCauchyRiemannSmoothL_clmApplyLinearMap_eq`), and if moreover
`g ∘ ι ∘ f` is regular then so is `ι ∘ f`
(`TauCeti.linearizedCauchyRiemannSmoothL_surjective_of_exact`). For a family of almost complex
structures over a base, seen as one structure on the total space, the first statement says that the
base directions are not obstructed at a curve which is regular in its fibre.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (the linearized operator) and Section 8.4
  (vertical almost complex structures on a fibration).
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
  {J : SmoothAlmostComplexStructure I N} {J' : SmoothAlmostComplexStructure I' N'}
  {g : C^∞⟮I, N; I', N'⟯} {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

local instance instVectorBundleRealPullbackFibration (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    VectorBundle ℝ G (J.pullbackComplexStructure f).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G _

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

section Exact

variable {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  (G₀ : Type*) [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  [Fact (finrank ℝ E₀ = 2 * finrank ℂ G₀)]
  {J₀ : SmoothAlmostComplexStructure I₀ N₀}
  {ι : C^∞⟮I₀, N₀; I, N⟯} {f : C^∞⟮𝓘(ℝ, ℂ), S; I₀, N₀⟯}

omit [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless] in
/-- The differential of a target map along a curve, on a vector given by its real reading. -/
private theorem targetDifferentialSection_fiberEquiv_symm
    {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) (x : S)
    (v : ((f : S → N) *ᵖ (TangentSpace I)) x) :
    targetDifferentialSection G G' g f hg x
        (((J.pullbackComplexStructure f).fiberEquiv x).symm v) =
      ((J'.pullbackComplexStructure (g.comp f)).fiberEquiv x).symm (mfderiv I I' g (f x) v) := by
  refine ((J'.pullbackComplexStructure (g.comp f)).fiberEquiv x).injective ?_
  -- `v` is a vector of `T_(f x) N` only by unfolding the pullback bundle, so the evaluation lemmas
  -- are applied as terms.
  exact (fiberEquiv_targetDifferentialSection_apply G G' g f hg x _).trans <|
    (congrArg (mfderiv I I' g (f x))
      (((J.pullbackComplexStructure f).fiberEquiv x).apply_symm_apply v)).trans
        (((J'.pullbackComplexStructure (g.comp f)).fiberEquiv x).apply_symm_apply _).symm

omit [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless] in
private theorem targetDifferentialSection_injective
    {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) {x : S}
    (h : Injective (mfderiv I I' g (f x))) :
    Injective (targetDifferentialSection G G' g f hg x) := fun v w hvw ↦
  ((J.pullbackComplexStructure f).fiberEquiv x).injective <| h <| by
    rw [← fiberEquiv_targetDifferentialSection_apply G G' g f hg,
      ← fiberEquiv_targetDifferentialSection_apply G G' g f hg, hvw]

omit [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless] in
private theorem targetDifferentialSection_surjective
    {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) {x : S}
    (h : Surjective (mfderiv I I' g (f x))) :
    Surjective (targetDifferentialSection G G' g f hg x) := fun w ↦ by
  obtain ⟨v, hv⟩ := h ((J'.pullbackComplexStructure (g.comp f)).fiberEquiv x w)
  exact ⟨_, (targetDifferentialSection_fiberEquiv_symm G G' hg x v).trans
    ((ContinuousLinearEquiv.symm_apply_eq _).2 hv)⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless] [I₀.Boundaryless] in
private theorem targetDifferentialSection_exact
    (hι : ∀ x, IsPseudoholomorphicAt J₀ J ι (f x))
    (hg : ∀ x, IsPseudoholomorphicAt J J' g (ι (f x))) {x : S}
    (h : Exact (mfderiv I₀ I ι (f x)) (mfderiv I I' g (ι (f x)))) :
    Exact (targetDifferentialSection G₀ G ι f hι x)
      (targetDifferentialSection G G' g (ι.comp f) hg x) := by
  intro v
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := (h ((J.pullbackComplexStructure (ι.comp f)).fiberEquiv x v)).1 <|
      (fiberEquiv_targetDifferentialSection_apply G G' g (ι.comp f) hg x v).symm.trans <|
        (congrArg _ hv).trans (map_zero _)
    exact ⟨_, (targetDifferentialSection_fiberEquiv_symm G₀ G hι x w).trans
      ((ContinuousLinearEquiv.symm_apply_eq _).2 hw)⟩
  · rintro ⟨w, rfl⟩
    refine ((J'.pullbackComplexStructure (g.comp (ι.comp f))).fiberEquiv x).injective ?_
    refine (fiberEquiv_targetDifferentialSection_apply G G' g (ι.comp f) hg x _).trans ?_
    refine (congrArg _ (fiberEquiv_targetDifferentialSection_apply G₀ G ι f hι x w)).trans ?_
    exact (h.apply_apply_eq_zero _).trans (map_zero _).symm

omit [IsManifold 𝓘(ℂ) ∞ S] [I.Boundaryless] [I'.Boundaryless] in
private theorem targetDifferentialSection_hasLeftInverse
    {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x)) {x : S}
    (h : Injective (mfderiv I I' g (f x))) :
    (targetDifferentialSection G G' g f hg x).HasLeftInverse := by
  have := VectorBundle.finiteDimensional ℝ G' (J'.pullbackComplexStructure (g.comp f)).Fiber x
  have := FiberBundle.t2Space G' (J'.pullbackComplexStructure (g.comp f)).Fiber x
  have := FiberBundle.t2Space G (J.pullbackComplexStructure f).Fiber x
  exact .of_injective_of_finiteDimensional (targetDifferentialSection_injective G G' hg h)

omit [I.Boundaryless] [I'.Boundaryless] in
private theorem clmApplyLinearMap_targetDifferentialSection_surjective
    [T2Space S] [SigmaCompactSpace S]
    {f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯} (hg : ∀ x, IsPseudoholomorphicAt J J' g (f x))
    (h : ∀ x, Surjective (mfderiv I I' g (f x))) :
    Surjective (targetDifferentialSection G G' g f hg).clmApplyLinearMap := by
  have (x : S) :=
    VectorBundle.finiteDimensional ℝ G' (J'.pullbackComplexStructure (g.comp f)).Fiber x
  have (x : S) := FiberBundle.t2Space G' (J'.pullbackComplexStructure (g.comp f)).Fiber x
  obtain ⟨s, hs, hψs⟩ :=
    (targetDifferentialSection G G' g f hg).contMDiff.exists_contMDiff_clm_bundle_rightInverse
      fun x ↦ ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional
        (targetDifferentialSection_surjective G G' hg (h x))
  exact ContMDiffSection.clmApplyLinearMap_surjective _ ⟨s, hs⟩ fun x v ↦
    DFunLike.congr_fun (hψs x) v

variable [T2Space S] [SigmaCompactSpace S]
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J₀ f)
  (hι : IsPseudoholomorphic J₀ J ι) (hg : IsPseudoholomorphic J J' g)

/-- **Solutions of the linearized equation lift from the base.** Let `f` be a pseudoholomorphic
curve in `N₀` and `ι : N₀ → N`, `g : N → N'` pseudoholomorphic maps with
`0 → T N₀ → T N → T N' → 0` exact along `f`. If `D_f` is onto, then every smooth solution `ν` of the
linearized equation at `g ∘ ι ∘ f` is `dg ξ` for a smooth solution `ξ` of the linearized equation at
`ι ∘ f`. -/
theorem exists_mem_ker_linearizedCauchyRiemannSmoothL_clmApplyLinearMap_eq
    (hinj : ∀ x, Injective (mfderiv I₀ I ι (f x)))
    (hex : ∀ x, Exact (mfderiv I₀ I ι (f x)) (mfderiv I I' g (ι (f x))))
    (hsurj : ∀ x, Surjective (mfderiv I I' g (ι (f x))))
    (h : Surjective (linearizedCauchyRiemannSmoothL G₀ hf))
    {ν : Cₛ^∞⟮𝓘(ℝ, ℂ); G', (J'.pullbackComplexStructure (g.comp (ι.comp f))).Fiber⟯}
    (hν : ν ∈ LinearMap.ker
      (linearizedCauchyRiemannSmoothL G' (hg.contMDiffMap_comp (hι.contMDiffMap_comp hf)))) :
    ∃ ξ ∈ LinearMap.ker (linearizedCauchyRiemannSmoothL G (hι.contMDiffMap_comp hf)),
      (targetDifferentialSection G G' g (ι.comp f)
        fun _ ↦ hg.isPseudoholomorphicAt _).clmApplyLinearMap ξ = ν := by
  have hι' (x : S) : IsPseudoholomorphicAt J₀ J ι (f x) := hι.isPseudoholomorphicAt _
  have hg' (x : S) : IsPseudoholomorphicAt J J' g (ι (f x)) := hg.isPseudoholomorphicAt _
  have hE (x : S) := targetDifferentialSection_exact G G' G₀ hι' hg' (hex x)
  have hL (x : S) := targetDifferentialSection_hasLeftInverse G₀ G hι' (hinj x)
  -- The connecting map lands in the cokernel of `D_f`, which vanishes.
  have hrow : Exact
      ((targetDifferentialSection G₀ G ι f hι').clmApplyLinearMap.restrictScalars ℝ)
      ((targetDifferentialSection G G' g (ι.comp f) hg').clmApplyLinearMap.restrictScalars ℝ) :=
    ContMDiffSection.exact_clmApplyLinearMap _ _ hE hL
  have hrow' := exact_smoothZeroOneSectionsMap (targetDifferentialSection G₀ G ι f hι')
    (targetDifferentialSection_I_smul G₀ G hι') (targetDifferentialSection G G' g (ι.comp f) hg')
    (targetDifferentialSection_I_smul G G' hg') hE hL
  have hδ := hrow.restrict_ker_snakeδ hrow'
    (clmApplyLinearMap_targetDifferentialSection_surjective G G' hg' hsurj)
    (smoothZeroOneSectionsMap_injective _ (targetDifferentialSection_I_smul G₀ G hι') fun x ↦
      targetDifferentialSection_injective G₀ G hι' (hinj x))
    (smoothZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G₀ G hι hf)
    (smoothZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hg
      (hι.contMDiffMap_comp hf))
  have : Subsingleton (smoothZeroOneSections G₀ (J₀.pullbackComplexStructure f).Fiber ⧸
      LinearMap.range (linearizedCauchyRiemannSmoothL G₀ hf)) := by
    rw [LinearMap.range_eq_top.2 h]
    infer_instance
  obtain ⟨⟨ξ, hξ⟩, hξν⟩ := (hδ ⟨ν, hν⟩).1 (Subsingleton.elim _ _)
  exact ⟨ξ, hξ, congrArg Subtype.val hξν⟩

/-- **A curve that is regular in the fibre and in the base is regular.** Let `f` be a
pseudoholomorphic curve in `N₀` and `ι : N₀ → N`, `g : N → N'` pseudoholomorphic maps with
`0 → T N₀ → T N → T N' → 0` exact along `f`. If the linearized operators at `f` and at `g ∘ ι ∘ f`
are onto, then so is the linearized operator at `ι ∘ f`. -/
theorem linearizedCauchyRiemannSmoothL_surjective_of_exact
    (hinj : ∀ x, Injective (mfderiv I₀ I ι (f x)))
    (hex : ∀ x, Exact (mfderiv I₀ I ι (f x)) (mfderiv I I' g (ι (f x))))
    (hsurj : ∀ x, Surjective (mfderiv I I' g (ι (f x))))
    (h₀ : Surjective (linearizedCauchyRiemannSmoothL G₀ hf))
    (h' : Surjective
      (linearizedCauchyRiemannSmoothL G' (hg.contMDiffMap_comp (hι.contMDiffMap_comp hf)))) :
    Surjective (linearizedCauchyRiemannSmoothL G (hι.contMDiffMap_comp hf)) := by
  have hι' (x : S) : IsPseudoholomorphicAt J₀ J ι (f x) := hι.isPseudoholomorphicAt _
  have hg' (x : S) : IsPseudoholomorphicAt J J' g (ι (f x)) := hg.isPseudoholomorphicAt _
  -- The four lemma, with zero modules on the right.
  exact LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ (0 : _ →ₗ[ℝ] Unit) _ _
    (0 : _ →ₗ[ℝ] Unit) _ _ _ (0 : Unit →ₗ[ℝ] Unit)
    (smoothZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G₀ G hι hf)
    (smoothZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hg
      (hι.contMDiffMap_comp hf)) (by ext)
    ((LinearMap.exact_zero_iff_surjective _ _).2
      (clmApplyLinearMap_targetDifferentialSection_surjective G G' hg' hsurj))
    (exact_smoothZeroOneSectionsMap (targetDifferentialSection G₀ G ι f hι')
      (targetDifferentialSection_I_smul G₀ G hι') (targetDifferentialSection G G' g (ι.comp f) hg')
      (targetDifferentialSection_I_smul G G' hg')
      (fun x ↦ targetDifferentialSection_exact G G' G₀ hι' hg' (hex x))
      fun x ↦ targetDifferentialSection_hasLeftInverse G₀ G hι' (hinj x))
    ((LinearMap.exact_zero_iff_surjective _ _).2
      (smoothZeroOneSectionsMap_surjective_of_surjective _
        (targetDifferentialSection_I_smul G G' hg') fun x ↦
        targetDifferentialSection_surjective G G' hg' (hsurj x)))
    h₀ h' (injective_of_subsingleton _)

end Exact

end TauCeti
