/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Coprod
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Quotient
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.MovingDomain
import TauCeti.Geometry.Manifold.VectorBundle.Section.Exact

/-!
# The normal operator and the linearized operator with moving domain

Let `f : S → X` be a smooth pseudoholomorphic embedding of a Riemann surface into a manifold with a
smooth almost complex structure `J`, and let `N = f^*TX ⧸ df(TS)` be its complex normal bundle.
Deforming `f` together with the complex structure of its domain leads to the operator
`(ξ, η) ↦ D_f ξ + df ∘ η` (`TauCeti.movingDomainLinearization`), for `ξ` a section of `f^*(TX, J)`
and `η` a `TS`-valued `(0,1)`-form. This file identifies its kernel and its cokernel, on smooth
sections, with those of the normal Cauchy–Riemann operator `D_N`, up to the infinitesimal
reparametrizations.

The differential of `f` and the normal class form an exact sequence of complex vector bundles
`0 → TS → f^*(TX, J) → N → 0`, which stays exact on smooth sections and on smooth `(0,1)`-forms:
exactness at `TS` and at `f^*(TX, J)` is local, and a metric on `X` splits the sequence smoothly
over `ℝ`, which makes the normal class onto on sections and forms. The operators `∂bar`, `D_f` and
`D_N` form a morphism between these two short exact sequences:

```text
0 → Γ(TS)       --df-->  Γ(f^*TX)       --[·]-->  Γ(N)       → 0
      | ∂bar               | D_f                    | D_N
0 → Ω^{0,1}(TS) --df-->  Ω^{0,1}(f^*TX) --[·]-->  Ω^{0,1}(N) → 0
```

Hence taking normal classes identifies the cokernel of the operator with moving domain with that of
`D_N` (`TauCeti.SmoothEmbedding.cokerMovingDomainLinearizationEquiv`), and one is onto exactly when
the other is (`TauCeti.SmoothEmbedding.movingDomainLinearization_surjective_iff`). The sequence
`Γ(TS) → ker (D_f + df) → ker D_N → 0`, whose first map `a ↦ (df · a, -∂bar a)` is the
infinitesimal reparametrization by the vector field `a` (`TauCeti.toKerMovingDomainLinearization`)
and whose second map is `(ξ, η) ↦ [ξ]`
(`TauCeti.SmoothEmbedding.kerMovingDomainLinearizationToKer`), is exact
(`TauCeti.SmoothEmbedding.exact_toKerMovingDomainLinearization_kerMovingDomainLinearizationToKer`,
`TauCeti.SmoothEmbedding.kerMovingDomainLinearizationToKer_surjective`), and its first map is
injective (`TauCeti.toKerMovingDomainLinearization_injective`). With the domain fixed, a solution
`ξ` of `D_f ξ = 0` whose normal class vanishes is `df · a` for a vector field `a` with `∂bar a = 0`
(`TauCeti.SmoothEmbedding.exists_dbarSmoothL_eq_zero_of_normalClass_eq_zero`).

The surface `S` need not be compact and `J` need not be integrable.

## Main definitions

* `TauCeti.SmoothEmbedding.normalClassSection`: the normal class as a smooth map of vector bundles
  `f^*(TX, J) → N`.
* `TauCeti.SmoothEmbedding.normalClassZeroOneSectionsMap`: its action on smooth `(0,1)`-forms.
* `TauCeti.SmoothEmbedding.cokerMovingDomainLinearizationEquiv`: the identification of cokernels.
* `TauCeti.SmoothEmbedding.kerMovingDomainLinearizationToKer`: the map `(ξ, η) ↦ [ξ]` of kernels.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), 347–407.
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

open SmoothAlmostComplexStructure

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `X` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f.toContMDiffMap)

/-- The holomorphic tangent bundle of the Riemann surface `S`. -/
local notation "TS" => (TangentSpace 𝓘(ℂ, ℂ) : S → Type)

/-- `f^*(TX, J)` as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealPullbackNormalMovingDomain : VectorBundle ℝ G' (Jf).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ G' (Jf).Fiber

/-- The holomorphic tangent bundle as a real vector bundle, by restriction of scalars. -/
local instance instVectorBundleRealTangentNormalMovingDomain : VectorBundle ℝ ℂ TS :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

variable (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-! ### The normal class as a map of complex vector bundles -/

/-- The **normal class** `f^*(TX, J) → (N, J_N)` of an embedding `f`, as a smooth real linear
bundle map between the complex vector bundles. -/
def normalClassSection :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Cₛ^∞⟮𝓘(ℝ, ℂ); G' →L[ℝ] G, fun x : S ↦ (Jf).Fiber x →L[ℝ] (JN).Fiber x⟯ :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  { toFun := fun x ↦ (((JN).fiberEquiv x).symm : f.isImmersion.NormalSpace x hn →L[ℝ]
        (JN).Fiber x).comp ((f.isImmersion.normalClassL x hn).comp
          ((Jf).fiberEquiv x :
            (Jf).Fiber x →L[ℝ] ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) x))
    contMDiff_toFun := by
      have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
      have hJN := f.contMDiff_normalComplexStructure hn J hm hdim hJ
      have hJf (x : S) := J.contMDiffAt_pullbackComplexStructure (f.toContMDiffMap.contMDiff x)
      exact ((JN).contMDiff_hom_fiberEquiv_symm G hJN).clm_bundle_comp
        ((f.contMDiff_normalClassL hn hm hdim).clm_bundle_comp
          (V₂ := (f : S → X) *ᵖ (TangentSpace I'))
          fun x ↦ (Jf).contMDiffAt_hom_fiberEquiv G' (hJf x)) }

/-- Read in the real bundles, `TauCeti.SmoothEmbedding.normalClassSection` is the normal class. -/
@[simp]
theorem fiberEquiv_normalClassSection_apply (x : S) (w : (Jf).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    (JN).fiberEquiv x (f.normalClassSection G G' J hn hdim hJ x w) =
      f.isImmersion.normalClass x hn ((Jf).fiberEquiv x w) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  (((JN).fiberEquiv x).apply_symm_apply _).trans
    (Manifold.IsImmersion.normalClassL_apply _ _ _ _)

/-- The normal class `f^*(TX, J) → (N, J_N)` is complex linear. -/
theorem normalClassSection_I_smul (x : S) (w : (Jf).Fiber x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    f.normalClassSection G G' J hn hdim hJ x (Complex.I • w) =
      Complex.I • f.normalClassSection G G' J hn hdim hJ x w := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  apply ((JN).fiberEquiv x).injective
  rw [(JN).fiberEquiv_I_smul, fiberEquiv_normalClassSection_apply,
    fiberEquiv_normalClassSection_apply, (Jf).fiberEquiv_I_smul, normalComplexStructure_apply,
    pullbackComplexStructure_apply]
  exact (normalComplexStructureAt_normalClass (hJ x) _).symm

/-- The sequence `TS → f^*(TX, J) → (N, J_N)` is exact on the fibres. -/
theorem exact_differentialSection_normalClassSection (x : S) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Exact (differentialSection G' f.toContMDiffMap J x)
      (f.normalClassSection G G' J hn hdim hJ x) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  intro w
  rw [← ((JN).fiberEquiv x).map_eq_zero_iff, fiberEquiv_normalClassSection_apply]
  refine (f.isImmersion.normalClass_eq_zero_iff x hn _).trans ?_
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(TangentSpace.complexToRealEquiv x).symm u, ((Jf).fiberEquiv x).injective ?_⟩
    rw [fiberEquiv_differentialSection_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hu
  · rintro ⟨a, rfl⟩
    exact ⟨_, (fiberEquiv_differentialSection_apply G' f.toContMDiffMap J x a).symm⟩

/-! ### The exact sequences of sections and of forms -/

/-- On smooth sections, the kernel of the normal class consists of the images `df · a` of vector
fields on the domain. -/
theorem exact_differentialSection_clmApplyLinearMap_normalClassSection_clmApplyLinearMap :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Exact
      ((differentialSection G' f.toContMDiffMap J).clmApplyLinearMap.restrictScalars ℝ)
      ((f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap.restrictScalars ℝ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  exact ContMDiffSection.exact_clmApplyLinearMap _ _
    (f.exact_differentialSection_normalClassSection G G' J hn hdim hJ)
    fun x ↦ differentialSection_hasLeftInverse G' _ J (f.isImmersion.mfderiv_injective hn x)

/-- The normal class of a `(0,1)`-form with values in `f^*(TX, J)`, as a real linear map
`η ↦ [η]` to the smooth `(0,1)`-forms with values in the normal bundle. -/
def normalClassZeroOneSectionsMap :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    smoothZeroOneSections G' (Jf).Fiber →ₗ[ℝ] smoothZeroOneSections G (JN).Fiber :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  smoothZeroOneSectionsMap (f.normalClassSection G G' J hn hdim hJ)
    (f.normalClassSection_I_smul G G' J hn hdim hJ)

@[simp]
theorem normalClassZeroOneSectionsMap_apply (η : smoothZeroOneSections G' (Jf).Fiber) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    (f.normalClassZeroOneSectionsMap G G' J hn hdim hJ η).val x v =
      f.normalClassSection G G' J hn hdim hJ x (η.val x v) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  smoothZeroOneSectionsMap_apply _ _ η x v

/-- `TauCeti.SmoothEmbedding.normalClassZeroOneSectionsMap` is the action of the bundle map
`TauCeti.SmoothEmbedding.normalClassSection` on `(0,1)`-forms. -/
theorem normalClassZeroOneSectionsMap_def :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    f.normalClassZeroOneSectionsMap G G' J hn hdim hJ =
      smoothZeroOneSectionsMap (f.normalClassSection G G' J hn hdim hJ)
        (f.normalClassSection_I_smul G G' J hn hdim hJ) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  (rfl)

section ZeroOne

variable {J} (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- On smooth `(0,1)`-forms, the kernel of the normal class consists of the forms `df ∘ η` for a
`TS`-valued form `η`. -/
theorem exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Exact (differentialZeroOneSectionsMap G' (f := f.toContMDiffMap) hf)
      (f.normalClassZeroOneSectionsMap G G' J hn hdim hJ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  rw [differentialZeroOneSectionsMap_def, normalClassZeroOneSectionsMap_def]
  exact exact_smoothZeroOneSectionsMap _ _ _ _
    (f.exact_differentialSection_normalClassSection G G' J hn hdim hJ)
    fun x ↦ differentialSection_hasLeftInverse G' _ J (f.isImmersion.mfderiv_injective hn x)

variable [I'.Boundaryless] in
/-- **Tangential solutions are reparametrizations.** For a pseudoholomorphic embedding `f`, a smooth
solution `ξ` of `D_f ξ = 0` whose normal class vanishes is `df · a` for a smooth vector field `a` on
the domain with `∂bar a = 0`. -/
theorem exists_dbarSmoothL_eq_zero_of_normalClass_eq_zero
    {ξ : Cₛ^∞⟮𝓘(ℝ, ℂ); G', (Jf).Fiber⟯}
    (hξ : linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf ξ = 0)
    (hξN : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
      (f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap ξ = 0) :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, TS⟯,
      dbarSmoothL ℂ TS a = 0 ∧
        (differentialSection G' f.toContMDiffMap J).clmApplyLinearMap a = ξ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  obtain ⟨a, rfl⟩ :=
    (f.exact_differentialSection_clmApplyLinearMap_normalClassSection_clmApplyLinearMap G G' J hn
      hdim hJ ξ).1 hξN
  refine ⟨a, differentialZeroOneSectionsMap_injective G' hf (f.isImmersion.mfderiv_injective hn) ?_,
    rfl⟩
  rw [map_zero, ← LinearMap.comp_apply, differentialZeroOneSectionsMap_comp_dbarSmoothL]
  exact hξ

end ZeroOne

/-! ### Smooth right inverses from a metric -/

section Metric

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- The normal class of an embedding has a smooth right inverse `(N, J_N) → f^*(TX, J)`, the
orthogonal representative for a metric on `X`. -/
private theorem exists_rightInverse_normalClassSection :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); G →L[ℝ] G', fun x : S ↦ (JN).Fiber x →L[ℝ] (Jf).Fiber x⟯,
      ∀ x v, f.normalClassSection G G' J hn hdim hJ x (s x v) = v := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have : IsManifold 𝓘(ℝ, ℂ) (∞ + 1) S := .of_le hm
  have : IsManifold I' (∞ + 1) X := .of_le hm
  have hJN := f.contMDiff_normalComplexStructure hn J hm hdim hJ
  have hJf (x : S) := J.contMDiffAt_pullbackComplexStructure (f.toContMDiffMap.contMDiff x)
  refine ⟨⟨fun x ↦ (((Jf).fiberEquiv x).symm :
      ((f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) x →L[ℝ] (Jf).Fiber x).comp
    ((f.normalRepresentative x hn).comp
      ((JN).fiberEquiv x : (JN).Fiber x →L[ℝ] f.isImmersion.NormalSpace x hn)), ?_⟩, fun x v ↦ ?_⟩
  · have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, V)) ∞
        (fun p : TotalSpace G (JN).Fiber ↦
          TotalSpace.mk' V (E := (f.toContMDiffMap : S → X) *ᵖ (TangentSpace I')) p.proj
            (f.normalRepresentative p.proj hn ((JN).fiberEquiv p.proj p.snd))) :=
      (Bundle.Pullback.contMDiff_iff f.toContMDiffMap f.toContMDiffMap.contMDiff).2
        ⟨contMDiff_proj _, (f.contMDiff_normalRepresentative hn hm hdim).comp
          ((JN).contMDiff_totalSpace_fiberEquiv G hJN)⟩
    exact (contMDiff_hom_bundle_iff _).2
      (((Jf).contMDiff_totalSpace_fiberEquiv_symm G' hJf).comp h)
  · apply ((JN).fiberEquiv x).injective
    rw [fiberEquiv_normalClassSection_apply]
    refine (congrArg (f.isImmersion.normalClass x hn)
      (((Jf).fiberEquiv x).apply_symm_apply _)).trans ?_
    exact normalClass_normalRepresentative f x hn _

/-- Every smooth section of the normal bundle is the normal class of a smooth section of
`f^*(TX, J)`. -/
theorem normalClassSection_clmApplyLinearMap_surjective :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Surjective
      ((f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap.restrictScalars ℝ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  obtain ⟨s, hs⟩ := f.exists_rightInverse_normalClassSection G G' J hn hdim hJ
  exact ContMDiffSection.clmApplyLinearMap_surjective _ s hs

variable {J} (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)

/-- Every smooth `(0,1)`-form with values in the normal bundle is the normal class of one with
values in `f^*(TX, J)`. -/
theorem normalClassZeroOneSectionsMap_surjective :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Surjective (f.normalClassZeroOneSectionsMap G G' J hn hdim hJ) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  obtain ⟨s, hs⟩ := f.exists_rightInverse_normalClassSection G G' J hn hdim hJ
  rw [normalClassZeroOneSectionsMap_def]
  exact smoothZeroOneSectionsMap_surjective _ _ s hs

variable [I'.Boundaryless]

/-- **The square of the normal class.** On smooth sections, `[D_f ξ] = D_N [ξ]`. -/
theorem normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    f.normalClassZeroOneSectionsMap G G' J hn hdim hJ ∘ₗ
        linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf =
      f.normalCauchyRiemannSmoothL G hn hdim hJ hf ∘ₗ
        (f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap.restrictScalars ℝ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  refine LinearMap.ext fun ξ ↦ Subtype.ext (ContMDiffSection.ext fun x ↦
    ContinuousLinearMap.ext fun v ↦ ((JN).fiberEquiv x).injective ?_)
  have hJf (x : S) := J.contMDiffAt_pullbackComplexStructure (f.toContMDiffMap.contMDiff x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, normalClassZeroOneSectionsMap_apply,
    normalCauchyRiemannSmoothL_apply, fiberEquiv_normalClassSection_apply,
    linearizedCauchyRiemannSmoothL_apply]
  refine f.normalClass_fiberEquiv_linearizedCauchyRiemannOperator J hn hdim hJ
    (.of_forall hf.isPseudoholomorphicAt)
    (((Jf).contMDiff_section_fiberEquiv G' hJf ξ.contMDiff x).mdifferentiableAt (by simp))
    (.of_forall fun y ↦ ?_) v
  rw [LinearMap.restrictScalars_apply, ContMDiffSection.clmApplyLinearMap_apply,
    ContMDiffSection.clmApply_apply, fiberEquiv_normalClassSection_apply]

/-! ### Cancellation of the tangent directions -/

/-- **The cokernel with moving domain is the cokernel of the normal operator.** Taking normal
classes identifies the cokernel of `(ξ, η) ↦ D_f ξ + df ∘ η` with that of `D_N`. -/
def cokerMovingDomainLinearizationEquiv :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    (smoothZeroOneSections G' (Jf).Fiber ⧸
        (movingDomainLinearization G' (f := f.toContMDiffMap) hf).range) ≃ₗ[ℝ]
      smoothZeroOneSections G (JN).Fiber ⧸ (f.normalCauchyRiemannSmoothL G hn hdim hJ hf).range :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  (Submodule.quotEquivOfEq _ _ (by rw [movingDomainLinearization_def])).trans
    ((f.exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap G G' hn hdim hJ
        hf).cokerCoprodEquiv
      (f.normalClassSection_clmApplyLinearMap_surjective G G' J hn hdim hJ)
      (f.normalClassZeroOneSectionsMap_surjective G G' hn hdim hJ)
      (f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hn hdim hJ hf))

@[simp]
theorem cokerMovingDomainLinearizationEquiv_mk (η : smoothZeroOneSections G' (Jf).Fiber) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    f.cokerMovingDomainLinearizationEquiv G G' hn hdim hJ hf (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (f.normalClassZeroOneSectionsMap G G' J hn hdim hJ η) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  rw [cokerMovingDomainLinearizationEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Function.Exact.cokerCoprodEquiv_mk]

/-- **Regularity with moving domain is regularity of the normal operator.** Every smooth
`(0,1)`-form with values in `f^*(TX, J)` is `D_f ξ + df ∘ η` for some `ξ` and `η` exactly when `D_N`
is onto. -/
theorem movingDomainLinearization_surjective_iff :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Surjective (movingDomainLinearization G' (f := f.toContMDiffMap) hf) ↔
      Function.Surjective (f.normalCauchyRiemannSmoothL G hn hdim hJ hf) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  rw [movingDomainLinearization_def]
  exact (f.exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap G G' hn hdim hJ
      hf).coprod_surjective_iff
    (f.normalClassSection_clmApplyLinearMap_surjective G G' J hn hdim hJ)
    (f.normalClassZeroOneSectionsMap_surjective G G' hn hdim hJ)
    (f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hn hdim hJ hf)

/-- The map `(ξ, η) ↦ [ξ]` from the kernel of the operator `(ξ, η) ↦ D_f ξ + df ∘ η` with moving
domain to the kernel of `D_N`. -/
def kerMovingDomainLinearizationToKer :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    LinearMap.ker (movingDomainLinearization G' (f := f.toContMDiffMap) hf) →ₗ[ℝ]
      LinearMap.ker (f.normalCauchyRiemannSmoothL G hn hdim hJ hf) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  (f.exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap G G' hn hdim hJ
      hf).kerCoprodToKer
      (f.normalClassZeroOneSectionsMap_comp_linearizedCauchyRiemannSmoothL G G' hn hdim hJ hf) ∘ₗ
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (movingDomainLinearization_def G' hf)) :
      LinearMap.ker (movingDomainLinearization G' (f := f.toContMDiffMap) hf) →ₗ[ℝ]
        LinearMap.ker ((linearizedCauchyRiemannSmoothL G' (f := f.toContMDiffMap) hf).coprod
          (differentialZeroOneSectionsMap G' hf)))

@[simp]
theorem coe_kerMovingDomainLinearizationToKer_apply
    (x : LinearMap.ker (movingDomainLinearization G' (f := f.toContMDiffMap) hf)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    (f.kerMovingDomainLinearizationToKer G G' hn hdim hJ hf x : Cₛ^∞⟮𝓘(ℝ, ℂ); G, (JN).Fiber⟯) =
      (f.normalClassSection G G' J hn hdim hJ).clmApplyLinearMap x.val.1 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  rw [kerMovingDomainLinearizationToKer, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Function.Exact.coe_kerCoprodToKer_apply, LinearEquiv.coe_ofEq_apply,
    LinearMap.restrictScalars_apply]

/-- **The kernel with moving domain.** The kernel of `(ξ, η) ↦ D_f ξ + df ∘ η` maps to the kernel
of `D_N` by `(ξ, η) ↦ [ξ]`, and the kernel of this map consists of the infinitesimal
reparametrizations `(df · a, -∂bar a)`, for `a` a smooth vector field on the domain. -/
theorem exact_toKerMovingDomainLinearization_kerMovingDomainLinearizationToKer :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Exact (toKerMovingDomainLinearization G' (f := f.toContMDiffMap) hf)
      (f.kerMovingDomainLinearizationToKer G G' hn hdim hJ hf) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  rw [toKerMovingDomainLinearization_def, kerMovingDomainLinearizationToKer,
    ← LinearEquiv.ofEq_symm (congrArg LinearMap.ker (movingDomainLinearization_def G' hf).symm)]
  exact (LinearEquiv.conj_exact_iff_exact _ _ _).2
    ((f.exact_differentialSection_clmApplyLinearMap_normalClassSection_clmApplyLinearMap G G' J
      hn hdim hJ).exact_toKerCoprod_kerCoprodToKer _
      (differentialZeroOneSectionsMap_injective G' hf (f.isImmersion.mfderiv_injective hn)) _ _)

/-- Every solution `ν` of `D_N ν = 0` is the normal class of some `ξ` with
`D_f ξ + df ∘ η = 0`. -/
theorem kerMovingDomainLinearizationToKer_surjective :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    Function.Surjective (f.kerMovingDomainLinearizationToKer G G' hn hdim hJ hf) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  rw [kerMovingDomainLinearizationToKer, LinearMap.coe_comp]
  exact ((f.exact_differentialZeroOneSectionsMap_normalClassZeroOneSectionsMap G G' hn hdim hJ
      hf).kerCoprodToKer_surjective
    (f.normalClassSection_clmApplyLinearMap_surjective G G' J hn hdim hJ) _).comp
    (LinearEquiv.surjective _)

end Metric

end TauCeti.SmoothEmbedding
