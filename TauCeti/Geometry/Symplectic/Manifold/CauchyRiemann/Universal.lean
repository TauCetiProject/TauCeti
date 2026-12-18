/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Cokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Topology.VectorBundle.Hom

/-!
# The universal linearized Cauchy–Riemann operator of a simple curve is onto

Let `f : S → N` be a smooth pseudoholomorphic map from a closed connected Riemann surface into a
manifold with a smooth almost complex structure `J`, and `1 < p < ∞`. Its linearized operator `D_f`
(`TauCeti.linearizedCauchyRiemannOperator`) is a smooth real Cauchy–Riemann operator on the complex
bundle `f^*(TN, J)`, with Sobolev realization
`D_f : W^{1,p}(S, f^*(TN, J)) → Lᵖ(S, Λ^{0,1} ⊗ f^*(TN, J))`. Varying `J` along a section `Y` of
`End(TN)` anticommuting with `J` changes the Cauchy–Riemann section at `f` by the variation form
`½ Y(f) ∘ df ∘ j` (`TauCeti.structureVariationForm`), a continuous `(0,1)`-form
(`TauCeti.continuous_structureVariationForm`). The **universal linearized operator**
`(ξ, Y) ↦ D_f ξ + ½ Y(f) ∘ df ∘ j` is the derivative of the Cauchy–Riemann section on the product
of the maps and the almost complex structures. This file proves that it is onto when `f` is
somewhere injective (the surjectivity step in the proof of McDuff–Salamon, Proposition 3.2.1): the
range of `D_f` and the variation forms of the smooth compactly supported variations of `J`
(`TauCeti.structureVariations`) span every `Lᵖ` `(0,1)`-form
(`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`).
This is the surjectivity on which the Sard–Smale construction of regular almost complex structures
rests.

The metrics are those of the duality theory of real Cauchy–Riemann operators: a smooth metric on
`TS` for which the complex structure of `S` is orthogonal, the Riemannian volume, and on
`f^*(TN, J)` the average over `J` of the pulled-back smooth metric of `N`
(`TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`), for which `J` is orthogonal.

## The argument

By the duality theory of `D_f`, the sum of its range and the variation forms is everything as soon
as every smooth `(0,1)`-form `η` with `D_f^* η = 0` that is `L²`-orthogonal to all variation forms
vanishes (`TauCeti.IsRealCauchyRiemannOperator.range_sobolevL_sup_span_eq_top`). The duality needs a
smooth metric connection on `f^*(TN, J)`, which exists
(`CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible`), and the statement
does not depend on it. The vanishing of `η` is the injective-point argument of McDuff–Salamon,
`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`: the
injective points of a somewhere injective curve are dense, and at each of them a variation of `J`
localized near the image point detects `η`.

## Main definitions

* `TauCeti.structureVariationSection`: the variation form of `Y`, as a continuous section.
* `TauCeti.structureVariations`: the `Lᵖ` classes of the variation forms of the smooth compactly
  supported variations of `J`.

## Main results

* `TauCeti.continuous_structureVariationForm`: the variation form of a smooth section of `End(TN)`
  is a continuous one-form.
* `TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`:
  for a somewhere injective closed curve, the universal linearized operator is onto.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.2 (Proposition 3.2.1 and its proof).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (J : SmoothAlmostComplexStructure I N)
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-! ### The variation forms as continuous sections -/

variable (G) in
/-- **The variation form is continuous.** For a smooth section `Y` of `End(TN)`, the
`f^*(TN, J)`-valued one-form `z ↦ ½ Y(f z) ∘ df_z ∘ j_z` (`TauCeti.structureVariationForm`) is a
continuous section of the bundle of one-forms. -/
theorem continuous_structureVariationForm
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    Continuous fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z
        (structureVariationForm f J z (Y (f z))) := by
  rw [continuous_hom_bundle_iff]
  -- On the tangent bundle of `S`, the vector `v` at `z` goes to `½ Y(f z) (df_z (j_z v))`, read in
  -- `f^*(TN, J)`: a composite of continuous maps of total spaces.
  have hj : Continuous fun q : TangentBundle 𝓘(ℝ, ℂ) S ↦
      (⟨q.proj, (ofComplexManifold ℂ S).toEndomorphism q.proj q.snd⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    ((ofComplexManifold ℂ S).toEndomorphism.contMDiff.continuous.comp
      (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ)))).clm_bundle_apply continuous_id
  have h₁ : Continuous fun q : TangentBundle 𝓘(ℝ, ℂ) S ↦ (⟨f q.proj, mfderiv 𝓘(ℝ, ℂ) I f q.proj
      ((ofComplexManifold ℂ S).toEndomorphism q.proj q.snd)⟩ : TangentBundle I N) :=
    (f.contMDiff.continuous_tangentMap (by simp)).comp hj
  have h₂ : Continuous fun q : TangentBundle 𝓘(ℝ, ℂ) S ↦ (⟨f q.proj, ((2⁻¹ : ℝ) • Y) (f q.proj)
      (mfderiv 𝓘(ℝ, ℂ) I f q.proj
        ((ofComplexManifold ℂ S).toEndomorphism q.proj q.snd))⟩ : TangentBundle I N) :=
    (((2⁻¹ : ℝ) • Y).contMDiff.continuous.comp (f.contMDiff.continuous.comp
      (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))))).clm_bundle_apply h₁
  have h₃ : Continuous fun q : TangentBundle 𝓘(ℝ, ℂ) S ↦
      TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) q.proj
        (((2⁻¹ : ℝ) • Y) (f q.proj) (mfderiv 𝓘(ℝ, ℂ) I f q.proj
          ((ofComplexManifold ℂ S).toEndomorphism q.proj q.snd))) :=
    (inducing_pullbackTotalSpaceEmbedding E (TangentSpace I) f).continuous_iff.2
      ((FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))).prodMk h₂)
  convert ((Jf).totalSpaceHomeomorph G).symm.continuous.comp h₃ using 2 with q
  rw [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply,
    structureVariationForm_apply]
  congr 1
  exact (map_smul ((Jf).fiberEquiv q.proj).symm (2⁻¹ : ℝ) _).symm

variable (G) in
/-- The variation form `½ Y(f) ∘ df ∘ j` (`TauCeti.structureVariationForm`) of a smooth section
`Y` of `End(TN)`, as a continuous section of the bundle of `f^*(TN, J)`-valued one-forms
(`TauCeti.continuous_structureVariationForm`). -/
def structureVariationSection
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) :
    Cₛ^0⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] G, fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z⟯ :=
  ⟨fun z ↦ structureVariationForm f J z (Y (f z)),
    contMDiff_zero_iff.2 (continuous_structureVariationForm f J G Y)⟩

@[simp]
theorem structureVariationSection_apply
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (z : S) :
    structureVariationSection f J G Y z = structureVariationForm f J z (Y (f z)) :=
  (rfl)

/-! ### The variations of `J` as `Lᵖ` forms -/

variable (A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure f).Fiber) (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

/-- The **variations of `J`** as `Lᵖ` `(0,1)`-forms: the classes in
`Lᵖ(S, Λ^{0,1} ⊗ f^*(TN, J))` of the variation forms `½ Y(f) ∘ df ∘ j`
(`TauCeti.structureVariationSection`) of the smooth sections `Y` of `End(TN)` with compact
support that anticommute with `J`, the tangent vectors at `J` to the almost complex structures.
Where `f` is pseudoholomorphic these forms are of type `(0,1)`
(`TauCeti.isZeroOneForm_structureVariationForm`); the set consists of the `Lᵖ` `(0,1)`-forms with
the same Sobolev data as one of them. -/
def structureVariations : Set (zeroOneSobolevSections A volume p 0) :=
  {w | ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
    IsCompact Y.tsupport ∧
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J.almostComplexStructureAt x).tangentSpace) ∧
      (w : SobolevSection A.tangentHom volume p 0) =
        SobolevSection.ofContMDiffSection A.tangentHom volume p 0
          (structureVariationSection f J G Y)}

variable {f J A p}

/-- Membership in the variations of `J`. -/
theorem mem_structureVariations {w : zeroOneSobolevSections A volume p 0} :
    w ∈ structureVariations f J A p ↔
      ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
        IsCompact Y.tsupport ∧
          (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
            (J.almostComplexStructureAt x).tangentSpace) ∧
          (w : SobolevSection A.tangentHom volume p 0) =
            SobolevSection.ofContMDiffSection A.tangentHom volume p 0
              (structureVariationSection f J G Y) :=
  Iff.rfl

/-- Where `f` is pseudoholomorphic, the variation form of a variation `Y` of `J` is an `Lᵖ`
`(0,1)`-form. -/
theorem ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYJ : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace) :
    SobolevSection.ofContMDiffSection A.tangentHom volume p 0 (structureVariationSection f J G Y) ∈
      zeroOneSobolevSections A volume p 0 :=
  ofContMDiffSection_mem_zeroOneSobolevSections fun z ↦
    isZeroOneForm_structureVariationForm (hf.isPseudoholomorphicAt z) (hYJ (f z))

/-- The `Lᵖ` class of the variation form of a compactly supported variation of `J` is one of the
variations of `J`. -/
theorem mk_mem_structureVariations
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYc : IsCompact Y.tsupport)
    (hYJ : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace)
    (hY : SobolevSection.ofContMDiffSection A.tangentHom volume p 0
      (structureVariationSection f J G Y) ∈ zeroOneSobolevSections A volume p 0) :
    (⟨_, hY⟩ : zeroOneSobolevSections A volume p 0) ∈ structureVariations f J A p :=
  ⟨Y, hYc, hYJ, rfl⟩

/-! ### Surjectivity of the universal operator -/

variable [I.Boundaryless] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [T2Space N] [T2Space S] [ConnectedSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **The universal linearized operator of a simple closed curve is onto** (the surjectivity step in
the proof of McDuff–Salamon, Proposition 3.2.1). Let `f : S → N` be a smooth pseudoholomorphic map
from a closed connected Riemann surface into a boundaryless manifold with a smooth almost complex
structure `J` and a smooth metric, with a smooth metric on `TS` for which the complex structure `j`
of `S` is orthogonal, and let `1 < p < ∞`. If `f` is somewhere injective, then every `Lᵖ`
`(0,1)`-form with values in `f^*(TN, J)` is `D_f ξ` plus a finite linear combination of variation
forms `½ Y(f) ∘ df ∘ j` of smooth compactly supported variations `Y` of `J`: the range of the
Sobolev realization `D_f : W^{1,p} → Lᵖ` and the variations of `J` (`TauCeti.structureVariations`)
span all `Lᵖ` `(0,1)`-forms. -/
theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (structureVariations f J A p) = ⊤ := by
  have := A.compactSpace
  have : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞)
  -- The averaged metric of `f^*(TN, J)` is smooth, and there is a smooth metric connection.
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ E ((f : S → N) *ᵖ (TangentSpace I)) :=
    Bundle.Pullback.isContMDiffRiemannianBundle f
  have hfib := Bundle.ContinuousComplexStructure.isContMDiffRiemannianBundle_fiber
    (IB := 𝓘(ℝ, ℂ)) (V := (f : S → N) *ᵖ (TangentSpace I)) (n := ∞) G (Jf) fun z ↦
      J.contMDiffAt_pullbackComplexStructure (f := f) (n := ⊤) (f.contMDiff z)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ G (Jf).Fiber := hfib
  obtain ⟨cov, hcovs, hcov⟩ :=
    CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible
      (I := 𝓘(ℝ, ℂ)) (F := G) (V := (Jf).Fiber) (n := ⊤) (k := ∞) le_rfl
  have hD := isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf
  have hDs := contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf
  have hV := Bundle.ContinuousComplexStructure.inner_I_smul_I_smul
    (V := (f : S → N) *ᵖ (TangentSpace I)) (Jf)
  refine IsRealCauchyRiemannOperator.range_sobolevL_sup_span_eq_top (V := (Jf).Fiber) A hD
    hDs cov hp hp_top hcov hj hV fun η hη hη01 _ hηT ↦ ?_
  -- A smooth `(0,1)`-form orthogonal to every variation form vanishes, by the injective-point
  -- argument.
  refine eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero
    (μ := riemannianVolume 𝓘(ℝ, ℂ) S) hj hf hfi hη.continuous hη01 fun Y hYc hYJ ↦ ?_
  have hY := ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections
    (A := A) (p := p) hf hYJ
  exact (zeroOneHilbertSchmidtL_ofContMDiffSection (A := A) (μ := volume) (p := p) (k := 0)
    isPositiveDensityMeasure_riemannianVolume hη.continuous hY).symm.trans
      (hηT _ (mk_mem_structureVariations hYc hYJ hY))

end TauCeti
