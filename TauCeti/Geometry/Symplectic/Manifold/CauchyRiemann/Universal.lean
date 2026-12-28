/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Cokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Duality
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.UniqueContinuation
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
somewhere injective (the surjectivity step in the proof of McDuff–Salamon, Proposition 3.2.1), even
when `J` may only be varied inside an open set `U` that `f` meets: the range of `D_f` and the
variation forms of the smooth variations of `J` with compact support in `U`
(`TauCeti.structureVariations`) span every `Lᵖ` `(0,1)`-form
(`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`).
This is the surjectivity on which the Sard–Smale construction of regular almost complex structures
rests. The relative form, with `J` held fixed off `U`, is the one needed to make `J` regular while
keeping it prescribed on a fixed region.

**Compatible structures.** When `J` is compatible with a symplectic form `σ`, the regular structures
are sought among the structures compatible with `σ`, whose tangent vectors at `J` are the
variations `Y` which are moreover skew-adjoint for `σ`, `σ(Y v, w) + σ(v, Y w) = 0`, equivalently
`σ(v, Y w) = σ(w, Y v)`. The universal operator is still onto with only these compatible
variations (`TauCeti.compatibleStructureVariations`), supported in `U`, when `J` preserves a
nondegenerate two-form `σ` which tames it at the points of the image of `f` in `U`
(`range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_eq_top`).
The argument is the same, with a compatible variation detecting `η` at an injective point
(`eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).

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
`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem`: the
injective points of a somewhere injective curve are dense, and at each of them mapped into `U` a
variation of `J` localized near the image point, inside `U`, detects `η`. So `η` vanishes on the
nonempty open set `f⁻¹(U)`, and hence everywhere by unique continuation for `D_f^*`
(`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero_of_formalAdjoint_eq_zero`).

## Main definitions

* `TauCeti.structureVariationSection`: the variation form of `Y`, as a continuous section.
* `TauCeti.structureVariationsIn`: the `Lᵖ` classes of the variation forms of the smooth sections
  of `End(TN)` with compact support in a given set and values in given subspaces.
* `TauCeti.structureVariations`: the `Lᵖ` classes of the variation forms of the smooth variations
  of `J` with compact support in a given set.
* `TauCeti.compatibleStructureVariations`: the same for the variations which are moreover
  skew-adjoint for a nondegenerate two-form `σ`.

## Main results

* `TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`:
  for a somewhere injective closed curve meeting an open set `U`, the universal linearized operator
  with variations of `J` supported in `U` is onto.
* `TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_univ_eq_top`:
  the case `U = univ`, all compactly supported variations.
* `range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_eq_top`:
  for `J` preserving a nondegenerate two-form `σ` and tamed by it along the image of `f` in `U`,
  the universal linearized operator with compatible variations of `J` supported in `U` is onto.
* `TauCeti.`
  `range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_univ_eq_top`:
  the case `U = univ` for `J` compatible with `σ`, all compactly supported compatible variations.
* `TauCeti.span_structureVariations_eq_bot_of_mfderiv_eq_zero`: where `df = 0` everywhere, the
  variations of `J` span nothing, so no surjectivity is gained from them. A constant map is the
  case `TauCeti.span_structureVariations_const_eq_bot`.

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

/-- The **variations of `J` with values in `C` supported in `U`** as `Lᵖ` `(0,1)`-forms, for a
subspace `C x` of the endomorphisms of each tangent space: the classes in
`Lᵖ(S, Λ^{0,1} ⊗ f^*(TN, J))` of the variation forms `½ Y(f) ∘ df ∘ j`
(`TauCeti.structureVariationSection`) of the smooth sections `Y` of `End(TN)` with compact support
contained in `U` and with `Y x ∈ C x` at every point. The variations of `J` are the case where `C x`
is the tangent space at `J x` to the complex structures (`TauCeti.structureVariations`), and the
compatible variations for a symplectic form the case where it is the compatible tangent space
(`TauCeti.compatibleStructureVariations`). -/
def structureVariationsIn (C : (x : N) → Submodule ℝ (Module.End ℝ (TangentSpace I x)))
    (U : Set N) : Set (zeroOneSobolevSections A volume p 0) :=
  {w | ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
    IsCompact Y.tsupport ∧ Y.tsupport ⊆ U ∧
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈ C x) ∧
      (w : SobolevSection A.tangentHom volume p 0) =
        SobolevSection.ofContMDiffSection A.tangentHom volume p 0
          (structureVariationSection f J G Y)}

/-- The **variations of `J` supported in `U`** as `Lᵖ` `(0,1)`-forms: the classes in
`Lᵖ(S, Λ^{0,1} ⊗ f^*(TN, J))` of the variation forms `½ Y(f) ∘ df ∘ j`
(`TauCeti.structureVariationSection`) of the smooth sections `Y` of `End(TN)` with compact
support contained in `U` that anticommute with `J`, the tangent vectors at `J` to the almost
complex structures which agree with `J` off `U`. For `U = univ` these are all compactly supported
variations; a smaller `U` holds `J` fixed on a region, as in relative transversality arguments.
Where `f` is pseudoholomorphic these forms are of type `(0,1)`
(`TauCeti.isZeroOneForm_structureVariationForm`); the set consists of the `Lᵖ` `(0,1)`-forms with
the same Sobolev data as one of them. It is `TauCeti.structureVariationsIn` for the tangent spaces
of the complex structures at `J`. -/
def structureVariations (U : Set N) : Set (zeroOneSobolevSections A volume p 0) :=
  structureVariationsIn f J A p (fun x ↦ (J.almostComplexStructureAt x).tangentSpace) U

variable {f J A p} {U V : Set N}

/-- Membership in the variations of `J` with values in `C` supported in `U`. -/
theorem mem_structureVariationsIn
    {C : (x : N) → Submodule ℝ (Module.End ℝ (TangentSpace I x))}
    {w : zeroOneSobolevSections A volume p 0} :
    w ∈ structureVariationsIn f J A p C U ↔
      ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
        IsCompact Y.tsupport ∧ Y.tsupport ⊆ U ∧
          (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈ C x) ∧
          (w : SobolevSection A.tangentHom volume p 0) =
            SobolevSection.ofContMDiffSection A.tangentHom volume p 0
              (structureVariationSection f J G Y) :=
  Iff.rfl

/-- Enlarging the subspaces and the region enlarges the variations of `J` with values in the
subspaces supported in the region. -/
theorem structureVariationsIn_mono
    {C C' : (x : N) → Submodule ℝ (Module.End ℝ (TangentSpace I x))} (hCC' : ∀ x, C x ≤ C' x)
    (hUV : U ⊆ V) :
    structureVariationsIn f J A p C U ⊆ structureVariationsIn f J A p C' V :=
  Set.ofPred_subset_ofPred.2 fun _ ↦ Exists.imp fun _ h ↦
    ⟨h.1, h.2.1.trans hUV, fun x ↦ hCC' x (h.2.2.1 x), h.2.2.2⟩

/-- The `Lᵖ` class of the variation form of a section `Y` of `End(TN)` with compact support in `U`
and values in `C` is one of the variations of `J` with values in `C` supported in `U`. -/
theorem mk_mem_structureVariationsIn
    {C : (x : N) → Submodule ℝ (Module.End ℝ (TangentSpace I x))}
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYc : IsCompact Y.tsupport) (hYU : Y.tsupport ⊆ U)
    (hYC : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈ C x)
    (hY : SobolevSection.ofContMDiffSection A.tangentHom volume p 0
      (structureVariationSection f J G Y) ∈ zeroOneSobolevSections A volume p 0) :
    (⟨_, hY⟩ : zeroOneSobolevSections A volume p 0) ∈ structureVariationsIn f J A p C U :=
  ⟨Y, hYc, hYU, hYC, rfl⟩

/-- The variations of `J` supported in `U` are the variations with values in the tangent spaces at
`J` to the complex structures. -/
theorem structureVariations_eq_structureVariationsIn :
    structureVariations f J A p U =
      structureVariationsIn f J A p (fun x ↦ (J.almostComplexStructureAt x).tangentSpace) U :=
  (rfl)

/-- Membership in the variations of `J` supported in `U`. -/
theorem mem_structureVariations {w : zeroOneSobolevSections A volume p 0} :
    w ∈ structureVariations f J A p U ↔
      ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
        IsCompact Y.tsupport ∧ Y.tsupport ⊆ U ∧
          (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
            (J.almostComplexStructureAt x).tangentSpace) ∧
          (w : SobolevSection A.tangentHom volume p 0) =
            SobolevSection.ofContMDiffSection A.tangentHom volume p 0
              (structureVariationSection f J G Y) :=
  mem_structureVariationsIn

/-- Enlarging the region enlarges the variations of `J` supported in it. -/
theorem structureVariations_mono (hUV : U ⊆ V) :
    structureVariations f J A p U ⊆ structureVariations f J A p V :=
  structureVariationsIn_mono (fun _ ↦ le_rfl) hUV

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

/-- The `Lᵖ` class of the variation form of a variation of `J` with compact support in `U` is one
of the variations of `J` supported in `U`. -/
theorem mk_mem_structureVariations
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYc : IsCompact Y.tsupport) (hYU : Y.tsupport ⊆ U)
    (hYJ : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace)
    (hY : SobolevSection.ofContMDiffSection A.tangentHom volume p 0
      (structureVariationSection f J G Y) ∈ zeroOneSobolevSections A volume p 0) :
    (⟨_, hY⟩ : zeroOneSobolevSections A volume p 0) ∈ structureVariations f J A p U :=
  mk_mem_structureVariationsIn hYc hYU hYJ hY

/-- **A map with vanishing differential has no nonzero variations of `J`.** If `df = 0` everywhere,
as for a constant map, every variation form `½ Y(f) ∘ df ∘ j` vanishes
(`TauCeti.structureVariationForm_eq_zero_of_mfderiv_eq_zero`), so the variations of `J` are at
most the zero form. -/
theorem structureVariations_subset_singleton_zero_of_mfderiv_eq_zero
    (hf : ∀ z, mfderiv 𝓘(ℝ, ℂ) I f z = 0) :
    structureVariations f J A p U ⊆ {0} := by
  rintro w ⟨Y, -, -, -, hw⟩
  have h0 : structureVariationSection f J G Y = 0 := by
    ext z : 1
    rw [structureVariationSection_apply, structureVariationForm_eq_zero_of_mfderiv_eq_zero J (hf z),
      ContMDiffSection.coe_zero, Pi.zero_apply]
  rw [Set.mem_singleton_iff, ← Submodule.coe_eq_zero, hw, h0]
  exact map_zero _

/-- If `df = 0` everywhere, as for a constant map, the variations of `J` span nothing: the
universal linearized operator has the range of `D_f` alone, and no transversality is gained by
varying `J`. -/
theorem span_structureVariations_eq_bot_of_mfderiv_eq_zero
    (hf : ∀ z, mfderiv 𝓘(ℝ, ℂ) I f z = 0) :
    Submodule.span ℝ (structureVariations f J A p U) = ⊥ :=
  Submodule.span_eq_bot.2 fun _ hw ↦
    structureVariations_subset_singleton_zero_of_mfderiv_eq_zero hf hw

/-- **A constant map has no variations of `J`.** For the constant map at `y`, the variation forms
`½ Y(u) ∘ du ∘ j` of all variations `Y` of `J` vanish, since `du = 0`, so they span nothing and
the universal linearized operator has the range of the linearized operator alone. -/
theorem span_structureVariations_const_eq_bot (y : N)
    (A : FiniteBundleAtlas ℂ S G (J.pullbackComplexStructure (ContMDiffMap.const y)).Fiber) :
    Submodule.span ℝ (structureVariations (ContMDiffMap.const y) J A p U) = ⊥ :=
  span_structureVariations_eq_bot_of_mfderiv_eq_zero fun _ ↦ mfderiv_const

/-! ### The compatible variations of `J` as `Lᵖ` forms -/

variable (f J A p) in
/-- The **compatible variations of `J` supported in `U`** as `Lᵖ` `(0,1)`-forms, for a
nondegenerate two-form `σ` on `N`: the classes in `Lᵖ(S, Λ^{0,1} ⊗ f^*(TN, J))` of the variation
forms `½ Y(f) ∘ df ∘ j` (`TauCeti.structureVariationSection`) of the smooth sections `Y` of
`End(TN)` with compact support contained in `U` that lie at every point in the compatible tangent
space of `J` (`TauCeti.SymplecticForm.compatibleTangentSpace`): `Y` anticommutes with `J` and is
skew-adjoint for `σ`, `σ(Y v, w) + σ(v, Y w) = 0`. When `σ` and `J` are compatible these are the
tangent vectors at `J` to the almost complex structures compatible with `σ` which agree with `J`
off `U`. It is `TauCeti.structureVariationsIn` for the compatible tangent spaces, and so lies among
the variations of `J` supported in `U`
(`TauCeti.compatibleStructureVariations_subset_structureVariations`). -/
def compatibleStructureVariations {σ : SmoothTwoForm I N} (hσ : σ.IsNondegenerate) (U : Set N) :
    Set (zeroOneSobolevSections A volume p 0) :=
  structureVariationsIn f J A p
    (fun x ↦ (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) U

/-- The compatible variations of `J` supported in `U` are the variations with values in the
compatible tangent spaces. -/
theorem compatibleStructureVariations_eq_structureVariationsIn {σ : SmoothTwoForm I N}
    {hσ : σ.IsNondegenerate} :
    compatibleStructureVariations f J A p hσ U = structureVariationsIn f J A p
      (fun x ↦ (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) U :=
  (rfl)

/-- Membership in the compatible variations of `J` supported in `U`. -/
theorem mem_compatibleStructureVariations {σ : SmoothTwoForm I N} {hσ : σ.IsNondegenerate}
    {w : zeroOneSobolevSections A volume p 0} :
    w ∈ compatibleStructureVariations f J A p hσ U ↔
      ∃ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
        IsCompact Y.tsupport ∧ Y.tsupport ⊆ U ∧
          (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
            (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) ∧
          (w : SobolevSection A.tangentHom volume p 0) =
            SobolevSection.ofContMDiffSection A.tangentHom volume p 0
              (structureVariationSection f J G Y) :=
  mem_structureVariationsIn

/-- Enlarging the region enlarges the compatible variations of `J` supported in it. -/
theorem compatibleStructureVariations_mono {σ : SmoothTwoForm I N} {hσ : σ.IsNondegenerate}
    (hUV : U ⊆ V) :
    compatibleStructureVariations f J A p hσ U ⊆ compatibleStructureVariations f J A p hσ V :=
  structureVariationsIn_mono (fun _ ↦ le_rfl) hUV

/-- The `Lᵖ` class of the variation form of a compatible variation of `J` with compact support in
`U` is one of the compatible variations of `J` supported in `U`. Where `f` is pseudoholomorphic the
membership `hY` holds
(`TauCeti.ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections` with
`TauCeti.SymplecticForm.compatibleTangentSpace_le_tangentSpace`). -/
theorem mk_mem_compatibleStructureVariations {σ : SmoothTwoForm I N} {hσ : σ.IsNondegenerate}
    {Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hYc : IsCompact Y.tsupport) (hYU : Y.tsupport ⊆ U)
    (hYσ : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x))
    (hY : SobolevSection.ofContMDiffSection A.tangentHom volume p 0
      (structureVariationSection f J G Y) ∈ zeroOneSobolevSections A volume p 0) :
    (⟨_, hY⟩ : zeroOneSobolevSections A volume p 0) ∈ compatibleStructureVariations f J A p hσ U :=
  mk_mem_structureVariationsIn hYc hYU hYσ hY

/-- The compatible variations of `J` supported in `U` are variations of `J` supported in `U`. -/
theorem compatibleStructureVariations_subset_structureVariations {σ : SmoothTwoForm I N}
    {hσ : σ.IsNondegenerate} :
    compatibleStructureVariations f J A p hσ U ⊆ structureVariations f J A p U :=
  structureVariationsIn_mono (fun _ ↦ SymplecticForm.compatibleTangentSpace_le_tangentSpace)
    subset_rfl

/-! ### Surjectivity of the universal operator -/

variable [I.Boundaryless] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
  [T2Space N] [T2Space S] [ConnectedSpace S] [MeasurableSpace S] [BorelSpace S]

omit [T2Space N] in
/-- The surjectivity argument for variations of `J` with values in subspaces `C x` of the
variations at each point: the range of `D_f` and the variations of `J` with values in `C`
supported in `U` (`TauCeti.structureVariationsIn`) span all `Lᵖ` `(0,1)`-forms as soon as a
continuous `(0,1)`-form `L²`-orthogonal to these variation forms vanishes over `U`, and `U` meets
the image of `f`. -/
private theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_eq_top
    [CompactSpace S] [IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
    (C : (x : N) → Submodule ℝ (Module.End ℝ (TangentSpace I x)))
    (hC : ∀ x, C x ≤ (J.almostComplexStructureAt x).tangentSpace)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) (hU : IsOpen U) {z₀ : S}
    (hz₀ : f z₀ ∈ U)
    (hvan : ∀ η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z,
      Continuous (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z)) →
      (∀ z, (ofComplexManifold ℂ S).IsZeroOneForm (η z)) →
      (∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
        IsCompact Y.tsupport → Y.tsupport ⊆ U →
          (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈ C x) →
        ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z)))
          ∂(riemannianVolume 𝓘(ℝ, ℂ) S) = 0) →
      ∀ z, f z ∈ U → η z = 0) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (structureVariationsIn f J A p C U) = ⊤ := by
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
    hDs cov hp hp_top hcov hj hV fun η hη hη01 hDη hηT ↦ ?_
  -- A smooth `(0,1)`-form orthogonal to every variation form of a variation supported in `U`
  -- vanishes over `U`.
  have hηU (z : S) (hz : z ∈ f ⁻¹' U) : η z = 0 := by
    refine hvan η hη.continuous hη01 (fun Y hYc hYU hYC ↦ ?_) z hz
    have hY := ofContMDiffSection_structureVariationSection_mem_zeroOneSobolevSections
      (A := A) (p := p) hf fun x ↦ hC x (hYC x)
    exact (zeroOneHilbertSchmidtL_ofContMDiffSection (A := A) (μ := volume) (p := p) (k := 0)
      isPositiveDensityMeasure_riemannianVolume hη.continuous hY).symm.trans
        (hηT _ (mk_mem_structureVariationsIn hYc hYU hYC hY))
  -- `f⁻¹(U)` is a nonempty open set and `D_f^* η = 0`, so `η` vanishes by unique continuation.
  exact hD.eq_zero_of_eqOn_zero_of_formalAdjoint_eq_zero cov hj hDs (hη.of_le (by simp)) hη01 hDη
    (hU.preimage f.contMDiff.continuous) ⟨z₀, hz₀⟩ hηU

/-- **The universal linearized operator of a simple closed curve is onto, relative to a region**
(the surjectivity step in the proof of McDuff–Salamon, Proposition 3.2.1, with `J` varied only
inside `U`). Let `f : S → N` be a smooth pseudoholomorphic map from a closed connected Riemann
surface into a boundaryless manifold with a smooth almost complex structure `J` and a smooth metric,
with a smooth metric on `TS` for which the complex structure `j` of `S` is orthogonal, and let
`1 < p < ∞`. Let `U` be an open subset of `N` containing a point of the image of `f`. If `f` is
somewhere injective, then every `Lᵖ` `(0,1)`-form with values in `f^*(TN, J)` is `D_f ξ` plus a
finite linear combination of variation forms `½ Y(f) ∘ df ∘ j` of smooth variations `Y` of `J`
with compact support in `U`: the range of the Sobolev realization `D_f : W^{1,p} → Lᵖ` and the
variations of `J` supported in `U` (`TauCeti.structureVariations`) span all `Lᵖ` `(0,1)`-forms. -/
theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f) (hU : IsOpen U) {z₀ : S} (hz₀ : f z₀ ∈ U) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (structureVariations f J A p U) = ⊤ := by
  have : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞)
  have := A.compactSpace
  -- The variations of `J` are those with values in the tangent spaces of the complex structures.
  rw [structureVariations_eq_structureVariationsIn]
  exact range_sobolevL_linearizedCauchyRiemannOperator_sup_span_eq_top
    (fun x ↦ (J.almostComplexStructureAt x).tangentSpace) (fun _ ↦ le_rfl) hp hp_top hj hf hU hz₀
    fun η hη hη01 h z hz ↦
      eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem
        (μ := riemannianVolume 𝓘(ℝ, ℂ) S) hj hf hfi hη hη01 hU h hz

/-- **The universal linearized operator of a simple closed curve is onto with compatible
variations of `J`, relative to a region** (the surjectivity step in the proof of McDuff–Salamon,
Proposition 3.2.1, for almost complex structures compatible with a symplectic form, with `J`
varied only inside `U`). Let `σ` be a nondegenerate two-form on `N` preserved by `J`, taming `J`
at the points of the image of `f` in `U`. In the setting of
`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top`,
every `Lᵖ` `(0,1)`-form with values in `f^*(TN, J)` is `D_f ξ` plus a finite linear combination of
variation forms `½ Y(f) ∘ df ∘ j` of smooth sections `Y` of `End(TN)` with compact support in `U`
which lie at every point in the compatible tangent space of `J`: the range of `D_f` and the
compatible variations of `J` supported in `U` (`TauCeti.compatibleStructureVariations`) span all
`Lᵖ` `(0,1)`-forms. For `U = univ` these are all compactly supported compatible variations, and
`σ` need only tame `J` along the image of `f`. -/
theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_eq_top
    {σ : SmoothTwoForm I N} (hσ : σ.IsNondegenerate) (hJσ : σ.Invariant J)
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f) (hU : IsOpen U)
    (hJ : ∀ z, f z ∈ U →
      (hσ.symplecticFormAt (f z)).Tames (J.almostComplexStructureAt (f z)))
    {z₀ : S} (hz₀ : f z₀ ∈ U) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (compatibleStructureVariations f J A p hσ U) = ⊤ := by
  have : IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞)
  have := A.compactSpace
  -- The compatible variations of `J` are those with values in the compatible tangent spaces.
  rw [compatibleStructureVariations_eq_structureVariationsIn]
  exact range_sobolevL_linearizedCauchyRiemannOperator_sup_span_eq_top
    (fun x ↦ (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x))
    (fun _ ↦ SymplecticForm.compatibleTangentSpace_le_tangentSpace) hp hp_top hj hf hU hz₀
    fun η hη hη01 h z hz ↦
      hσ.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem hJσ
        (μ := riemannianVolume 𝓘(ℝ, ℂ) S) hj hf hfi hη hη01 hU hJ h hz

/-- **The universal linearized operator of a simple closed curve is onto** (the surjectivity step in
the proof of McDuff–Salamon, Proposition 3.2.1). Let `f : S → N` be a smooth pseudoholomorphic map
from a closed connected Riemann surface into a boundaryless manifold with a smooth almost complex
structure `J` and a smooth metric, with a smooth metric on `TS` for which the complex structure `j`
of `S` is orthogonal, and let `1 < p < ∞`. If `f` is somewhere injective, then every `Lᵖ`
`(0,1)`-form with values in `f^*(TN, J)` is `D_f ξ` plus a finite linear combination of variation
forms `½ Y(f) ∘ df ∘ j` of smooth compactly supported variations `Y` of `J`: the range of the
Sobolev realization `D_f : W^{1,p} → Lᵖ` and the variations of `J` (`TauCeti.structureVariations`)
span all `Lᵖ` `(0,1)`-forms. -/
theorem range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_univ_eq_top
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (structureVariations f J A p univ) = ⊤ :=
  range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_eq_top hp hp_top hj
    hf hfi isOpen_univ (mem_univ (f (Classical.arbitrary S)))

/-- **The universal linearized operator of a simple closed curve is onto with compatible
variations** (McDuff–Salamon, Proposition 3.2.1, for compatible almost complex structures). Let
`J` be compatible with a two-form `σ` on `N`: `σ` is preserved by `J` and tames it. Under the
hypotheses of
`TauCeti.range_sobolevL_linearizedCauchyRiemannOperator_sup_span_structureVariations_univ_eq_top`,
the range of the Sobolev realization `D_f : W^{1,p} → Lᵖ` and the variation forms
`½ Y(f) ∘ df ∘ j` of the smooth compactly supported variations `Y` of `J` tangent to the
`σ`-compatible structures (`TauCeti.compatibleStructureVariations` with `U = univ`) still span all
`Lᵖ` `(0,1)`-forms. This is the surjectivity on which the Sard–Smale construction of regular
`σ`-compatible almost complex structures rests. -/
theorem
  range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_univ_eq_top
    {σ : SmoothTwoForm I N} (hσJ : σ.Compatible J) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f) :
    (IsRealCauchyRiemannOperator.sobolevL (V := (Jf).Fiber) A
        (isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator f J G hf)
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator f J G hf) volume p).range ⊔
      Submodule.span ℝ (compatibleStructureVariations f J A p hσJ.isNondegenerate univ) = ⊤ :=
  range_sobolevL_linearizedCauchyRiemannOperator_sup_span_compatibleStructureVariations_eq_top
    hσJ.isNondegenerate hσJ.invariant hp hp_top hj hf hfi isOpen_univ
    (fun z _ ↦ hσJ.isNondegenerate.tames_iff.1 hσJ.tames (f z))
    (mem_univ (f (Classical.arbitrary S)))

end TauCeti
