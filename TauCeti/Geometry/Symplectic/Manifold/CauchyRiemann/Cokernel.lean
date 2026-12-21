/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Variation
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HilbertSchmidt
public import TauCeti.Topology.VectorBundle.Complex.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.Pullback
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
public import TauCeti.Topology.FiberBundle.Separation
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Variations of the almost complex structure and the cokernel of `D_f`

Let `f : S → N` be a pseudoholomorphic map from a Riemann surface into a manifold with a smooth
almost complex structure `J`. In the transversality theory of pseudoholomorphic curves the
Cauchy–Riemann section `∂bar_J f = ½ (df + J(f) ∘ df ∘ j)` is differentiated both in the map `f`,
which gives the linearized operator `D_f` (`TauCeti.linearizedCauchyRiemannOperator`), and in the
almost complex structure `J`. A variation `Y` of `J`, a section of `End(TN)` anticommuting with
`J`, changes it by the `f^*(TN, J)`-valued one-form `½ Y(f) ∘ df ∘ j`, the variation form
`z ↦ structureVariationForm f J z (Y (f z))` (`TauCeti.structureVariationForm`). Where `f` is
pseudoholomorphic this is a `(0,1)`-form (`TauCeti.isZeroOneForm_structureVariationForm`).

The universal linearized operator `(ξ, Y) ↦ D_f ξ + ½ Y(f) ∘ df ∘ j` is onto as soon as no nonzero
element of the cokernel of `D_f` is `L²`-orthogonal to all the variation forms. That cokernel is
represented by the smooth `(0,1)`-forms `η` with `D_f^* η = 0`
(`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivQuotientRange`). This file proves the
vanishing statement of McDuff–Salamon's proof of Proposition 3.2.1:

* **at an injective point.** If `η` is continuous and of type `(0,1)` near an injective point
  `z₀` of `f` (`df_{z₀} ≠ 0`, and points with image close to `f z₀` are close to `z₀`), and
  `∫ ⟪η, ½ Y(f) ∘ df ∘ j⟫_HS = 0` for every smooth variation `Y` supported near `f z₀`, then
  `η z₀ = 0`
  (`TauCeti.eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero`);
* **for a simple closed curve.** If `f` is somewhere injective and `S` is compact and connected,
  a continuous `(0,1)`-form `η` orthogonal to the variation forms of the variations supported in an
  open set `U` vanishes at every point mapped into `U`
  (`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem`),
  since the injective points of `f` are dense
  (`TauCeti.IsSomewhereInjective.dense_setOf_isInjectivePoint`), hence dense in the open set
  `f⁻¹(U)`. For `U = N`, an `η` orthogonal to all variation forms vanishes
  (`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`).

Both hold with the smaller class of variations tangent to the compatible almost complex
structures of a two-form `σ` on `N` preserved by `J`: those `Y` which are moreover skew-adjoint for
`σ` (`TauCeti.SymplecticForm.compatibleTangentSpace`). At an injective point it is enough that `σ`
be nondegenerate and tame `J` there
(`TauCeti.SmoothTwoForm.IsNondegenerate.`
`eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero`), and for a simple
closed curve that `J` be `σ`-compatible, again relative to an open set `U`
(`TauCeti.SmoothTwoForm.Compatible.`
`eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem`) or for
all variations
(`TauCeti.SmoothTwoForm.Compatible.`
`eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`). Some compatible
variation still sends any nonzero vector to any vector at a point where `J` is `σ`-compatible
(`TauCeti.SymplecticForm.Compatible.exists_mem_compatibleTangentSpace_apply_eq`), and such a value
extends to a compatible variation localized near the image point
(`TauCeti.SmoothTwoForm.IsNondegenerate.`
`exists_contMDiffSection_mem_compatibleTangentSpace_integral_pairing_pos`).

The proof reads the pairing pointwise. For `(0,1)`-forms `η` and `θ`, compatible metrics and a
nonzero tangent vector `v`, `⟪η, θ⟫_HS = 2 ⟪η v, θ v⟫ / ⟪v, v⟫`
(`IsZeroOneForm.hilbertSchmidtInner_eq_two_mul_inner_apply_div` in
`TauCeti.SmoothAlmostComplexStructure`), so with `v` a continuous nonvanishing vector field near
`z₀` the pairing of `η` with the variation form of `Y` is `⟪η v, Y(f) (df (j v))⟫ / ⟪v, v⟫`,
continuous near `z₀`. At `z₀` the vectors `η z₀ v` and `df (j v)` are nonzero: `η z₀` and `df_{z₀}`
are nonzero real-linear maps out of `ℂ` which intertwine multiplication by `i` with a complex
structure up to sign, so they vanish at no nonzero vector. Some endomorphism anticommuting with
`J (f z₀)` sends `df (j v)` to `η z₀ v`
(`TauCeti.AlmostComplexStructure.exists_mem_tangentSpace_apply_eq`). Localizing such a variation
near the injective point gives a positive pairing
(`SmoothAlmostComplexStructure.exists_contMDiffSection_mem_tangentSpace_integral_pairing_pos`).

## Main definitions

* `TauCeti.structureVariationForm f J z B`: the one-form `½ B ∘ df_z ∘ j_z` at `z` for an
  endomorphism `B` of `T_{f z} N`, linear in `B`.

## Main results

* `TauCeti.isZeroOneForm_structureVariationForm`: it is a `(0,1)`-form for `B` anticommuting with
  `J`.
* `TauCeti.continuous_structureVariationForm`: the variation form of a smooth section of `End(TN)`
  is a continuous one-form.
* `TauCeti.structureVariationForm_eq_zero_of_mfderiv_eq_zero`: it vanishes where `df = 0`.
* `TauCeti.eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero`: a
  one-form orthogonal to the variation forms vanishes at injective points.
* `TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem`:
  for a somewhere injective closed curve, a one-form orthogonal to the variation forms of the
  variations supported in an open set `U` vanishes over `U`.
* `TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`: for a
  somewhere injective closed curve, a one-form orthogonal to all variation forms vanishes
  everywhere.
* `TauCeti.SmoothTwoForm.IsNondegenerate.`
  `eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero`,
  `TauCeti.SmoothTwoForm.Compatible.`
  `eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem` and
  `TauCeti.SmoothTwoForm.Compatible.`
  `eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`: the same for
  one-forms orthogonal only to the variations tangent to the `σ`-compatible structures.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.2 (Proposition 3.2.1 and its proof, and
  Lemma 3.2.2).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) (J : SmoothAlmostComplexStructure I N)

/-- The complex structure `x ↦ J (f x)` on the pullback of the tangent bundle of `N` along `f`. -/
local notation "Jf" => (SmoothAlmostComplexStructure.pullbackComplexStructure J f)

/-- The `f^*(TN, J)`-valued one-form `½ B ∘ df_z ∘ j_z` at `z`, for an endomorphism `B` of
`T_{f z} N`; the underlying map of `TauCeti.structureVariationForm`. -/
private def structureVariationFormAux (z : S)
    (B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z :=
  (2⁻¹ : ℝ) •
    (((Jf).fiberEquiv z).symm : ((f : S → N) *ᵖ (TangentSpace I)) z →L[ℝ] (Jf).Fiber z).comp
    (B.comp ((mfderiv 𝓘(ℝ, ℂ) I f z).comp ((ofComplexManifold ℂ S).toEndomorphism z)))

private theorem fiberEquiv_structureVariationFormAux_apply (z : S)
    (B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (Jf).fiberEquiv z (structureVariationFormAux f J z B v) =
      (2⁻¹ : ℝ) • B (mfderiv 𝓘(ℝ, ℂ) I f z (ofComplexManifold ℂ S z v)) := by
  rw [structureVariationFormAux, smul_apply, map_smul]
  -- `fiberEquiv` undoes its inverse, applied to `B (df_z (i v))`.
  exact congrArg _ (((Jf).fiberEquiv z).apply_symm_apply _)

/-- The **variation of the Cauchy–Riemann section in the direction of a variation of `J`**: for
an endomorphism `B` of `T_{f z} N`, the `f^*(TN, J)`-valued one-form `½ B ∘ df_z ∘ j_z` at `z`,
where `j` is the complex structure of `S`. For a variation `Y` of `J`, the one-form
`z ↦ structureVariationForm f J z (Y (f z))` is `½ Y(f) ∘ df ∘ j`, the derivative of
`∂bar_J f = ½ (df + J(f) ∘ df ∘ j)` along a path of almost complex structures through `J` with
velocity `Y`; together with `D_f` it makes up the universal linearized operator of transversality
arguments. -/
def structureVariationForm (z : S) :
    (TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) →ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) where
  toFun := structureVariationFormAux f J z
  map_add' B B' := by
    ext v
    apply ((Jf).fiberEquiv z).injective
    simp only [add_apply, map_add, fiberEquiv_structureVariationFormAux_apply]
    -- The fibre of `f *ᵖ TN` at `z` is `T_{f z} N`, with the same addition.
    exact smul_add (2⁻¹ : ℝ) (_ : TangentSpace I (f z)) _
  map_smul' c B := by
    ext v
    apply ((Jf).fiberEquiv z).injective
    simp only [RingHom.id_apply, smul_apply, map_smul, fiberEquiv_structureVariationFormAux_apply]
    exact smul_comm (2⁻¹ : ℝ) c (_ : TangentSpace I (f z))

/-- The value of the variation form at `v`, read in `f *ᵖ TN`: `½ B (df_z (i v))`. -/
@[simp]
theorem fiberEquiv_structureVariationForm_apply (z : S)
    (B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (Jf).fiberEquiv z (structureVariationForm f J z B v) =
      (2⁻¹ : ℝ) • B (mfderiv 𝓘(ℝ, ℂ) I f z (ofComplexManifold ℂ S z v)) :=
  fiberEquiv_structureVariationFormAux_apply f J z B v

/-- The value of the variation form at `v`: `½ B (df_z (i v))`, read in `f^*(TN, J)`. -/
theorem structureVariationForm_apply (z : S)
    (B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    structureVariationForm f J z B v =
      (2⁻¹ : ℝ) • ((Jf).fiberEquiv z).symm
        (B (mfderiv 𝓘(ℝ, ℂ) I f z (ofComplexManifold ℂ S z v))) := by
  rw [structureVariationForm, LinearMap.coe_mk, AddHom.coe_mk, structureVariationFormAux,
    smul_apply]
  -- The composite is applied factor by factor.
  rfl

variable {f} in
/-- **The variation form vanishes where `df = 0`.** At a point where the differential of `f`
vanishes, as everywhere for a constant map, the one-form `½ B ∘ df_z ∘ j_z` is zero for every
endomorphism `B`, so varying `J` does not move the Cauchy–Riemann section there. -/
theorem structureVariationForm_eq_zero_of_mfderiv_eq_zero {z : S}
    (hf : mfderiv 𝓘(ℝ, ℂ) I f z = 0) (B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) :
    structureVariationForm f J z B = 0 := by
  ext v
  apply ((Jf).fiberEquiv z).injective
  rw [fiberEquiv_structureVariationForm_apply, hf]
  simp only [zero_apply, map_zero, smul_zero]
  -- The fibre of `f *ᵖ TN` at `z` is `T_{f z} N`, with the same zero.
  rfl

variable {f J}

/-- **The variation form is a `(0,1)`-form** at a point where `f` is pseudoholomorphic, for a
variation `B` anticommuting with `J (f z)`. -/
theorem isZeroOneForm_structureVariationForm {z : S}
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z)
    {B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)}
    (hB : (B : Module.End ℝ (TangentSpace I (f z))) ∈
      (J.almostComplexStructureAt (f z)).tangentSpace) :
    (ofComplexManifold ℂ S).IsZeroOneForm (structureVariationForm f J z B) := by
  rw [isZeroOneForm_iff]
  intro v
  apply ((Jf).fiberEquiv z).injective
  rw [map_neg, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
    fiberEquiv_structureVariationForm_apply, fiberEquiv_structureVariationForm_apply,
    pullbackComplexStructure_apply, hf.mfderiv_apply_commute, hf.mfderiv_apply_commute]
  -- `B (J w) = -J (B w)` and `J (J w) = -w`, with `w = df_z v`.
  have hBJ (w : TangentSpace I (f z)) :
      B (J.toEndomorphism (f z) w) = -J.toEndomorphism (f z) (B w) := by
    simpa [almostComplexStructureAt_apply] using
      AlmostComplexStructure.mem_tangentSpace_iff_apply.1 hB w
  have hJJ (w : TangentSpace I (f z)) : J.toEndomorphism (f z) (J.toEndomorphism (f z) w) = -w :=
    J.apply_apply (f z) w
  -- The equation lives in `f *ᵖ TN`; state it in `T_{f z} N`, where `J (f z)` acts.
  have key (w : TangentSpace I (f z)) :
      (2⁻¹ : ℝ) • B (J.toEndomorphism (f z) (J.toEndomorphism (f z) w)) =
        -J.toEndomorphism (f z) ((2⁻¹ : ℝ) • B (J.toEndomorphism (f z) w)) := by
    simp only [hJJ, hBJ, map_neg, map_smul, smul_neg, _root_.neg_neg]
  exact key _

/-! ### Variations detect cokernel elements -/

section Cokernel

variable [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-- Applying a smooth section `Y` of `End(TN)` to the image under `df` of a continuously varying
tangent vector `g x` of `S`, read in `f^*(TN, J)` over the base point of `g x`, is continuous. -/
private theorem continuousAt_fiberEquiv_symm_apply {X : Type*} [TopologicalSpace X]
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    {g : X → TangentBundle 𝓘(ℝ, ℂ) S} {x : X} (hg : ContinuousAt g x) :
    ContinuousAt (fun x ↦ TotalSpace.mk' G (E := (Jf).Fiber) (g x).proj
      (((Jf).fiberEquiv (g x).proj).symm
        (Y (f (g x).proj) (mfderiv 𝓘(ℝ, ℂ) I f (g x).proj (g x).snd)))) x := by
  have hp : ContinuousAt (fun x ↦ (g x).proj) x :=
    (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))).continuousAt.comp hg
  have h₁ : ContinuousAt (fun x ↦
      (⟨f (g x).proj, mfderiv 𝓘(ℝ, ℂ) I f (g x).proj (g x).snd⟩ : TangentBundle I N)) x :=
    (f.contMDiff.continuous_tangentMap (by simp)).continuousAt.comp hg
  have h₂ : ContinuousAt (fun x ↦ (⟨f (g x).proj,
      Y (f (g x).proj) (mfderiv 𝓘(ℝ, ℂ) I f (g x).proj (g x).snd)⟩ : TangentBundle I N)) x :=
    (Y.contMDiff.continuous.continuousAt.comp
      (f.contMDiff.continuous.continuousAt.comp hp)).clm_bundle_apply h₁
  have h₃ : ContinuousAt (fun x ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I))
      (g x).proj (Y (f (g x).proj) (mfderiv 𝓘(ℝ, ℂ) I f (g x).proj (g x).snd))) x :=
    (inducing_pullbackTotalSpaceEmbedding E (TangentSpace I) f).continuousAt_iff.2 (hp.prodMk h₂)
  simpa only [Function.comp_def,
    Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply] using
    ((Jf).totalSpaceHomeomorph G).symm.continuous.continuousAt.comp h₃

variable (f J G) in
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
  -- `f^*(TN, J)`.
  have hj : Continuous fun q : TangentBundle 𝓘(ℝ, ℂ) S ↦
      (⟨q.proj, (ofComplexManifold ℂ S).toEndomorphism q.proj q.snd⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    ((ofComplexManifold ℂ S).toEndomorphism.contMDiff.continuous.comp
      (FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ)))).clm_bundle_apply continuous_id
  convert continuous_iff_continuousAt.2 fun q ↦
    continuousAt_fiberEquiv_symm_apply ((2⁻¹ : ℝ) • Y) hj.continuousAt using 2 with q
  rw [structureVariationForm_apply]
  congr 1
  exact (map_smul ((Jf).fiberEquiv q.proj).symm (2⁻¹ : ℝ) _).symm

/-- A continuous one-form along a somewhere injective pseudoholomorphic map from a compact
connected Riemann surface vanishes at every point mapped into an open set `U` as soon as it vanishes
at every injective point mapped into `U`, given through its two properties: `df ≠ 0` there, and
points whose image is close to its image are close to it. The injective points are dense, hence
dense in the open set `f⁻¹(U)`. -/
private theorem eq_zero_of_forall_comap_nhds_le
    [T2Space N] [I.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space S]
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z}
    (hη : Continuous fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z))
    {U : Set N} (hU : IsOpen U)
    (h₀ : ∀ z, f z ∈ U → (𝓝 (f z)).comap f ≤ 𝓝 z → mfderiv 𝓘(ℝ, ℂ) I f z ≠ 0 → η z = 0)
    {z : S} (hz : f z ∈ U) :
    η z = 0 := by
  -- `η` vanishes at every injective point of `f` over `U`.
  have h₀' (y : S) (hy : IsInjectivePoint 𝓘(ℝ, ℂ) I f y) (hyU : f y ∈ U) : η y = 0 := by
    have hinj : (𝓝 (f y)).comap f ≤ 𝓝 y := by
      simpa only [(isInjectivePoint_iff.1 hy).2, nhdsSet_singleton] using
        f.contMDiff.continuous.isClosedMap.comap_nhds_le (y := f y)
    exact h₀ y hyU hinj (mfderiv_ne_zero_of_injective hy.injective_mfderiv)
  -- The injective points are dense, so those over the open set `f⁻¹(U)` are dense in it, and the
  -- zero set of the continuous section `η` is closed.
  have hD := hfi.dense_setOf_isInjectivePoint (f.contMDiff.of_le (by simp)) hf
  have hcl := isClosed_eq hη (Bundle.Trivialization.continuous_zeroSection ℝ (F := ℂ →L[ℝ] G)
    (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z))
  have hz' := hcl.closure_subset_iff.2 (fun y hy ↦ by simp [zeroSection, h₀' y hy.2 hy.1])
    (hD.open_subset_closure_inter (hU.preimage f.contMDiff.continuous) hz)
  simpa [zeroSection] using hz'

variable [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [RiemannianBundle (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]

/-- The pairing `B ↦ ⟪η z, structureVariationForm f J z B⟫_HS` of an endomorphism `B` of
`T_{f z} N` with a one-form `η z`. -/
private def variationPairing (η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) (z : S) :
    (TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) →ₗ[ℝ] ℝ :=
  (η z).hilbertSchmidtInnerL.toLinearMap ∘ₗ structureVariationForm f J z

omit [FiniteDimensional ℝ E] in
private theorem variationPairing_apply (η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z)
    (z : S) (B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)) :
    variationPairing η z B = (η z).hilbertSchmidtInner (structureVariationForm f J z B) := by
  rw [variationPairing, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.hilbertSchmidtInnerL_apply]

omit [FiniteDimensional ℝ E] in
/-- Near a point where `f` is pseudoholomorphic and `η` is a `(0,1)`-form, the pairing of `η`
with the variation form of a variation `Y` is read off a nonzero vector `v`:
`⟪η, ½ Y(f) df j⟫_HS = ⟪η v, Y(f) (df (j v))⟫ / ⟪v, v⟫`. -/
private theorem variationPairing_apply_eq_inner_div
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z} {z : S}
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z)
    (hη : (ofComplexManifold ℂ S).IsZeroOneForm (η z))
    {B : TangentSpace I (f z) →L[ℝ] TangentSpace I (f z)}
    (hB : (B : Module.End ℝ (TangentSpace I (f z))) ∈
      (J.almostComplexStructureAt (f z)).tangentSpace)
    {v : TangentSpace 𝓘(ℝ, ℂ) z} (hv : v ≠ 0) :
    variationPairing η z B = ⟪η z v, ((Jf).fiberEquiv z).symm
      (B (mfderiv 𝓘(ℝ, ℂ) I f z (ofComplexManifold ℂ S z v)))⟫ / ⟪v, v⟫ := by
  have hθ := isZeroOneForm_structureVariationForm hf hB
  have hV := Bundle.ContinuousComplexStructure.inner_I_smul_I_smul
      (V := (f : S → N) *ᵖ (TangentSpace I)) (Jf) z
  have h2 := hη.hilbertSchmidtInner_eq_two_mul_inner_apply_div hθ (hj z) hV
    Complex.finrank_real_complex hv
  -- `variationPairing η z B` is the Hilbert–Schmidt pairing with the variation form of `B`.
  rw [variationPairing_apply, h2]
  rw [structureVariationForm_apply, real_inner_smul_right]
  ring

/-- Near a point `z₀` near which `f` is pseudoholomorphic and `η` is a continuous `(0,1)`-form,
the pairing of `η` with the variation form of a smooth variation `Y` of `J` is continuous: near
each point it is `⟪η y (e y), Y (f y) (df (j (e y)))⟫ / ⟪e y, e y⟫` for a tangent field `e`
continuous and nonzero near `z₀`. -/
private theorem eventually_continuousAt_variationPairing
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z} {z₀ : S}
    (hf : ∀ᶠ z in 𝓝 z₀, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z)) z)
    (hη01 : ∀ᶠ z in 𝓝 z₀, (ofComplexManifold ℂ S).IsZeroOneForm (η z))
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    (hY : ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace)
    {e : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z}
    (he : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun y ↦ TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℝ, ℂ)) y
      (e y)) z ∧ e z ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ variationPairing η z (Y (f z))) z := by
  filter_upwards [eventually_eventually_nhds.2 (hf.and (hη01.and he)), hη, he]
    with z hz hηz hez
  have hjz := ((ofComplexManifold ℂ S).toEndomorphism.contMDiff.continuous.continuousAt
    (x := z)).clm_bundle_apply hez.1
  have : IsContinuousRiemannianBundle E ((f : S → N) *ᵖ (TangentSpace I)) :=
    Bundle.Pullback.instIsContinuousRiemannianBundle f
  have := Bundle.ContinuousComplexStructure.isContinuousRiemannianBundle_fiber
    (V := (f : S → N) *ᵖ (TangentSpace I)) (Jf) G
  refine ContinuousAt.congr (((hηz.clm_bundle_apply hez.1).inner_bundle
    (continuousAt_fiberEquiv_symm_apply Y hjz)).div (hez.1.inner_bundle hez.1)
      (inner_self_ne_zero.2 hez.2)) ?_
  filter_upwards [hz] with y hy
  exact (variationPairing_apply_eq_inner_div hj hy.1 hy.2.1 (hY (f y)) hy.2.2.2).symm

omit [FiniteDimensional ℝ E] in
/-- The linear algebra at a point `z₀` where `f` is pseudoholomorphic with `df_{z₀} ≠ 0` and
`η z₀` is a nonzero `(0,1)`-form: there are a tangent field `e` of `S`, continuous and nonzero
near `z₀`, and vectors `a ≠ 0` and `b` of `T_{f z₀} N` such that every endomorphism anticommuting
with `J (f z₀)` which sends `a` to `b` pairs positively with `η` at `z₀`. Here `a = df (j e₀)` and
`b` is `η z₀ e₀` for `e₀ = e z₀`. -/
private theorem exists_pos_variationPairing_of_apply_eq
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z} {z₀ : S}
    (hf₀ : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z₀)
    (hη01₀ : (ofComplexManifold ℂ S).IsZeroOneForm (η z₀))
    (hdf : mfderiv 𝓘(ℝ, ℂ) I f z₀ ≠ 0) (hη₀ : η z₀ ≠ 0) :
    ∃ e : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z, (∀ᶠ z in 𝓝 z₀, ContinuousAt
        (fun y ↦ TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℝ, ℂ)) y (e y)) z ∧ e z ≠ 0) ∧
      ∃ a b : TangentSpace I (f z₀), a ≠ 0 ∧
        ∀ B : TangentSpace I (f z₀) →L[ℝ] TangentSpace I (f z₀),
          (B : Module.End ℝ (TangentSpace I (f z₀))) ∈
            (J.almostComplexStructureAt (f z₀)).tangentSpace →
          B a = b → 0 < variationPairing η z₀ B := by
  -- The first vector field `e` of the local frame of `TS` at `z₀` is continuous and nonzero
  -- near `z₀`.
  set t := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) z₀
  let e := t.localFrame Complex.basisOneI 0
  have he : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun y ↦ TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℝ, ℂ)) y
      (e y)) z ∧ e z ≠ 0 := by
    filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀)]
      with z hz
    refine ⟨(contMDiffAt_localFrame_of_mem (I := 𝓘(ℝ, ℂ)) (n := ∞) t _ 0 hz).continuousAt, ?_⟩
    simp only [e]
    rw [t.localFrame_apply_of_mem_baseSet _ hz]
    exact (t.basisAt _ hz).ne_zero 0
  -- At `z₀`: a nonzero value `η z₀ e₀` and a nonzero vector `df (j e₀)`.
  obtain ⟨-, he₀⟩ := he.self_of_nhds
  set e₀ := e z₀
  have hηe₀ := hη01₀.apply_ne_zero hη₀ he₀
  have hdf₀ : mfderiv 𝓘(ℝ, ℂ) I f z₀ (ofComplexManifold ℂ S z₀ e₀) ≠ 0 := by
    rw [ofComplexManifold_apply_tangentSpace]
    exact (map_ne_zero_iff _ (hf₀.injective_mfderiv_iff_ne_zero.2 hdf)).2
      (smul_ne_zero (M := ℂ) Complex.I_ne_zero he₀)
  -- An endomorphism sending `df (j e₀)` to `η z₀ e₀` pairs positively with `η`.
  refine ⟨e, he, _, (Jf).fiberEquiv z₀ (η z₀ e₀), hdf₀, fun B hB hBa ↦ ?_⟩
  rw [variationPairing_apply_eq_inner_div hj hf₀ hη01₀ hB he₀, hBa,
    ContinuousLinearEquiv.symm_apply_apply]
  exact div_pos (real_inner_self_pos.2 hηe₀) (real_inner_self_pos.2 he₀)

variable [T2Space N] [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ℂ (fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z)]

/-- **Variations of `J` detect cokernel elements of `D_f` at injective points** (McDuff–Salamon,
the proof of Proposition 3.2.1). Let `f : S → N` be a smooth map from a Riemann surface into a
manifold with a smooth almost complex structure `J`, pseudoholomorphic near `z₀`, with metrics on
`TS` for which the complex structure `j` of `S` is orthogonal and on `TN`, and let `η` be a
`f^*(TN, J)`-valued one-form, continuous and of type `(0,1)` near `z₀`. Suppose that `z₀` is an
injective point of `f`: `df_{z₀} ≠ 0` and points whose image is close to `f z₀` are close to `z₀`.
If `η` is `L²`-orthogonal to the variation form `½ Y(f) ∘ df ∘ j` of every smooth variation `Y`
of `J` (anticommuting with `J`) with compact support in a neighbourhood `W` of `f z₀`, then
`η z₀ = 0`. -/
theorem eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero
    [MeasurableSpace S] [OpensMeasurableSpace S] [T2Space S] {μ : Measure S}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z} {z₀ : S}
    (hf : ∀ᶠ z in 𝓝 z₀, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z)) z)
    (hη01 : ∀ᶠ z in 𝓝 z₀, (ofComplexManifold ℂ S).IsZeroOneForm (η z))
    (hinj : (𝓝 (f z₀)).comap f ≤ 𝓝 z₀) (hdf : mfderiv 𝓘(ℝ, ℂ) I f z₀ ≠ 0)
    {W : Set N} (hW : W ∈ 𝓝 (f z₀))
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ W →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J.almostComplexStructureAt x).tangentSpace) →
      ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z))) ∂μ = 0) :
    η z₀ = 0 := by
  by_contra hη₀
  obtain ⟨e, he, a, b, ha, hpos⟩ := exists_pos_variationPairing_of_apply_eq hj
    hf.self_of_nhds hη01.self_of_nhds hdf hη₀
  -- A variation `A₀` of `J (f z₀)` sending `a` to `b` pairs positively with `η`; localize it.
  obtain ⟨A₀, hA₀, hA₀a⟩ :=
    (J.almostComplexStructureAt (f z₀)).exists_mem_tangentSpace_apply_eq ha b
  have := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨Y, hYc, hYW, hYJ, hYpos⟩ :=
    J.exists_contMDiffSection_mem_tangentSpace_integral_pairing_pos (μ := μ)
      (variationPairing η) (Eventually.of_forall fun z ↦ f.contMDiff.continuous.continuousAt)
      (fun Y hY ↦ eventually_continuousAt_variationPairing hj hf hη hη01 Y hY he) hinj
      (A₀ := LinearMap.toContinuousLinearMap A₀) (by simpa using hA₀)
      (hpos _ (by simpa using hA₀) (by simpa using hA₀a)) hW
  simp only [variationPairing_apply] at hYpos
  exact hYpos.ne' (h Y hYc hYW hYJ)

/-- **A `(0,1)`-form orthogonal to the variations of `J` supported in an open set vanishes over
it** (the relative form of McDuff–Salamon, the proof of Proposition 3.2.1). Let `f : S → N` be a
smooth somewhere injective pseudoholomorphic map from a compact connected Riemann surface into a
Hausdorff manifold with a smooth almost complex structure `J`, with metrics on `TS`, for which the
complex structure `j` of `S` is orthogonal, and on `TN`, and let `U` be an open subset of `N`. A
continuous `f^*(TN, J)`-valued `(0,1)`-form `η` which is `L²`-orthogonal to the variation form
`½ Y(f) ∘ df ∘ j` of every smooth variation `Y` of `J` with compact support in `U` vanishes at
every point `z` with `f z ∈ U`. -/
theorem eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem
    [I.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    {μ : Measure S} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z}
    (hη : Continuous fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z))
    (hη01 : ∀ z, (ofComplexManifold ℂ S).IsZeroOneForm (η z)) {U : Set N} (hU : IsOpen U)
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ U →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J.almostComplexStructureAt x).tangentSpace) →
      ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z))) ∂μ = 0)
    {z : S} (hz : f z ∈ U) :
    η z = 0 :=
  eq_zero_of_forall_comap_nhds_le hf hfi hη hU (fun _ hyU hinj hdf ↦
    eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero (μ := μ) hj
      (Eventually.of_forall hf.isPseudoholomorphicAt) (Eventually.of_forall fun _ ↦ hη.continuousAt)
      (Eventually.of_forall hη01) hinj hdf (hU.mem_nhds hyU) h) hz

/-- **A `(0,1)`-form orthogonal to all variations of `J` vanishes** (McDuff–Salamon, the proof of
Proposition 3.2.1). Let `f : S → N` be a smooth somewhere injective
pseudoholomorphic map from a compact connected Riemann surface into a Hausdorff manifold with a
smooth almost complex structure `J`, with metrics on `TS`, for which the complex structure `j` of
`S` is orthogonal, and on `TN`. A continuous `f^*(TN, J)`-valued `(0,1)`-form `η` which is
`L²`-orthogonal to the variation form `½ Y(f) ∘ df ∘ j` of every smooth variation `Y` of `J` with
compact support vanishes. -/
theorem eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero
    [I.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    {μ : Measure S} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z}
    (hη : Continuous fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z))
    (hη01 : ∀ z, (ofComplexManifold ℂ S).IsZeroOneForm (η z))
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (J.almostComplexStructureAt x).tangentSpace) →
      ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z))) ∂μ = 0) :
    η = 0 :=
  funext fun _ ↦
    eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem (μ := μ)
      hj hf hfi hη hη01 isOpen_univ (fun Y hYc _ hYJ ↦ h Y hYc hYJ) (mem_univ _)

/-! ### Variations of compatible almost complex structures -/

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I N}

/-- **Compatible variations of `J` detect cokernel elements of `D_f` at injective points**
(McDuff–Salamon, the proof of Proposition 3.2.1, with Lemma 3.2.2 for compatible structures). Let
`σ` be a nondegenerate two-form on `N` preserved by `J` and taming `J` at `f z₀`. Under the
hypotheses of
`TauCeti.eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero`, if `η`
is `L²`-orthogonal only to the variation forms `½ Y(f) ∘ df ∘ j` of the smooth variations `Y` of
`J` with compact support in `W` which are tangent to the `σ`-compatible structures
(anticommuting with `J` and skew-adjoint for `σ` at every point), then still `η z₀ = 0`. -/
theorem
    IsNondegenerate.eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero
    [MeasurableSpace S] [OpensMeasurableSpace S] [T2Space S] {μ : Measure S}
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hσ : σ.IsNondegenerate) (hJσ : σ.Invariant J)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z} {z₀ : S}
    (hJ₀ : (hσ.symplecticFormAt (f z₀)).Tames (J.almostComplexStructureAt (f z₀)))
    (hf : ∀ᶠ z in 𝓝 z₀, IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z)) z)
    (hη01 : ∀ᶠ z in 𝓝 z₀, (ofComplexManifold ℂ S).IsZeroOneForm (η z))
    (hinj : (𝓝 (f z₀)).comap f ≤ 𝓝 z₀) (hdf : mfderiv 𝓘(ℝ, ℂ) I f z₀ ≠ 0)
    {W : Set N} (hW : W ∈ 𝓝 (f z₀))
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ W →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)) →
      ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z))) ∂μ = 0) :
    η z₀ = 0 := by
  by_contra hη₀
  obtain ⟨e, he, a, b, ha, hpos⟩ := exists_pos_variationPairing_of_apply_eq hj
    hf.self_of_nhds hη01.self_of_nhds hdf hη₀
  -- A compatible variation `A₀` of `J (f z₀)` sending `a` to `b` pairs positively with `η`.
  obtain ⟨A₀, hA₀, hA₀a⟩ := (SymplecticForm.Compatible.of_tames
    (hσ.invariant_iff.1 hJσ (f z₀)) hJ₀).exists_mem_compatibleTangentSpace_apply_eq ha b
  have := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨Y, hYc, hYW, hYJ, hYpos⟩ :=
    hσ.exists_contMDiffSection_mem_compatibleTangentSpace_integral_pairing_pos (μ := μ) hJσ
      (variationPairing η) (Eventually.of_forall fun z ↦ f.contMDiff.continuous.continuousAt)
      (fun Y hY ↦ eventually_continuousAt_variationPairing hj hf hη hη01 Y
        (fun x ↦ SymplecticForm.compatibleTangentSpace_le_tangentSpace (hY x)) he) hinj
      (A₀ := LinearMap.toContinuousLinearMap A₀) (by simpa using hA₀)
      (hpos _ (by simpa using SymplecticForm.compatibleTangentSpace_le_tangentSpace hA₀)
        (by simpa using hA₀a)) hW
  simp only [variationPairing_apply] at hYpos
  exact hYpos.ne' (h Y hYc hYW hYJ)

/-- **A `(0,1)`-form orthogonal to the compatible variations of `J` supported in an open set
vanishes over it** (the relative form of McDuff–Salamon, the proof of Proposition 3.2.1, for
compatible structures). Let `J` be compatible with a two-form `σ` on `N`: `σ` is preserved by `J`
and tames it. Under the hypotheses of
`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem`, a
continuous `(0,1)`-form `η` which is `L²`-orthogonal to the variation forms `½ Y(f) ∘ df ∘ j` of
the smooth variations `Y` of `J` with compact support in the open set `U` which are tangent to the
`σ`-compatible structures (anticommuting with `J` and skew-adjoint for `σ` at every point)
vanishes at every point `z` with `f z ∈ U`. -/
theorem
    Compatible.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem
    [I.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    {μ : Measure S} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hσJ : σ.Compatible J)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z}
    (hη : Continuous fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z))
    (hη01 : ∀ z, (ofComplexManifold ℂ S).IsZeroOneForm (η z)) {U : Set N} (hU : IsOpen U)
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ U →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hσJ.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
          (J.almostComplexStructureAt x)) →
      ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z))) ∂μ = 0)
    {z : S} (hz : f z ∈ U) :
    η z = 0 :=
  eq_zero_of_forall_comap_nhds_le hf hfi hη hU (fun y hyU hinj hdf ↦
    IsNondegenerate.eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero
      (μ := μ) hσJ.isNondegenerate hσJ.invariant hj
      (hσJ.isNondegenerate.tames_iff.1 hσJ.tames (f y))
      (Eventually.of_forall hf.isPseudoholomorphicAt)
      (Eventually.of_forall fun _ ↦ hη.continuousAt) (Eventually.of_forall hη01) hinj hdf
      (hU.mem_nhds hyU) h) hz

/-- **A `(0,1)`-form orthogonal to all compatible variations of `J` vanishes** (McDuff–Salamon,
the proof of Proposition 3.2.1, for compatible structures). Let `J` be compatible with a two-form
`σ` on `N`: `σ` is preserved by `J` and tames it. Under the hypotheses of
`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`, a
continuous `(0,1)`-form `η` which is `L²`-orthogonal to the variation forms `½ Y(f) ∘ df ∘ j` of
the compactly supported smooth variations `Y` of `J` tangent to the `σ`-compatible structures
(anticommuting with `J` and skew-adjoint for `σ` at every point) vanishes. -/
theorem Compatible.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero
    [I.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space S] [MeasurableSpace S]
    [OpensMeasurableSpace S]
    {μ : Measure S} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hσJ : σ.Compatible J)
    (hj : ∀ z (u v : TangentSpace 𝓘(ℝ, ℂ) z),
      ⟪ofComplexManifold ℂ S z u, ofComplexManifold ℂ S z v⟫ = ⟪u, v⟫)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hfi : IsSomewhereInjective 𝓘(ℝ, ℂ) I f)
    {η : Π z : S, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z}
    (hη : Continuous fun z ↦ TotalSpace.mk' (ℂ →L[ℝ] G)
      (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z) z (η z))
    (hη01 : ∀ z, (ofComplexManifold ℂ S).IsZeroOneForm (η z))
    (h : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hσJ.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
          (J.almostComplexStructureAt x)) →
      ∫ z, (η z).hilbertSchmidtInner (structureVariationForm f J z (Y (f z))) ∂μ = 0) :
    η = 0 :=
  funext fun _ ↦
    hσJ.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero_of_mem
      (μ := μ) hj hf hfi hη hη01 isOpen_univ (fun Y hYc _ hYJ ↦ h Y hYc hYJ) (mem_univ _)

end SmoothTwoForm

end Cokernel

end TauCeti
