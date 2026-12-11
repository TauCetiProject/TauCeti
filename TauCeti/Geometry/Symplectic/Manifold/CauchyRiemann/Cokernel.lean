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
import TauCeti.LinearAlgebra.Complex.Module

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
  a continuous `(0,1)`-form `η` orthogonal to all variation forms vanishes
  (`TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`),
  since the injective points of `f` are dense
  (`TauCeti.IsSomewhereInjective.dense_setOf_isInjectivePoint`).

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
(`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffSection_mem_tangentSpace_pairing_pos`).

## Main definitions

* `TauCeti.structureVariationForm f J z B`: the one-form `½ B ∘ df_z ∘ j_z` at `z` for an
  endomorphism `B` of `T_{f z} N`, linear in `B`.

## Main results

* `TauCeti.isZeroOneForm_structureVariationForm`: it is a `(0,1)`-form for `B` anticommuting with
  `J`.
* `TauCeti.eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero`: a
  one-form orthogonal to the variation forms vanishes at injective points.
* `TauCeti.eq_zero_of_isSomewhereInjective_of_forall_integral_hilbertSchmidtInner_eq_zero`: for a
  somewhere injective closed curve, it vanishes everywhere.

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
    rw [add_apply, map_add, fiberEquiv_structureVariationFormAux_apply,
      fiberEquiv_structureVariationFormAux_apply, fiberEquiv_structureVariationFormAux_apply,
      add_apply]
    exact smul_add (2⁻¹ : ℝ) (_ : TangentSpace I (f z)) _
  map_smul' c B := by
    ext v
    apply ((Jf).fiberEquiv z).injective
    rw [RingHom.id_apply, smul_apply, map_smul,
      fiberEquiv_structureVariationFormAux_apply, fiberEquiv_structureVariationFormAux_apply,
      smul_apply]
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
    rw [hJJ, hBJ, map_neg, map_smul, map_neg, hJJ, smul_neg, smul_neg, _root_.neg_neg, smul_neg]
  exact key _

/-! ### Variations detect cokernel elements -/

section Cokernel

/-- The vector field near `z₀` which is `1` in the trivialization of `TS` at `z₀`. -/
private def refVector (z₀ z : S) : TangentSpace 𝓘(ℝ, ℂ) z :=
  (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) z₀).symm z 1

/-- Near `z₀`, the reference vector field is continuous and nonzero. -/
private theorem eventually_continuousAt_refVector_and_ne_zero (z₀ : S) :
    ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun y ↦ TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℝ, ℂ)) y
      (refVector z₀ y)) z ∧ refVector z₀ z ≠ 0 := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) z₀
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z₀)]
    with z hz
  refine ⟨(e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
    fun y hy ↦ ⟨hy, mem_univ _⟩).continuousAt (e.open_baseSet.mem_nhds hz), ?_⟩
  intro h0
  have h : ((e.continuousLinearEquivAt ℝ z hz).symm : ℂ → TangentSpace 𝓘(ℝ, ℂ) z) 1 = 0 := by
    rw [e.symm_continuousLinearEquivAt_eq hz, e.symmL_apply hz]
    exact h0
  exact one_ne_zero ((e.continuousLinearEquivAt ℝ z hz).symm.map_eq_zero_iff.1 h)

variable [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [FiniteDimensional ℂ G] [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]

/-- `f^*(TN, J)` as a real vector bundle, by restriction of scalars. -/
local instance : VectorBundle ℝ G (Jf).Fiber := VectorBundle.restrictScalars ℝ ℂ G (Jf).Fiber

/-- Applying a smooth section `Y` of `End(TN)` to the image under `df` of a continuous tangent
field `w` of `S`, read in `f^*(TN, J)`, gives a continuous section. -/
private theorem continuousAt_fiberEquiv_symm_apply
    (Y : Cₛ^∞⟮I; E →L[ℝ] E, fun x : N ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯)
    {w : Π y : S, TangentSpace 𝓘(ℝ, ℂ) y} {z : S}
    (hw : ContinuousAt (fun y ↦ TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℝ, ℂ)) y (w y)) z) :
    ContinuousAt (fun y ↦ TotalSpace.mk' G (E := (Jf).Fiber) y
      (((Jf).fiberEquiv y).symm (Y (f y) (mfderiv 𝓘(ℝ, ℂ) I f y (w y))))) z := by
  have h₁ : ContinuousAt (fun y ↦ (⟨f y, mfderiv 𝓘(ℝ, ℂ) I f y (w y)⟩ : TangentBundle I N)) z :=
    (f.contMDiff.continuous_tangentMap (by simp)).continuousAt.comp hw
  have h₂ : ContinuousAt (fun y ↦
      (⟨f y, Y (f y) (mfderiv 𝓘(ℝ, ℂ) I f y (w y))⟩ : TangentBundle I N)) z :=
    (Y.contMDiff.continuous.continuousAt.comp
      f.contMDiff.continuous.continuousAt).clm_bundle_apply h₁
  have h₃ : ContinuousAt (fun y ↦ TotalSpace.mk' E (E := (f : S → N) *ᵖ (TangentSpace I)) y
      (Y (f y) (mfderiv 𝓘(ℝ, ℂ) I f y (w y)))) z :=
    (inducing_pullbackTotalSpaceEmbedding E (TangentSpace I) f).continuousAt_iff.2
      (continuousAt_id.prodMk h₂)
  simpa only [Function.comp_def,
    Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply] using
    ((Jf).totalSpaceHomeomorph G).symm.continuous.continuousAt.comp h₃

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

omit [FiniteDimensional ℝ E] [RiemannianBundle fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z] in
/-- A nonzero `(0,1)`-form at `z` vanishes at no nonzero tangent vector: it intertwines
multiplication by `i` with `-i`. -/
private theorem apply_ne_zero_of_isZeroOneForm {z : S}
    {η : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z} (hη : (ofComplexManifold ℂ S).IsZeroOneForm η)
    (hη₀ : η ≠ 0) {v : TangentSpace 𝓘(ℝ, ℂ) z} (hv : v ≠ 0) : η v ≠ 0 := by
  let A : (Jf).Fiber z →ₗ[ℝ] (Jf).Fiber z := -(Complex.I • LinearMap.id)
  have hI := isZeroOneForm_iff.1 hη ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z)
  rw [ofComplexManifold_apply, smul_eq_mul, mul_one] at hI
  exact fun h₀ ↦ hη₀ <| ContinuousLinearMap.coe_injective <|
    η.toLinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero (A := A) hI
      (fun v ↦ by simp [A, smul_smul]) hv h₀

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : N ↦ TangentSpace I x]
  [RiemannianBundle fun z : S ↦ TangentSpace 𝓘(ℝ, ℂ) z] in
/-- The derivative of a pseudoholomorphic map at a point where it is nonzero vanishes at no
nonzero tangent vector `j v`: it intertwines `j` with `J`. -/
private theorem mfderiv_apply_ne_zero {z : S}
    (hf : IsPseudoholomorphicAt (ofComplexManifold ℂ S) J f z)
    (hdf : mfderiv 𝓘(ℝ, ℂ) I f z ≠ 0) {v : TangentSpace 𝓘(ℝ, ℂ) z} (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℂ) I f z (ofComplexManifold ℂ S z v) ≠ 0 := by
  have hI := hf.mfderiv_apply_commute ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z)
  rw [ofComplexManifold_apply, smul_eq_mul, mul_one] at hI
  rw [ofComplexManifold_apply_tangentSpace]
  exact fun h₀ ↦ hdf <| ContinuousLinearMap.coe_injective <|
    (mfderiv 𝓘(ℝ, ℂ) I f z).toLinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero
      (A := (J.toEndomorphism (f z)).toLinearMap) hI
      (J.apply_apply (f z)) (smul_ne_zero Complex.I_ne_zero hv) h₀

/-- Near a point `z₀` near which `f` is pseudoholomorphic and `η` is a continuous `(0,1)`-form,
the pairing of `η` with the variation form of a smooth variation `Y` of `J` is continuous: near
each point it is `⟪η y (e y), Y (f y) (df (j (e y)))⟫ / ⟪e y, e y⟫` for the reference vector
field `e`. -/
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
      (J.almostComplexStructureAt x).tangentSpace) :
    ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ variationPairing η z (Y (f z))) z := by
  have he := eventually_continuousAt_refVector_and_ne_zero (S := S) z₀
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
  have he := eventually_continuousAt_refVector_and_ne_zero (S := S) z₀
  -- At `z₀`: a nonzero value `η z₀ e₀` and a nonzero vector `df (j e₀)`.
  obtain ⟨-, he₀⟩ := he.self_of_nhds
  set e₀ := refVector z₀ z₀
  have hf₀ := hf.self_of_nhds
  have hηe₀ := apply_ne_zero_of_isZeroOneForm hη01.self_of_nhds hη₀ he₀
  have hdf₀ := mfderiv_apply_ne_zero hf₀ hdf he₀
  -- A variation `A₀` of `J (f z₀)` sending `df (j e₀)` to `η z₀ e₀` pairs positively with `η`.
  obtain ⟨A₀, hA₀, hA₀e⟩ := (J.almostComplexStructureAt (f z₀)).exists_mem_tangentSpace_apply_eq
    hdf₀ ((Jf).fiberEquiv z₀ (η z₀ e₀))
  have hpos : 0 < variationPairing η z₀ (LinearMap.toContinuousLinearMap A₀) := by
    rw [variationPairing_apply_eq_inner_div hj hf₀ hη01.self_of_nhds (by simpa using hA₀) he₀,
      LinearMap.coe_toContinuousLinearMap', hA₀e, ContinuousLinearEquiv.symm_apply_apply]
    exact div_pos (real_inner_self_pos.2 hηe₀) (real_inner_self_pos.2 he₀)
  have := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨Y, hYc, hYW, hYJ, hYpos⟩ := J.exists_contMDiffSection_mem_tangentSpace_pairing_pos
    (μ := μ) (variationPairing η) (Eventually.of_forall fun z ↦ f.contMDiff.continuous.continuousAt)
    (eventually_continuousAt_variationPairing hj hf hη hη01) hinj (by simpa using hA₀) hpos hW
  simp only [variationPairing_apply] at hYpos
  exact hYpos.ne' (h Y hYc hYW hYJ)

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
    η = 0 := by
  -- `η` vanishes at every injective point of `f`.
  have h₀ (z : S) (hz : IsInjectivePoint 𝓘(ℝ, ℂ) I f z) : η z = 0 := by
    have hinj : (𝓝 (f z)).comap f ≤ 𝓝 z := by
      simpa only [(isInjectivePoint_iff.1 hz).2, nhdsSet_singleton] using
        f.contMDiff.continuous.isClosedMap.comap_nhds_le (y := f z)
    have hdf : mfderiv 𝓘(ℝ, ℂ) I f z ≠ 0 := fun h₀ ↦ one_ne_zero (α := ℂ) <|
      hz.injective_mfderiv (a₁ := (1 : ℂ)) (a₂ := 0) (by rw [h₀]; rfl)
    exact eq_zero_of_forall_integral_hilbertSchmidtInner_structureVariationForm_eq_zero (μ := μ) hj
      (Eventually.of_forall hf.isPseudoholomorphicAt) (Eventually.of_forall fun y ↦ hη.continuousAt)
      (Eventually.of_forall hη01) hinj hdf univ_mem fun Y hYc _ hYJ ↦ h Y hYc hYJ
  -- The injective points are dense, and the zero set of the continuous section `η` is closed.
  have hD := hfi.dense_setOf_isInjectivePoint (f.contMDiff.of_le (by simp)) hf
  funext z
  have hcl := isClosed_eq hη (Bundle.Trivialization.continuous_zeroSection ℝ (F := ℂ →L[ℝ] G)
    (E := fun z ↦ TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] (Jf).Fiber z))
  have hz := hcl.closure_subset_iff.2 (fun y hy ↦ by simp [zeroSection, h₀ y hy]) (hD z)
  simpa [zeroSection] using hz

end Cokernel

end TauCeti
