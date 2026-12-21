/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Subbundle
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
public import TauCeti.Geometry.Symplectic.Finrank
public import TauCeti.Topology.Algebra.Module.Alternating.FiniteDimensional

/-!
# The smooth subbundles of forms of type `(p,q)`

Let `J` be a smooth almost complex structure on a manifold `M` of real dimension `2m`, and let `F`
be a finite-dimensional complex normed space. At every point `x`, the complex-valued
`(p + q)`-forms on `T_x M` of type `(p,q)` for `J x` form a complex subspace
(`ContinuousLinearMap.typeForms`), the range of the fibrewise type projection. This file shows that
these subspaces are the fibres of a smooth complex subbundle of the bundle of complex-valued
`(p + q)`-forms (`TauCeti.SmoothAlmostComplexStructure.hasLocalContMDiffSubbundleFrames_typeForms`,
`TauCeti.SmoothAlmostComplexStructure.typeFormsComplexStructure`).

Two facts give the subbundle:

* the fibrewise type projection is a smooth map of the total space of the bundle of forms
  (`TauCeti.SmoothAlmostComplexStructure.contMDiff_totalSpace_typeProjection`). It is a complex
  polynomial in the derivation induced by `J`, and in bundle coordinates that derivation is a
  continuous bilinear expression in the coordinates of `J` and of the form. The regularity
  statements are proved for forms along an arbitrary map into `M`, here the bundle projection
  (`ContMDiffAt.aeval_alternatingDerivation_sectionAlong`);
* the fibres have constant dimension (`TauCeti.SmoothAlmostComplexStructure.finrank_typeForms`).
  A complex linear isomorphism `(ℂᵐ, i) ≃ (T_x M, J x)` pulls the forms of type `(p,q)` for `J x`
  back to the forms of type `(p,q)` on `ℂᵐ` (`ContinuousLinearMap.typeFormsCongr`), so every fibre
  is modelled on the forms of type `(p,q)` on `ℂᵐ`, of real dimension
  `TauCeti.typeFormsFinrank m F p q`.

A smooth fibrewise projection of constant rank has a smooth range bundle
(`TauCeti.hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range`). Multiplication by `i`
is a smooth complex structure on the bundle of complex-valued forms
(`TauCeti.complexFormComplexStructure`) which preserves every type, so it restricts to the
subbundles. The splitting of every fibre into its types, and its orthogonality for the Hermitian
Gram product when `J` is orthogonal, are the pointwise statements
`ContinuousLinearMap.sum_typeProjection` and
`TauCeti.complexAlternatingFormInner_eq_sum_typeProjection`.

No metric and no integrability of `J` are needed.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 1.2
  and Section 2.6.
-/

public noncomputable section

open Bundle Module Polynomial
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {n : WithTop ℕ∞} {b : N → M} {z₀ : N}

section SectionAlong

variable [IsManifold I 1 M]

/-- Applying a fixed linear map to the values of forms along a map preserves `C^n` regularity. -/
theorem _root_.ContMDiffAt.compContinuousAlternatingMap_sectionAlong (L : F →L[ℝ] G)
    {α : ∀ z, TangentSpace I (b z) [⋀^Fin k]→L[ℝ] Trivial M F (b z)}
    (hα : ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z) (α z)) z₀) :
    ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] G)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] G)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M G x) (b z)
        (L.compContinuousAlternatingMap (α z))) z₀ := by
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hα ⊢
  refine ⟨hα.1, ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin k)
    L).contDiff.comp_contMDiffAt hα.2).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)⟩
  ext v
  simp [ContinuousAlternatingMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization]

/-- The derivation of forms along a map, by a `C^n` endomorphism field of the tangent bundle read
along the same map, preserves `C^n` regularity. -/
theorem _root_.ContMDiffAt.alternatingDerivation_sectionAlong
    {A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {α : ∀ z, TangentSpace I (b z) [⋀^Fin k]→L[ℝ] Trivial M F (b z)}
    (hA : ContMDiffAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b z) (A (b z))) z₀)
    (hα : ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z) (α z)) z₀) :
    ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z)
        ((A (b z)).alternatingDerivation (α z))) z₀ := by
  classical
  rw [contMDiffAt_hom_bundle] at hA
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hα ⊢
  refine ⟨hα.1, (((ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM F
    (ContinuousLinearMap.id ℝ E) (ι := Fin k)).contDiff.comp_contMDiffAt hα.2).clm_apply
      hA.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [hα.1.continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace I) (b z₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (b z₀)))] with z hz
  simpa only [Function.update_self, Function.comp_apply,
    ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply] using
    inCoordinates_alternatingDerivation A
    (Function.update (0 : RoughForm I M F k) (b z) (α z)) (b z₀) (b z) hz

/-- A complex polynomial in the derivation of forms along a map, by a `C^n` endomorphism field of
the tangent bundle, preserves `C^n` regularity. -/
theorem _root_.ContMDiffAt.aeval_alternatingDerivation_sectionAlong
    {A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiffAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b z) (A (b z))) z₀)
    (g : ℂ[X]) {α : ∀ z, TangentSpace I (b z) [⋀^Fin k]→L[ℝ] Trivial M F (b z)}
    (hα : ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z) (α z)) z₀) :
    ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z)
        (aeval (A (b z)).alternatingDerivation g (α z))) z₀ := by
  induction g using Polynomial.induction_on' generalizing α with
  | add g₁ g₂ h₁ h₂ =>
    simpa only [map_add, LinearMap.add_apply] using (h₁ hα).add_sectionAlong (h₂ hα)
  | monomial m c =>
    have hpow : ∀ (m : ℕ) {β : ∀ z, TangentSpace I (b z) [⋀^Fin k]→L[ℝ] Trivial M F (b z)},
        ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
            (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z) (β z)) z₀ →
        ContMDiffAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
          (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
            (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) (b z)
            (((A (b z)).alternatingDerivation ^ m) (β z))) z₀ := by
      intro m
      induction m with
      | zero => intro β hβ; simpa using hβ
      | succ m ih =>
        intro β hβ
        simpa only [pow_succ, mul_apply_eq_comp] using ih (hA.alternatingDerivation_sectionAlong hβ)
    -- `c • β` is `β` followed by multiplication by `c` on the coefficients.
    refine ((hpow m hα).compContinuousAlternatingMap_sectionAlong
      ((c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ)).congr_of_eventuallyEq
        (.of_forall fun z ↦ congrArg (TotalSpace.mk' _ (b z))
          (ContinuousAlternatingMap.ext fun v ↦ ?_))
    simp [aeval_monomial, mul_apply_eq_comp]

end SectionAlong

section ComplexStructure

variable [IsManifold I 1 M]

/-- Multiplication by `i` on complex-valued `k`-forms is a smooth map of the total space of the
bundle of `k`-forms. -/
theorem contMDiff_totalSpace_I_smul_complexForm :
    ContMDiff (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun v : TotalSpace (E [⋀^Fin k]→L[ℝ] F)
          (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) ↦
        TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) v.proj
          (Complex.I • v.snd)) := fun _ ↦
  (contMDiffAt_id.compContinuousAlternatingMap_sectionAlong
    ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ)).congr_of_eventuallyEq
      (.of_forall fun v ↦ congrArg (TotalSpace.mk' _ v.proj)
        (ContinuousAlternatingMap.ext fun w ↦ by simp))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]

/-- The bundle of complex-valued `k`-forms is a complex vector bundle: multiplication by `i` on its
fibres is a continuous complex structure. -/
def complexFormComplexStructure :
    Bundle.ContinuousComplexStructure (E [⋀^Fin k]→L[ℝ] F)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) :=
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  .ofContinuous (fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ _)
    (contMDiff_totalSpace_I_smul_complexForm (n := 0)).continuous
    fun _ v ↦ by simp [smul_smul]

@[simp]
theorem complexFormComplexStructure_apply (x : M)
    (v : TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) :
    complexFormComplexStructure (I := I) (F := F) (k := k) x v = Complex.I • v := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  exact (Bundle.ContinuousComplexStructure.ofContinuous_apply
    (F := E [⋀^Fin k]→L[ℝ] F) (V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x)
    _ _ _ x v).trans rfl

end ComplexStructure

/-- The real dimension of the complex-valued forms of type `(p,q)` on `ℂᵐ`, with values in `F`,
for the standard complex structure of `ℂᵐ`. -/
def typeFormsFinrank (m : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (p q : ℕ) : ℕ :=
  finrank ℝ ((Complex.I • ContinuousLinearMap.id ℝ (Fin m → ℂ)).typeForms (F := F) p q)

namespace SmoothAlmostComplexStructure

variable [IsManifold I ∞ M] (J : SmoothAlmostComplexStructure I M) (p q : ℕ)

/-- The type projection of complex-valued `k`-forms, applied fibrewise, is a smooth map of the
total space of the bundle of `k`-forms. -/
theorem contMDiff_totalSpace_typeProjection :
    ContMDiff (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun v : TotalSpace (E [⋀^Fin k]→L[ℝ] F)
          (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) ↦
        TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x) v.proj
          ((J.toEndomorphism v.proj).typeProjection p q v.snd)) := fun _ ↦ by
  simp only [ContinuousLinearMap.typeProjection_eq_aeval]
  exact ContMDiffAt.aeval_alternatingDerivation_sectionAlong
    (J.toEndomorphism.contMDiff.comp (Bundle.contMDiff_proj _)).contMDiffAt _ contMDiffAt_id

variable [FiniteDimensional ℝ E]

/-- Every fibre of the forms of type `(p,q)` has the real dimension of the forms of type `(p,q)`
on `ℂᵐ`, `2m` being the dimension of `M`. -/
theorem finrank_typeForms (x : M) :
    finrank ℝ ((J.toEndomorphism x).typeForms (F := F) p q) =
      typeFormsFinrank (finrank ℝ E / 2) F p q := by
  let K := J.almostComplexStructureAt x
  have hG : finrank ℝ (TangentSpace I x) = 2 * finrank ℂ (Fin (finrank ℝ E / 2) → ℂ) := by
    simpa only [Module.finrank_fin_fun, VectorBundle.finrank_eq ℝ E (TangentSpace I) x] using
      (Nat.two_mul_div_two_of_even K.even_finrank_real).symm
  obtain ⟨φ, hφ⟩ := K.exists_linearEquiv_I_smul hG
  exact ((ContinuousLinearMap.typeFormsCongr p q φ.toContinuousLinearEquiv fun w ↦ by
    simpa [K] using (hφ w).symm).restrictScalars ℝ).finrank_eq

/-- **The forms of type `(p,q)` form a smooth subbundle.** On a manifold with a smooth almost
complex structure, the complex-valued `(p + q)`-forms of type `(p,q)` have smooth local frames of a
fixed size near every point. -/
theorem hasLocalContMDiffSubbundleFrames_typeForms [FiniteDimensional ℂ F] :
    HasLocalContMDiffSubbundleFrames I ∞ (E [⋀^Fin (p + q)]→L[ℝ] F)
      (Fin (typeFormsFinrank (finrank ℝ E / 2) F p q))
      (fun x ↦ ((J.toEndomorphism x).typeForms (F := F) p q).restrictScalars ℝ) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  refine hasLocalContMDiffSubbundleFrames_of_contMDiff_totalSpace_range
    (F₁ := E [⋀^Fin (p + q)]→L[ℝ] F)
    (fun x ↦ ((J.toEndomorphism x).typeProjection (F := F) p q).restrictScalars ℝ)
    (J.contMDiff_totalSpace_typeProjection p q) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [LinearMap.range_restrictScalars, ContinuousLinearMap.range_typeProjection _ _ _
      (J.apply_apply x)]
  · exact J.finrank_typeForms p q x

variable [FiniteDimensional ℂ F]

/-- **The forms of type `(p,q)` form a complex subbundle.** Multiplication by `i` restricts to a
continuous complex structure on the smooth subbundle of forms of type `(p,q)`
(`TauCeti.SmoothAlmostComplexStructure.hasLocalContMDiffSubbundleFrames_typeForms`), which is thus
a complex vector bundle. -/
def typeFormsComplexStructure :
    letI := subbundleTopology (E [⋀^Fin (p + q)]→L[ℝ] F)
      (F' := Fin (typeFormsFinrank (finrank ℝ E / 2) F p q) → ℝ)
      (fun x ↦ ((J.toEndomorphism x).typeForms (F := F) p q).restrictScalars ℝ)
    letI := (J.hasLocalContMDiffSubbundleFrames_typeForms (F := F) p q).fiberBundle
    letI := (J.hasLocalContMDiffSubbundleFrames_typeForms (F := F) p q).vectorBundle
    Bundle.ContinuousComplexStructure (Fin (typeFormsFinrank (finrank ℝ E / 2) F p q) → ℝ)
      (fun x ↦ ((J.toEndomorphism x).typeForms (F := F) p q).restrictScalars ℝ) :=
  (J.hasLocalContMDiffSubbundleFrames_typeForms (F := F) p q).subbundleComplexStructure
    complexFormComplexStructure
    (contMDiff_totalSpace_I_smul_complexForm.congr fun v ↦ by
      rw [complexFormComplexStructure_apply])
    fun x v hv ↦ by
      rw [complexFormComplexStructure_apply]
      exact Submodule.smul_mem ((J.toEndomorphism x).typeForms p q) Complex.I hv

/-- The complex structure of the forms of type `(p,q)` is multiplication by `i`. -/
@[simp]
theorem coe_typeFormsComplexStructure_apply (x : M)
    (v : ((J.toEndomorphism x).typeForms (F := F) p q).restrictScalars ℝ) :
    letI := subbundleTopology (E [⋀^Fin (p + q)]→L[ℝ] F)
      (F' := Fin (typeFormsFinrank (finrank ℝ E / 2) F p q) → ℝ)
      (fun x ↦ ((J.toEndomorphism x).typeForms (F := F) p q).restrictScalars ℝ)
    letI := (J.hasLocalContMDiffSubbundleFrames_typeForms (F := F) p q).fiberBundle
    letI := (J.hasLocalContMDiffSubbundleFrames_typeForms (F := F) p q).vectorBundle
    (J.typeFormsComplexStructure p q x v : TangentSpace I x [⋀^Fin (p + q)]→L[ℝ] Trivial M F x) =
      Complex.I • (v : TangentSpace I x [⋀^Fin (p + q)]→L[ℝ] Trivial M F x) := by
  rw [typeFormsComplexStructure,
    HasLocalContMDiffSubbundleFrames.subbundleComplexStructure_coe_apply,
    complexFormComplexStructure_apply]

end SmoothAlmostComplexStructure

end TauCeti
