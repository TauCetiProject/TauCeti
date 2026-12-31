/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ConjugateDeterminant
import TauCeti.Geometry.Manifold.FiberBundle.Associated.EquivariantMap

/-!
# Self-dual two-forms of the charge conjugate of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X`, and let
`s' = s.chargeConj` be its charge conjugate, whose principal bundle is the extension of that of `s`
along charge conjugation `χ` of `Spinᶜ(4)`. Since `χ` covers the identity rotation, `g` and `χ g`
act in the same way on the model two-vectors
(`TauCeti.SpinCStructure.TwoFormModel.chargeConj_smul`), and

`κ : Λ⁺_s x ≃ Λ⁺_{s'} x`,  `[p, α] ↦ [[p, 1], α]`

is a well-defined linear equivalence of the self-dual two-form bundles of `s` and `s'`
(`TauCeti.SpinCStructure.selfDualTwoFormBundleChargeConjEquiv`). It is smooth, and it is the
identity on two-forms of `E`: it carries the self-dual part of a two-form in `Λ⁺_s` to the
self-dual part of the same form in `Λ⁺_{s'}`. As the conjugate `Ā` of a determinant connection `A`
has the opposite curvature, `F_Ā⁺ = -κ F_A⁺`.

With the identity `q(j ψ) = -q(ψ)` for charge conjugation of positive spinors, this compares the
curvature equations of the two structures:

`(-η)⁺ = q(j ψ)` in `Λ⁺_{s'}` if and only if `η⁺ = q(ψ)` in `Λ⁺_s`.

## Main definitions

* `TauCeti.SpinCStructure.selfDualTwoFormBundleChargeConjEquiv`: the identification `κ` on fibres.
* `TauCeti.SpinCStructure.selfDualChargeConjSection`: the identification `κ` of smooth sections.
* `TauCeti.SpinCStructure.selfDualChargeConjSectionLinearEquiv`: the same map, as an equivalence
  linear over the smooth real functions.

## Main results

* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_chargeConj_selfDualPartForm`: the
  self-dual parts for `s` and `s'` are the same form.
* `TauCeti.SpinCStructure.selfDualPartForm_chargeConj`: `κ` commutes with the self-dual part of
  two-forms.
* `TauCeti.SpinCStructure.selfDualTwoVector_chargeConj`: `κ` is the identity on two-vectors.
* `TauCeti.SpinCStructure.selfDualPartForm_chargeConj_neg_eq_quadraticTwoFormSelfDual_iff`: the
  comparison of the curvature equations at a point.
* `TauCeti.SpinCStructure.selfDualCurvatureSection_chargeConj_conjDetConnection`:
  `F_Ā⁺ = -κ F_A⁺`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §1.1.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- Charge conjugation of `Spinᶜ(4)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm 4 0) hpos)

/-- Charge conjugation of `Spinᶜ(4)` is continuous. -/
local notation "hχ" => spinCGroup.continuous_chargeConj (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_chargeConjFormModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The identification of self-dual two-forms -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (o hQ b) in
/-- **The self-dual two-forms of the charge conjugate** are those of `s`: the fibrewise linear
equivalence `κ : Λ⁺_s x ≃ Λ⁺_{s'} x`, `[p, α] ↦ [[p, 1], α]`, for the charge conjugate `s'` of `s`
(`TauCeti.SpinCStructure.selfDualTwoFormBundleChargeConjEquiv_mk`). It is well defined because
charge conjugation of `Spinᶜ(4)` covers the identity rotation. -/
def selfDualTwoFormBundleChargeConjEquiv (s : SpinCStructure F E 4) (x : X) :
    s.selfDualTwoFormBundle o hQ b x ≃L[ℝ] s.chargeConj.selfDualTwoFormBundle o hQ b x :=
  (Extend.associatedContinuousLinearEquiv ℝ (P := s.P) (F := TwoFormModel.selfDual o hQ b) χ hχ
    (fun g α ↦ (TwoFormModel.chargeConj_smul_selfDual g α).symm) x).symm

/-- **The identification of self-dual two-forms in a frame**: `[p, α] ↦ [[p, 1], α]`. -/
@[simp]
theorem selfDualTwoFormBundleChargeConjEquiv_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel.selfDual o hQ b) :
    s.selfDualTwoFormBundleChargeConjEquiv o hQ b x (AssociatedBundle.mk SpinC p α) =
      AssociatedBundle.mk (P := s.chargeConj.P) SpinC (s.chargeConjInl x p) α := by
  rw [chargeConjInl_def]
  exact Extend.associatedContinuousLinearEquiv_symm_mk χ hχ _ p α

/-- **The inverse identification in a frame**: `[[p, h], α] ↦ [p, h • α]`. -/
@[simp]
theorem selfDualTwoFormBundleChargeConjEquiv_symm_mk (s : SpinCStructure F E 4) {x : X}
    (p : s.P x) (h : SpinC) (α : TwoFormModel.selfDual o hQ b) :
    (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).symm
        (AssociatedBundle.mk (P := s.chargeConj.P) SpinC (Extend.mk χ hχ p h) α) =
      AssociatedBundle.mk SpinC p (h • α) :=
  -- By definition, the inverse is the identification of the bundles associated to an extension.
  Extend.associatedContinuousLinearEquiv_mk χ hχ _ p h α

/-- **The inverse identification at `[p, 1]`**: `[[p, 1], α] ↦ [p, α]`. -/
@[simp]
theorem selfDualTwoFormBundleChargeConjEquiv_symm_mk_chargeConjInl (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (α : TwoFormModel.selfDual o hQ b) :
    (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).symm
        (AssociatedBundle.mk (P := s.chargeConj.P) SpinC (s.chargeConjInl x p) α) =
      AssociatedBundle.mk SpinC p α := by
  rw [chargeConjInl_def, Extend.inl_def, selfDualTwoFormBundleChargeConjEquiv_symm_mk, one_smul]

/-- The class of a model two-vector in the frame `[p, 1]` of the charge conjugate has the same form
as its class in the frame `p` of `s`. -/
theorem twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl (s : SpinCStructure F E 4)
    {x : X} [FiniteDimensional ℝ (E x)] (p : s.P x) (α : TwoFormModel hQ b) :
    s.chargeConj.twoFormBundleEquivAlternatingForm hQ b x
        (AssociatedBundle.mk (P := s.chargeConj.P) SpinC (s.chargeConjInl x p) α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (AssociatedBundle.mk SpinC p α) := by
  ext v
  rw [twoFormBundleEquivAlternatingForm_mk_apply, twoFormBundleEquivAlternatingForm_mk_apply,
    vectorFrame_chargeConjInl]

/-- **The identification is the identity on two-forms**: `κ` carries the self-dual part of a
two-form `η` on `E x` in `Λ⁺_s x` to its self-dual part in `Λ⁺_{s'} x`. -/
theorem selfDualPartForm_chargeConj (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.chargeConj.selfDualPartForm o hQ b x η =
      s.selfDualTwoFormBundleChargeConjEquiv o hQ b x (s.selfDualPartForm o hQ b x η) := by
  obtain ⟨p, α, h⟩ := AssociatedBundle.exists_mk
    ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η)
  -- The two-vector of `η` in the frame `[p, 1]` is its two-vector in the frame `p`.
  have h' : (s.chargeConj.twoFormBundleEquivAlternatingForm hQ b x).symm η =
      AssociatedBundle.mk SpinC (s.chargeConjInl x p) α := by
    rw [LinearEquiv.symm_apply_eq, twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl]
    exact (LinearEquiv.symm_apply_eq _).1 h.symm
  rw [selfDualPartForm_apply, selfDualPartForm_apply, h', ← h,
    AssociatedBundle.continuousLinearMap_mk, AssociatedBundle.continuousLinearMap_mk,
    selfDualTwoFormBundleChargeConjEquiv_mk]

/-- **The identification `κ` of self-dual two-forms is the identity on two-vectors**: `α` in `Λ⁺_s`
and `κ α` in `Λ⁺_{s'}` are the same element of `⋀² E x`. -/
@[simp]
theorem selfDualTwoVector_chargeConj (s : SpinCStructure F E 4) {x : X}
    [∀ x, FiniteDimensional ℝ (E x)] (α : s.selfDualTwoFormBundle o hQ b x) :
    s.chargeConj.selfDualTwoVector o hQ b x (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x α) =
      s.selfDualTwoVector o hQ b x α := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  -- The two-vector of a vector `v` of the two-form bundle is that of its alternating form.
  have key (s : SpinCStructure F E 4) (v : s.twoFormBundle hQ b x) :
      (s.twoFormEquiv hQ b x).symm v =
        (alternatingFormEquiv (E x) 2).symm (s.twoFormBundleEquivAlternatingForm hQ b x v) := by
    rw [LinearEquiv.symm_apply_eq, ← twoFormBundleEquivAlternatingForm_symm_apply,
      LinearEquiv.symm_apply_apply]
  rw [selfDualTwoFormBundleChargeConjEquiv_mk, selfDualTwoVector_apply, selfDualTwoVector_apply,
    selfDualTwoFormBundleInclusion_mk, selfDualTwoFormBundleInclusion_mk, key, key,
    twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl]

/-! ### The curvature equations at a point -/

variable (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)}

/-- **A `Spinᶜ` structure and its charge conjugate have the same self-dual parts**: the element
`η⁺` of `Λ⁺_{s'}` and the element `η⁺` of `Λ⁺_s` are the same alternating two-form. -/
theorem twoFormBundleEquivAlternatingForm_chargeConj_selfDualPartForm
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.chargeConj.twoFormBundleEquivAlternatingForm hQ b x
        (s.chargeConj.selfDualTwoFormBundleInclusion o hQ b
          (s.chargeConj.selfDualPartForm o hQ b x η)) =
      s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η)) := by
  obtain ⟨α, rfl⟩ := (s.twoFormBundleEquivAlternatingForm hQ b x).surjective η
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  rw [selfDualTwoFormBundleInclusion_selfDualPartForm,
    selfDualTwoFormBundleInclusion_selfDualPartForm, LinearEquiv.symm_apply_apply,
    ← twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl, LinearEquiv.symm_apply_apply,
    selfDualPartTwoFormBundle_mk, selfDualPartTwoFormBundle_mk,
    twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl]

/-- **Charge conjugation of the curvature equation, at a point.** For an alternating two-form `η`
and a positive spinor `ψ`, `(-η)⁺ = q(j ψ)` in `Λ⁺_{s'}` if and only if `η⁺ = q(ψ)` in `Λ⁺_s`. -/
theorem selfDualPartForm_chargeConj_neg_eq_quadraticTwoFormSelfDual_iff
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.chargeConj.selfDualPartForm o hQ b x (-η) =
        s.chargeConj.quadraticTwoFormSelfDual o hQ b ρ' hρ'
          (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x ψ) ↔
      s.selfDualPartForm o hQ b x η = s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ := by
  -- Compare both sides as alternating two-forms on `E x`.
  have hinj (t : SpinCStructure F E 4) : Function.Injective fun a ↦
      t.twoFormBundleEquivAlternatingForm hQ b x (t.selfDualTwoFormBundleInclusion o hQ b a) :=
    (t.twoFormBundleEquivAlternatingForm hQ b x).injective.comp
      (t.selfDualTwoFormBundleInclusion_injective x)
  rw [← (hinj s.chargeConj).eq_iff, ← (hinj s).eq_iff]
  simp only [map_neg,
    twoFormBundleEquivAlternatingForm_chargeConj_selfDualPartForm,
    selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    twoFormBundleEquivAlternatingForm_twoFormEquiv,
    quadraticTwoForm_halfSpinorBundleChargeConjEquiv, neg_inj]

end Fibre

/-! ### Smooth sections -/

section Smooth

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E 4)

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

variable (o hQ b) in
/-- **The identification of smooth self-dual two-forms** `η ↦ κ η` of a `Spinᶜ` structure of rank
four and its charge conjugate, as a linear equivalence of smooth sections. -/
def selfDualChargeConjSection :
    Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮IB; Λ⁺, s.chargeConj.selfDualTwoFormBundle o hQ b⟯ :=
  -- On total spaces, `κ` acts on frames by `[p, α] ↦ [[p, 1], α]`, and its inverse is the smooth
  -- identification of the bundles associated to the extension `s.chargeConj.P` of `s.P`.
  ContMDiffSection.mapEquiv
    (fun x ↦ (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).toLinearEquiv)
    (ContMDiff.associatedBundle_of_apply_mk_eq_mk (f := id) s.contMDiff_fiberwiseMap_chargeConjInl
      contDiff_id (fun _ p α ↦ s.selfDualTwoFormBundleChargeConjEquiv_mk p α) contMDiff_id)
    (((ManifoldTotalSpace.contMDiff_homeomorph_symm (n := ∞) (IB := IB) (F := Λ⁺)
        (E := s.selfDualTwoFormBundle o hQ b)).comp
      ((Extend.associatedDiffeomorph (IF := 𝓘(ℝ, Λ⁺)) χ hχ
          (fun g α ↦ (TwoFormModel.chargeConj_smul_selfDual g α).symm)).contMDiff.comp
        (ManifoldTotalSpace.contMDiff_homeomorph (n := ∞) (IB := IB) (F := Λ⁺)
          (E := AssociatedBundle SpinC (Extend s.P χ hχ) Λ⁺)))).congr fun z ↦ by
      rw [Function.comp_apply, Function.comp_apply,
        Extend.homeomorph_symm_associatedDiffeomorph_apply, Homeomorph.symm_apply_apply,
        Extend.associatedHomeomorph_apply]
      -- By definition, the inverse of `κ` is `Extend.associatedContinuousLinearEquiv`.
      exact congrArg (TotalSpace.mk z.proj) (congrFun
        (Extend.coe_associatedContinuousLinearEquiv (𝕜 := ℝ) (P := s.P) χ hχ _ z.proj) z.snd))

/-- The identification of smooth self-dual two-forms is taken pointwise. -/
@[simp]
theorem selfDualChargeConjSection_apply (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) (x : X) :
    s.selfDualChargeConjSection o hQ b η x =
      s.selfDualTwoFormBundleChargeConjEquiv o hQ b x (η x) :=
  ContMDiffSection.mapEquiv_apply _ _ _ η x

/-- The inverse identification of smooth self-dual two-forms is taken pointwise. -/
@[simp]
theorem selfDualChargeConjSection_symm_apply
    (η : Cₛ^∞⟮IB; Λ⁺, s.chargeConj.selfDualTwoFormBundle o hQ b⟯) (x : X) :
    (s.selfDualChargeConjSection o hQ b).symm η x =
      (s.selfDualTwoFormBundleChargeConjEquiv o hQ b x).symm (η x) := by
  obtain ⟨η, rfl⟩ := (s.selfDualChargeConjSection o hQ b).surjective η
  rw [LinearEquiv.symm_apply_apply, selfDualChargeConjSection_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The identification of smooth self-dual two-forms is linear over the smooth functions. -/
@[simp]
theorem selfDualChargeConjSection_smul_function (f : C^∞⟮IB, X; ℝ⟯)
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    s.selfDualChargeConjSection o hQ b (f • η) = f • s.selfDualChargeConjSection o hQ b η := by
  ext x : 1
  simp only [selfDualChargeConjSection_apply, ContMDiffSection.smul_apply, map_smul]

variable (o hQ b) in
/-- **The identification of smooth self-dual two-forms, linear over the smooth functions**: the
equivalence `TauCeti.SpinCStructure.selfDualChargeConjSection` as an isomorphism of modules over
the smooth real functions. -/
def selfDualChargeConjSectionLinearEquiv :
    Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ ≃ₗ[C^∞⟮IB, X; ℝ⟯]
      Cₛ^∞⟮IB; Λ⁺, s.chargeConj.selfDualTwoFormBundle o hQ b⟯ :=
  (s.selfDualChargeConjSection o hQ b).toAddEquiv.toLinearEquiv
    s.selfDualChargeConjSection_smul_function

/-- The equivalence linear over the smooth functions is the identification of smooth self-dual
two-forms. -/
@[simp]
theorem selfDualChargeConjSectionLinearEquiv_apply
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    s.selfDualChargeConjSectionLinearEquiv o hQ b η = s.selfDualChargeConjSection o hQ b η :=
  (rfl)

/-- The inverse of the equivalence linear over the smooth functions is the inverse identification
of smooth self-dual two-forms. -/
@[simp]
theorem selfDualChargeConjSectionLinearEquiv_symm_apply
    (η : Cₛ^∞⟮IB; Λ⁺, s.chargeConj.selfDualTwoFormBundle o hQ b⟯) :
    (s.selfDualChargeConjSectionLinearEquiv o hQ b).symm η =
      (s.selfDualChargeConjSection o hQ b).symm η :=
  (rfl)

end Smooth

/-! ### The self-dual curvature of the conjugate connection -/

section Curvature

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B] [IB.Boundaryless]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

/-- **The self-dual curvature of the conjugate connection**: `F_Ā⁺ = -κ F_A⁺` for the conjugate `Ā`
of a determinant connection `A`, under the identification `κ` of the self-dual two-forms of a
`Spinᶜ` structure and of its charge conjugate. -/
theorem selfDualCurvatureSection_chargeConj_conjDetConnection (hA : IsConnectionForm A) :
    s.chargeConj.selfDualCurvatureSection o hQ b
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (s.isConnectionForm_conjDetConnection hA) =
      -s.selfDualChargeConjSection o hQ b (s.selfDualCurvatureSection o hQ b hs hA) := by
  ext x : 1
  rw [ContMDiffSection.coe_neg, Pi.neg_apply, selfDualChargeConjSection_apply,
    selfDualCurvatureSection_apply, selfDualCurvatureSection_apply, selfDualPartForm_chargeConj,
    s.circleCurvature_conjDetConnection hA, SmoothForm.neg_toRoughForm, Pi.neg_apply, map_neg,
    map_neg]

end Curvature

end TauCeti.SpinCStructure
