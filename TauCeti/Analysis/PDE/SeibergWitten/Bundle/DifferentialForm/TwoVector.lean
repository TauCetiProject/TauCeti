/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Vectors of the self-dual two-form bundle as two-vectors and as two-forms

Let `s` be a `Spinᶜ` structure on a rank-four bundle `E` with a fibrewise inner product. Its
self-dual two-form bundle `Λ⁺_s` (`TauCeti.SpinCStructure.selfDualTwoFormBundle`) is the associated
bundle in which the self-dual part `d⁺` and the quadratic map `q` take their values, while
estimates and the Hodge star live on the two-vectors `Λ² E_x` of the fibres. This file compares the
two. The inclusion `Λ⁺_s → Λ²_s` followed by the identification of `Λ²_s` with the bundle of
two-vectors is an isometric embedding `Λ⁺_s(x) → Λ² E_x`
(`TauCeti.SpinCStructure.selfDualTwoVector`), whose values are self-dual for the orientation
induced by `s`.

On a manifold, a smooth section of `Λ⁺_s` is in this way a smooth self-dual two-form
(`TauCeti.SpinCStructure.exists_smoothForm_eq_selfDualTwoVector`), so statements about smooth
self-dual two-forms, such as orthogonality to the image of a differential operator, apply to it.

## Main definitions

* `TauCeti.SpinCStructure.selfDualTwoVector`: the two-vector of a vector of `Λ⁺_s`, as a linear
  isometry.

## Main results

* `TauCeti.SpinCStructure.selfDualTwoVector_mem_selfDualForms`: these two-vectors are self-dual.
* `TauCeti.SpinCStructure.selfDualTwoVector_selfDualPartForm`,
  `TauCeti.SpinCStructure.selfDualTwoVector_quadraticTwoFormSelfDualPolar`: the two-vectors of the
  self-dual part of a two-form and of the polarization of `q`.
* `TauCeti.SpinCStructure.TwoFormModel.finrank_selfDual`: `Λ⁺` has rank three.
* `TauCeti.SpinCStructure.contMDiff_twoFormBundleEquivAlternatingForm`: the two-form of a smooth
  section of `Λ²_s` is smooth.
* `TauCeti.SpinCStructure.exists_smoothForm_eq_selfDualTwoVector`: a smooth section of `Λ⁺_s` is a
  smooth two-form.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 2–4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup exteriorPower
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

universe w

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_selfDualTwoVectorModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

/-! ### Self-dual vectors as two-vectors -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- The inclusion of `Λ⁺_s` into the bundle of two-vectors preserves inner products. -/
theorem inner_selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4) {x : X}
    (a a' : s.selfDualTwoFormBundle o hQ b x) :
    ⟪s.selfDualTwoFormBundleInclusion o hQ b a, s.selfDualTwoFormBundleInclusion o hQ b a'⟫_ℝ =
      ⟪a, a'⟫_ℝ := by
  obtain ⟨p, a, rfl⟩ := AssociatedBundle.exists_mk a
  obtain ⟨a', rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) (F := selfDual o hQ b) p).2 a'
  rw [selfDualTwoFormBundleInclusion_mk, selfDualTwoFormBundleInclusion_mk,
    AssociatedBundle.inner_mk, AssociatedBundle.inner_mk, Submodule.coe_inner]

variable [∀ x, FiniteDimensional ℝ (E x)]

variable (o hQ b) in
/-- **The two-vector of a vector of `Λ⁺_s`**: the isometric embedding of the fibre of the self-dual
two-form bundle at `x` into the two-vectors of `E x`. -/
def selfDualTwoVector (s : SpinCStructure F E 4) (x : X) :
    s.selfDualTwoFormBundle o hQ b x →ₗᵢ[ℝ] ⋀[ℝ]^2 (E x) :=
  LinearMap.isometryOfInner
    ((s.twoFormEquiv hQ b x).symm.toLinearMap ∘ₗ
      (s.selfDualTwoFormBundleInclusion o hQ b (x := x)).toLinearMap) fun a a' ↦ by
    rw [← s.inner_twoFormEquiv_twoFormEquiv (hQ := hQ) (b := b), LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact inner_selfDualTwoFormBundleInclusion s a a'

/-- The two-vector of a vector of `Λ⁺_s` is the two-vector of its inclusion in `Λ²_s`. -/
theorem selfDualTwoVector_apply (s : SpinCStructure F E 4) {x : X}
    (a : s.selfDualTwoFormBundle o hQ b x) :
    s.selfDualTwoVector o hQ b x a =
      (s.twoFormEquiv hQ b x).symm (s.selfDualTwoFormBundleInclusion o hQ b a) :=
  (rfl)

/-- The two-vector of the polarization `q'(ψ, φ)` with values in `Λ⁺_s`. -/
@[simp]
theorem selfDualTwoVector_quadraticTwoFormSelfDualPolar
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.selfDualTwoVector o hQ b x (s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ φ) =
      (s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ) := by
  rw [selfDualTwoVector_apply, selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDualPolar]

variable [∀ x, Fact (finrank ℝ (E x) = 4)]

/-- The Hodge star of two-vectors of the fibre at `x`, for the orientation induced by `s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ _ = 4) : 2 + 2 = finrank ℝ _)

/-- The two-vector of a vector of `Λ⁺_s` is self-dual. -/
theorem selfDualTwoVector_mem_selfDualForms (s : SpinCStructure F E 4) {x : X}
    (a : s.selfDualTwoFormBundle o hQ b x) :
    s.selfDualTwoVector o hQ b x a ∈ s.selfDualForms o b x := by
  rw [← hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff (hQ := hQ), selfDualTwoVector_apply,
    LinearEquiv.apply_symm_apply, hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion]

/-- The two-vector of the self-dual part of a two-form with two-vector `α` is `(α + ⋆α) / 2`. -/
@[simp]
theorem selfDualTwoVector_selfDualPartForm (s : SpinCStructure F E 4) {x : X}
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.selfDualTwoVector o hQ b x (s.selfDualPartForm o hQ b x η) =
      (2⁻¹ : ℝ) • ((alternatingFormEquiv (E x) 2).symm η +
        ⋆[s, x] ((alternatingFormEquiv (E x) 2).symm η)) := by
  rw [selfDualTwoVector_apply, selfDualTwoFormBundleInclusion_selfDualPartForm,
    twoFormBundleEquivAlternatingForm_symm_apply, selfDualPartTwoFormBundle_twoFormEquiv,
    LinearEquiv.symm_apply_apply]

end Fibre

/-- The self-dual model `Λ⁺` has dimension three. -/
theorem TwoFormModel.finrank_selfDual :
    finrank ℝ (selfDual o hQ b) = 3 := by
  have hdim : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  rw [← o.finrank_eigenspace_hodgeStar_one_of_finrank_eq_four hdim]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules
    (toExteriorPower (hQ := hQ) (b := b)).toLinearEquiv _ _ ?_)
  ext α
  obtain ⟨α, rfl⟩ := (toExteriorPower (hQ := hQ) (b := b)).surjective α
  simp [← toExteriorPower_hodgeStar]

/-! ### Smooth sections as smooth two-forms -/

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

include hs in
/-- **The form of a smooth section of `Λ²_s` is smooth.** If `α` is a smooth section of the
two-form bundle `Λ²_s` of a smooth `Spinᶜ` structure, then the alternating forms `α_x` on the
tangent spaces form a smooth section of `Λ² T*M`. This is the converse of
`contMDiff_twoFormBundleEquivAlternatingForm_symm`. -/
theorem contMDiff_twoFormBundleEquivAlternatingForm [T2Space M]
    {α : ∀ x, s.twoFormBundle hQ b x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, TwoFormModel hQ b)) ∞
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b) x (α x))) :
    ContMDiff I (I.prod 𝓘(ℝ, EM [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) x
        (s.twoFormBundleEquivAlternatingForm hQ b x (α x))) := by
  have : ContMDiffSMul IC 𝓘(ℝ, TwoFormModel hQ b) ∞ SpinC (TwoFormModel hQ b) :=
    ContinuousSMul.contMDiffSMul _
  have : ContMDiffVectorBundle ∞ (TwoFormModel hQ b) (s.twoFormBundle hQ b) I :=
    AssociatedBundle.contMDiffVectorBundle IC
  let Φ (x : M) : (TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) ≃L[ℝ] s.twoFormBundle hQ b x :=
    (s.twoFormBundleEquivAlternatingForm hQ b x).symm.toContinuousLinearEquiv
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, (EM [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] TwoFormModel hQ b)) ∞
      (fun x ↦ TotalSpace.mk' ((EM [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] TwoFormModel hQ b)
        (E := fun x : M ↦ (TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x) →L[ℝ]
          s.twoFormBundle hQ b x) x (Φ x).toContinuousLinearMap) := by
    rw [Manifold.contMDiff_hom_iff]
    intro η hη
    refine (s.contMDiff_twoFormBundleEquivAlternatingForm_symm (hQ := hQ) (b := b) hs
      (SmoothBundleForm.ofContMDiffSection (I := I) (F := ℝ) (V := Trivial M ℝ)
        ⟨η, hη⟩)).congr fun x ↦ ?_
    rw [SmoothBundleForm.coe_ofContMDiffSection]
    rfl
  exact hΦ.clm_bundle_equiv_symm.clm_bundle_apply hα

include hs in
/-- **Sections of `Λ⁺_s` are smooth self-dual two-forms.** For a smooth section `w` of the self-dual
two-form bundle of a smooth `Spinᶜ` structure there is a smooth two-form `β` whose two-vector at
every point `x` is that of `w x`; it is self-dual by `selfDualTwoVector_mem_selfDualForms`. -/
theorem exists_smoothForm_eq_selfDualTwoVector [T2Space M]
    (w : Cₛ^∞⟮I; selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯) :
    ∃ β : SmoothForm I M ℝ 2, ∀ x,
      (alternatingFormEquiv (TangentSpace I x) 2).symm (β.val x) =
        s.selfDualTwoVector o hQ b x (w x) := by
  have h := ContMDiff.associatedBundleContinuousLinearMap (P := s.P) (IB := I)
    (selfDual o hQ b).subtypeL (fun (_ : SpinC) _ ↦ rfl) w.contMDiff
  let η : Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯ :=
    ⟨fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x (AssociatedBundle.continuousLinearMap
      (selfDual o hQ b).subtypeL (fun _ _ ↦ rfl) x (w x)),
      s.contMDiff_twoFormBundleEquivAlternatingForm (hQ := hQ) (b := b) hs h⟩
  refine ⟨SmoothBundleForm.ofContMDiffSection η, fun x ↦ ?_⟩
  rw [SmoothBundleForm.coe_ofContMDiffSection, LinearEquiv.symm_apply_eq,
    selfDualTwoVector_apply, ← s.twoFormBundleEquivAlternatingForm_twoFormEquiv (hQ := hQ) (b := b),
    LinearEquiv.apply_symm_apply, selfDualTwoFormBundleInclusion_eq_continuousLinearMap]
  rfl

end Smooth

end TauCeti.SpinCStructure
