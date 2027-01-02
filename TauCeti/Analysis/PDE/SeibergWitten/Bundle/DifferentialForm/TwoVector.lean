/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap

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
When `s` induces the orientation of `M`, taking the self-dual part in `Λ⁺_s` is a linear
equivalence `Ω⁺(M) ≃ Γ(Λ⁺_s)` from the smooth self-dual two-forms of `M`
(`TauCeti.SpinCStructure.selfDualFormsEquivSection`): its value at `x` is the vector of `Λ⁺_s x`
whose two-form is the value of the form at `x`
(`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_selfDualFormsEquivSection_apply`). It is
injective because a self-dual form is its own self-dual part, and surjective because the two-form
of a smooth section of `Λ⁺_s` is a smooth self-dual two-form.

## Main definitions

* `TauCeti.SpinCStructure.selfDualTwoVector`: the two-vector of a vector of `Λ⁺_s`, as a linear
  isometry.
* `TauCeti.SpinCStructure.selfDualFormsEquivSection`: the identification `Ω⁺(M) ≃ Γ(Λ⁺_s)`.
* `TauCeti.SpinCStructure.selfDualPartSmoothForm`: the self-dual part `Ω²(M) → Γ(Λ⁺_s)`.

## Main results

* `TauCeti.SpinCStructure.selfDualTwoVector_mem_selfDualForms`: these two-vectors are self-dual.
* `TauCeti.SpinCStructure.alternatingFormEquiv_symm_selfDualFormEquiv_symm`: on an oriented
  four-manifold, the self-dual two-form of a vector of `Λ⁺_s` has the two-vector of that vector.
* `TauCeti.SpinCStructure.selfDualTwoVector_selfDualPartForm`,
  `TauCeti.SpinCStructure.selfDualTwoVector_quadraticTwoFormSelfDualPolar`: the two-vectors of the
  self-dual part of a two-form and of the polarization of `q`.
* `TauCeti.SpinCStructure.norm_selfDualPartForm_le`: the self-dual part of a two-form is no longer
  than the form.
* `TauCeti.SpinCStructure.exists_smoothForm_eq_selfDualTwoVector`: a smooth section of `Λ⁺_s` is a
  smooth two-form.
* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_selfDualFormsEquivSection_apply`: the
  section of a self-dual form has the values of the form.
* `TauCeti.SpinCStructure.surjective_selfDualPartSmoothForm`: every smooth section of `Λ⁺_s` is
  the self-dual part of a smooth two-form.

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

/-- Taking the self-dual part does not increase the norm of a two-form, measured on two-vectors. -/
theorem norm_selfDualPartForm_le (s : SpinCStructure F E 4) {x : X}
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖s.selfDualPartForm o hQ b x η‖ ≤ ‖(alternatingFormEquiv (E x) 2).symm η‖ := by
  rw [← (s.selfDualTwoVector o hQ b x).norm_map, selfDualTwoVector_selfDualPartForm, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have h := norm_add_le ((alternatingFormEquiv (E x) 2).symm η)
    (⋆[s, x] ((alternatingFormEquiv (E x) 2).symm η))
  rw [Orientation.norm_hodgeStar] at h
  linarith

end Fibre

/-! ### Comparison with the self-dual forms of an oriented four-manifold -/

section Oriented

variable {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ EM] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {om : Manifold.Orientation I M (Fin (2 + 2))}
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}

/-- When `s` induces the orientation of `M` at `x`, the self-dual two-form of a vector of `Λ⁺_s x`
(`TauCeti.SpinCStructure.selfDualFormEquiv`) has the same two-vector as that vector. -/
theorem alternatingFormEquiv_symm_selfDualFormEquiv_symm {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (α : s.selfDualTwoFormBundle o hQ b x) :
    (alternatingFormEquiv (TangentSpace I x) 2).symm
        ((selfDualFormEquiv hs).symm α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =
      s.selfDualTwoVector o hQ b x α := by
  rw [coe_selfDualFormEquiv_symm_apply, selfDualTwoVector_apply, LinearEquiv.symm_apply_eq,
    ← s.twoFormBundleEquivAlternatingForm_twoFormEquiv (hQ := hQ) (b := b),
    LinearEquiv.apply_symm_apply]

end Oriented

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
  simp only [η, ContMDiffSection.coeFn_mk]

end Smooth

/-! ### Self-dual forms as sections of `Λ⁺_s` -/

section SelfDualForms

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation I M (Fin (2 + 2))}

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

variable (o hQ b) in
/-- The self-dual part in `Λ⁺_s` of the smooth self-dual two-forms of `M`, as a linear map to the
smooth sections of `Λ⁺_s`; the underlying map of
`TauCeti.SpinCStructure.selfDualFormsEquivSection`. -/
private def selfDualFormsToSection :
    SmoothForm.selfDualForms (I := I) (M := M) om →ₗ[ℝ]
      Cₛ^∞⟮I; selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 2).toLinearMap ∘ₗ
      (SmoothForm.selfDualForms om).subtype

omit [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
private theorem selfDualFormsToSection_apply
    (η : SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
    s.selfDualFormsToSection o hQ b hs η x =
      s.selfDualPartForm o hQ b x ((η : SmoothForm I M ℝ 2).val x) := by
  simp [selfDualFormsToSection, SmoothBundleForm.toContMDiffSection_apply]

include hs in
/-- A smooth section of `Λ⁺_s` is a smooth two-form whose value at `x` is the two-form of the vector
of `Λ⁺_s x` given by the section. -/
private theorem exists_smoothForm_val_eq [T2Space M]
    (w : Cₛ^∞⟮I; selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯) :
    ∃ β : SmoothForm I M ℝ 2, ∀ x, β.val x = s.twoFormBundleEquivAlternatingForm hQ b x
      (s.selfDualTwoFormBundleInclusion o hQ b (w x)) := by
  obtain ⟨β, hβ⟩ := s.exists_smoothForm_eq_selfDualTwoVector (hQ := hQ) (b := b) hs w
  refine ⟨β, fun x ↦ ?_⟩
  rw [← LinearEquiv.symm_apply_eq, twoFormBundleEquivAlternatingForm_symm_apply, hβ,
    selfDualTwoVector_apply, LinearEquiv.apply_symm_apply]

private theorem bijective_selfDualFormsToSection [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    Function.Bijective (s.selfDualFormsToSection o hQ b hs (om := om)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη ↦ ?_, fun w ↦ ?_⟩
  · -- The two-form of the self-dual part of `η` is `η`.
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    have h := twoFormBundleEquivAlternatingForm_selfDualPartForm_of_mem (hQ := hQ) (b := b)
      (hso x) (RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.1
        (SmoothForm.coe_mem_selfDualForms_iff.2 η.property) x)
    rw [← selfDualFormsToSection_apply hs, hη] at h
    simpa using h.symm
  · -- The two-form of a section of `Λ⁺_s` is a smooth self-dual two-form.
    obtain ⟨β, hβx⟩ := exists_smoothForm_val_eq hs w
    have hβmem : β ∈ SmoothForm.selfDualForms om := by
      refine SmoothForm.coe_mem_selfDualForms_iff.1
        (RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.2 fun x ↦ ?_)
      rw [hβx, twoFormBundleEquivAlternatingForm_mem_selfDualSubspace_iff (hso x)]
      exact s.hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion (w x)
    refine ⟨⟨β, hβmem⟩, ContMDiffSection.ext fun x ↦ ?_⟩
    rw [selfDualFormsToSection_apply]
    exact (congrArg _ (hβx x)).trans
      (s.selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion (w x))

variable (o hQ b) in
/-- **Self-dual two-forms are sections of `Λ⁺_s`**: when `s` induces the orientation of `M`,
taking the self-dual part in `Λ⁺_s` is a linear equivalence from the smooth self-dual two-forms of
`M` onto the smooth sections of the self-dual two-form bundle `Λ⁺_s`. -/
def selfDualFormsEquivSection [T2Space M] (hso : ∀ x, o[s, x] = om.orientationAt x) :
    SmoothForm.selfDualForms (I := I) (M := M) om ≃ₗ[ℝ]
      Cₛ^∞⟮I; selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯ :=
  LinearEquiv.ofBijective (s.selfDualFormsToSection o hQ b hs)
    (bijective_selfDualFormsToSection hs hso)

/-- The section of a self-dual form takes the self-dual parts of its values. -/
@[simp]
theorem selfDualFormsEquivSection_apply [T2Space M] (hso : ∀ x, o[s, x] = om.orientationAt x)
    (η : SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
    s.selfDualFormsEquivSection o hQ b hs hso η x =
      s.selfDualPartForm o hQ b x ((η : SmoothForm I M ℝ 2).val x) :=
  selfDualFormsToSection_apply hs η x

/-- **The section of a self-dual form has the values of the form**: the two-form of the vector of
`Λ⁺_s x` at `x` is the value of the self-dual form at `x`. -/
theorem twoFormBundleEquivAlternatingForm_selfDualFormsEquivSection_apply [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x)
    (η : SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
    s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualFormsEquivSection o hQ b hs hso η x)) =
      (η : SmoothForm I M ℝ 2).val x := by
  rw [selfDualFormsEquivSection_apply]
  exact twoFormBundleEquivAlternatingForm_selfDualPartForm_of_mem (hso x)
    (RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.1
      (SmoothForm.coe_mem_selfDualForms_iff.2 η.property) x)

/-- **The self-dual form of a section of `Λ⁺_s`**: its value at `x` is the two-form of the vector
of `Λ⁺_s x` given by the section. -/
@[simp]
theorem selfDualFormsEquivSection_symm_apply_coe [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x)
    (w : Cₛ^∞⟮I; selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯) (x : M) :
    ((s.selfDualFormsEquivSection o hQ b hs hso).symm w : SmoothForm I M ℝ 2).val x =
      s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (w x)) := by
  conv_rhs => rw [← (s.selfDualFormsEquivSection o hQ b hs hso).apply_symm_apply w]
  exact (twoFormBundleEquivAlternatingForm_selfDualFormsEquivSection_apply hs hso _ x).symm

variable (o hQ b) in
/-- The self-dual part in `Λ⁺_s` of a smooth two-form of `M`, as a linear map to the smooth sections
of `Λ⁺_s`. -/
def selfDualPartSmoothForm :
    SmoothForm I M ℝ 2 →ₗ[ℝ] Cₛ^∞⟮I; selfDual o hQ b, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 2).toLinearMap

omit [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- The self-dual part of a smooth two-form is the self-dual part of its section. -/
theorem selfDualPartSmoothForm_apply (η : SmoothForm I M ℝ 2) :
    s.selfDualPartSmoothForm o hQ b hs η =
      s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η) := by
  rw [selfDualPartSmoothForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  rw [SmoothForm.toContMDiffSectionEquiv_apply, SmoothForm.toContMDiffSection_apply,
    SmoothBundleForm.toContMDiffSection_apply]

/-- **Every smooth section of `Λ⁺_s` is the self-dual part of a smooth two-form**: of the two-form
whose value at `x` is the two-form of the vector of `Λ⁺_s x` given by the section. -/
theorem surjective_selfDualPartSmoothForm [T2Space M] :
    Function.Surjective (s.selfDualPartSmoothForm o hQ b hs) := fun w ↦ by
  obtain ⟨β, hβ⟩ := exists_smoothForm_val_eq hs w
  refine ⟨β, ContMDiffSection.ext fun x ↦ ?_⟩
  rw [selfDualPartSmoothForm_apply, selfDualPartSection_apply,
    SmoothBundleForm.toContMDiffSection_apply, hβ]
  exact s.selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion (w x)

end SelfDualForms

end TauCeti.SpinCStructure
