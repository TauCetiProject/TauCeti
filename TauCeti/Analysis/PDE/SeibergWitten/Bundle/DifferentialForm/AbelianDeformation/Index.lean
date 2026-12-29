/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic

/-!
# The index of the abelian deformation operator of a `Spinᶜ` structure

Let `M` be a Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, and suppose that the
orientation of `M` is the one induced by `s`. The abelian deformation operator of `s`,
`T θ = (2 div θ♯, d⁺θ)` (`TauCeti.SpinCStructure.abelianDeformationSection`), takes its self-dual
part in the associated bundle `Λ⁺_s`, whereas the operator `T a = (-2 d*a, (da)⁺)` of the oriented
manifold (`TauCeti.SeibergWitten.abelianDeformationOperator`) takes it in the smooth self-dual
two-forms `Ω⁺(M)`. This file identifies the two.

**Self-dual forms as sections of `Λ⁺_s`.** Taking the self-dual part in `Λ⁺_s` of a self-dual
two-form of `M` is a linear equivalence `Ω⁺(M) ≃ Γ(Λ⁺_s)`
(`TauCeti.SpinCStructure.selfDualFormsEquivSection`): its value at `x` is the vector of `Λ⁺_s x`
whose two-form is the value of the form at `x`
(`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_selfDualFormsEquivSection_apply`). It is
injective because a self-dual form is its own self-dual part, and surjective because the two-form
of a smooth section of `Λ⁺_s` is a smooth self-dual two-form.

**The comparison.** With the identification of smooth zero-forms and smooth functions
(`TauCeti.SmoothBundleForm.degreeZeroEquiv`), the two operators agree:
`T_s` read on smooth forms is `T` followed by this equivalence
(`TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`). The function components
agree because `d* = -div` on one-forms
(`TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`), and the self-dual
components because the self-dual part in `Λ⁺_s` of `dθ` only sees its self-dual part `(dθ)⁺`.
So on a closed manifold `T_s` has the index of `T` on smooth forms, `b₁ - b₀ - b₂⁺`
(`TauCeti.SpinCStructure.index_abelianDeformationSection`).

## Main definitions

* `TauCeti.SpinCStructure.selfDualFormsEquivSection`: the identification `Ω⁺(M) ≃ Γ(Λ⁺_s)`.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationSection_toContMDiffSection`: `T_s` is `T` read through
  these identifications.
* `TauCeti.SpinCStructure.index_abelianDeformationSection`: the index of `T_s` on smooth sections
  is `b₁ - b₀ - b₂⁺`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.Manifold (divergence)
open scoped ContDiff Manifold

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
local instance finiteDimensional_abelianDeformationIndexModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

local notation "Λ⁺" => selfDual o hQ b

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

omit [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- **The self-dual part of a self-dual form**: when `s` induces the orientation of `M` at `x`,
the two-form of the self-dual part in `Λ⁺_s x` of a self-dual two-form `η` of `M` at `x` is `η`. -/
theorem twoFormBundleEquivAlternatingForm_selfDualPartForm_of_mem {x : M}
    (hso : o[s, x] = om.orientationAt x) {η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ selfDualSubspace om x) :
    s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η)) = η := by
  rw [twoFormBundleEquivAlternatingForm_selfDualPartForm hso, selfDualProjCLM_eq_self_of_mem hη]

variable (o hQ b) in
/-- The self-dual part in `Λ⁺_s` of the smooth self-dual two-forms of `M`, as a linear map to the
smooth sections of `Λ⁺_s`. It is bijective when `s` induces the orientation of `M`
(`TauCeti.SpinCStructure.selfDualFormsEquivSection`). -/
def selfDualFormsToSection :
    SmoothForm.selfDualForms (I := I) (M := M) om →ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 2).toLinearMap ∘ₗ
      (SmoothForm.selfDualForms om).subtype

omit [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- The section of a self-dual form takes the self-dual parts of its values. -/
@[simp]
theorem selfDualFormsToSection_apply (η : SmoothForm.selfDualForms (I := I) (M := M) om)
    (x : M) :
    s.selfDualFormsToSection o hQ b hs η x =
      s.selfDualPartForm o hQ b x ((η : SmoothForm I M ℝ 2).val x) := by
  simp [selfDualFormsToSection, SmoothBundleForm.toContMDiffSection_apply]

/-- When `s` induces the orientation of `M`, the self-dual part in `Λ⁺_s` is a bijection from the
smooth self-dual two-forms of `M` onto the smooth sections of `Λ⁺_s`. -/
theorem bijective_selfDualFormsToSection [T2Space M] (hso : ∀ x, o[s, x] = om.orientationAt x) :
    Function.Bijective (s.selfDualFormsToSection o hQ b hs (om := om)) := by
  have hmem (η : SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
      (η : SmoothForm I M ℝ 2).val x ∈ selfDualSubspace om x :=
    RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.1
      (SmoothForm.coe_mem_selfDualForms_iff.2 η.property) x
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη ↦ ?_, fun w ↦ ?_⟩
  · -- The two-form of the self-dual part of `η` is `η`.
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    have h := twoFormBundleEquivAlternatingForm_selfDualPartForm_of_mem (hQ := hQ) (b := b)
      (hso x) (hmem η x)
    rw [← selfDualFormsToSection_apply hs, hη] at h
    simpa using h.symm
  · -- The two-form of a section of `Λ⁺_s` is a smooth self-dual two-form.
    obtain ⟨β, hβ⟩ := s.exists_smoothForm_eq_selfDualTwoVector (hQ := hQ) (b := b) hs w
    have hβx (x : M) : β.val x = s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (w x)) := by
      rw [← LinearEquiv.symm_apply_eq, twoFormBundleEquivAlternatingForm_symm_apply, hβ,
        selfDualTwoVector_apply, LinearEquiv.apply_symm_apply]
    have hβmem : β ∈ SmoothForm.selfDualForms om := by
      refine SmoothForm.coe_mem_selfDualForms_iff.1
        (RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.2 fun x ↦ ?_)
      rw [hβx, twoFormBundleEquivAlternatingForm_mem_selfDualSubspace_iff (hso x)]
      exact s.hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion (w x)
    refine ⟨⟨β, hβmem⟩, ContMDiffSection.ext fun x ↦ ?_⟩
    apply s.selfDualTwoFormBundleInclusion_injective x
    apply (s.twoFormBundleEquivAlternatingForm hQ b x).injective
    rw [selfDualFormsToSection_apply,
      twoFormBundleEquivAlternatingForm_selfDualPartForm_of_mem (hso x) (hmem ⟨β, hβmem⟩ x)]
    exact hβx x

variable (o hQ b) in
/-- **Self-dual two-forms are sections of `Λ⁺_s`**: when `s` induces the orientation of `M`,
taking the self-dual part in `Λ⁺_s` is a linear equivalence from the smooth self-dual two-forms of
`M` onto the smooth sections of the self-dual two-form bundle `Λ⁺_s`. -/
def selfDualFormsEquivSection [T2Space M] (hso : ∀ x, o[s, x] = om.orientationAt x) :
    SmoothForm.selfDualForms (I := I) (M := M) om ≃ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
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

omit [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  [ContMDiffFiberBundle ∞ SpinC s.P I IC] in
/-- **The self-dual part in `Λ⁺_s` only sees the self-dual part**: when `s` induces the orientation
of `M` at `x`, a two-form `η` of `M` at `x` and its self-dual part `(η + ⋆η) / 2` have the same
self-dual part in `Λ⁺_s x`. -/
theorem selfDualPartForm_selfDualProjCLM {x : M} (hso : o[s, x] = om.orientationAt x)
    (η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.selfDualPartForm o hQ b x (selfDualProjCLM om x η) = s.selfDualPartForm o hQ b x η := by
  apply s.selfDualTwoFormBundleInclusion_injective x
  apply (s.twoFormBundleEquivAlternatingForm hQ b x).injective
  rw [twoFormBundleEquivAlternatingForm_selfDualPartForm hso,
    twoFormBundleEquivAlternatingForm_selfDualPartForm hso,
    selfDualProjCLM_eq_self_of_mem (selfDualProjCLM_mem_selfDualSubspace om even_two x η)]

/-- **The abelian deformation operator of `s` is that of the oriented manifold**: when `s` induces
the orientation of `M`, the operator `T_s θ = (2 div θ♯, d⁺θ)` at a smooth one-form `θ` is the pair
of sections given by the function `-2 d*θ` and the self-dual form `(dθ)⁺`, the components of
`T θ` (`TauCeti.SeibergWitten.abelianDeformationOperator`), the latter read in `Λ⁺_s` by
`TauCeti.SpinCStructure.selfDualFormsEquivSection`. -/
theorem abelianDeformationSection_toContMDiffSection [T2Space M]
    (hso : ∀ x, o[s, x] = om.orientationAt x) (θ : SmoothForm I M ℝ 1) :
    s.abelianDeformationSection o hQ b hs (SmoothBundleForm.toContMDiffSection θ) =
      (ContMDiffSection.prodLinearEquiv ℝ I _ _ ∞ _ _).symm
        (SmoothBundleForm.degreeZeroEquiv (SeibergWitten.abelianDeformationOperator om θ).1,
          s.selfDualFormsEquivSection o hQ b hs hso
            (SeibergWitten.abelianDeformationOperator om θ).2) := by
  have hθ : ⇑(SmoothBundleForm.toContMDiffSection θ) = θ.val :=
    funext (SmoothBundleForm.toContMDiffSection_apply θ)
  ext x : 1
  refine Prod.ext ?_ ?_
  · -- The function components: `d* = -div` on one-forms.
    have h := SmoothForm.codifferential_apply_eq_neg_divergence_metricDual om
      (show 0 + 1 + 3 = 2 + 2 from rfl) θ x
    rw [show (0 : Fin 0 → TangentSpace I x) = ![] from Subsingleton.elim _ _] at h
    simp [h]
  · -- The self-dual components: the self-dual part in `Λ⁺_s` of `dθ` is that of `(dθ)⁺`.
    simp [hθ, selfDualDerivSection_apply, RoughForm.selfDualPart_eq_selfDualProjCLM,
      selfDualPartForm_selfDualProjCLM (hso x)]

end SelfDualForms

/-! ### The index -/

section Index

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2))}

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- **The index of the abelian deformation operator of `s` is `b₁ - b₀ - b₂⁺`.** On a closed
Riemannian four-manifold oriented by a smooth `Spinᶜ` structure `s`, the operator
`T_s θ = (2 div θ♯, d⁺θ)` on smooth sections has index `dim ker - dim coker` equal to the first
Betti number minus the zeroth minus the dimension of the space of harmonic self-dual two-forms. -/
theorem index_abelianDeformationSection (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (s.abelianDeformationSection o hQ b hs).index =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) -
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) -
        finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms om).subtype) := by
  let e := (SmoothBundleForm.degreeZeroEquiv.prodCongr
    (s.selfDualFormsEquivSection o hQ b hs hso)).trans
      (ContMDiffSection.prodLinearEquiv ℝ 𝓘(ℝ, CoordinateSpace n) ℝ Λ⁺ ∞ (Trivial M ℝ)
        (s.selfDualTwoFormBundle o hQ b)).symm
  let i := SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) 1
  have h : s.abelianDeformationSection o hQ b hs =
      (e : _ →ₗ[ℝ] _) ∘ₗ SeibergWitten.abelianDeformationOperator om ∘ₗ (i.symm : _ →ₗ[ℝ] _) := by
    refine LinearMap.ext fun θ ↦ ?_
    obtain ⟨θ, rfl⟩ := i.surjective θ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      SmoothBundleForm.toContMDiffSectionEquiv_apply]
    exact abelianDeformationSection_toContMDiffSection hs hso θ
  rw [h, LinearMap.index_equiv_comp, LinearMap.index_comp_equiv,
    SeibergWitten.index_abelianDeformationOperator]

end Index

end TauCeti.SpinCStructure
