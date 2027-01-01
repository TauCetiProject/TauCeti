/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCliffordMap
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SpinCConnection
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
import TauCeti.Geometry.Lie.Representation
import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Topology.VectorBundle.SpinStructure.Wedge

/-!
# Self-dual parts of forms and curvatures in the bundle `Λ⁺` of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure of rank four, with bundles of two-vectors `Λ²_s` and of self-dual
two-forms `Λ⁺_s ⊆ Λ²_s` (`TauCeti.SpinCStructure.selfDualTwoFormBundle`). The quadratic map `q` of
the Seiberg–Witten equations takes values in `Λ⁺_s`, while the exterior derivative of a one-form and
the curvature of a connection are differential forms on the base. This file puts both in `Λ⁺_s`.

On the fibres, the self-dual part of an alternating two-form `η` is the element
`η⁺ = (α + ⋆α) / 2` of `Λ⁺_s x`, for the two-vector `α` of `η`
(`TauCeti.SpinCStructure.selfDualPartForm`). For a smooth `Spinᶜ` structure on the tangent bundle of
a Riemannian four-manifold `M`, the self-dual part of a smooth two-form is a smooth section of
`Λ⁺_s`. The proof writes the two-vector of `η` near a point as `½ ∑ᵢⱼ η(Dᵢ, Dⱼ) Fᵢ ∧ Fⱼ`, for the
chart frame `Fᵢ` and its metric-dual frame `Dᵢ`. This gives two objects on `M`.

* The operator `d⁺θ = (dθ)⁺` from smooth one-forms to smooth sections of `Λ⁺_s`, a differential
  operator of order one.
* The self-dual curvature `F_A⁺` of a connection `A` on the determinant circle bundle, a smooth
  section of `Λ⁺_s`, for a connection form of curvature `i F`. If the connection is translated by
  the imaginary one-form `i θ`, then `F_{A + iθ}⁺ = F_A⁺ + d⁺θ`.

As in `TauCeti.SpinCStructure.quadraticTwoFormSelfDual`, a real self-dual form `α` stands for the
imaginary form `i α`.

## Main definitions

* `TauCeti.SpinCStructure.selfDualPartForm`: the self-dual part `⋀²(E x)* → Λ⁺_s x`.
* `TauCeti.SpinCStructure.selfDualPartSection`: the self-dual part of smooth two-forms.
* `TauCeti.SpinCStructure.selfDualDerivSection`: the operator `d⁺`.
* `TauCeti.SpinCStructure.selfDualCurvatureSection`: the self-dual curvature `F_A⁺`.
* `TauCeti.SpinCStructure.selfDualFormEquiv`: if `s` induces the orientation of `M`, the self-dual
  two-forms on `T_x M` are identified with `Λ⁺_s x`.

## Main results

* `TauCeti.SpinCStructure.contMDiff_twoFormBundleEquivAlternatingForm_symm`: the two-vector of a
  smooth two-form is a smooth section of `Λ²_s`.
* `TauCeti.SpinCStructure.contMDiff_twoFormBundleEquivAlternatingForm`: conversely, the two-form
  of a smooth section of `Λ²_s` is smooth.
* `TauCeti.SpinCStructure.contMDiff_cliffordRestriction_alternatingFormEquiv_symm`: for a smooth
  two-form `β` and a smooth section `ψ` of `W⁺`, the section `C(β) ψ` is smooth.
* `TauCeti.SpinCStructure.selfDualDerivSection_mem_differentialOperators_one`: `d⁺` has order one.
* `TauCeti.SpinCStructure.selfDualCurvatureSection_add_mpullback_proj_mapCoeff`:
  `F_{A + iθ}⁺ = F_A⁺ + d⁺θ`.
* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_selfDualPartForm`: if `s` induces the
  orientation of `M`, the self-dual part in `Λ⁺_s` is the self-dual part of forms on `M`.
* `TauCeti.SpinCStructure.selfDualPartForm_selfDualProjCLM`: the self-dual part in `Λ⁺_s` of a
  two-form only depends on its self-dual part.
* `TauCeti.SpinCStructure.selfDualPartForm_eq_zero_iff`: it vanishes exactly when the self-dual part
  on `M` does.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §1.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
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
local instance finiteDimensional_selfDualFormModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

/-! ### The self-dual part on the fibres -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b) in
/-- **The self-dual part of a two-form in `Λ⁺_s`**: the linear map `⋀²(E x)* → Λ⁺_s x` that sends
an alternating two-form on `E x` to the self-dual part of its two-vector. -/
def selfDualPartForm (s : SpinCStructure F E 4) (x : X) [FiniteDimensional ℝ (E x)] :
    (E x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] s.selfDualTwoFormBundle o hQ b x :=
  (AssociatedBundle.continuousLinearMap (P := s.P) (selfDualPartL o hQ b) selfDualPartL_smul
    x).toLinearMap ∘ₗ (s.twoFormBundleEquivAlternatingForm hQ b x).symm.toLinearMap

/-- The self-dual part of a two-form is the descended model self-dual part of its two-vector. -/
theorem selfDualPartForm_apply (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.selfDualPartForm o hQ b x η =
      AssociatedBundle.continuousLinearMap (P := s.P) (selfDualPartL o hQ b) selfDualPartL_smul x
        ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η) := by
  rw [selfDualPartForm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe]

/-- The self-dual part of a two-form, included in `Λ²_s`, is the self-dual part of its
two-vector. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_selfDualPartForm (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η) =
      s.selfDualPartTwoFormBundle o hQ b x
        ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η) := by
  rw [selfDualPartForm_apply]
  obtain ⟨p, α, h⟩ := AssociatedBundle.exists_mk
    ((s.twoFormBundleEquivAlternatingForm hQ b x).symm η)
  rw [← h, AssociatedBundle.continuousLinearMap_mk, selfDualTwoFormBundleInclusion_mk,
    selfDualPartTwoFormBundle_mk, coe_selfDualPartL_apply]

/-- **The self-dual part is a projection**: it fixes the form of a vector of `Λ⁺_s`. -/
@[simp]
theorem selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion
    (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]
    (a : s.selfDualTwoFormBundle o hQ b x) :
    s.selfDualPartForm o hQ b x
        (s.twoFormBundleEquivAlternatingForm hQ b x (s.selfDualTwoFormBundleInclusion o hQ b a)) =
      a := by
  obtain ⟨p, a, rfl⟩ := AssociatedBundle.exists_mk a
  rw [selfDualPartForm_apply, LinearEquiv.symm_apply_apply, selfDualTwoFormBundleInclusion_mk,
    AssociatedBundle.continuousLinearMap_mk, selfDualPartL_coe]

end Fibre

/-! ### Smoothness on the tangent bundle -/

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

include hs in
/-- **The two-vector of a smooth two-form is smooth.** For a smooth `Spinᶜ` structure on the tangent
bundle of a Riemannian four-manifold and a smooth two-form `η`, the section of `Λ²_s` whose form is
`η` (`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm`) is smooth. -/
theorem contMDiff_twoFormBundleEquivAlternatingForm_symm (η : SmoothForm I M ℝ 2) :
    ContMDiff I (I.prod 𝓘(ℝ, TwoFormModel hQ b)) ∞
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b) x
        ((s.twoFormBundleEquivAlternatingForm hQ b x).symm (η.val x))) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  have hx : x ∈ (trivializationAt EM (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt EM _ x
  -- The classes in `Λ¹_s` of the vectors of the chart frame are smooth, hence so are their wedges.
  have hF (i : Fin (finrank ℝ EM)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, VectorModel hQ b)) ∞
        (fun y ↦ TotalSpace.mk' (VectorModel hQ b) (E := s.vectorBundle hQ b) y
          (s.vectorEquiv hQ b y (Riemannian.Tensor.chartLocalFrame (I := I) x i y))) x :=
    (s.contMDiff_totalSpace_vectorEquiv (hQ := hQ) (b := b) hs _).comp x
      (Riemannian.Tensor.contMDiffAt_chartLocalFrame (n := ∞) x i)
  have hD (i : Fin (finrank ℝ EM)) :=
    Riemannian.Tensor.contMDiffAt_chartDualFrame (I := I) (n := ∞) x hx i
  have hη (i j : Fin (finrank ℝ EM)) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ η.val y ![Riemannian.Tensor.chartDualFrame (I := I) x i y,
        Riemannian.Tensor.chartDualFrame (I := I) x j y]) x := by
    have h := SmoothBundleForm.contMDiffAt_eval₂ η (hD i) (hD j)
    rw [contMDiffAt_section_iff] at h
    simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply,
      SmoothBundleForm.eval₂_apply] using h
  have hsum : ContMDiffAt I (I.prod 𝓘(ℝ, TwoFormModel hQ b)) ∞
      (fun y ↦ TotalSpace.mk' (TwoFormModel hQ b) (E := s.twoFormBundle hQ b) y
        ((2⁻¹ : ℝ) • ∑ i, ∑ j,
          η.val y ![Riemannian.Tensor.chartDualFrame (I := I) x i y,
            Riemannian.Tensor.chartDualFrame (I := I) x j y] •
          AssociatedBundle.bilinearMap (P := s.P) (wedgeL hQ b) wedgeL_smul_smul y
            (s.vectorEquiv hQ b y (Riemannian.Tensor.chartLocalFrame (I := I) x i y))
            (s.vectorEquiv hQ b y (Riemannian.Tensor.chartLocalFrame (I := I) x j y)))) x :=
    (ContMDiffAt.sum_section fun i _ ↦ ContMDiffAt.sum_section fun j _ ↦
      ContMDiffAt.smul_section (hη i j)
        ((hF i).associatedBundleBilinearMap (wedgeL hQ b) wedgeL_smul_smul
          (hF j))).const_smul_section
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  congr 1
  rw [s.twoFormBundleEquivAlternatingForm_symm_eq_sum fun v ↦
    (Riemannian.Tensor.sum_inner_chartDualFrame_smul (I := I) x hy v).2]
  simp only [bilinearMap_wedgeL_vectorEquiv]

include hs in
/-- **The form of a smooth section of `Λ²_s` is smooth.** If `α` is a smooth section of the
two-form bundle `Λ²_s` of a smooth `Spinᶜ` structure, then the alternating forms `α_x` on the
tangent spaces form a smooth section of `Λ² T*M`. This is the converse of
`TauCeti.SpinCStructure.contMDiff_twoFormBundleEquivAlternatingForm_symm`. -/
theorem contMDiff_twoFormBundleEquivAlternatingForm [ContMDiffFiberBundle ∞ SpinC s.P I IC]
    [T2Space M] {α : ∀ x, s.twoFormBundle hQ b x}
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
    simp only [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.coeFn_mk, Φ,
      ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv']
  exact hΦ.clm_bundle_equiv_symm.clm_bundle_apply hα

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

include hs in
/-- **The Clifford action of a smooth two-form is smooth**: for a smooth real two-form `β`, read as
a field of two-vectors, and a smooth section `ψ` of `W⁺`, the section `C(β) ψ` of `W⁺` is smooth. -/
theorem contMDiff_cliffordRestriction_alternatingFormEquiv_symm (β : SmoothForm I M ℝ 2)
    {ψ : ∀ y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) :
    ContMDiff I (I.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y
        (s.cliffordRestriction o hQ b ρ hρ y
          ((alternatingFormEquiv (TangentSpace I y) 2).symm (β.val y)) (ψ y))) := by
  simpa only [twoFormBundleEquivAlternatingForm_symm_apply,
    cliffordRestrictionTwoFormBundle_twoFormEquiv] using
    (s.contMDiff_twoFormBundleEquivAlternatingForm_symm (hQ := hQ) (b := b) hs
      β).cliffordRestrictionTwoFormBundle hψ

local notation "Λ⁺" => selfDual o hQ b

variable (o hQ b) in
/-- **The self-dual part of smooth two-forms**, `η ↦ η⁺`, as a linear map from the smooth sections
of `Λ² T*M` to those of the self-dual two-form bundle `Λ⁺_s` of a smooth `Spinᶜ` structure. -/
def selfDualPartSection :
    Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ where
  toFun η := ⟨fun x ↦ s.selfDualPartForm o hQ b x (η x),
    (ContMDiff.associatedBundleContinuousLinearMap (selfDualPartL o hQ b) selfDualPartL_smul
      (s.contMDiff_twoFormBundleEquivAlternatingForm_symm (hQ := hQ) (b := b) hs
        (SmoothBundleForm.ofContMDiffSection η))).congr fun x ↦ by
          rw [SmoothBundleForm.coe_ofContMDiffSection, selfDualPartForm_apply]⟩
  map_add' η θ := ContMDiffSection.ext fun x ↦ (s.selfDualPartForm o hQ b x).map_add (η x) (θ x)
  map_smul' c η := ContMDiffSection.ext fun x ↦ (s.selfDualPartForm o hQ b x).map_smul c (η x)

/-- The self-dual part of a section is taken pointwise. -/
@[simp]
theorem selfDualPartSection_apply
    (η : Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) : s.selfDualPartSection o hQ b hs η x = s.selfDualPartForm o hQ b x (η x) :=
  (rfl)

/-- The self-dual part is linear over the smooth functions, a differential operator of order
zero. -/
theorem selfDualPartSection_mem_differentialOperators_zero :
    s.selfDualPartSection o hQ b hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; EM [⋀^Fin 2]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 2]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun f η ↦ ContMDiffSection.ext fun x ↦ by
    rw [selfDualPartSection_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
      selfDualPartSection_apply]
    exact (s.selfDualPartForm o hQ b x).map_smul (f x) (η x)

variable (o hQ b) in
/-- **The self-dual exterior derivative** `d⁺ : Γ(Λ¹ T*M) → Γ(Λ⁺_s)`, `d⁺θ = (dθ)⁺`, with values in
the self-dual two-form bundle of a smooth `Spinᶜ` structure on the tangent bundle. -/
def selfDualDerivSection :
    Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs ∘ₗ mextDerivSection I M 1

/-- `d⁺θ` is the self-dual part of `dθ`. -/
theorem selfDualDerivSection_apply
    (θ : Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    s.selfDualDerivSection o hQ b hs θ =
      s.selfDualPartSection o hQ b hs (mextDerivSection I M 1 θ) :=
  (rfl)

/-- `d⁺` is a differential operator of order at most one. -/
theorem selfDualDerivSection_mem_differentialOperators_one :
    s.selfDualDerivSection o hQ b hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ 1 := by
  rw [selfDualDerivSection]
  simpa only [zero_add] using comp_mem_differentialOperators
    (s.selfDualPartSection_mem_differentialOperators_zero (o := o) (hQ := hQ) (b := b) hs)
    (mextDerivSection_mem_differentialOperators_one I M 1)

/-! ### The self-dual part of the curvature of the determinant connection -/

variable [I.Boundaryless] [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  {A' : SmoothForm (I.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

variable (o hQ b) in
/-- **The self-dual curvature of the determinant connection**, `F_A⁺` as a smooth section of `Λ⁺_s`:
the self-dual part of the real curvature two-form `F` of the connection form `A'` on the
determinant circle bundle, whose curvature is `i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`). -/
def selfDualCurvatureSection (hA' : IsConnectionForm A') :
    Cₛ^∞⟮I; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection hA'.circleCurvature)

/-- `F_A⁺` is the self-dual part of the real curvature two-form of `A'`. -/
@[simp]
theorem selfDualCurvatureSection_apply (hA' : IsConnectionForm A') (x : M) :
    s.selfDualCurvatureSection o hQ b hs hA' x =
      s.selfDualPartForm o hQ b x (hA'.circleCurvature.val x) := by
  rw [selfDualCurvatureSection, selfDualPartSection_apply,
    SmoothBundleForm.toContMDiffSection_apply]

/-- **The curvature of a translated connection**: translating the determinant connection by the
imaginary one-form `i θ` adds `d⁺θ` to its self-dual curvature. -/
theorem selfDualCurvatureSection_add_mpullback_proj_mapCoeff
    (hA' : IsConnectionForm A') (θ : SmoothForm I M ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ))) :
    s.selfDualCurvatureSection o hQ b hs hA'' =
      s.selfDualCurvatureSection o hQ b hs hA' +
        s.selfDualDerivSection o hQ b hs (SmoothBundleForm.toContMDiffSection θ) := by
  rw [selfDualCurvatureSection, selfDualCurvatureSection, selfDualDerivSection_apply, ← map_add,
    hA'.circleCurvature_add_mpullback_proj_mapCoeff θ hA'']
  have hval : ⇑(SmoothBundleForm.toContMDiffSection θ) = θ.val :=
    funext (SmoothBundleForm.toContMDiffSection_apply θ)
  congr 1
  ext x : 1
  simp [mextDerivₗ_apply, hval]

end Smooth

/-! ### Comparison with the self-dual forms of an oriented four-manifold -/

section Oriented

variable {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ EM] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {om : Manifold.Orientation I M (Fin (2 + 2))}
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}

/-- **The self-dual part in `Λ⁺_s` is the self-dual part of forms**: when `s` induces the
orientation of `M` at `x`, the two-form of `η⁺ ∈ Λ⁺_s x` is the self-dual part `(η + ⋆η) / 2`. -/
theorem twoFormBundleEquivAlternatingForm_selfDualPartForm {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η)) =
      selfDualProjCLM om x η := by
  rw [selfDualTwoFormBundleInclusion_selfDualPartForm,
    ← selfDualProjCLM_twoFormBundleEquivAlternatingForm hs, LinearEquiv.apply_symm_apply]

/-- **The two models of the self-dual two-forms**: when `s` induces the orientation of `M` at `x`,
taking the self-dual part in `Λ⁺_s x` (`TauCeti.SpinCStructure.selfDualPartForm`) is an equivalence
from the self-dual two-forms on `T_x M` to `Λ⁺_s x`. The inverse sends a vector of `Λ⁺_s x` to its
two-form. -/
def selfDualFormEquiv {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) :
    selfDualSubspace om x ≃ₗ[ℝ] s.selfDualTwoFormBundle o hQ b x :=
  .ofBijective (s.selfDualPartForm o hQ b x ∘ₗ (selfDualSubspace om x).subtype) <| by
    refine ⟨fun β γ h ↦ Subtype.ext ?_, fun α ↦ ?_⟩
    · have h' := congrArg (fun α ↦ s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b α)) h
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
        twoFormBundleEquivAlternatingForm_selfDualPartForm hs,
        selfDualProjCLM_eq_self_of_mem β.property, selfDualProjCLM_eq_self_of_mem γ.property]
        using h'
    · have h :=
        s.selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion α
      refine ⟨⟨s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b α), ?_⟩, h⟩
      rw [← h, twoFormBundleEquivAlternatingForm_selfDualPartForm hs]
      exact selfDualProjCLM_mem_selfDualSubspace om even_two x _

/-- The vector of `Λ⁺_s` of a self-dual two-form is its self-dual part. -/
@[simp]
theorem selfDualFormEquiv_apply {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (β : selfDualSubspace om x) :
    selfDualFormEquiv (hQ := hQ) hs β = s.selfDualPartForm o hQ b x β :=
  (rfl)

/-- The two-form of a vector of `Λ⁺_s`. -/
@[simp]
theorem coe_selfDualFormEquiv_symm_apply {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (α : s.selfDualTwoFormBundle o hQ b x) :
    ((selfDualFormEquiv hs).symm α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.selfDualTwoFormBundleInclusion o hQ b α) := by
  obtain ⟨β, rfl⟩ := (selfDualFormEquiv (hQ := hQ) hs).surjective α
  rw [LinearEquiv.symm_apply_apply, selfDualFormEquiv_apply,
    twoFormBundleEquivAlternatingForm_selfDualPartForm hs,
    selfDualProjCLM_eq_self_of_mem β.property]

/-- **The self-dual part of a self-dual form**: when `s` induces the orientation of `M` at `x`,
the two-form of the self-dual part in `Λ⁺_s x` of a self-dual two-form `η` of `M` at `x` is `η`. -/
theorem twoFormBundleEquivAlternatingForm_selfDualPartForm_of_mem {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) {η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ selfDualSubspace om x) :
    s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η)) = η := by
  rw [twoFormBundleEquivAlternatingForm_selfDualPartForm hs, selfDualProjCLM_eq_self_of_mem hη]

/-- **The self-dual part in `Λ⁺_s` only sees the self-dual part**: when `s` induces the orientation
of `M` at `x`, a two-form `η` of `M` at `x` and its self-dual part `(η + ⋆η) / 2` have the same
self-dual part in `Λ⁺_s x`. -/
theorem selfDualPartForm_selfDualProjCLM {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.selfDualPartForm o hQ b x (selfDualProjCLM om x η) = s.selfDualPartForm o hQ b x η := by
  rw [← twoFormBundleEquivAlternatingForm_selfDualPartForm (hQ := hQ) (b := b) hs η,
    selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion]

/-- **The two models of the self-dual part vanish on the same two-forms**: when `s` induces the
orientation of `M` at `x`, the self-dual part in `Λ⁺_s x` of a two-form `η` of `M` at `x` vanishes
exactly when `(η + ⋆η) / 2` does. -/
theorem selfDualPartForm_eq_zero_iff {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) {η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    s.selfDualPartForm o hQ b x η = 0 ↔ selfDualProjCLM om x η = 0 := by
  constructor
  · intro h
    rw [← twoFormBundleEquivAlternatingForm_selfDualPartForm (hQ := hQ) hs, h, map_zero, map_zero]
  · intro h
    rw [← selfDualPartForm_selfDualProjCLM hs, h, map_zero]

end Oriented

end TauCeti.SpinCStructure
