/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Rescaled
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Section
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero

/-!
# The abelian deformation operator of a `Spinᶜ` structure and an almost complex structure

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold `M`, inducing the orientation
of `M`, and let `J` be an almost complex structure compatible with the metric and the orientation.
The abelian deformation operator `T θ = (2 div θ♯, d⁺θ)` of `s`
(`TauCeti.SpinCStructure.abelianDeformationSection`) takes values in the smooth sections of
`ℝ ⊕ Λ⁺_s`, where `Λ⁺_s` is the self-dual two-form bundle associated to `s`. This file reads on
these sections the homotopy `T_t`, `0 ≤ t ≤ 1`, from `T` to an operator which is complex linear for
`J` (`TauCeti.SeibergWitten.abelianDeformationHomotopy`), and the almost complex structure `J_S` of
its target, `J_S(f, η) = (-2 ⟨ω, η⟩, (f / 4) ω + D_J η / 2)`
(`TauCeti.SeibergWitten.rescaledDeformationComplexStructure`).

Pairs of a function and a self-dual two-form of `M` are the smooth sections of `ℝ ⊕ Λ⁺_s`
(`TauCeti.SpinCStructure.deformationTargetEquivSection`), and the two constructions are carried
along this identification. As operators on sections, `T_t - T` and `J_S` commute with multiplication
by smooth functions, so they have order zero, and `T₁` intertwines the almost complex structure
`J₁ a = -a ∘ J` of one-forms with `J_S`.

## Main definitions

* `TauCeti.SpinCStructure.deformationTargetEquivSection`: the pairs of a function and a self-dual
  two-form as sections of `ℝ ⊕ Λ⁺_s`.
* `TauCeti.SpinCStructure.abelianDeformationHomotopySection`: the homotopy `T_t` on sections.
* `TauCeti.SpinCStructure.deformationTargetSectionComplexStructure`: the almost complex structure
  `J_S` on sections of `ℝ ⊕ Λ⁺_s`.

## Main results

* `TauCeti.SpinCStructure.abelianDeformationHomotopySection_zero`: `T₀ = T`.
* `TauCeti.SpinCStructure.abelianDeformationHomotopySection_sub_mem_differentialOperators_zero`:
  `T_t - T` has order zero.
* `TauCeti.SpinCStructure.isComplexLinearMap_abelianDeformationHomotopySection_one`: `T₁` is complex
  linear.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 2–4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup exteriorPower
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.SeibergWitten (abelianDeformationHomotopy abelianDeformationOperator
  deformationTargetEval rescaledDeformationComplexStructure)
open scoped ContDiff Manifold InnerProductSpace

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
local instance finiteDimensional_complexDeformationSectionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

open TwoFormModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {om : Manifold.Orientation I M (Fin (2 + 2))}

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceComplexDeformation (x : M) :
    Fact (finrank ℝ (TangentSpace I x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM).symm.trans
      finrank_euclideanSpace_fin)⟩

/-- The orientation of `T_x M` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- The smooth one-forms, as sections of `Λ¹ T*M`. -/
local notation "Γ¹" => Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯

/-- The smooth sections of `ℝ ⊕ Λ⁺_s`. -/
local notation "Γ(ℝ⊕Λ⁺)" => Cₛ^∞⟮I; ℝ × selfDual o hQ b,
  Trivial M ℝ ×ᵇ SpinCStructure.selfDualTwoFormBundle o hQ b s⟯

/-! ### The fibre of the target -/

variable (o hQ b s) in
/-- A vector of `ℝ ⊕ Λ⁺_s` at `x`, with the vector of `Λ⁺_s` read as a two-vector of `T_x M`. -/
def deformationTargetTwoVector (x : M) :
    (Trivial M ℝ x × s.selfDualTwoFormBundle o hQ b x) →ₗ[ℝ] ℝ × ⋀[ℝ]^2 (TangentSpace I x) :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (s.selfDualTwoVector o hQ b x).toLinearMap

omit [FiniteDimensional ℝ EM] [T2Space M] [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem deformationTargetTwoVector_apply (x : M)
    (q : Trivial M ℝ x × s.selfDualTwoFormBundle o hQ b x) :
    s.deformationTargetTwoVector o hQ b x q = (q.1, s.selfDualTwoVector o hQ b x q.2) :=
  (rfl)

omit [FiniteDimensional ℝ EM] [T2Space M] [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)] in
/-- A vector of `ℝ ⊕ Λ⁺_s` is determined by its number and its two-vector. -/
theorem deformationTargetTwoVector_injective (x : M) :
    Function.Injective (s.deformationTargetTwoVector o hQ b x) :=
  Function.injective_id.prodMap (s.selfDualTwoVector o hQ b x).injective

/-! ### Functions and self-dual two-forms as sections -/

variable (o hQ b) in
/-- **The pairs of a function and a self-dual two-form are the sections of `ℝ ⊕ Λ⁺_s`**, when `s`
induces the orientation of `M`. -/
def deformationTargetEquivSection (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) om) ≃ₗ[ℝ] Γ(ℝ⊕Λ⁺) :=
  ((SmoothBundleForm.degreeZeroEquiv (I := I) (F := ℝ) (V := Trivial M ℝ)).prodCongr
    (s.selfDualFormsEquivSection o hQ b hs hso)).trans
      (ContMDiffSection.prodLinearEquiv ℝ I ℝ (selfDual o hQ b) ∞ (Trivial M ℝ)
        (s.selfDualTwoFormBundle o hQ b)).symm

/-- **The section of a pair of forms has the values of the forms**, when the vectors of `Λ⁺_s` are
read as two-vectors. -/
theorem deformationTargetTwoVector_deformationTargetEquivSection
    (hso : ∀ x, o[s, x] = om.orientationAt x)
    (p : SmoothForm I M ℝ 0 × SmoothForm.selfDualForms (I := I) (M := M) om) (x : M) :
    s.deformationTargetTwoVector o hQ b x (s.deformationTargetEquivSection o hQ b hs hso p x) =
      deformationTargetEval om x p := by
  have h : s.deformationTargetEquivSection o hQ b hs hso p x =
      (p.1.val x 0, s.selfDualFormsEquivSection o hQ b hs hso p.2 x) := by
    simp only [deformationTargetEquivSection, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      ContMDiffSection.prodLinearEquiv_symm_apply, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.inlLinearMap_apply, ContMDiffSection.inrLinearMap_apply, Prod.mk_add_mk,
      add_zero, zero_add, SmoothBundleForm.degreeZeroEquiv_apply]
  have h₂ : s.selfDualTwoVector o hQ b x (s.selfDualFormsEquivSection o hQ b hs hso p.2 x) =
      (alternatingFormEquiv (TangentSpace I x) 2).symm ((p.2 : SmoothForm I M ℝ 2).val x) := by
    rw [LinearEquiv.eq_symm_apply, selfDualTwoVector_apply,
      ← s.twoFormBundleEquivAlternatingForm_twoFormEquiv (hQ := hQ) (b := b),
      LinearEquiv.apply_symm_apply]
    exact twoFormBundleEquivAlternatingForm_selfDualFormsEquivSection_apply hs hso p.2 x
  rw [h, deformationTargetTwoVector_apply, h₂, SeibergWitten.deformationTargetEval_apply]

/-! ### The homotopy on sections -/

variable {J : SmoothAlmostComplexStructure I M} (hJo : J.IsCompatibleOrientation om)

variable (o hQ b) in
/-- **The homotopy `T_t` on sections** from the abelian deformation operator `T θ = (2 div θ♯, d⁺θ)`
of `s` (`t = 0`) to an operator which is complex linear for `J` (`t = 1`): the homotopy
`TauCeti.SeibergWitten.abelianDeformationHomotopy` read on the sections of `ℝ ⊕ Λ⁺_s`. -/
def abelianDeformationHomotopySection (hso : ∀ x, o[s, x] = om.orientationAt x) (t : ℝ) :
    Γ¹ →ₗ[ℝ] Γ(ℝ⊕Λ⁺) :=
  (s.deformationTargetEquivSection o hQ b hs hso).toLinearMap ∘ₗ
    abelianDeformationHomotopy om J hJo t ∘ₗ
      (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm.toLinearMap

/-- `T_t` on the section of a one-form is the section of `T_t` of the one-form. -/
theorem abelianDeformationHomotopySection_apply (hso : ∀ x, o[s, x] = om.orientationAt x) (t : ℝ)
    (θ : Γ¹) :
    s.abelianDeformationHomotopySection o hQ b hs hJo hso t θ =
      s.deformationTargetEquivSection o hQ b hs hso
        (abelianDeformationHomotopy om J hJo t (SmoothBundleForm.ofContMDiffSection θ)) := by
  rw [abelianDeformationHomotopySection, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]

/-- The values of `T_t` on sections are those of `T_t` on forms. -/
theorem deformationTargetTwoVector_abelianDeformationHomotopySection_apply
    (hso : ∀ x, o[s, x] = om.orientationAt x) (t : ℝ) (θ : Γ¹) (x : M) :
    s.deformationTargetTwoVector o hQ b x
        (s.abelianDeformationHomotopySection o hQ b hs hJo hso t θ x) =
      deformationTargetEval om x
        (abelianDeformationHomotopy om J hJo t (SmoothBundleForm.ofContMDiffSection θ)) := by
  rw [abelianDeformationHomotopySection_apply,
    deformationTargetTwoVector_deformationTargetEquivSection]

/-- **The homotopy starts at the abelian deformation operator of `s`.** -/
@[simp]
theorem abelianDeformationHomotopySection_zero (hso : ∀ x, o[s, x] = om.orientationAt x) :
    s.abelianDeformationHomotopySection o hQ b hs hJo hso 0 =
      s.abelianDeformationSection o hQ b hs := by
  refine LinearMap.ext fun θ ↦ ContMDiffSection.ext fun x ↦
    deformationTargetTwoVector_injective x ?_
  rw [deformationTargetTwoVector_abelianDeformationHomotopySection_apply,
    SeibergWitten.abelianDeformationHomotopy_zero,
    SeibergWitten.deformationTargetEval_abelianDeformationOperator, abelianDeformationSection_apply,
    deformationTargetTwoVector_apply, selfDualDerivSection_apply, selfDualPartSection_apply,
    selfDualTwoVector_selfDualPartForm, ← hso x, ← ofContMDiffSection_mextDerivSection,
    SmoothBundleForm.coe_ofContMDiffSection, SmoothBundleForm.coe_ofContMDiffSection]

/-- `T_t = T + t R`, where `R` is the order-zero operator `S (δ_ω - δ₀)` read on sections. -/
private theorem abelianDeformationHomotopySection_eq_add_smul_comp
    (hso : ∀ x, o[s, x] = om.orientationAt x) (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hJo hso t =
      s.abelianDeformationSection o hQ b hs +
        t • (s.deformationTargetEquivSection o hQ b hs hso).toLinearMap ∘ₗ
          ((SeibergWitten.deformationTargetRescale om).toLinearMap ∘ₗ
            (SeibergWitten.complexDeformationOperator om J hJo -
              SeibergWitten.asdDeformationOperator om)) ∘ₗ
            (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm.toLinearMap := by
  rw [← abelianDeformationHomotopySection_zero hs hJo hso, abelianDeformationHomotopySection,
    abelianDeformationHomotopySection, SeibergWitten.abelianDeformationHomotopy_eq_add_smul_sub,
    SeibergWitten.abelianDeformationHomotopy_zero, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul]

/-- The homotopy is affine in `t`: `T_t = T + t (T₁ - T)`. -/
theorem abelianDeformationHomotopySection_eq_add_smul (hso : ∀ x, o[s, x] = om.orientationAt x)
    (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hJo hso t =
      s.abelianDeformationSection o hQ b hs +
        t • (s.abelianDeformationHomotopySection o hQ b hs hJo hso 1 -
          s.abelianDeformationSection o hQ b hs) := by
  rw [abelianDeformationHomotopySection_eq_add_smul_comp hs hJo hso t,
    abelianDeformationHomotopySection_eq_add_smul_comp hs hJo hso 1, one_smul, add_sub_cancel_left]

/-- **`T_t - T` has order zero**: it commutes with multiplication by smooth functions. -/
theorem abelianDeformationHomotopySection_sub_mem_differentialOperators_zero
    (hso : ∀ x, o[s, x] = om.orientationAt x) (t : ℝ) :
    s.abelianDeformationHomotopySection o hQ b hs hJo hso t -
        s.abelianDeformationSection o hQ b hs ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γ¹ Γ(ℝ⊕Λ⁺) 0 := by
  rw [abelianDeformationHomotopySection_eq_add_smul_comp, add_sub_cancel_left]
  refine Submodule.smul_mem _ t (mem_differentialOperators_zero_iff.2 fun f θ ↦
    ContMDiffSection.ext fun x ↦ deformationTargetTwoVector_injective x ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContMDiffSection.smul_apply,
    _root_.map_smul, deformationTargetTwoVector_deformationTargetEquivSection,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]
  rw [SmoothBundleForm.ofContMDiffSection_smul_eq_funSMulₗ, ← SmoothForm.wedge_ofFunction,
    SeibergWitten.complexDeformationOperator_sub_asdDeformationOperator_wedge,
    ← SeibergWitten.deformationTargetMulRight_rescale,
    SeibergWitten.deformationTargetEval_deformationTargetMulRight]
  simp

/-! ### The almost complex structure of the target on sections -/

variable (o hQ b) in
/-- **The almost complex structure `J_S` on the sections of `ℝ ⊕ Λ⁺_s`**,
`J_S(f, η) = (-2 ⟨ω, η⟩, (f / 4) ω + D_J η / 2)` for the Kähler two-vector `ω` of `J` and the
derivation action `D_J` of `J` on two-vectors: at every point it is
`TauCeti.SeibergWitten.rescaledDeformationComplexStructure`
(`deformationTargetTwoVector_deformationTargetSectionComplexStructure_apply`). -/
def deformationTargetSectionComplexStructure (hso : ∀ x, o[s, x] = om.orientationAt x) :
    AlmostComplexStructure Γ(ℝ⊕Λ⁺) :=
  ((SeibergWitten.deformationTargetComplexStructure om J hJo).transport
    (SeibergWitten.deformationTargetRescale om)).transport
      (s.deformationTargetEquivSection o hQ b hs hso)

/-- `J_S` acts at every point by `TauCeti.SeibergWitten.rescaledDeformationComplexStructure`, when
the vectors of `Λ⁺_s` are read as two-vectors. -/
theorem deformationTargetTwoVector_deformationTargetSectionComplexStructure_apply
    (hso : ∀ x, o[s, x] = om.orientationAt x) (q : Γ(ℝ⊕Λ⁺)) (x : M) :
    s.deformationTargetTwoVector o hQ b x
        (s.deformationTargetSectionComplexStructure o hQ b hs hJo hso q x) =
      rescaledDeformationComplexStructure (J.almostComplexStructureAt x)
        (s.deformationTargetTwoVector o hQ b x (q x)) := by
  obtain ⟨p, rfl⟩ := (s.deformationTargetEquivSection o hQ b hs hso).surjective q
  obtain ⟨p, rfl⟩ := (SeibergWitten.deformationTargetRescale om).surjective p
  rw [deformationTargetSectionComplexStructure, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply, AlmostComplexStructure.transport_apply,
    LinearEquiv.symm_apply_apply, deformationTargetTwoVector_deformationTargetEquivSection,
    deformationTargetTwoVector_deformationTargetEquivSection,
    SeibergWitten.deformationTargetEval_deformationTargetRescale,
    SeibergWitten.deformationTargetEval_deformationTargetRescale,
    SeibergWitten.rescaledDeformationComplexStructure_deformationFiberRescale]
  refine congrArg _ ?_
  rw [SeibergWitten.deformationTargetEval_apply, SeibergWitten.deformationTargetEval_apply]
  exact SeibergWitten.deformationTargetComplexStructure_apply_eq om J hJo _ x

/-- `J_S` commutes with multiplication by smooth functions: it is an operator of order zero. -/
theorem deformationTargetSectionComplexStructure_mem_differentialOperators_zero
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    (s.deformationTargetSectionComplexStructure o hQ b hs hJo hso).toLinearMap ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Γ(ℝ⊕Λ⁺) Γ(ℝ⊕Λ⁺) 0 := by
  refine mem_differentialOperators_zero_iff.2 fun f q ↦ ContMDiffSection.ext fun x ↦
    deformationTargetTwoVector_injective x ?_
  rw [deformationTargetTwoVector_deformationTargetSectionComplexStructure_apply,
    ContMDiffSection.smul_apply, _root_.map_smul, _root_.map_smul, ContMDiffSection.smul_apply,
    _root_.map_smul, deformationTargetTwoVector_deformationTargetSectionComplexStructure_apply]

/-- **The homotopy ends at a complex-linear operator**: `T₁ (J₁ θ) = J_S (T₁ θ)` for the almost
complex structure `J₁ θ = -θ ∘ J` of one-forms. -/
theorem isComplexLinearMap_abelianDeformationHomotopySection_one
    (hso : ∀ x, o[s, x] = om.orientationAt x) :
    IsComplexLinearMap J.covectorSectionComplexStructure
      (s.deformationTargetSectionComplexStructure o hQ b hs hJo hso)
      (s.abelianDeformationHomotopySection o hQ b hs hJo hso 1) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun θ ↦ ContMDiffSection.ext fun x ↦
    deformationTargetTwoVector_injective x ?_
  rw [deformationTargetTwoVector_deformationTargetSectionComplexStructure_apply,
    deformationTargetTwoVector_abelianDeformationHomotopySection_apply,
    deformationTargetTwoVector_abelianDeformationHomotopySection_apply,
    ← SeibergWitten.deformationTargetEval_abelianDeformationHomotopy_one_covectorComplexStructure]
  refine congrArg _ (congrArg _ ?_)
  rw [SmoothAlmostComplexStructure.covectorSectionComplexStructure_apply,
    ← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.symm_apply_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]

end TauCeti.SpinCStructure
