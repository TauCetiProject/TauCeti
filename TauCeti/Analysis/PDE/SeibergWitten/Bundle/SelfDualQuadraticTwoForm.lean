/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.HodgeStar
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothQuadraticTwoForm
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry

/-!
# The quadratic map into the self-dual two-form bundle

The Hodge star from `Bundle.HodgeStar` gives the self-dual model for
`SpinCStructure.selfDualTwoFormBundle`. The equivariant quadratic map underlying
`Bundle.SmoothQuadraticTwoForm` descends to `SpinCStructure.quadraticTwoFormBundleMap`
with this smaller codomain. Real self-dual forms represent imaginary forms via multiplication by
`i`, as in the pointwise `SeibergWitten.quadraticTwoForm`.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

universe w

local notation "SpinC" => spinCGroup (realCliffordForm 4 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}

open TwoFormModel

variable (o hQ b) in
/-- The `+1` eigenspace of the model Hodge star for `o`. -/
def selfDualTwoFormModel : Submodule ℝ (TwoFormModel hQ b) :=
  Module.End.eigenspace (hodgeStar o hQ b).toLinearEquiv.toLinearMap 1

/-- Membership in the self-dual model is the fixed-point equation for the model Hodge star. -/
@[simp]
theorem mem_selfDualTwoFormModel_iff {a : TwoFormModel hQ b} :
    a ∈ selfDualTwoFormModel o hQ b ↔ hodgeStar o hQ b a = a := by
  rw [selfDualTwoFormModel, Module.End.mem_eigenspace_iff]
  simp only [one_smul, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]

/-- The model Hodge star fixes each element of the self-dual model. -/
@[simp]
theorem selfDualTwoFormModel_hodgeStar_coe (a : selfDualTwoFormModel o hQ b) :
    hodgeStar o hQ b (a : TwoFormModel hQ b) = a :=
  mem_selfDualTwoFormModel_iff.mp a.property

/-- The `SpinC` action preserves the self-dual submodule and its additive structure. -/
instance : DistribMulAction SpinC (selfDualTwoFormModel o hQ b) where
  smul g a := ⟨g • a.val, by
    rw [mem_selfDualTwoFormModel_iff, hodgeStar_smul, selfDualTwoFormModel_hodgeStar_coe]⟩
  one_smul a := Subtype.ext (one_smul SpinC a.val)
  mul_smul g k a := Subtype.ext (mul_smul g k a.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a d := Subtype.ext (smul_add g a.val d.val)

/-- The restricted `SpinC` action commutes with real scalar multiplication. -/
instance : SMulCommClass SpinC ℝ (selfDualTwoFormModel o hQ b) where
  smul_comm g r a := Subtype.ext (smul_comm g r a.val)

/-- The restricted `SpinC` action is continuous in the subspace topology. -/
instance : ContinuousSMul SpinC (selfDualTwoFormModel o hQ b) where
  continuous_smul := by
    exact (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable (o hQ b) in
/-- The self-dual two-form bundle associated to the action of `Spinᶜ(4)` on its self-dual model. -/
abbrev selfDualTwoFormBundle (s : SpinCStructure F E 4) : X → Type _ :=
  AssociatedBundle SpinC s.P (selfDualTwoFormModel o hQ b)

variable (o hQ b) in
/-- The inclusion of the self-dual fibre into the full two-form fibre. -/
def selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4) {x : X} :
    s.selfDualTwoFormBundle o hQ b x → s.twoFormBundle hQ b x :=
  AssociatedBundle.map (⟨Subtype.val, fun _ _ ↦ rfl⟩ :
    selfDualTwoFormModel o hQ b →[SpinC] TwoFormModel hQ b)

/-- In a principal frame, inclusion forgets the self-duality constraint on the model value. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_mk (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (a : selfDualTwoFormModel o hQ b) :
    s.selfDualTwoFormBundleInclusion o hQ b (AssociatedBundle.mk SpinC p a) =
      AssociatedBundle.mk SpinC p (a : TwoFormModel hQ b) :=
  AssociatedBundle.map_mk _ p a

open Orientation.HalfSpinModel

variable (o hQ b ρ hρ) in
/-- The equivariant model quadratic map with codomain the self-dual Hodge eigenspace. -/
def quadraticTwoFormSelfDualHom :
    o.HalfSpinModel hQ b ρ hρ 1 →[SpinC] selfDualTwoFormModel o hQ b where
  toFun ψ := ⟨quadraticTwoFormHom o hQ b ρ hρ ψ, by
    let : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3
    have hdim : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
    let q := SeibergWitten.quadraticTwoForm o ρ hdim (toPositiveHalfSpinors o hQ b ρ hρ ψ)
    have hq : o.hodgeStar hdim q.val = q.val :=
      (Module.End.mem_eigenspace_iff.mp q.property).trans (one_smul ℝ _)
    refine mem_selfDualTwoFormModel_iff.mpr (toExteriorPower.injective ?_)
    simpa only [toExteriorPower_hodgeStar, toExteriorPower_quadraticTwoFormHom_apply] using hq⟩
  map_smul' g ψ := Subtype.ext ((quadraticTwoFormHom o hQ b ρ hρ).map_smul g ψ)

/-- Coercing the self-dual model value gives the ambient quadratic value. -/
@[simp]
theorem quadraticTwoFormSelfDualHom_coe (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    (quadraticTwoFormSelfDualHom o hQ b ρ hρ ψ : TwoFormModel hQ b) =
      quadraticTwoFormHom o hQ b ρ hρ ψ :=
  (rfl)

variable (o hQ b ρ hρ) in
/-- The quadratic map on positive half-spinors with values in the self-dual two-form bundle. -/
def quadraticTwoFormBundleMap (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) : s.selfDualTwoFormBundle o hQ b x :=
  AssociatedBundle.map (quadraticTwoFormSelfDualHom o hQ b ρ hρ) ψ

/-- In a principal frame, the bundle map is given by the self-dual model quadratic map. -/
@[simp]
theorem quadraticTwoFormBundleMap_mk (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoFormBundleMap o hQ b ρ hρ (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p (quadraticTwoFormSelfDualHom o hQ b ρ hρ ψ) :=
  AssociatedBundle.map_mk _ p ψ

/-- Including the self-dual value recovers the pointwise quadratic two-form. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_quadraticTwoFormBundleMap (s : SpinCStructure F E 4)
    {x : X} (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.selfDualTwoFormBundleInclusion o hQ b (s.quadraticTwoFormBundleMap o hQ b ρ hρ ψ) =
      s.twoFormEquiv hQ b x (s.quadraticTwoForm o hQ b ρ hρ x ψ) := by
  rw [twoFormEquiv_quadraticTwoForm]
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk ψ
  simp only [quadraticTwoFormBundleMap_mk, selfDualTwoFormBundleInclusion_mk,
    AssociatedBundle.map_mk, quadraticTwoFormSelfDualHom_coe]

/-- The self-dual quadratic value is unchanged by a unit-norm complex scalar. -/
theorem quadraticTwoFormBundleMap_smul_of_norm_eq_one (s : SpinCStructure F E 4)
    {x : X} {u : ℂ} (hu : ‖u‖ = 1) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormBundleMap o hQ b ρ hρ (u • ψ) =
      s.quadraticTwoFormBundleMap o hQ b ρ hρ ψ := by
  have hi : Function.Injective (s.selfDualTwoFormBundleInclusion o hQ b (x := x)) := by
    rw [selfDualTwoFormBundleInclusion]
    exact AssociatedBundle.map_injective _ Subtype.val_injective x
  apply hi
  simp only [selfDualTwoFormBundleInclusion_quadraticTwoFormBundleMap,
    quadraticTwoForm_smul_of_norm_eq_one s hu ψ]

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- The quadratic map of total spaces is smooth with the self-dual model as its target fibre. -/
theorem smooth_quadraticTwoFormBundleMap (s : SpinCStructure F E 4) :
    ContMDiff (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (IB.prod 𝓘(ℝ, selfDualTwoFormModel o hQ b)) ∞
      (fun p : TotalSpace (o.HalfSpinModel hQ b ρ hρ 1) (s.halfSpinorBundle o hQ b ρ hρ 1) ↦
        (⟨p.proj, s.quadraticTwoFormBundleMap o hQ b ρ hρ p.snd⟩ :
          TotalSpace (selfDualTwoFormModel o hQ b) (s.selfDualTwoFormBundle o hQ b))) := by
  let f : o.HalfSpinModel hQ b ρ hρ 1 →[SpinC] selfDualTwoFormModel o hQ b :=
    quadraticTwoFormSelfDualHom o hQ b ρ hρ
  have hc := (selfDualTwoFormModel o hQ b).isClosed_of_finiteDimensional
  have hf : ContDiff ℝ ∞ f :=
    ContDiff.of_subtypeVal_comp hc contDiff_quadraticTwoFormHom
  have h := (ManifoldTotalSpace.contMDiff_homeomorph_symm ∞ (selfDualTwoFormModel o hQ b)
    (s.selfDualTwoFormBundle o hQ b) IB).comp
      (ContMDiff.associatedBundleTotalSpaceMap f hf.contMDiff
        (ManifoldTotalSpace.contMDiff_homeomorph ∞ (o.HalfSpinModel hQ b ρ hρ 1)
          (s.halfSpinorBundle o hQ b ρ hρ 1) IB))
  refine h.congr fun p ↦ ?_
  rw [Function.comp_apply, Homeomorph.symm_apply_apply]
  obtain ⟨x, ψ⟩ := p
  obtain ⟨q, v, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [AssociatedBundle.totalSpaceMap_mk, quadraticTwoFormBundleMap_mk]

end TauCeti.SpinCStructure
