/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.HodgeStar
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothQuadraticTwoForm

/-!
# The quadratic map into the self-dual two-form bundle

The Hodge star from `Bundle.HodgeStar` gives the self-dual model for
`SpinCStructure.selfDualTwoFormBundle`. The equivariant quadratic map underlying
`Bundle.SmoothQuadraticTwoForm` descends to `SpinCStructure.quadraticTwoFormSelfDual`
with this smaller codomain. The model map `Orientation.HalfSpinModel.quadraticTwoFormSelfDualHom`
is `C^n`, and the descent sends `C^n` families of positive half-spinors to `C^n` families of
self-dual two-forms.

The polarization `q'` descends in the same way, to the symmetric real-bilinear maps
`SpinCStructure.quadraticTwoFormSelfDualPolar : W⁺ × W⁺ → Λ⁺` with `q'(ψ, ψ) = 2 q(ψ)` and
`q(ψ + φ) = q(ψ) + q(φ) + q'(ψ, φ)` (`SpinCStructure.quadraticTwoFormSelfDual_add`).

Real self-dual forms represent imaginary forms via multiplication by
`i`, as in the pointwise `SeibergWitten.quadraticTwoForm`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §1.1.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

universe w

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

open TauCeti TauCeti.SpinCStructure TauCeti.SpinCStructure.TwoFormModel

local notation "SpinC" => spinCGroup (realCliffordForm 4 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0))

namespace Orientation.HalfSpinModel
/-- The model quadratic two-form is fixed by the Hodge star. -/
theorem quadraticTwoFormHom_mem_selfDual (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormHom o hQ b ρ hρ ψ ∈ selfDual o hQ b := by
  let : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3
  have hdim : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  let q := SeibergWitten.quadraticTwoForm o ρ hdim (toPositiveHalfSpinors o hQ b ρ hρ ψ)
  have hq : o.hodgeStar hdim q.val = q.val :=
    (Module.End.mem_eigenspace_iff.mp q.property).trans (one_smul ℝ _)
  refine mem_selfDual_iff.mpr (toExteriorPower.injective ?_)
  simpa only [toExteriorPower_hodgeStar, toExteriorPower_quadraticTwoFormHom_apply] using hq

variable (o hQ b ρ hρ) in
/-- The equivariant model quadratic map with codomain the self-dual Hodge eigenspace. -/
def quadraticTwoFormSelfDualHom : o.HalfSpinModel hQ b ρ hρ 1 →[SpinC] selfDual o hQ b where
  toFun ψ := ⟨_, quadraticTwoFormHom_mem_selfDual ψ⟩
  map_smul' g ψ := Subtype.ext <| by
    rw [coe_smul_selfDual]
    exact (quadraticTwoFormHom o hQ b ρ hρ).map_smul g ψ

/-- Coercing the self-dual model value gives the ambient quadratic value. -/
@[simp]
theorem quadraticTwoFormSelfDualHom_coe (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    (quadraticTwoFormSelfDualHom o hQ b ρ hρ ψ : TwoFormModel hQ b) =
      quadraticTwoFormHom o hQ b ρ hρ ψ :=
  by rfl

/-- The equivariant quadratic map into the self-dual model is `C^n` for every `n`. -/
theorem contDiff_quadraticTwoFormSelfDualHom {n : ℕ∞ω} :
    ContDiff ℝ n (quadraticTwoFormSelfDualHom o hQ b ρ hρ) := by
  let q := quadraticTwoFormSelfDualHom o hQ b ρ hρ
  let p := (selfDual o hQ b).orthogonalProjectionOnto
  have he : p ∘ quadraticTwoFormHom o hQ b ρ hρ = q :=
    funext fun v ↦ Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (q v)
  rw [← he]
  exact p.contDiff.comp contDiff_quadraticTwoFormHom

/-- The model polarization takes self-dual values, being a difference of values of `q`. -/
theorem quadraticTwoFormPolarL_mem_selfDual (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormPolarL o hQ b ρ hρ ψ φ ∈ selfDual o hQ b := by
  rw [quadraticTwoFormPolarL_eq_sub]
  exact sub_mem (sub_mem (quadraticTwoFormHom_mem_selfDual _) (quadraticTwoFormHom_mem_selfDual _))
    (quadraticTwoFormHom_mem_selfDual _)

variable (o hQ b ρ hρ) in
/-- **The polarization of the self-dual model quadratic map** `(ψ, φ) ↦ q'(ψ, φ)`, as a continuous
real-bilinear map with values in the self-dual model. -/
def quadraticTwoFormSelfDualPolarL :
    o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] selfDual o hQ b :=
  ContinuousLinearMap.compL ℝ _ _ _ (selfDual o hQ b).orthogonalProjectionOnto ∘L
    quadraticTwoFormPolarL o hQ b ρ hρ

/-- Coercing the self-dual model polarization gives the ambient polarization. -/
@[simp]
theorem coe_quadraticTwoFormSelfDualPolarL (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ ψ φ : TwoFormModel hQ b) =
      quadraticTwoFormPolarL o hQ b ρ hρ ψ φ :=
  congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (⟨_, quadraticTwoFormPolarL_mem_selfDual ψ φ⟩ : selfDual o hQ b))

/-- **`Spinᶜ` equivariance of the self-dual model polarization**: `q'(g ψ, g φ) = g q'(ψ, φ)`. -/
theorem quadraticTwoFormSelfDualPolarL_smul_smul (g : SpinC) (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    quadraticTwoFormSelfDualPolarL o hQ b ρ hρ (g • ψ) (g • φ) =
      g • quadraticTwoFormSelfDualPolarL o hQ b ρ hρ ψ φ :=
  Subtype.ext <| by
    simp only [coe_smul_selfDual, coe_quadraticTwoFormSelfDualPolarL,
      quadraticTwoFormPolarL_smul_smul]

end Orientation.HalfSpinModel

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable (o hQ b ρ hρ) in
/-- The quadratic map on positive half-spinors with values in the self-dual two-form bundle. -/
def quadraticTwoFormSelfDual (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) : s.selfDualTwoFormBundle o hQ b x :=
  AssociatedBundle.map (quadraticTwoFormSelfDualHom o hQ b ρ hρ) ψ

/-- In a principal frame, the bundle map is given by the self-dual model quadratic map. -/
@[simp]
theorem quadraticTwoFormSelfDual_mk (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (ψ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoFormSelfDual o hQ b ρ hρ (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p (quadraticTwoFormSelfDualHom o hQ b ρ hρ ψ) :=
  AssociatedBundle.map_mk _ p ψ

/-- Including the self-dual value recovers the pointwise quadratic two-form. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual (s : SpinCStructure F E 4)
    {x : X} (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.selfDualTwoFormBundleInclusion o hQ b (s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ) =
      s.twoFormEquiv hQ b x (s.quadraticTwoForm o hQ b ρ hρ x ψ) := by
  rw [twoFormEquiv_quadraticTwoForm]
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk ψ
  simp only [quadraticTwoFormSelfDual_mk, selfDualTwoFormBundleInclusion_mk,
    AssociatedBundle.map_mk, quadraticTwoFormSelfDualHom_coe]

/-- The self-dual quadratic value is unchanged by a unit-norm complex scalar. -/
theorem quadraticTwoFormSelfDual_smul_of_norm_eq_one (s : SpinCStructure F E 4)
    {x : X} {u : ℂ} (hu : ‖u‖ = 1) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormSelfDual o hQ b ρ hρ (u • ψ) =
      s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ := by
  apply selfDualTwoFormBundleInclusion_injective
  simp only [selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    quadraticTwoForm_smul_of_norm_eq_one s hu ψ]

variable (o hQ b ρ hρ) in
/-- **The polarization of the self-dual quadratic map** `W⁺_x → Hom_ℝ (W⁺_x, Λ⁺_s x)` on the
positive half-spinor bundle, with values in the self-dual two-form bundle: the model polarization
descended to the associated bundles
(`TauCeti.SpinCStructure.quadraticTwoFormSelfDualPolar_mk`). -/
def quadraticTwoFormSelfDualPolar (s : SpinCStructure F E 4) (x : X) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ]
      s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] s.selfDualTwoFormBundle o hQ b x :=
  AssociatedBundle.bilinearMap (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
    quadraticTwoFormSelfDualPolarL_smul_smul x

/-- In a principal frame, the polarization is given by the self-dual model polarization. -/
@[simp]
theorem quadraticTwoFormSelfDualPolar_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ φ : o.HalfSpinModel hQ b ρ hρ 1) :
    s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (AssociatedBundle.mk SpinC p ψ)
        (AssociatedBundle.mk SpinC p φ) =
      AssociatedBundle.mk SpinC p (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ ψ φ) :=
  AssociatedBundle.bilinearMap_mk (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
    quadraticTwoFormSelfDualPolarL_smul_smul p ψ φ

/-- Including the self-dual polarization recovers the polarization in the two-form bundle. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDualPolar (s : SpinCStructure F E 4)
    {x : X} (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.selfDualTwoFormBundleInclusion o hQ b (s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ φ) =
      s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ 1) p).2 φ
  simp only [quadraticTwoFormSelfDualPolar_mk, selfDualTwoFormBundleInclusion_mk,
    quadraticTwoFormPolarBundle_mk, coe_quadraticTwoFormSelfDualPolarL]

/-- **The polarization takes values in the self-dual forms**: read on `⋀² (E x)`, `q'(ψ, φ)` lies in
`Λ⁺_x`. -/
theorem twoFormEquiv_symm_quadraticTwoFormPolarBundle_mem_selfDualForms
    [∀ x, Fact (finrank ℝ (E x) = 4)] (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    (s.twoFormEquiv hQ b x).symm (s.quadraticTwoFormPolarBundle o hQ b ρ hρ x ψ φ) ∈
      s.selfDualForms o b x := by
  rw [← sub_eq_iff_eq_add'.2 (s.quadraticTwoForm_add ψ φ)]
  exact sub_mem (s.quadraticTwoForm_mem_selfDualForms _)
    (add_mem (s.quadraticTwoForm_mem_selfDualForms _) (s.quadraticTwoForm_mem_selfDualForms _))

/-- The polarization of the self-dual quadratic map is symmetric. -/
theorem quadraticTwoFormSelfDualPolar_comm (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ φ =
      s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x φ ψ := by
  apply selfDualTwoFormBundleInclusion_injective
  simp only [selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDualPolar,
    quadraticTwoFormPolarBundle_comm s ψ φ]

/-- On the diagonal the polarization is twice the self-dual quadratic map:
`q'(ψ, ψ) = 2 q(ψ)`. -/
@[simp]
theorem quadraticTwoFormSelfDualPolar_self (s : SpinCStructure F E 4) {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ ψ =
      (2 : ℝ) • s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ := by
  apply selfDualTwoFormBundleInclusion_injective
  simp only [map_smul, selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDualPolar,
    quadraticTwoFormPolarBundle_self, selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual]

/-- **Real polarization of the self-dual quadratic map**: `q(ψ + φ) = q(ψ) + q(φ) + q'(ψ, φ)` in
the self-dual two-form bundle. -/
theorem quadraticTwoFormSelfDual_add (s : SpinCStructure F E 4) {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ + φ) =
      s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ + s.quadraticTwoFormSelfDual o hQ b ρ hρ φ +
        s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ φ := by
  apply selfDualTwoFormBundleInclusion_injective
  simp only [map_add, selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDualPolar, quadraticTwoForm_add,
    LinearEquiv.apply_symm_apply]

/-- The polarization is unchanged when both spinors are multiplied by the same unit-norm complex
scalar: `q'(u ψ, u φ) = q'(ψ, φ)`. -/
theorem quadraticTwoFormSelfDualPolar_smul_smul_of_norm_eq_one (s : SpinCStructure F E 4)
    {x : X} {u : ℂ} (hu : ‖u‖ = 1) (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (u • ψ) (u • φ) =
      s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ φ := by
  rw [← sub_eq_iff_eq_add'.2 (s.quadraticTwoFormSelfDual_add (u • ψ) (u • φ)),
    ← sub_eq_iff_eq_add'.2 (s.quadraticTwoFormSelfDual_add ψ φ), ← smul_add]
  simp only [s.quadraticTwoFormSelfDual_smul_of_norm_eq_one hu]

end TauCeti.SpinCStructure

open Orientation.HalfSpinModel

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X] {n : ℕ∞ω}
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X} {ψ : ∀ m, s.halfSpinorBundle o hQ b ρ hρ 1 (f m)}
  {t : Set M} {m₀ : M}

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => selfDual o hQ b

/-- The self-dual quadratic map preserves `C^n` families within a set at a point. -/
theorem ContMDiffWithinAt.quadraticTwoFormSelfDual
    (hψ : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, S⁺)) n
      (fun m ↦ TotalSpace.mk' S⁺ (f m) (ψ m)) t m₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, Λ⁺)) n
      (fun m ↦ TotalSpace.mk' Λ⁺ (f m) (s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ m))) t m₀ := by
  exact hψ.associatedBundleMap (quadraticTwoFormSelfDualHom o hQ b ρ hρ)
    contDiff_quadraticTwoFormSelfDualHom.contMDiff.contMDiffAt

/-- The self-dual quadratic map preserves `C^n` families at a point. -/
theorem ContMDiffAt.quadraticTwoFormSelfDual
    (hψ : ContMDiffAt IM (IB.prod 𝓘(ℝ, S⁺)) n (fun m ↦ TotalSpace.mk' S⁺ (f m) (ψ m)) m₀) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, Λ⁺)) n
      (fun m ↦ TotalSpace.mk' Λ⁺ (f m) (s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ m))) m₀ :=
  ContMDiffAt.associatedBundleMap (quadraticTwoFormSelfDualHom o hQ b ρ hρ)
    contDiff_quadraticTwoFormSelfDualHom.contMDiff.contMDiffAt hψ

/-- The self-dual quadratic map preserves `C^n` families on a set. -/
theorem ContMDiffOn.quadraticTwoFormSelfDual
    (hψ : ContMDiffOn IM (IB.prod 𝓘(ℝ, S⁺)) n (fun m ↦ TotalSpace.mk' S⁺ (f m) (ψ m)) t) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, Λ⁺)) n
      (fun m ↦ TotalSpace.mk' Λ⁺ (f m) (s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ m))) t :=
  hψ.associatedBundleMap (quadraticTwoFormSelfDualHom o hQ b ρ hρ)
    contDiff_quadraticTwoFormSelfDualHom.contMDiff

/-- The self-dual quadratic map preserves `C^n` families, in particular `C^n` sections. -/
theorem ContMDiff.quadraticTwoFormSelfDual
    (hψ : ContMDiff IM (IB.prod 𝓘(ℝ, S⁺)) n (fun m ↦ TotalSpace.mk' S⁺ (f m) (ψ m))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, Λ⁺)) n
      (fun m ↦ TotalSpace.mk' Λ⁺ (f m) (s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ m))) :=
  ContMDiff.associatedBundleMap (quadraticTwoFormSelfDualHom o hQ b ρ hρ)
    contDiff_quadraticTwoFormSelfDualHom.contMDiff hψ

/-- The self-dual quadratic map on total spaces is `C^n` for every `n`. -/
theorem TauCeti.SpinCStructure.contMDiff_quadraticTwoFormSelfDual (s : SpinCStructure F E 4) :
    ContMDiff (IB.prod 𝓘(ℝ, S⁺)) (IB.prod 𝓘(ℝ, Λ⁺)) n
      (fun p : TotalSpace S⁺ (s.halfSpinorBundle o hQ b ρ hρ 1) ↦
        TotalSpace.mk' Λ⁺ p.proj (s.quadraticTwoFormSelfDual o hQ b ρ hρ p.snd)) :=
  ContMDiff.quadraticTwoFormSelfDual (f := TotalSpace.proj) (ψ := TotalSpace.snd) contMDiff_id

/-- The polarization of the self-dual quadratic map is the `C^n` section of the iterated Hom bundle
`Hom (W⁺, Hom (W⁺, Λ⁺))` descended from the model polarization, for every `n`. It takes priority
over `TauCeti.AssociatedBundle.bilinearSection_apply`, so that `simp` reaches the named
polarization. -/
@[simp high]
theorem TauCeti.SpinCStructure.bilinearSection_quadraticTwoFormSelfDualPolarL_apply
    (s : SpinCStructure F E 4) (x : X) :
    AssociatedBundle.bilinearSection n IB s.P (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
      quadraticTwoFormSelfDualPolarL_smul_smul x = s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x :=
  AssociatedBundle.bilinearSection_apply _ _ x
