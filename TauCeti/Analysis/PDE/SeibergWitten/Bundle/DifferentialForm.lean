/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.HodgeStar
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic

/-!
# The bundle of two-vectors of a `Spinᶜ` structure as two-forms

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with bundle of two-vectors `Λ²_s = P ×_{Spinᶜ(4)} ⋀² V`
(`TauCeti.SpinCStructure.twoFormBundle`). The Seiberg–Witten curvature equation `F_A⁺ = q(ψ) + η`
equates the self-dual part of the curvature, a two-form of the base, with the quadratic two-form
`q(ψ)`, which is built in `Λ²_s` and in the two-vectors `⋀² (E x)`. This file identifies the
fibres of `Λ²_s` with the alternating two-forms on `E x`, and the Hodge stars, the self-dual parts
and the inner products on the two sides.

**The identification.** The fibre `Λ²_s x` is identified with `⋀² (E x)`
(`TauCeti.SpinCStructure.twoFormEquiv`), and the metric identifies `⋀² (E x)` with the continuous
alternating two-forms on `E x` (`TauCeti.alternatingFormEquiv`), the form of `α` being
`v ↦ ⟪α, v₀ ∧ v₁⟫`. Their composite
`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm : Λ²_s x ≃ (E x [⋀^Fin 2]→L[ℝ] ℝ)`
sends the class `[p, α]` of a frame `p` and a model two-vector `α` to the form
`v ↦ ⟪α, κ_p v₀ ∧ κ_p v₁⟫`, where `κ_p : E x ≃ V` is the isometry of the frame
(`TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_mk_apply`). It is an isometry for the
inner product of forms
(`TauCeti.SpinCStructure.alternatingFormInner_twoFormBundleEquivAlternatingForm`).

**Hodge stars and self-dual forms.** For the orientation of `E x` induced by `s`, the Hodge star of
forms corresponds to the Hodge star of `Λ²_s`
(`TauCeti.SpinCStructure.formHodgeStar_twoFormBundleEquivAlternatingForm`), so the self-dual forms
are the self-dual vectors of `Λ²_s`.

**On a Riemannian four-manifold.** When `E` is the tangent bundle of an oriented Riemannian
four-manifold `M` and `s` induces the orientation of `M`, the fibres of `Λ²_s` are the two-forms of
`M` at each point. Then the Hodge star of `Λ²_s` is the Hodge star of two-forms of `M`
(`TauCeti.SpinCStructure.formHodgeStarCLM_twoFormBundleEquivAlternatingForm`), its self-dual part
is the self-dual part `(1 + ⋆) / 2` of two-forms
(`TauCeti.SpinCStructure.selfDualProjCLM_twoFormBundleEquivAlternatingForm`), and a family of
two-vectors has the self-dual part of the corresponding rough two-form
(`TauCeti.SpinCStructure.selfDualPart_twoFormBundleEquivAlternatingForm`). Since `η⁺` is
`(η♯ + ⋆η♯) / 2` at each point (`TauCeti.SmoothForm.alternatingFormEquiv_symm_selfDualPart`), for a
two-form `η` of `M` the equation `η⁺ = α` for the orientation of `M` is the same equation for the
orientation induced by `s`. The quadratic two-form
`q_x(ψ)`, read as a two-form of `M`, lies in the self-dual forms `Λ⁺_x` of `M`
(`TauCeti.SpinCStructure.alternatingFormEquiv_quadraticTwoForm_mem_selfDualSubspace`), so the
curvature equation `F_A⁺ = q(ψ) + η` is an equation between self-dual two-forms of `M`. These are
pointwise statements: they involve neither the smoothness of the frames of `s` nor the charts of
`Λ²_s`.

## Main definitions

* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm`: the identification of the fibre of
  `Λ²_s` with the alternating two-forms on `E x`.

## Main results

* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_mk_apply`: the form of `[p, α]`.
* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_symm_eq_sum`: the two-vector of a form,
  `½ ∑ᵢⱼ η(Dᵢ, Dⱼ) Fᵢ ∧ Fⱼ` in dual families `Fᵢ`, `Dᵢ`.
* `TauCeti.SpinCStructure.alternatingFormInner_twoFormBundleEquivAlternatingForm`: the
  identification is an isometry.
* `TauCeti.SpinCStructure.formHodgeStar_twoFormBundleEquivAlternatingForm`: it intertwines the
  Hodge stars.
* `TauCeti.SpinCStructure.formHodgeStarCLM_twoFormBundleEquivAlternatingForm`,
  `TauCeti.SpinCStructure.selfDualProjCLM_twoFormBundleEquivAlternatingForm`,
  `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_mem_selfDualSubspace_iff`: on the
  tangent bundle of an oriented Riemannian four-manifold, the Hodge star, the self-dual part and
  the self-dual vectors of `Λ²_s` are those of the two-forms of the manifold.
* `TauCeti.SpinCStructure.hodgeStar_twoFormBundleEquivAlternatingForm`,
  `TauCeti.SpinCStructure.selfDualPart_twoFormBundleEquivAlternatingForm`: the same for families
  of two-vectors and rough two-forms.
* `TauCeti.SpinCStructure.alternatingFormEquiv_quadraticTwoForm_mem_selfDualSubspace`: the
  quadratic two-form is a self-dual two-form of the manifold.
* `TauCeti.SpinCStructure.alternatingFormEquiv_symm_mem_selfDualForms`: a smooth self-dual
  two-form of the manifold is a self-dual two-vector of `s`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §1.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1 and §4.1.
-/

public section

noncomputable section

open Bundle Module TauCeti CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_differentialFormModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### The identification of the fibres with two-forms -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (hQ b) in
/-- **The two-vectors of a `Spinᶜ` structure as two-forms**: the identification of the fibre
`Λ²_s x` with the continuous alternating two-forms on `E x`, through `Λ²_s x ≃ ⋀² (E x)` and the
metric identification of two-vectors with two-forms, `α ↦ (v ↦ ⟪α, v₀ ∧ v₁⟫)`. -/
def twoFormBundleEquivAlternatingForm (s : SpinCStructure F E 4) (x : X)
    [FiniteDimensional ℝ (E x)] :
    s.twoFormBundle hQ b x ≃ₗ[ℝ] E x [⋀^Fin 2]→L[ℝ] ℝ :=
  (s.twoFormEquiv hQ b x).symm.trans (alternatingFormEquiv (E x) 2)

/-- The class of a two-vector `α` of `E x` is sent to the form of `α`. -/
@[simp]
theorem twoFormBundleEquivAlternatingForm_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α : ⋀[ℝ]^2 (E x)) :
    s.twoFormBundleEquivAlternatingForm hQ b x (s.twoFormEquiv hQ b x α) =
      alternatingFormEquiv (E x) 2 α := by
  simp [twoFormBundleEquivAlternatingForm]

/-- The inverse sends the form of a two-vector `α` of `E x` to the class of `α`. -/
@[simp]
theorem twoFormBundleEquivAlternatingForm_symm_apply (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (ω : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    (s.twoFormBundleEquivAlternatingForm hQ b x).symm ω =
      s.twoFormEquiv hQ b x ((alternatingFormEquiv (E x) 2).symm ω) :=
  (rfl)

/-- **A two-form in dual frames.** If `Fᵢ` and `Dᵢ` are finite families of vectors of `E x` with
`v = ∑ᵢ ⟪Fᵢ, v⟫ Dᵢ` for all `v`, then the two-vector of `η` is
`½ ∑ᵢⱼ η(Dᵢ, Dⱼ) Fᵢ ∧ Fⱼ`. -/
theorem twoFormBundleEquivAlternatingForm_symm_eq_sum (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] {ι : Type*} [Fintype ι] {f d : ι → E x}
    (hfd : ∀ v, ∑ i, ⟪f i, v⟫_ℝ • d i = v) (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    (s.twoFormBundleEquivAlternatingForm hQ b x).symm η =
      (2⁻¹ : ℝ) • ∑ i, ∑ j, η ![d i, d j] •
        s.twoFormEquiv hQ b x (exteriorPower.ιMulti ℝ 2 ![f i, f j]) := by
  rw [twoFormBundleEquivAlternatingForm_symm_apply, alternatingFormEquiv_symm_two_eq_sum hfd]
  simp only [map_smul, map_sum]

/-- **The form of a class in a frame**: the class `[p, α]` of a model two-vector `α` is the form
`v ↦ ⟪α, κ_p v₀ ∧ κ_p v₁⟫`, for the isometry `κ_p : E x ≃ V` of the frame `p`. -/
theorem twoFormBundleEquivAlternatingForm_mk_apply (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (p : s.P x) (α : TwoFormModel hQ b) (v : Fin 2 → E x) :
    s.twoFormBundleEquivAlternatingForm hQ b x (AssociatedBundle.mk SpinC p α) v =
      ⟪TwoFormModel.toExteriorPower α, exteriorPower.ιMulti ℝ 2 (s.vectorFrame b p ∘ v)⟫_ℝ := by
  set κ := s.vectorFrame b p
  -- `κ` has the same underlying linear map as a linear isometry and as a linear equivalence.
  have hκ : κ.toLinearIsometry.toLinearMap = κ.toLinearEquiv.toLinearMap := (rfl)
  rw [twoFormBundleEquivAlternatingForm, LinearEquiv.trans_apply, twoFormEquiv_symm_mk,
    alternatingFormEquiv_apply, LinearIsometryEquiv.toLinearEquiv_symm,
    ← exteriorPower.inner_map_map κ.toLinearIsometry, hκ, exteriorPower.map_map_symm,
    exteriorPower.map_apply_ιMulti]
  simp

/-- **The identification is an isometry**: the inner product of the forms of two vectors of
`Λ²_s x` is their inner product. -/
@[simp]
theorem alternatingFormInner_twoFormBundleEquivAlternatingForm (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α β : s.twoFormBundle hQ b x) :
    alternatingFormInner (E x) 2 (s.twoFormBundleEquivAlternatingForm hQ b x α)
        (s.twoFormBundleEquivAlternatingForm hQ b x β) = ⟪α, β⟫_ℝ := by
  obtain ⟨α, rfl⟩ := (s.twoFormEquiv hQ b x).surjective α
  obtain ⟨β, rfl⟩ := (s.twoFormEquiv hQ b x).surjective β
  simp

/-! ### The Hodge stars -/

variable [∀ x, Fact (finrank ℝ (E x) = 4)]

/-- The dimension `Fact` makes the fibres finite-dimensional. -/
local instance (priority := 100) finiteDimensional_differentialFormFiber (x : X) :
    FiniteDimensional ℝ (E x) := .of_fact_finrank_eq_succ 3

/-- The dimension of the fibre `E x`, in the form taken by the Hodge star of two-forms. -/
local notation "hklE" x =>
  (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

/-- The orientation of the fibre `E x` induced by `s` from the model orientation `o`. -/
local notation "o[" s ", " x "]" =>
  OrthonormalFrameLift.fiberOrientation (s : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- **The identification intertwines the Hodge stars**: for the orientation of `E x` induced by
`s`, the Hodge star of the form of `α ∈ Λ²_s x` is the form of `⋆α`. -/
@[simp]
theorem formHodgeStar_twoFormBundleEquivAlternatingForm (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    (o[s, x]).formHodgeStar (hklE x) (s.twoFormBundleEquivAlternatingForm hQ b x α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) := by
  obtain ⟨α, rfl⟩ := (s.twoFormEquiv hQ b x).surjective α
  rw [hodgeStarTwoFormBundle_twoFormEquiv, twoFormBundleEquivAlternatingForm_twoFormEquiv,
    twoFormBundleEquivAlternatingForm_twoFormEquiv, Orientation.formHodgeStar_alternatingFormEquiv]

end Fibre

/-! ### On the tangent bundle of an oriented Riemannian four-manifold -/

section Manifold

variable {EM H M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EM H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ EM] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {om : Manifold.Orientation I M (Fin (2 + 2))}
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}

/-- The orientation of `T_x M` induced by `s` from the model orientation `o`. -/
local notation "o[" s ", " x "]" =>
  OrthonormalFrameLift.fiberOrientation (s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- **The Hodge star of `Λ²_s` is the Hodge star of two-forms**: when `s` induces the orientation
of `M` at `x`, the Hodge star of two-forms of `M` sends the form of `α ∈ Λ²_s x` to the form of
`⋆α`. -/
theorem formHodgeStarCLM_twoFormBundleEquivAlternatingForm {x : M}
    (hs : o[s, x] = om.orientationAt x) (α : s.twoFormBundle hQ b x) :
    formHodgeStarCLM om rfl x (s.twoFormBundleEquivAlternatingForm hQ b x α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) := by
  let : ∀ y : M, Fact (finrank ℝ (TangentSpace I y) = 4) := om.fact_finrank_tangentSpace
  rw [formHodgeStarCLM_apply, ← hs]
  exact formHodgeStar_twoFormBundleEquivAlternatingForm s α

/-- **The self-dual part of `Λ²_s` is the self-dual part of two-forms**: when `s` induces the
orientation of `M` at `x`, the form of `P⁺ α = (α + ⋆α) / 2` is the self-dual part of the form of
`α`. -/
theorem selfDualProjCLM_twoFormBundleEquivAlternatingForm {x : M}
    (hs : o[s, x] = om.orientationAt x) (α : s.twoFormBundle hQ b x) :
    selfDualProjCLM om x (s.twoFormBundleEquivAlternatingForm hQ b x α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.selfDualPartTwoFormBundle o hQ b x α) := by
  rw [selfDualProjCLM_apply, formHodgeStarCLM_twoFormBundleEquivAlternatingForm hs,
    selfDualPartTwoFormBundle_apply, map_smul, map_add]

/-- **The self-dual vectors of `Λ²_s` are the self-dual two-forms**: when `s` induces the
orientation of `M` at `x`, the form of `α ∈ Λ²_s x` lies in `Λ⁺_x` exactly when `⋆α = α`. -/
theorem twoFormBundleEquivAlternatingForm_mem_selfDualSubspace_iff {x : M}
    (hs : o[s, x] = om.orientationAt x) {α : s.twoFormBundle hQ b x} :
    s.twoFormBundleEquivAlternatingForm hQ b x α ∈ selfDualSubspace om x ↔
      s.hodgeStarTwoFormBundle o hQ b x α = α := by
  rw [mem_selfDualSubspace_iff, formHodgeStarCLM_twoFormBundleEquivAlternatingForm hs,
    (s.twoFormBundleEquivAlternatingForm hQ b x).injective.eq_iff]

/-- **The quadratic two-form is a self-dual two-form of the manifold**: when `s` induces the
orientation of `M` at `x`, the two-form of `M` at `x` of `q_x(ψ)` lies in `Λ⁺_x`. So the
curvature equation `F_A⁺ = q(ψ) + η` equates self-dual two-forms of `M`. -/
theorem alternatingFormEquiv_quadraticTwoForm_mem_selfDualSubspace
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {x : M}
    (hs : o[s, x] = om.orientationAt x) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    alternatingFormEquiv (TangentSpace I x) 2 (s.quadraticTwoForm o hQ b ρ hρ x ψ) ∈
      selfDualSubspace om x := by
  let : ∀ y : M, Fact (finrank ℝ (TangentSpace I y) = 4) := om.fact_finrank_tangentSpace
  rw [mem_selfDualSubspace_iff, formHodgeStarCLM_apply, ← hs,
    Orientation.formHodgeStar_alternatingFormEquiv]
  exact congrArg _ ((mem_selfDualForms_iff s).1 (quadraticTwoForm_mem_selfDualForms s ψ))

/-- **The Hodge star of a family of two-vectors**: when `s` induces the orientation of `M`, the
Hodge star of the rough two-form of a family `α` of two-vectors of `Λ²_s` is the form of `⋆α`. -/
theorem hodgeStar_twoFormBundleEquivAlternatingForm
    (hs : ∀ x, o[s, x] = om.orientationAt x) (α : ∀ x, s.twoFormBundle hQ b x) :
    RoughForm.hodgeStar om rfl (fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x (α x)) =
      fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x
        (s.hodgeStarTwoFormBundle o hQ b x (α x)) := by
  funext x
  rw [RoughForm.hodgeStar_apply, ← formHodgeStarCLM_apply]
  exact formHodgeStarCLM_twoFormBundleEquivAlternatingForm (hs x) (α x)

/-- **The self-dual part of a family of two-vectors**: when `s` induces the orientation of `M`,
the self-dual part `(1 + ⋆) / 2` of the rough two-form of a family `α` of two-vectors of `Λ²_s` is
the form of its self-dual part `P⁺ α`. -/
theorem selfDualPart_twoFormBundleEquivAlternatingForm
    (hs : ∀ x, o[s, x] = om.orientationAt x) (α : ∀ x, s.twoFormBundle hQ b x) :
    RoughForm.selfDualPart om (fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x (α x)) =
      fun x ↦ s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualPartTwoFormBundle o hQ b x (α x)) := by
  rw [RoughForm.selfDualPart_apply, hodgeStar_twoFormBundleEquivAlternatingForm hs]
  funext x
  simp [selfDualPartTwoFormBundle_apply]

open scoped ContDiff in
omit [Fact (finrank ℝ V = 4)] in
/-- **Self-dual forms of the manifold are self-dual for `s`**: when `s` induces the orientation of
`M` at `x`, the two-vector representing a smooth self-dual two-form of `M` at `x` lies in the
self-dual two-vectors `Λ⁺_x` of `s`. -/
theorem alternatingFormEquiv_symm_mem_selfDualForms [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
    [∀ x : M, Fact (finrank ℝ (TangentSpace I x) = 4)] {x : M}
    (hs : o[s, x] = om.orientationAt x)
    {α : SmoothForm I M ℝ 2} (hα : α ∈ SmoothForm.selfDualForms om) :
    (alternatingFormEquiv (TangentSpace I x) 2).symm (α.val x) ∈ s.selfDualForms o b x := by
  rw [mem_selfDualForms_iff, hs]
  exact SmoothForm.hodgeStar_alternatingFormEquiv_symm_of_mem_selfDualForms om hα x

end Manifold

end TauCeti.SpinCStructure
