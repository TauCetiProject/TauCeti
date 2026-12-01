/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic

/-!
# The Liouville flow rescales the form and its primitive

Let `Z` be a complete `C¹` Liouville vector field of a two-form `σ`, `L_Z σ = σ`, with flow `ψ`.
Then `ψₜ^* σ = e^t σ` for every time `t`
(`TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`): the flow rescales `σ`, and
is conformally symplectic when `σ` is symplectic. If moreover `α` is a primitive of `σ` whose
Liouville field is `Z`, `dα = σ` and `ι_Z σ = α`, then also `ψₜ^* α = e^t α`
(`TauCeti.mpullback_globalFlow_eq_exp_smul_of_interior_eq`): the flow rescales the primitive, so
that it is an exact conformal symplectomorphism when `σ` is symplectic.

Near a hypersurface `Σ` of contact type, such as the boundary of a Liouville domain, the flow
sweeps out a family of hypersurfaces `ψₜ(Σ)` whose characteristic foliations are conjugate under
`ψₜ`, because `ψₜ` multiplies the symplectic form by a constant; this is how almost existence of
closed characteristics near `Σ` yields closed characteristics on `Σ` itself. On the cylindrical end
of the completion of a Liouville domain, swept out from the boundary by the flow, the identity
`ψₜ^* α = e^t α` says that `α` has the form `e^t α|_Σ` of a symplectization.

Without completeness the same identities hold wherever the maximal flow `φ` of `Z` is defined:
`(φₜ^* σ)ₓ = e^t σₓ` and `(φₜ^* α)ₓ = e^t αₓ` whenever `φₜ(x)` is defined
(`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul`,
`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`). These describe the Liouville flow
near a hypersurface of contact type when the Liouville field is not complete. Near such a
hypersurface the field is often a Liouville field only on a neighbourhood of it; the first identity
still holds at `x` as soon as `L_Z σ = σ` along the trajectory from `x` to `φₜ x`
(`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc`).

The local identities integrate infinitesimal ones along the flow
(`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul`): `L_Z σ = σ` by definition, and
`L_Z α = α` by Cartan's formula (`TauCeti.mlieDerivForm_eq_self_of_interior_eq`). The identities
for a complete field are the case where the maximal flow is defined everywhere.

## Main results

* `TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`: `ψₜ^* σ = e^t σ`.
* `TauCeti.mpullback_globalFlow_eq_exp_smul_of_interior_eq`: `ψₜ^* α = e^t α`.
* `TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul`,
  `TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`: the same along the maximal flow,
  wherever it is defined.
* `TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc`: `(φₜ^* σ)ₓ = e^t σₓ` for a
  field that is a Liouville field only along the trajectory from `x` to `φₜ x`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (Liouville vector fields and hypersurfaces of contact type).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains and their completions).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {Z : (x : M) → TangentSpace I x}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

section MaximalFlow

variable (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hZ

/-- **A field that is Liouville along a trajectory rescales the two-form there.** Let the maximal
flow `φ` of a `C¹` vector field `Z` through `x` be defined at time `t`, and let the two-form `σ` be
differentiable with `L_Z σ = σ` at each point `φₛ x` for times `s` between `0` and `t`. Then
`(φₜ^* σ)ₓ = e^t σₓ`. Away from this trajectory `Z` need not be a Liouville field, as near a
hypersurface of contact type. -/
theorem mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc {σ : RoughForm I M ℝ 2} {t : ℝ}
    {x : M} (hx : (t, x) ∈ flowDomain Z)
    (hσ : ∀ s ∈ Set.uIcc 0 t, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)) (flowOf Z s x))
    (hZσ : ∀ s ∈ Set.uIcc 0 t, mlieDerivForm Z σ (flowOf Z s x) = σ (flowOf Z s x)) :
    mpullback I I (flowOf Z t) σ x = Real.exp t • σ x := by
  simpa using mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc hZ hx
    (g := fun _ ↦ 1) continuousOn_const hσ fun s hs ↦ by rw [one_smul, hZσ s hs]

/-- **The local Liouville flow rescales the two-form.** Wherever the maximal flow `φ` of a `C¹`
Liouville vector field `Z` of a differentiable two-form `σ`, `L_Z σ = σ`, is defined at `(t, x)`,
`(φₜ^* σ)ₓ = e^t σₓ`. No completeness of `Z` is needed. -/
theorem IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul {σ : RoughForm I M ℝ 2}
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)))
    (hZσ : IsLiouvilleVectorField σ Z) {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain Z) :
    mpullback I I (flowOf Z t) σ x = Real.exp t • σ x := by
  have hL : mlieDerivForm Z σ = fun y ↦ (fun _ : M ↦ (1 : ℝ)) y • σ y := by
    simp only [one_smul]
    exact isLiouvilleVectorField_iff.mp hZσ
  simpa using mpullback_flowOf_apply_eq_exp_integral_smul hZ continuous_const hσ hL hx

/-- **The local Liouville flow rescales the primitive.** If `α` is a differentiable primitive of
the two-form `σ`, and the `C¹` vector field `Z` is its Liouville field, `ι_Z σ = α`, then wherever
the maximal flow `φ` of `Z` is defined at `(t, x)`, `(φₜ^* α)ₓ = e^t αₓ`. No completeness of `Z` is
needed. -/
theorem mpullback_flowOf_apply_eq_exp_smul_of_interior_eq {α : RoughForm I M ℝ 1}
    {σ : RoughForm I M ℝ 2}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
    (hdα : mextDeriv α = σ) (hZα : σ.interior Z = α) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z) :
    mpullback I I (flowOf Z t) α x = Real.exp t • α x := by
  have hL : mlieDerivForm Z α = fun y ↦ (fun _ : M ↦ (1 : ℝ)) y • α y := by
    simp only [one_smul]
    exact mlieDerivForm_eq_self_of_interior_eq hα (hZ.mdifferentiable (by norm_num))
      (by rw [hdα, hZα])
  simpa using mpullback_flowOf_apply_eq_exp_integral_smul hZ continuous_const hα hL hx

end MaximalFlow

variable (hc : IsCompleteVectorField Z)
  (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hc hZ

/-- **The Liouville flow rescales the two-form.** The flow `ψ` of a complete `C¹` Liouville
vector field `Z` of a differentiable two-form `σ`, `L_Z σ = σ`, satisfies `ψₜ^* σ = e^t σ`; when `σ`
is symplectic, the flow is conformally symplectic. -/
theorem IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul {σ : RoughForm I M ℝ 2}
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)))
    (hZσ : IsLiouvilleVectorField σ Z) (t : ℝ) :
    mpullback I I (globalFlow Z hZ hc t) σ = Real.exp t • σ := by
  rw [← flowOf_eq_globalFlow]
  exact funext fun x ↦ IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul hZ hσ hZσ
    (hc.mem_flowDomain t x)

/-- **The Liouville flow rescales the primitive.** If `α` is a differentiable primitive of the
two-form `σ`, and the complete `C¹` vector field `Z` is its Liouville field, `ι_Z σ = α`, then the
flow `ψ` of `Z` satisfies `ψₜ^* α = e^t α`; when `σ` is symplectic, the flow is exact conformally
symplectic. -/
theorem mpullback_globalFlow_eq_exp_smul_of_interior_eq {α : RoughForm I M ℝ 1}
    {σ : RoughForm I M ℝ 2}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
    (hdα : mextDeriv α = σ) (hZα : σ.interior Z = α) (t : ℝ) :
    mpullback I I (globalFlow Z hZ hc t) α = Real.exp t • α := by
  rw [← flowOf_eq_globalFlow]
  exact funext fun x ↦ mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hZ hα hdα hZα
    (hc.mem_flowDomain t x)

end TauCeti
