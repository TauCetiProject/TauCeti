/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart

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
hypersurface the field is often a Liouville field only on a neighbourhood of it; for a form `β`
of any degree, `(φₜ^* β)ₓ = e^t βₓ` still holds at `x` as soon as `L_Z β = β` along the trajectory
from `x` to `φₜ x` (`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc`).

This integrates the infinitesimal identity along the flow
(`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc`), and the two local
identities are its cases `β = σ` and `β = α`: `L_Z σ = σ` by definition, and `L_Z α = α` by
Cartan's formula (`TauCeti.mlieDerivForm_eq_self_of_interior_eq`). The identities for a complete
field are the case where the maximal flow is defined everywhere.

The rescaling makes `β` vanish on stable sets: if the flow carries a family of points to a point `p`
as `t → ∞` with derivative bounded in a chart at `p`, then `e^t β` stays bounded on the tangent
vectors of the family, so `β` vanishes on them (`TauCeti.apply_mfderiv_eq_zero_of_tendsto_flowOf`).
Again `L_Z β = β` is needed only along the forward trajectories of these points.
For `β = σ` this says that stable sets are isotropic
(`TauCeti.IsLiouvilleVectorField.apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf`).

## Main results

* `TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`: `ψₜ^* σ = e^t σ`.
* `TauCeti.mpullback_globalFlow_eq_exp_smul_of_interior_eq`: `ψₜ^* α = e^t α`.
* `TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul`,
  `TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`: the same along the maximal flow,
  wherever it is defined.
* `TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc`: `(φₜ^* β)ₓ = e^t βₓ` for a
  form `β` with `L_Z β = β` only along the trajectory from `x` to `φₜ x`.
* `TauCeti.apply_mfderiv_eq_zero_of_tendsto_flowOf`: a form `β` with `L_Z β = β` along the forward
  trajectory of `f x` vanishes on the image of the derivative of `f` at `x`, if the trajectory
  converges and the derivatives of the flow along `f` at `x` stay bounded;
  `TauCeti.IsLiouvilleVectorField.apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf` is the case
  `β = σ`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.5 (Liouville vector fields and hypersurfaces of contact type).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains and their completions).
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {Z : (x : M) → TangentSpace I x}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

section MaximalFlow

variable (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hZ

/-- **A field that is Liouville along a trajectory rescales the form there.** Let the maximal flow
`φ` of a `C¹` vector field `Z` through `x` be defined at time `t`, and let the `k`-form `β` be
differentiable with `L_Z β = β` at each point `φₛ x` for times `s` between `0` and `t`. Then
`(φₜ^* β)ₓ = e^t βₓ`. Away from this trajectory `Z` need not be a Liouville field, as near a
hypersurface of contact type. -/
theorem mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {β : RoughForm I M F k} {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z)
    (hβ : ∀ s ∈ Set.uIcc 0 t, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (β y)) (flowOf Z s x))
    (hZβ : ∀ s ∈ Set.uIcc 0 t, mlieDerivForm Z β (flowOf Z s x) = β (flowOf Z s x)) :
    mpullback I I (flowOf Z t) β x = Real.exp t • β x := by
  simpa using mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc hZ hx
    (g := fun _ ↦ 1) continuousOn_const hβ fun s hs ↦ by rw [one_smul, hZβ s hs]

/-- **The local Liouville flow rescales the two-form.** Wherever the maximal flow `φ` of a `C¹`
Liouville vector field `Z` of a differentiable two-form `σ`, `L_Z σ = σ`, is defined at `(t, x)`,
`(φₜ^* σ)ₓ = e^t σₓ`. No completeness of `Z` is needed. -/
theorem IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul {σ : RoughForm I M ℝ 2}
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)))
    (hZσ : IsLiouvilleVectorField σ Z) {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain Z) :
    mpullback I I (flowOf Z t) σ x = Real.exp t • σ x :=
  mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc hZ hx (fun _ _ ↦ hσ _)
    fun _ _ ↦ congrFun (isLiouvilleVectorField_iff.mp hZσ) _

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
    mpullback I I (flowOf Z t) α x = Real.exp t • α x :=
  mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc hZ hx (fun _ _ ↦ hα _) fun _ _ ↦
    congrFun (mlieDerivForm_eq_self_of_interior_eq hα (hZ.mdifferentiable (by norm_num))
      (by rw [hdα, hZα])) _

/-- **A form rescaled by `e^t` vanishes on a stable set.** Let `Z` be a `C¹` vector field with flow
`φ`, let `f` be a map from a normed space, and let `β` be a differentiable `k`-form with
`L_Z β = β` at the points `φₛ (f x)`, `s ≥ 0`. If `φₜ (f x)` is defined for large `t` and converges
to a point `p` as `t → ∞`, and the derivatives of `φₜ ∘ f` at `x`, read in the chart at `p`, stay
bounded, then `β` vanishes on the image of the derivative of `f` at `x`. Indeed
`e^t β (df v₁, …, df vₖ)` is the value of `β` on the vectors `d(φₜ ∘ f) vᵢ`, which is bounded. -/
theorem apply_mfderiv_eq_zero_of_tendsto_flowOf {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {β : RoughForm I M F k}
    (hβ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (β y)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → M} {x : V}
    (hZβ : ∀ s, 0 ≤ s → mlieDerivForm Z β (flowOf Z s (f x)) = β (flowOf Z s (f x)))
    (hdom : ∀ᶠ t in atTop, (t, f x) ∈ flowDomain Z) {p : M}
    (hlim : Tendsto (fun t ↦ flowOf Z t (f x)) atTop (𝓝 p)) {C : ℝ}
    (hC : ∀ᶠ t in atTop, ‖fderiv ℝ (fun w ↦ extChartAt I p (flowOf Z t (f w))) x‖ ≤ C)
    (v : Fin k → V) : β (f x) (fun i ↦ mfderiv 𝓘(ℝ, V) I f x (v i)) = 0 := by
  -- If `f` is not differentiable at `x`, its derivative is that of the constant map `f x`.
  wlog hf : MDifferentiableAt 𝓘(ℝ, V) I f x generalizing f C
  · have h := this (f := fun _ ↦ f x) (C := 0) hZβ hdom hlim (.of_forall fun t ↦ by simp)
      mdifferentiableAt_const
    rwa [mfderiv_const, ← mfderiv_zero_of_not_mdifferentiableAt hf] at h
  obtain ⟨r, hr, B, hB, -, hbound⟩ :=
    ((isSmoothForm_def 0 β).2 (contMDiff_zero_iff.2 hβ.continuous)).exists_ball_norm_inChartAt_le p
  have hlim' : Tendsto (fun t ↦ extChartAt I p (flowOf Z t (f x))) atTop
      (𝓝 (extChartAt I p p)) := (continuousAt_extChartAt p).tendsto.comp hlim
  have hle : ∀ᶠ t in atTop, Real.exp t * ‖β (f x) (fun i ↦ mfderiv 𝓘(ℝ, V) I f x (v i))‖ ≤
      B * ∏ i, C * ‖v i‖ := by
    filter_upwards [hC, hdom, hlim'.eventually (Metric.ball_mem_nhds _ hr),
      hlim.eventually (extChartAt_source_mem_nhds (I := I) p), eventually_ge_atTop 0]
      with t htC htd htr hts ht0
    have hψ := mdifferentiableAt_flowOf_apply hZ htd
    have hscale := DFunLike.congr_fun (mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc hZ htd
      (fun _ _ ↦ hβ _) fun s hs ↦ hZβ s (Set.uIcc_of_le ht0 ▸ hs).1)
      fun i ↦ mfderiv 𝓘(ℝ, V) I f x (v i)
    have hchart := β.inChartAt_apply_fderiv_extChartAt_comp p
      (f := fun w ↦ flowOf Z t (f w)) (hψ.comp x hf).continuousAt hts v
    have hdψ (u : V) : mfderiv 𝓘(ℝ, V) I (fun w ↦ flowOf Z t (f w)) x u =
        mfderiv I I (flowOf Z t) (f x) (mfderiv 𝓘(ℝ, V) I f x u) :=
      DFunLike.congr_fun (mfderiv_comp x hψ hf) u
    have hval : Real.exp t • β (f x) (fun i ↦ mfderiv 𝓘(ℝ, V) I f x (v i)) =
        β.inChartAt p (extChartAt I p (flowOf Z t (f x)))
          (fun i ↦ fderiv ℝ (extChartAt I p ∘ fun w ↦ flowOf Z t (f w)) x (v i)) :=
      (hscale.symm.trans (mpullback_apply _ _ _ _)).trans
        ((congrArg (β _) (funext fun i ↦ (hdψ (v i)).symm)).trans hchart.symm)
    rw [← Real.norm_of_nonneg (Real.exp_pos t).le, ← norm_smul, hval]
    exact (ContinuousAlternatingMap.le_of_opNorm_le (hbound _ htr) _).trans
      (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ ContinuousLinearMap.le_of_opNorm_le _ htC (v i)) hB)
  exact norm_eq_zero.1 (eq_zero_of_eventually_abs_exp_mul_le one_pos (hle.mono fun t ht ↦ by
    rwa [mul_one, abs_of_nonneg (by positivity)]))

/-- **The Liouville flow forces isotropy of a stable set.** Let `Z` be a `C¹` Liouville field of a
differentiable two-form `σ`, `L_Z σ = σ`, with flow `φ`, and let `f` be a map from a normed space.
If `φₜ (f x)` is defined for large `t` and converges to a point `p` as `t → ∞`, and the derivatives
of `φₜ ∘ f` at `x`, read in the chart at `p`, stay bounded, then `σ` vanishes on the image of the
derivative of `f` at `x`. This is `TauCeti.apply_mfderiv_eq_zero_of_tendsto_flowOf` for `σ`. -/
theorem IsLiouvilleVectorField.apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf
    {σ : RoughForm I M ℝ 2}
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)))
    (hZσ : IsLiouvilleVectorField σ Z)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → M} {x : V}
    (hdom : ∀ᶠ t in atTop, (t, f x) ∈ flowDomain Z) {p : M}
    (hlim : Tendsto (fun t ↦ flowOf Z t (f x)) atTop (𝓝 p)) {C : ℝ}
    (hC : ∀ᶠ t in atTop, ‖fderiv ℝ (fun w ↦ extChartAt I p (flowOf Z t (f w))) x‖ ≤ C) (v w : V) :
    σ (f x) ![mfderiv 𝓘(ℝ, V) I f x v, mfderiv 𝓘(ℝ, V) I f x w] = 0 := by
  rw [← apply_mfderiv_eq_zero_of_tendsto_flowOf hZ hσ
    (fun _ _ ↦ congrFun (isLiouvilleVectorField_iff.1 hZσ) _) hdom hlim hC ![v, w]]
  congr 1
  funext i
  fin_cases i <;> rfl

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
