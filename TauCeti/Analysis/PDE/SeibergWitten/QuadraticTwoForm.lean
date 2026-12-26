/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction
public import TauCeti.Analysis.PDE.SeibergWitten.TracePairing

import Mathlib.LinearAlgebra.Center
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry

/-!
# The quadratic two-form of the Seiberg–Witten equations

Let `W⁺` be the positive half-spinors of a Hermitian Clifford module over an oriented real inner
product space `V` of dimension four, with `W⁺` of complex dimension two, and let
`C : iΛ⁺ ≃ {T : W⁺ → W⁺ | T* = T, tr T = 0}` be the Clifford isomorphism
(`TauCeti.SeibergWitten.cliffordRestrictionEquiv`) with adjoint `τ = C*`
(`TauCeti.SeibergWitten.cliffordRestrictionAdjoint`). The **quadratic two-form** of a positive
spinor `ψ` is the imaginary self-dual form
`q(ψ) = C⁻¹ Q₀(ψ) = τ(ψψ*) / 4`,
where `Q₀(ψ) = ψψ* - (‖ψ‖² / 2) Id` is `TauCeti.SeibergWitten.quadraticEnd`. The curvature
equation of the Seiberg–Witten equations reads `F_A⁺ = q(ψ) + η`. As for `C`, the imaginary form
`i q(ψ)` is indexed by a real self-dual form.

This file proves the pointwise algebra and calculus of `q` needed by the nonlinear analysis of the
equations, transporting those of `Q₀` through `C`. The map `q` is real-quadratic, so its
polarization `q'(ψ, φ) = τ(B(ψ, φ)) / 4`, with `B` the polarization of `Q₀`, and its derivative
are only real-linear. The polarization and local Lipschitz estimates hold in every half-spinor
rank.

## Main definitions

* `TauCeti.SeibergWitten.quadraticTwoForm o ρ hkl ψ`: the self-dual form `q(ψ) = τ(Q₀(ψ)) / 4`.
* `TauCeti.SeibergWitten.quadraticTwoFormPolar o ρ hkl`: its real polarization
  `q'(ψ, φ) = τ(B(ψ, φ)) / 4`, as a continuous real-bilinear map.
* `TauCeti.SeibergWitten.quadraticTwoFormPolarL o ρ hkl`: the same polarization with values in
  the two-vectors.

## Main results

* `quadraticTwoForm_eq_rankOne`: `q(ψ) = τ(ψψ*) / 4`.
* `cliffordRestriction_quadraticTwoForm`, `quadraticTwoForm_eq_symm_cliffordRestrictionEquiv`:
  `C(i q(ψ)) = Q₀(ψ)`, that is `q = C⁻¹ ∘ Q₀`.
* `cliffordRestriction_quadraticTwoForm_apply_self`: `C(i q(ψ)) ψ = (‖ψ‖² / 2) ψ`.
* `exists_eq_smul_one_of_forall_commute_cliffordRestriction`: Schur's lemma, an endomorphism of a
  two-dimensional `W⁺` commuting with every `C(iα)` is a homothety.
* `quadraticTwoForm_smul`, `quadraticTwoForm_smul_of_norm_eq_one`: `q(c ψ) = |c|² q(ψ)`; in
  particular `q` is invariant under unit phases.
* `quadraticTwoForm_sqrt_smul`: `q(√r ψ) = r q(ψ)` for `0 ≤ r`.
* `norm_quadraticTwoForm`, `norm_quadraticTwoForm_sq`: `‖q(ψ)‖ = ‖ψ‖² / (2 √2)`, that is
  `‖q(ψ)‖² = ‖ψ‖⁴ / 8`; in particular `q(ψ) = 0` only for `ψ = 0`
  (`quadraticTwoForm_eq_zero_iff`).
* `inner_quadraticTwoForm_eq_re_inner`: `⟪q(ψ), ω⟫ = Re⟪ψ, C(iω) ψ⟫ / 4` for every two-form `ω`.
* `cliffordRestriction_quadraticTwoFormPolar`: `C(i q'(ψ, φ)) = φψ* + ψφ* - Re⟪ψ, φ⟫ Id`.
* `quadraticTwoForm_add`: `q(ψ + φ) = q(ψ) + q(φ) + q'(ψ, φ)`.
* `inner_quadraticTwoFormPolar_eq_re_inner`: `⟪q'(ψ, φ), x⟫ = Re⟪φ, C(i x) ψ⟫ / 2` for every
  two-form `x`.
* `quadraticTwoFormPolar_smul_self`: `q'(ψ, c ψ) = 2 Re(c) q(ψ)`, so the derivative of `q` kills
  the infinitesimal gauge directions `ξ ψ` with `ξ` imaginary.
* `quadraticTwoFormPolar_I_smul_left`: `q'(i ψ, φ) = -q'(ψ, i φ)`.
* `norm_quadraticTwoFormPolar_le`: `‖q'(ψ, φ)‖ ≤ ‖ψ‖ ‖φ‖ / √2`.
* `abs_re_inner_cliffordRestriction_apply_le`, `abs_re_inner_cliffordRestriction_apply_self_le`:
  `|Re⟪φ, C(iμ) ψ⟫| ≤ √2 ‖μ‖ ‖ψ‖ ‖φ‖`, in particular `|Re⟪ψ, C(iμ) ψ⟫| ≤ √2 ‖μ‖ ‖ψ‖²`, for every
  two-form `μ`.
* `norm_cliffordRestriction_apply_le`: `‖C(iμ) ψ‖ ≤ √2 ‖μ‖ ‖ψ‖` for every two-form `μ`.
* `norm_quadraticTwoForm_sub_le`: `q` is locally Lipschitz,
  `‖q(ψ) - q(φ)‖ ≤ ‖ψ - φ‖ (‖ψ‖ + ‖φ‖) / (2 √2)`.
* `hasFDerivAt_quadraticTwoForm`, `contDiff_quadraticTwoForm`: `q` is smooth, with real Fréchet
  derivative `q'(ψ, ·)` at `ψ`.
* `contDiffAt_quadraticTwoForm_comp`: `y ↦ q(Ψ y)` is as smooth at `x` as the spinor field `Ψ`.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ 3

/-! ### The quadratic two-form -/

/-- **The quadratic two-form** `q(ψ) = C⁻¹ Q₀(ψ) = τ(ψψ*) / 4` of a positive spinor, indexed by
real self-dual forms: `C(i q(ψ)) = Q₀(ψ)`. -/
def quadraticTwoForm (ψ : positiveHalfSpinors o ρ) :
    Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  (4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl (quadraticEnd ψ)

/-- Unfolding lemma for `quadraticTwoForm`. -/
theorem quadraticTwoForm_def (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl ψ =
      (4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl (quadraticEnd ψ) :=
  (rfl)

include hQ in
/-- `q(ψ) = τ(ψψ*) / 4`. -/
theorem quadraticTwoForm_eq_rankOne (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl ψ =
      (4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl (InnerProductSpace.rankOne ℂ ψ ψ) := by
  simp [quadraticTwoForm_def, quadraticEnd_def, map_sub, ← ContinuousLinearMap.one_def,
    cliffordRestrictionAdjoint_smul_one o ρ hQ]

include hQ in
variable {ρ} in
/-- `C(i q(ψ)) = Q₀(ψ)`. -/
theorem cliffordRestriction_quadraticTwoForm
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ψ : positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ (quadraticTwoForm o ρ hkl ψ) = quadraticEnd ψ := by
  rw [quadraticTwoForm_def, Submodule.coe_smul, map_smul,
    cliffordRestriction_cliffordRestrictionAdjoint_of_mem_traceFreeSelfAdjoint o hQ hρ hkl h₂
      (quadraticEnd_mem_traceFreeSelfAdjoint h₂ ψ), smul_smul]
  norm_num

include hQ in
variable {ρ} in
/-- `q = C⁻¹ ∘ Q₀`: `q(ψ)` is the self-dual form that the Clifford isomorphism sends to `Q₀(ψ)`. -/
theorem quadraticTwoForm_eq_symm_cliffordRestrictionEquiv
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl ψ = (cliffordRestrictionEquiv o hQ hρ hkl h₂).symm
      ⟨quadraticEnd ψ, quadraticEnd_mem_traceFreeSelfAdjoint h₂ ψ⟩ := by
  rw [LinearEquiv.eq_symm_apply]
  exact Subtype.ext ((coe_cliffordRestrictionEquiv_apply o hQ hρ hkl h₂ _).trans
    (cliffordRestriction_quadraticTwoForm o hQ hkl hρ h₂ ψ))

include hQ in
variable {ρ} in
/-- `C(i q(ψ)) ψ = (‖ψ‖² / 2) ψ`. -/
theorem cliffordRestriction_quadraticTwoForm_apply_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ψ : positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ (quadraticTwoForm o ρ hkl ψ) ψ = ((‖ψ‖ : ℂ) ^ 2 / 2) • ψ := by
  rw [cliffordRestriction_quadraticTwoForm o hQ hkl hρ h₂, quadraticEnd_apply_self]

include hQ in
variable {ρ} in
/-- **Schur's lemma for the positive half-spinors.** If `W⁺` has complex dimension two, an
endomorphism of `W⁺` commuting with the Clifford action `C(iα)` of every two-form is a
homothety. -/
theorem exists_eq_smul_one_of_forall_commute_cliffordRestriction
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    {T : Module.End ℂ (positiveHalfSpinors o ρ)}
    (hT : ∀ x, Commute T (cliffordRestriction o ρ x : Module.End ℂ (positiveHalfSpinors o ρ))) :
    ∃ c : ℂ, T = c • 1 := by
  have hkl : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  -- The operators `C(i q(ψ)) = ψψ* - (‖ψ‖² / 2) Id` force every `ψ` to be an eigenvector of `T`.
  refine LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun ψ hlin ↦ ?_
  -- `T` commutes with `C(i q(ψ)) = Q₀(ψ)`, and `Q₀(ψ) ψ = (‖ψ‖² / 2) ψ`, so
  -- `⟪ψ, T ψ⟫ ψ = ‖ψ‖² T ψ`.
  have h := LinearMap.congr_fun (hT (quadraticTwoForm o ρ hkl ψ)).eq ψ
  rw [cliffordRestriction_quadraticTwoForm o hQ hkl hρ h₂ ψ, mul_apply_eq_comp,
    mul_apply_eq_comp, ContinuousLinearMap.coe_coe, quadraticEnd_apply_self, quadraticEnd_apply,
    map_smul] at h
  have hrel : ⟪ψ, T ψ⟫_ℂ • ψ + (-(‖ψ‖ : ℂ) ^ 2) • T ψ = 0 := by
    rw [← sub_eq_zero.mpr h.symm]
    module
  rcases eq_or_ne ψ 0 with rfl | hψ
  · exact hlin.ne_zero 0 rfl
  · have := (LinearIndependent.pair_iff.mp hlin _ _ hrel).2
    simp [hψ] at this

/-- `q` is homogeneous of degree two for the real structure: `q(c ψ) = |c|² q(ψ)`. -/
theorem quadraticTwoForm_smul (c : ℂ) (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl (c • ψ) = ‖c‖ ^ 2 • quadraticTwoForm o ρ hkl ψ := by
  rw [quadraticTwoForm_def, quadraticTwoForm_def, quadraticEnd_smul, map_smul, smul_comm]

/-- `q` is invariant under unit phases: `q(u ψ) = q(ψ)` when `|u| = 1`. -/
theorem quadraticTwoForm_smul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1)
    (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl (u • ψ) = quadraticTwoForm o ρ hkl ψ := by
  rw [quadraticTwoForm_smul, hu, one_pow, one_smul]

/-- `q(√r ψ) = r q(ψ)` for `0 ≤ r`, the scaling behind Taubes's normalization `Ψ = √r (…)`. -/
theorem quadraticTwoForm_sqrt_smul {r : ℝ} (hr : 0 ≤ r) (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • ψ) = r • quadraticTwoForm o ρ hkl ψ := by
  rw [quadraticTwoForm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    Real.sq_sqrt hr]

/-- `q(0) = 0`. -/
@[simp]
theorem quadraticTwoForm_zero : quadraticTwoForm o ρ hkl 0 = 0 := by
  simp [quadraticTwoForm_def]

/-- `q(-ψ) = q(ψ)`. -/
@[simp]
theorem quadraticTwoForm_neg (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl (-ψ) = quadraticTwoForm o ρ hkl ψ := by
  simp [quadraticTwoForm_def]

include hQ in
variable {ρ} in
/-- The norm of the quadratic two-form: `‖q(ψ)‖ = ‖ψ‖² / (2 √2)`. -/
theorem norm_quadraticTwoForm (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ψ : positiveHalfSpinors o ρ) :
    ‖quadraticTwoForm o ρ hkl ψ‖ = ‖ψ‖ ^ 2 / (2 * √2) := by
  have : Nontrivial (positiveHalfSpinors o ρ) := Module.nontrivial_of_finrank_eq_succ h₂
  have h := norm_cliffordRestriction_coe o hQ hρ hkl (quadraticTwoForm o ρ hkl ψ)
  rw [cliffordRestriction_quadraticTwoForm o hQ hkl hρ h₂, norm_quadraticEnd] at h
  rw [eq_div_iff (by positivity)]
  linarith

include hQ in
variable {ρ} in
/-- `‖q(ψ)‖² = ‖ψ‖⁴ / 8`. -/
theorem norm_quadraticTwoForm_sq (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ψ : positiveHalfSpinors o ρ) :
    ‖quadraticTwoForm o ρ hkl ψ‖ ^ 2 = ‖ψ‖ ^ 4 / 8 := by
  rw [norm_quadraticTwoForm o hQ hkl hρ h₂, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

include hQ in
variable {ρ} in
/-- `q(ψ)` vanishes exactly when `ψ` does. -/
theorem quadraticTwoForm_eq_zero_iff (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {ψ : positiveHalfSpinors o ρ} :
    quadraticTwoForm o ρ hkl ψ = 0 ↔ ψ = 0 := by
  rw [← norm_eq_zero, norm_quadraticTwoForm o hQ hkl hρ h₂]
  simp

include hQ in
/-- The pairing of `q` with a self-dual form, the case of `inner_quadraticTwoForm_eq_re_inner`
where `ω` lies in the domain of `τ`. -/
private theorem inner_quadraticTwoForm_eq_re_inner_of_hodgeStar_eq_self {ω : ⋀[ℝ]^2 V}
    (hω : o.hodgeStar hkl ω = ω) (ψ : positiveHalfSpinors o ρ) :
    ⟪(quadraticTwoForm o ρ hkl ψ : ⋀[ℝ]^2 V), ω⟫ =
      (⟪ψ, cliffordRestriction o ρ ω ψ⟫_ℂ).re / 4 := by
  have hmem : ω ∈ Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
    Module.End.mem_eigenspace_iff.2 (by simpa using hω)
  have h := inner_cliffordRestrictionAdjoint_left o ρ hkl (quadraticEnd ψ) ⟨ω, hmem⟩
  rw [trace_quadraticEnd_mul_of_trace_eq_zero (trace_cliffordRestriction o ρ hQ ω)] at h
  rw [quadraticTwoForm_def, Submodule.coe_smul, real_inner_smul_left]
  simp only [Submodule.coe_inner] at h ⊢
  rw [h]
  ring

include hQ in
/-- The pairing of `q` with a two-form: `⟪q(ψ), ω⟫ = Re⟪ψ, C(iω) ψ⟫ / 4`. The form `ω` need not be
self-dual: `q(ψ)` is self-dual, so it pairs with `ω` as with its self-dual part
`(ω + ⋆ω) / 2`, and `C` kills the anti-self-dual part `(ω - ⋆ω) / 2`. -/
theorem inner_quadraticTwoForm_eq_re_inner (ω : ⋀[ℝ]^2 V) (ψ : positiveHalfSpinors o ρ) :
    ⟪(quadraticTwoForm o ρ hkl ψ : ⋀[ℝ]^2 V), ω⟫ =
      (⟪ψ, cliffordRestriction o ρ ω ψ⟫_ℂ).re / 4 := by
  have hstar := o.hodgeStar_hodgeStar_of_even even_two hkl ω
  -- The self-dual part of `ω`, on which `C` acts as on `ω`.
  have hplus : o.hodgeStar hkl ((2 : ℝ)⁻¹ • (ω + o.hodgeStar hkl ω)) =
      (2 : ℝ)⁻¹ • (ω + o.hodgeStar hkl ω) := by
    rw [map_smul, map_add, hstar, add_comm]
  have hC : cliffordRestriction o ρ ((2 : ℝ)⁻¹ • (ω + o.hodgeStar hkl ω)) =
      cliffordRestriction o ρ ω := by
    rw [map_smul, map_add, cliffordRestriction_hodgeStar o ρ hQ hkl, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hq := o.inner_hodgeStar_right_of_hodgeStar_eq_self even_two hkl
    (o.hodgeStar_coe_of_mem_eigenspace_one hkl (quadraticTwoForm o ρ hkl ψ)) ω
  have h := inner_quadraticTwoForm_eq_re_inner_of_hodgeStar_eq_self o ρ hQ hkl hplus ψ
  rw [hC, real_inner_smul_right, inner_add_right, hq] at h
  linarith

/-! ### Polarization and derivative -/

/-- The real-bilinear map `(ψ, φ) ↦ L (B(ψ, φ))`. It is stated for an arbitrary complex inner
product space because instance search does not find the real normed-space structure on the
endomorphisms of the submodule `W⁺`. -/
private def postcompQuadraticEndPolar {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (E →L[ℂ] E) →L[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ E _ F L).comp quadraticEndPolar

/-- The real polarization of `q`, `(ψ, φ) ↦ τ(B(ψ, φ)) / 4`, as a continuous real-bilinear map:
`C(i q'(ψ, φ)) = φψ* + ψφ* - Re⟪ψ, φ⟫ Id`. It is the real Fréchet derivative of `q` at `ψ`. -/
def quadraticTwoFormPolar :
    positiveHalfSpinors o ρ →L[ℝ] positiveHalfSpinors o ρ →L[ℝ]
      Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1 :=
  postcompQuadraticEndPolar ((4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl)

/-- Unfolding lemma for `quadraticTwoFormPolar`: `q'(ψ, φ) = τ(B(ψ, φ)) / 4`. -/
theorem quadraticTwoFormPolar_apply (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl ψ φ =
      (4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl (quadraticEndPolar ψ φ) :=
  (rfl)

/-- The polarization `q'` of the quadratic two-form with values in the two-vectors, as a
continuous real-bilinear map. -/
def quadraticTwoFormPolarL :
    positiveHalfSpinors o ρ →L[ℝ] positiveHalfSpinors o ρ →L[ℝ] ⋀[ℝ]^2 V :=
  (ContinuousLinearMap.compL ℝ _ _ _ (Submodule.subtypeL _)).comp (quadraticTwoFormPolar o ρ hkl)

/-- `quadraticTwoFormPolarL` is the polarization `q'` read as a two-vector. -/
@[simp]
theorem quadraticTwoFormPolarL_apply (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolarL o ρ hkl ψ φ = (quadraticTwoFormPolar o ρ hkl ψ φ : ⋀[ℝ]^2 V) :=
  (rfl)

include hQ in
variable {ρ} in
/-- `C(i q'(ψ, φ)) = B(ψ, φ) = φψ* + ψφ* - Re⟪ψ, φ⟫ Id`. -/
theorem cliffordRestriction_quadraticTwoFormPolar
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (ψ φ : positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ (quadraticTwoFormPolar o ρ hkl ψ φ) = quadraticEndPolar ψ φ := by
  rw [quadraticTwoFormPolar_apply, Submodule.coe_smul, map_smul,
    cliffordRestriction_cliffordRestrictionAdjoint_of_mem_traceFreeSelfAdjoint o hQ hρ hkl h₂
      (quadraticEndPolar_mem_traceFreeSelfAdjoint h₂ ψ φ), smul_smul]
  norm_num

/-- The polarization of `q` is symmetric. -/
theorem quadraticTwoFormPolar_comm (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl ψ φ = quadraticTwoFormPolar o ρ hkl φ ψ := by
  rw [quadraticTwoFormPolar_apply, quadraticTwoFormPolar_apply, quadraticEndPolar_comm]

/-- The polarization of `q` restricts on the diagonal to `2 q`. -/
@[simp]
theorem quadraticTwoFormPolar_self (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl ψ ψ = (2 : ℝ) • quadraticTwoForm o ρ hkl ψ := by
  rw [quadraticTwoFormPolar_apply, quadraticEndPolar_self, map_nsmul, quadraticTwoForm_def]
  module

/-- Real polarization of `q`: `q(ψ + φ) = q(ψ) + q(φ) + q'(ψ, φ)`. -/
theorem quadraticTwoForm_add (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoForm o ρ hkl (ψ + φ) = quadraticTwoForm o ρ hkl ψ +
      quadraticTwoForm o ρ hkl φ + quadraticTwoFormPolar o ρ hkl ψ φ := by
  simp [quadraticTwoForm_def, quadraticTwoFormPolar_apply, quadraticEnd_add]

include hQ in
variable {ρ} in
/-- **The pairing of the polarization of `q` with a two-form**:
`⟪q'(ψ, φ), x⟫ = Re⟪φ, C(i x) ψ⟫ / 2`. This polarizes
`⟪q(ψ), x⟫ = Re⟪ψ, C(i x) ψ⟫ / 4` (`inner_quadraticTwoForm_eq_re_inner`), using that `C(i x)` is
self-adjoint. -/
theorem inner_quadraticTwoFormPolar_eq_re_inner
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (x : ⋀[ℝ]^2 V)
    (ψ φ : positiveHalfSpinors o ρ) :
    ⟪(quadraticTwoFormPolar o ρ hkl ψ φ : ⋀[ℝ]^2 V), x⟫ =
      (⟪φ, cliffordRestriction o ρ x ψ⟫_ℂ).re / 2 := by
  have hpol : ⟪(quadraticTwoForm o ρ hkl (ψ + φ) : ⋀[ℝ]^2 V), x⟫ =
      ⟪(quadraticTwoForm o ρ hkl ψ : ⋀[ℝ]^2 V), x⟫ + ⟪(quadraticTwoForm o ρ hkl φ : ⋀[ℝ]^2 V), x⟫ +
        ⟪(quadraticTwoFormPolar o ρ hkl ψ φ : ⋀[ℝ]^2 V), x⟫ := by
    rw [quadraticTwoForm_add, Submodule.coe_add, Submodule.coe_add, inner_add_left,
      inner_add_left]
  have hsymm := (isSelfAdjoint_cliffordRestriction o hρ x).isSymmetric φ ψ
  simp only [ContinuousLinearMap.coe_coe] at hsymm
  rw [inner_quadraticTwoForm_eq_re_inner o ρ hQ hkl, inner_quadraticTwoForm_eq_re_inner o ρ hQ hkl,
    inner_quadraticTwoForm_eq_re_inner o ρ hQ hkl, map_add, inner_add_left, inner_add_right,
    inner_add_right] at hpol
  have hre : (⟪ψ, cliffordRestriction o ρ x φ⟫_ℂ).re = (⟪φ, cliffordRestriction o ρ x ψ⟫_ℂ).re := by
    rw [← hsymm, ← inner_conj_symm, Complex.conj_re]
  simp only [Complex.add_re] at hpol
  linarith

/-- `q'(ψ, c ψ) = 2 Re(c) q(ψ)`. In particular the derivative of `q` vanishes along the
infinitesimal gauge directions `ξ ψ` with `ξ` imaginary. -/
theorem quadraticTwoFormPolar_smul_self (c : ℂ) (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl ψ (c • ψ) = (2 * c.re) • quadraticTwoForm o ρ hkl ψ := by
  rw [quadraticTwoFormPolar_apply, quadraticEndPolar_smul_self, map_smul, quadraticTwoForm_def,
    smul_comm]

/-- `q'(ψ, i ψ) = 0`: the derivative of `q` vanishes along the infinitesimal phase direction. -/
@[simp]
theorem quadraticTwoFormPolar_I_smul_self (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl ψ (Complex.I • ψ) = 0 := by
  simp [quadraticTwoFormPolar_apply]

/-- `q'(i ψ, φ) = -q'(ψ, i φ)`: multiplication by `i` is skew for the polarization of `q`. -/
theorem quadraticTwoFormPolar_I_smul_left (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl (Complex.I • ψ) φ =
      -quadraticTwoFormPolar o ρ hkl ψ (Complex.I • φ) := by
  rw [quadraticTwoFormPolar_apply, quadraticTwoFormPolar_apply, quadraticEndPolar_I_smul_left,
    map_neg, smul_neg]

include hQ in
variable {ρ} in
/-- The polarization of `q` satisfies `‖q'(ψ, φ)‖ ≤ ‖ψ‖ ‖φ‖ / √2`. -/
theorem norm_quadraticTwoFormPolar_le (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (ψ φ : positiveHalfSpinors o ρ) :
    ‖quadraticTwoFormPolar o ρ hkl ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ / √2 := by
  set p := quadraticTwoFormPolar o ρ hkl ψ φ
  by_cases hp : p = 0
  · rw [hp, norm_zero]; positivity
  have hpair : ⟪(p : ⋀[ℝ]^2 V), (p : ⋀[ℝ]^2 V)⟫ = (⟪φ, cliffordRestriction o ρ p ψ⟫_ℂ).re / 2 :=
    inner_quadraticTwoFormPolar_eq_re_inner o hQ hkl hρ p ψ φ
  rw [real_inner_self_eq_norm_sq, Submodule.norm_coe] at hpair
  have hcs := re_inner_le_norm (𝕜 := ℂ) φ (cliffordRestriction o ρ p ψ)
  rw [RCLike.re_to_complex, norm_cliffordRestriction_apply_of_hodgeStar_eq_self o hQ hρ hkl
    (o.hodgeStar_coe_of_mem_eigenspace_one hkl p), Submodule.norm_coe] at hcs
  have hb : 2 * ‖p‖ ≤ √2 * (‖ψ‖ * ‖φ‖) := by
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.2 hp)).1
    nlinarith only [hpair, hcs]
  rw [le_div_iff₀ (by positivity)]
  calc ‖p‖ * √2 = (2 * ‖p‖) / √2 := by
         rw [eq_div_iff (by positivity), mul_assoc, Real.mul_self_sqrt zero_le_two, mul_comm]
    _ ≤ ‖ψ‖ * ‖φ‖ := (div_le_iff₀' (by positivity)).2 hb

include hQ in
variable {ρ} in
/-- The Clifford action of a two-form pairs two positive spinors boundedly:
`|Re⟪φ, C(iμ) ψ⟫| ≤ √2 ‖μ‖ ‖ψ‖ ‖φ‖`. -/
theorem abs_re_inner_cliffordRestriction_apply_le
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (μ : ⋀[ℝ]^2 V) (ψ φ : positiveHalfSpinors o ρ) :
    |(⟪φ, cliffordRestriction o ρ μ ψ⟫_ℂ).re| ≤ √2 * ‖μ‖ * ‖ψ‖ * ‖φ‖ := by
  have hkl : 2 + 2 = finrank ℝ V := (Fact.out : finrank ℝ V = 4).symm
  set p := quadraticTwoFormPolar o ρ hkl ψ φ
  have hcs := abs_real_inner_le_norm (p : ⋀[ℝ]^2 V) μ
  rw [inner_quadraticTwoFormPolar_eq_re_inner o hQ hkl hρ, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2), Submodule.norm_coe] at hcs
  apply (div_le_div_iff_of_pos_right (by norm_num : 0 < (2 : ℝ))).1
  calc |(⟪φ, cliffordRestriction o ρ μ ψ⟫_ℂ).re| / 2 ≤ ‖p‖ * ‖μ‖ := hcs
    _ ≤ (‖ψ‖ * ‖φ‖ / √2) * ‖μ‖ :=
      mul_le_mul_of_nonneg_right (norm_quadraticTwoFormPolar_le o hQ hkl hρ ψ φ) (norm_nonneg _)
    _ = (√2 * ‖μ‖ * ‖ψ‖ * ‖φ‖) / 2 := by
      field_simp
      linear_combination -‖μ‖ * ‖ψ‖ * ‖φ‖ * Real.mul_self_sqrt zero_le_two

include hQ in
variable {ρ} in
/-- The pairing of a positive spinor with the Clifford action of a two-form on it is bounded:
`|Re⟪ψ, C(iμ) ψ⟫| ≤ √2 ‖μ‖ ‖ψ‖²`. -/
theorem abs_re_inner_cliffordRestriction_apply_self_le
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (μ : ⋀[ℝ]^2 V) (ψ : positiveHalfSpinors o ρ) :
    |(⟪ψ, cliffordRestriction o ρ μ ψ⟫_ℂ).re| ≤ √2 * ‖μ‖ * ‖ψ‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact abs_re_inner_cliffordRestriction_apply_le o hQ hρ μ ψ ψ

include hQ in
variable {ρ} in
/-- The Clifford action of a two-form is bounded on positive spinors:
`‖C(iμ) ψ‖ ≤ √2 ‖μ‖ ‖ψ‖`. For self-dual `μ` this is an equality
(`TauCeti.SeibergWitten.norm_cliffordRestriction_apply_of_hodgeStar_eq_self`). -/
theorem norm_cliffordRestriction_apply_le
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (μ : ⋀[ℝ]^2 V) (ψ : positiveHalfSpinors o ρ) :
    ‖cliffordRestriction o ρ μ ψ‖ ≤ √2 * ‖μ‖ * ‖ψ‖ := by
  set φ := cliffordRestriction o ρ μ ψ
  have h := le_of_abs_le (abs_re_inner_cliffordRestriction_apply_le o hQ hρ μ ψ φ)
  rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  rw [sq] at h
  rcases (norm_nonneg φ).eq_or_lt with hφ | hφ
  · rw [← hφ]
    positivity
  · exact le_of_mul_le_mul_right h hφ

/-- `q'(ψ - φ, ψ + φ) = 2 (q(ψ) - q(φ))`. -/
theorem quadraticTwoFormPolar_sub_add (ψ φ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl (ψ - φ) (ψ + φ) =
      (2 : ℝ) • (quadraticTwoForm o ρ hkl ψ - quadraticTwoForm o ρ hkl φ) := by
  rw [quadraticTwoFormPolar_apply, quadraticEndPolar_sub_add, map_nsmul, map_sub,
    quadraticTwoForm_def, quadraticTwoForm_def]
  module

include hQ in
variable {ρ} in
/-- `q` is locally Lipschitz: `‖q(ψ) - q(φ)‖ ≤ ‖ψ - φ‖ (‖ψ‖ + ‖φ‖) / (2 √2)`. -/
theorem norm_quadraticTwoForm_sub_le (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (ψ φ : positiveHalfSpinors o ρ) :
    ‖quadraticTwoForm o ρ hkl ψ - quadraticTwoForm o ρ hkl φ‖ ≤
      ‖ψ - φ‖ * (‖ψ‖ + ‖φ‖) / (2 * √2) := by
  have h := norm_quadraticTwoFormPolar_le o hQ hkl hρ (ψ - φ) (ψ + φ)
  rw [quadraticTwoFormPolar_sub_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [le_div_iff₀ (by positivity)]
  calc _ = (2 * ‖quadraticTwoForm o ρ hkl ψ - quadraticTwoForm o ρ hkl φ‖) * √2 := by ring
    _ ≤ ‖ψ - φ‖ * ‖ψ + φ‖ := (le_div_iff₀ (by positivity)).1 h
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le ψ φ) (norm_nonneg _)

private theorem quadraticTwoForm_eq_comp :
    quadraticTwoForm o ρ hkl =
      ((4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl) ∘ quadraticEnd := by
  ext1 ψ
  rw [quadraticTwoForm_def, Function.comp_apply, smul_apply]

private theorem quadraticTwoFormPolar_eq_comp (ψ : positiveHalfSpinors o ρ) :
    quadraticTwoFormPolar o ρ hkl ψ =
      ((4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl).comp (quadraticEndPolar ψ) := by
  ext1 φ
  rw [quadraticTwoFormPolar_apply, ContinuousLinearMap.comp_apply,
    smul_apply]

/-- Composing `Q₀` with a real-linear map of the endomorphisms has strict derivative `L ∘ B(ψ, ·)`.
It is stated for an arbitrary complex inner product space for the same instance-search reason as
`postcompQuadraticEndPolar`. -/
private theorem hasStrictFDerivAt_comp_quadraticEnd {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (E →L[ℂ] E) →L[ℝ] F) (ψ : E) :
    HasStrictFDerivAt (L ∘ quadraticEnd) (L.comp (quadraticEndPolar ψ)) ψ :=
  L.hasStrictFDerivAt.comp ψ (hasStrictFDerivAt_quadraticEnd ψ)

/-- The real Fréchet derivative of `q` at `ψ` is `q'(ψ, ·)`; this holds in the strict sense. -/
theorem hasStrictFDerivAt_quadraticTwoForm (ψ : positiveHalfSpinors o ρ) :
    HasStrictFDerivAt (quadraticTwoForm o ρ hkl) (quadraticTwoFormPolar o ρ hkl ψ) ψ := by
  rw [quadraticTwoForm_eq_comp, quadraticTwoFormPolar_eq_comp]
  exact hasStrictFDerivAt_comp_quadraticEnd ((4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl) ψ

/-- The real Fréchet derivative of `q` at `ψ` is `q'(ψ, ·)`. -/
theorem hasFDerivAt_quadraticTwoForm (ψ : positiveHalfSpinors o ρ) :
    HasFDerivAt (quadraticTwoForm o ρ hkl) (quadraticTwoFormPolar o ρ hkl ψ) ψ :=
  (hasStrictFDerivAt_quadraticTwoForm o ρ hkl ψ).hasFDerivAt

/-- The real Fréchet derivative of `q` at `ψ` is `q'(ψ, ·)`. -/
theorem fderiv_quadraticTwoForm (ψ : positiveHalfSpinors o ρ) :
    fderiv ℝ (quadraticTwoForm o ρ hkl) ψ = quadraticTwoFormPolar o ρ hkl ψ :=
  (hasFDerivAt_quadraticTwoForm o ρ hkl ψ).fderiv

/-- `q` is a smooth map of the underlying real vector space. -/
theorem contDiff_quadraticTwoForm {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticTwoForm o ρ hkl) := by
  rw [quadraticTwoForm_eq_comp]
  exact ((4 : ℝ)⁻¹ • cliffordRestrictionAdjoint o ρ hkl).contDiff.comp contDiff_quadraticEnd

variable {o ρ} in
/-- The two-form field `y ↦ q(Ψ y)` is as smooth at `x` as the spinor field `Ψ`. -/
theorem contDiffAt_quadraticTwoForm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {Ψ : E → positiveHalfSpinors o ρ} {x : E} (hΨ : ContDiffAt ℝ n Ψ x) :
    ContDiffAt ℝ n (fun y ↦ (quadraticTwoForm o ρ hkl (Ψ y) : ⋀[ℝ]^2 V)) x :=
  (Submodule.subtypeL (Module.End.eigenspace (o.hodgeStar hkl : Module.End ℝ (⋀[ℝ]^2 V)) 1)
    ).contDiff.contDiffAt.comp x ((contDiff_quadraticTwoForm o ρ hkl).contDiffAt.comp x hΨ)

end TauCeti.SeibergWitten
