/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral

/-!
# The Hermitian action of the integers on a theta torus

Let `Y = (β_Y, Q, B)` be a polarized period map for PEL data `D` over a CM field `E`
(`TauCeti.PolarizedPeriodMap`), with period lattice `Λ_0` and the action of `E` on `V` through `Q`
(`TauCeti.PolarizedPeriodMap.scalarAction`). The form `B` has symmetric real part and is complex
linear in its second variable, but need not be Hermitian. The Hermitian part `H = B - B₁` of the
Appell–Humbert datum of `Y` (`TauCeti.AppellHumbertData.hermitianPart`), with `B₁` the part of `B`
that is complex linear in both variables, is a Hermitian form with the same Riemann form `E_B`, and
`Re H (u, u) = π E_B (i u, u)`, which is positive. If `Y` is a theta torus
(`TauCeti.PolarizedPeriodMap.IsThetaTorus`), multiplication by `conj c` is adjoint to
multiplication by `c ∈ 𝓞_E` for `B`, hence for `H`, and `𝓞_E` with complex conjugation and the
integer `β₁ = #T β - ⌊#T / 2⌋` (`TauCeti.PELData.rescaledBeta`) is a Hermitian action on `V ⧸ Λ_0`
(`TauCeti.PolarizedPeriodMap.IsThetaTorus.isHermitianAction`). So the results on Hermitian actions
(`TauCeti.IsHermitianAction`), such as the criterion for a multiplicative theta norm, which depends
only on the lattice, apply to theta tori.

## Main declarations

* `TauCeti.PolarizedPeriodMap.IsThetaTorus.isHermitianAction`: the Hermitian action of `𝓞_E` on
  a theta torus.

## Provenance

Adapted from the private `New.ThetaTori.ThetaTorus.riemannForm_smul_add_pullForm` and
`New.ThetaTori.ThetaTorus.isHermitianAction_smul_add_pullForm` in
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here the form is the Hermitian part of the Appell–Humbert datum of a polarized period map, the
positivity and the integrality of the Riemann form come from the polarized period map, and only the
adjointness of the action uses the theta torus.
-/

public section

noncomputable section

open Complex NumberField IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-- **The Hermitian action of `𝓞_E` on a theta torus.** If the polarized period map `Y` is a theta
torus, then `𝓞_E`, with complex conjugation, acting on `V` through `Q`, the Hermitian part `H` of
the Appell–Humbert datum of `Y` on `Λ_0` and the integer `β₁ = #T β - ⌊#T / 2⌋` form a Hermitian
action on `V ⧸ Λ_0`: `𝓞_E` preserves `Λ_0`, `H` is positive definite with Riemann form `E_B`,
integral on `Λ_0`, multiplication by `conj c` is adjoint to multiplication by `c` for `H`, and
`conj β₁ = 1 - β₁`. -/
theorem IsThetaTorus.isHermitianAction (hx : x.IsThetaTorus) :
    IsHermitianAction x.periodLattice (x.scalarAction.comp (algebraMap (𝓞 E) E))
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).hermitianPart
      D.rescaledBeta where
  map_mem c _ hl := x.scalarAction_mem_periodLattice c hl
  conj_apply u v := AppellHumbertData.conj_hermitianPart_apply _ u v
  re_apply_self_pos hu := by
    rw [AppellHumbertData.re_hermitianPart_self, riemannForm_appellHumbertData]
    exact mul_pos Real.pi_pos
      (ContinuousLinearMap.hasPositiveRiemannForm_iff.mp x.hasPositiveRiemannForm _ hu)
  exists_riemannForm_eq_intCast hl hm := by
    obtain ⟨k, hk⟩ := LinearMap.BilinForm.exists_apply_eq_intCast_of_mem_dualSubmodule
      (x.latticeOver_le_dualSubmodule_periodLattice bot_le hl) hm
    exact ⟨k, by rw [← ContinuousLinearMap.riemannForm_apply,
      AppellHumbertData.riemannForm_hermitianPart, riemannForm_appellHumbertData, hk]⟩
  apply_map c u v := by
    simp only [RingHom.comp_apply, AppellHumbertData.hermitianPart_apply,
      AppellHumbertData.complexBilinearPart_apply, form_appellHumbertData,
      ← map_smul (x.scalarAction _) I, hx.form_scalarAction]
    simp
  star_eq := D.conj_rescaledBeta

end TauCeti.PolarizedPeriodMap
