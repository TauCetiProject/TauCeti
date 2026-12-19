/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart
public import TauCeti.LinearAlgebra.LinearMap.Fiber
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-!
# The inclusive principal map on scalar weak full-group forms

The carrier consists of all full-group invariant, upper-half-plane holomorphic functions of
integral weight with a meromorphic cusp germ at period one. Its principal map extracts its
own Laurent coefficients at exponents −n, including zero. No arbitrary function space or
abstract principal map is supplied as an assumption. The kernel is an analytic zero-cusp
germ, and each attained datum has a unique preimage exactly when that actual kernel is zero.
These statements concern the scalar exponent-zero case; no dimension or surjectivity result
and no vector-valued reconstruction are asserted.
-/

public noncomputable section

open UpperHalfPlane Function TauCeti.UpperHalfPlane
open scoped ModularForm MatrixGroups

namespace TauCeti

/-- All scalar weakly holomorphic full-group forms with integral weight and exponent zero. -/
def levelOneWeakCarrier (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | DifferentiableOn ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} ∧
    MeromorphicAt (cuspFunction 1 f) 0 ∧ ∀ γ ∈ 𝒮ℒ, f ∣[k] γ = f}
  zero_mem' := by
    refine ⟨differentiableOn_const (0 : ℂ), ?_, fun γ _ ↦ SlashAction.zero_slash k γ⟩
    exact meromorphicAt_cuspFunction_const 0
  add_mem' := by
    rintro f g ⟨hf, hfm, hfi⟩ ⟨hg, hgm, hgi⟩
    refine ⟨hf.add hg, meromorphicAt_cuspFunction_add hfm hgm, ?_⟩
    intro γ hγ
    rw [SlashAction.add_slash, hfi γ hγ, hgi γ hγ]
  smul_mem' := by
    rintro c f ⟨hf, hfm, hfi⟩
    refine ⟨hf.const_smul c, ?_, ?_⟩
    · have heq : c • f = (fun _ : ℍ ↦ c) * f := by
        ext τ
        simp
      rw [heq]
      exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const c) hfm
    · let sf : SlashInvariantForm 𝒮ℒ k := ⟨f, hfi⟩
      intro γ hγ
      exact SlashInvariantForm.slash_action_eqn (c • sf) γ hγ

/-- Membership states the actual three function properties without coefficient assumptions. -/
theorem mem_levelOneWeakCarrier_iff (k : ℤ) (f : ℍ → ℂ) :
    f ∈ levelOneWeakCarrier k ↔
      DifferentiableOn ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} ∧
        MeromorphicAt (cuspFunction 1 f) 0 ∧ ∀ γ ∈ 𝒮ℒ, f ∣[k] γ = f := Iff.rfl

/-- Meromorphicity is a proved projection of this actual carrier, not a supplier parameter. -/
theorem levelOneWeakCarrier_meromorphic (k : ℤ) (f : levelOneWeakCarrier k) :
    MeromorphicAt (cuspFunction 1 f) 0 := f.property.2.1

/-- The actual exponent-zero inclusive principal map on the whole scalar weak carrier. -/
def levelOneWeakPrincipalMap (k : ℤ) : levelOneWeakCarrier k →ₗ[ℂ] (ℕ →₀ ℂ) :=
  principalMap 1 (levelOneWeakCarrier k) (levelOneWeakCarrier_meromorphic k)

/-- Every datum is the corresponding coefficient of the same weak form, including zero. -/
theorem levelOneWeakPrincipalMap_apply (k : ℤ) (f : levelOneWeakCarrier k) (n : ℕ) :
    levelOneWeakPrincipalMap k f n =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff (-(n : ℤ)) :=
  principalMap_apply 1 (levelOneWeakCarrier k)
    (levelOneWeakCarrier_meromorphic k) f n

/-- The actual kernel has an analytic cusp germ with zero constant value. -/
theorem mem_levelOneWeakPrincipalMap_ker_iff (k : ℤ) (f : levelOneWeakCarrier k) :
    f ∈ (levelOneWeakPrincipalMap k).ker ↔
      AnalyticAt ℂ (cuspFunction 1 f) 0 ∧ cuspFunction 1 f 0 = 0 :=
  mem_principalMap_ker_iff_analytic_zero 1 (levelOneWeakCarrier k)
    (levelOneWeakCarrier_meromorphic k) f

/-- Each nonempty actual fiber is a translate of the identified analytic zero-cusp kernel. -/
theorem levelOneWeakPrincipalMap_fiber (k : ℤ) {p : ℕ →₀ ℂ}
    {f₀ f : levelOneWeakCarrier k} (hf₀ : levelOneWeakPrincipalMap k f₀ = p) :
    levelOneWeakPrincipalMap k f = p ↔
      AnalyticAt ℂ (cuspFunction 1 (f - f₀)) 0 ∧ cuspFunction 1 (f - f₀) 0 = 0 :=
  by
  rw [← hf₀]
  exact principalMap_eq_iff_analytic_sub_zero 1 (levelOneWeakCarrier k)
    (levelOneWeakCarrier_meromorphic k) f f₀

/-- An attained principal datum has a unique weak form exactly when this actual kernel is zero. -/
theorem levelOneWeakPrincipalMap_existsUnique_iff (k : ℤ) {p : ℕ →₀ ℂ}
    (hp : p ∈ LinearMap.range (levelOneWeakPrincipalMap k)) :
    (∃! f : levelOneWeakCarrier k, levelOneWeakPrincipalMap k f = p) ↔
      (levelOneWeakPrincipalMap k).ker = ⊥ :=
  (levelOneWeakPrincipalMap k).existsUnique_preimage_iff_ker_eq_bot hp

end TauCeti
