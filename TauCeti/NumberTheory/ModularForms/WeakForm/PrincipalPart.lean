/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.LinearAlgebra.LinearMap.Fiber
public import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# Inclusive principal maps on scalar weak forms

The carrier uses the existing `IsWeakForm Γ k` predicate and its linear closure API. When the
strict level of Γ is positive, in particular for finite-index Γ, the cusp function at that level is
the actual cusp germ, and it is meromorphic. At strict level `0` the cusp function is constant near
`0` and carries no information about the behaviour at `i∞`.
The principal map records the Laurent coefficients of this same function at exponents −n,
including zero. Its kernel is an analytic zero-cusp germ and an attained fibre is a translate
of that kernel. The full-group scalar exponent-zero case is Γ = ⊤. An attained datum has a
unique preimage precisely when the kernel is zero, by the generic linear-map criterion.
No vector-valued reconstruction, dimension, surjectivity or cokernel result is asserted.
-/

public noncomputable section

open Filter Function UpperHalfPlane ModularForm TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

/-- The submodule of scalar weak forms of integral weight on Γ. -/
def weakFormCarrier (Γ : Subgroup SL(2, ℤ)) (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsWeakForm Γ k f}
  zero_mem' := isWeakForm_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Membership is precisely the existing weak-form predicate. -/
@[simp]
theorem mem_weakFormCarrier_iff (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) :
    f ∈ weakFormCarrier Γ k ↔ IsWeakForm Γ k f := Iff.rfl

/-- The existing weak-form cusp theorem supplies meromorphy at the strict level. -/
theorem weakFormCarrier_meromorphic (Γ : Subgroup SL(2, ℤ))
    (k : ℤ) (f : weakFormCarrier Γ k) :
    MeromorphicAt (cuspFunction Γ.strictLevel f) 0 := by
  simpa only [SlashAction.slash_one] using f.property.meromorphicAt_cuspFunction_slash 1

/-- The inclusive principal map of the actual scalar weak-form space. -/
def weakFormPrincipalMap (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    weakFormCarrier Γ k →ₗ[ℂ] (ℕ →₀ ℂ) :=
  principalMap Γ.strictLevel (weakFormCarrier Γ k) (weakFormCarrier_meromorphic Γ k)

/-- Each principal coefficient is the Laurent coefficient of the same weak form. -/
@[simp]
theorem weakFormPrincipalMap_apply (Γ : Subgroup SL(2, ℤ))
    (k : ℤ) (f : weakFormCarrier Γ k) (n : ℕ) :
    weakFormPrincipalMap Γ k f n =
      (laurentQExpansion Γ.strictLevel f).coeff (-(n : ℤ)) :=
  principalMap_apply Γ.strictLevel (weakFormCarrier Γ k)
    (weakFormCarrier_meromorphic Γ k) f n

/-- The actual kernel consists of analytic cusp germs with zero constant value. -/
theorem mem_weakFormPrincipalMap_ker_iff (Γ : Subgroup SL(2, ℤ))
    (k : ℤ) (f : weakFormCarrier Γ k) :
    f ∈ (weakFormPrincipalMap Γ k).ker ↔
      AnalyticAt ℂ (cuspFunction Γ.strictLevel f) 0 ∧ cuspFunction Γ.strictLevel f 0 = 0 :=
  mem_principalMap_ker_iff_analytic_zero Γ.strictLevel (weakFormCarrier Γ k)
    (weakFormCarrier_meromorphic Γ k) f

/-- An attained fibre is a translate of the identified analytic zero-cusp kernel. -/
theorem weakFormPrincipalMap_fiber (Γ : Subgroup SL(2, ℤ))
    (k : ℤ) {p : ℕ →₀ ℂ} {f₀ f : weakFormCarrier Γ k}
    (hf₀ : weakFormPrincipalMap Γ k f₀ = p) :
    weakFormPrincipalMap Γ k f = p ↔
      AnalyticAt ℂ (cuspFunction Γ.strictLevel (f - f₀)) 0 ∧
        cuspFunction Γ.strictLevel (f - f₀) 0 = 0 := by
  rw [← hf₀]
  exact principalMap_eq_iff_analytic_sub_zero Γ.strictLevel (weakFormCarrier Γ k)
    (weakFormCarrier_meromorphic Γ k) f f₀

namespace IsWeakForm

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} {g : SL(2, ℤ)}

/-! ### Change of cusp representative -/

/-- The principal part does not see a left factor whose slash action fixes the function. -/
theorem principalPart_slash_mul_left (hf : ∀ γ ∈ Γ, f ∣[k] γ = f)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (p : ℝ) :
    principalPart p (f ∣[k] (γ * g)) = principalPart p (f ∣[k] g) := by
  rw [SlashAction.slash_mul, hf γ hγ]

/-- At any period of `f ∣[k] g`, replacing `g` by `-g` multiplies the principal part by
`(-1)ᵏ`. -/
theorem principalPart_slash_neg (hf : IsWeakForm Γ k f) {p : ℝ}
    (hper : Periodic ((f ∣[k] g) ∘ ofComplex) p) :
    principalPart p (f ∣[k] (-g)) = (-1 : ℂ) ^ k • principalPart p (f ∣[k] g) := by
  ext n
  rw [ModularForm.SL_slash_neg, principalPart_apply,
    laurentQExpansion_smul ((hf.slash g).meromorphicAt_cuspFunction hper),
    HahnSeries.coeff_smul, smul_apply, principalPart_apply]

/-- At any positive period `p` of `f ∣[k] g`, replacing `g` by `g Tʲ` twists the principal
part by `𝕢 p j`. -/
theorem principalPart_slash_mul_T_zpow (hf : IsWeakForm Γ k f) {p : ℝ} (hp : 0 < p)
    (hper : Periodic ((f ∣[k] g) ∘ ofComplex) p) (j : ℤ) :
    principalPart p (f ∣[k] (g * ModularGroup.T ^ j)) =
      principalTwist (Units.mk0 (Periodic.qParam p (j : ℝ)) (Periodic.qParam_ne_zero _))
        (principalPart p (f ∣[k] g)) := by
  apply principalPart_eq_principalTwist_of_laurentQExpansion_eq_rescale
  have hfun : f ∣[k] (g * ModularGroup.T ^ j) = fun τ ↦ (f ∣[k] g) ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [SlashAction.slash_mul, ModularForm.slash_T_zpow_apply]
  rw [hfun]
  exact laurentQExpansion_vadd hp hper ((hf.slash g).meromorphicAt_cuspFunction hper) j

end IsWeakForm

end TauCeti
