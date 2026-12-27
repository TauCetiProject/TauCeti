/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.AlgebraicRule
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.RegularFunction

/-!
# Weak forms on `Γ₁(N)` are weak arithmetic modular forms

The analytic avatar of a weak arithmetic modular form `f` of weight `k` on `Γ₁(N)` over `ℂ` is the
weak form `z ↦ (2 π i)⁻ᵏ f(E_z, α_z)` (`TauCeti.analyticAvatar`). This file proves that for `N ≥ 4`
nothing is lost and nothing is missing: taking avatars is an isomorphism

`weakArithmeticForms ℂ N k ≃ₗ[ℂ] weakFormCarrier (Gamma1 N) k` (`TauCeti.analyticAvatarEquiv`)

from the weak arithmetic modular forms to the holomorphic functions on `ℍ` of weight `k` for `Γ₁(N)`
which are meromorphic at every cusp. In particular every modular form of weight `k` for `Γ₁(N)` is
the avatar of exactly one weak arithmetic modular form
(`ModularFormClass.existsUnique_isWeakArithmeticForm`). A weak arithmetic form has values on
marked curves over all `ℂ`-algebras, so injectivity says more than that the avatar determines the
values over `ℂ` (`TauCeti.IsWeakArithmeticForm.apply_eq_of_analyticAvatar_eq`): it determines the
values on families too.

## The proof

Weak arithmetic modular forms are the rules `X ↦ u ^ k * t(x)` of the regular functions `t` on
`Y₁(N)_ℂ` (`TauCeti.IsWeakArithmeticForm.existsUnique_regularFunctionRule_eq`). At `(E_z, α_z)` the
scale `u` is that of the Tate normal form of `(E_z, 1 / N)`, and `x` is the point `u₁(z)`.

*Injectivity.* The points `u₁(z)` separate the regular functions on `Y₁(N)_ℂ`.

*Surjectivity.* A weak form is `u(z) ^ k * t(u₁(z))` for some regular function `t`
(`TauCeti.IsWeakForm.exists_eq_tateNormalFormScale_zpow_mul_sectionValue`), which is where the
algebraicity of the compact Riemann surface `X₁(N)` enters.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1 and Appendix 1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup ModularForm
open CategoryTheory Limits AlgebraicGeometry TauCeti.MuMarkedWeierstrassCurve
open TauCeti.AlgebraicGeometry.UniversalTate TauCeti.GroupScheme
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}
  {f g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

-- The value at `(E_z, α_z)` of the rule of a regular function `t` on `Y₁(N)_ℂ`.
private theorem regularFunctionRule_muMarkedWeierstrassCurve (hN : 4 ≤ N)
    (t : Γ(complexYOne N, ⊤)) (z : ℍ) :
    regularFunctionRule (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection hN k t
        (.of ℂ ℂ) (z.muMarkedWeierstrassCurve N) =
      (z.pointedWeierstrassCurve N).tateNormalFormScale ^ k *
        (complexYOnePoint hN z).sectionValue t := by
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  have hw := ((isWeakArithmeticForm_regularFunctionRule hζ hN k t).hasWeight (.of ℂ ℂ)).comp
    (ofPoint hζ)
  rw [muMarkedWeierstrassCurve_def]
  refine (hw.eq_tateNormalFormScale_zpow_mul hN _).trans ?_
  rw [Function.comp_apply, ofPoint_exactOrderOfTateNormalForm, regularFunctionRule_ofYOnePoint_self,
    ← exactOrderToComplexYOne_pointedWeierstrassCurve hN z]
  congr 2
  ext1
  · rw [prod.lift_fst, exactOrderToComplexYOne_fst]
  · rw [prod.lift_snd, exactOrderToComplexYOne_snd]

/-- **The avatar determines a weak arithmetic modular form**, for `N ≥ 4`: two forms of weight `k`
with the same avatar agree on the marked curves over every `ℂ`-algebra. -/
theorem IsWeakArithmeticForm.eq_of_analyticAvatar_eq (hN : 4 ≤ N) (hf : IsWeakArithmeticForm k f)
    (hg : IsWeakArithmeticForm k g) (h : analyticAvatar k f = analyticAvatar k g) : f = g := by
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  obtain ⟨s, rfl, -⟩ := hf.existsUnique_regularFunctionRule_eq hζ hN
  obtain ⟨t, rfl, -⟩ := hg.existsUnique_regularFunctionRule_eq hζ hN
  refine congrArg _ (eq_of_sectionValue_complexYOnePoint_eq hN fun z ↦ ?_)
  have hz := congrFun (hf.apply_eq_of_analyticAvatar_eq hg h) (z.muMarkedWeierstrassCurve N)
  rwa [regularFunctionRule_muMarkedWeierstrassCurve, regularFunctionRule_muMarkedWeierstrassCurve,
    mul_right_inj' (zpow_ne_zero k (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN z))]
    at hz

/-- **Every weak form is an avatar**: for `N ≥ 4`, a holomorphic function on `ℍ` of weight `k` for
`Γ₁(N)`, meromorphic at every cusp, is the avatar of a weak arithmetic modular form of the same
weight. -/
theorem IsWeakForm.exists_analyticAvatar_eq (hN : 4 ≤ N) {F : ℍ → ℂ}
    (hF : IsWeakForm (Gamma1 N) k F) :
    ∃ f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A,
      IsWeakArithmeticForm k f ∧ analyticAvatar k f = F := by
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  obtain ⟨t, ht⟩ := hF.exists_eq_tateNormalFormScale_zpow_mul_sectionValue hN
  refine ⟨(2 * Real.pi * I : ℂ) ^ k • regularFunctionRule hζ hN k t,
    (isWeakArithmeticForm_regularFunctionRule hζ hN k t).smul _, funext fun z ↦ ?_⟩
  rw [analyticAvatar_smul, Pi.smul_apply, analyticAvatar_apply,
    regularFunctionRule_muMarkedWeierstrassCurve, ← ht, smul_eq_mul, ← mul_assoc,
    ← zpow_add₀ two_pi_I_ne_zero, add_neg_cancel, zpow_zero, one_mul]

/-- **The analytic comparison.** For `N ≥ 4` and every integer `k`, the analytic avatar is an
isomorphism from the weak arithmetic modular forms of weight `k` on `Γ₁(N)` over `ℂ` to the weak
forms of weight `k` for `Γ₁(N)`. -/
noncomputable def analyticAvatarEquiv (hN : 4 ≤ N) (k : ℤ) :
    weakArithmeticForms ℂ N k ≃ₗ[ℂ] weakFormCarrier (Gamma1 N) k :=
  .ofBijective (analyticAvatarHom N k)
    ⟨fun f g h ↦ Subtype.ext <| (mem_weakArithmeticForms.1 f.property).eq_of_analyticAvatar_eq hN
        (mem_weakArithmeticForms.1 g.property) (by simpa using congrArg Subtype.val h),
      fun F ↦
        have hF := (mem_weakFormCarrier_iff _ _ _).1 F.property
        have ⟨f, hf, h⟩ := hF.exists_analyticAvatar_eq hN
        ⟨⟨f, mem_weakArithmeticForms.2 hf⟩, Subtype.ext (by simpa using h)⟩⟩

/-- The weak form attached to a weak arithmetic modular form `f` is the avatar of `f`. -/
@[simp]
theorem coe_analyticAvatarEquiv_apply (hN : 4 ≤ N) (f : weakArithmeticForms ℂ N k) :
    (analyticAvatarEquiv hN k f : ℍ → ℂ) = analyticAvatar k f.val :=
  coe_analyticAvatarHom_apply f

/-- The avatar of the weak arithmetic modular form attached to a weak form `F` is `F`. -/
@[simp]
theorem analyticAvatar_analyticAvatarEquiv_symm (hN : 4 ≤ N)
    (F : weakFormCarrier (Gamma1 N) k) :
    analyticAvatar k ((analyticAvatarEquiv hN k).symm F).val = F := by
  rw [← coe_analyticAvatarEquiv_apply hN, LinearEquiv.apply_symm_apply]

/-- **Modular forms are weak arithmetic modular forms.** For `N ≥ 4` and every integer `k`, a
modular form of weight `k` for `Γ₁(N)` is the avatar of exactly one weak arithmetic modular form of
weight `k` on `Γ₁(N)` over `ℂ`. -/
theorem _root_.ModularFormClass.existsUnique_isWeakArithmeticForm {F : Type*}
    [FunLike F ℍ ℂ] [ModularFormClass F ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k]
    (hN : 4 ≤ N) (h : F) : ∃! f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A,
      IsWeakArithmeticForm k f ∧ analyticAvatar k f = h := by
  obtain ⟨f, hf, hfh⟩ := (ModularFormClass.isWeakForm h).exists_analyticAvatar_eq hN
  exact ⟨f, ⟨hf, hfh⟩, fun g ⟨hg, hgh⟩ ↦ hg.eq_of_analyticAvatar_eq hN hf (hgh.trans hfh.symm)⟩

end TauCeti
