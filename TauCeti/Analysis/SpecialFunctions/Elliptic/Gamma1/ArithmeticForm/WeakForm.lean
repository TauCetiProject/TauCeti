/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.AlgebraicRule
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.AuxiliaryLevel
import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.RegularFunction

/-!
# Weak forms on `Γ₁(N)` are weak arithmetic modular forms

The analytic avatar of a weak arithmetic modular form `f` of weight `k` on `Γ₁(N)` over `ℂ` is the
weak form `z ↦ (2 π i)⁻ᵏ f(E_z, α_z)` (`TauCeti.analyticAvatar`). This file proves that for every
`N ≥ 1` nothing is lost and nothing is missing: taking avatars is an isomorphism

`weakArithmeticForms ℂ N k ≃ₗ[ℂ] weakFormCarrier (Gamma1 N) k` (`TauCeti.analyticAvatarEquiv`)

from the weak arithmetic modular forms to the holomorphic functions on `ℍ` of weight `k` for `Γ₁(N)`
which are meromorphic at every cusp. In particular every modular form of weight `k` for `Γ₁(N)` is
the avatar of exactly one weak arithmetic modular form
(`ModularFormClass.existsUnique_isWeakArithmeticForm`). A weak arithmetic form has values on
marked curves over all `ℂ`-algebras, so injectivity says more than that the avatar determines the
values over `ℂ` (`TauCeti.IsWeakArithmeticForm.apply_eq_of_analyticAvatar_eq`): it determines the
values on families too.

## The proof

*Levels `N ≥ 4`.* Weak arithmetic modular forms are the rules `X ↦ u ^ k * t(x)` of the regular
functions `t` on `Y₁(N)_ℂ` (`TauCeti.IsWeakArithmeticForm.existsUnique_regularFunctionRule_eq`). At
`(E_z, α_z)` the scale `u` is that of the Tate normal form of `(E_z, 1 / N)`, and `x` is the point
`u₁(z)`. The comparison is injective as the points `u₁(z)` separate the regular functions on
`Y₁(N)_ℂ`. It is surjective as a weak form is `u(z) ^ k * t(u₁(z))` for some regular function `t`
(`TauCeti.IsWeakForm.exists_eq_tateNormalFormScale_zpow_mul_sectionValue`), which is where the
algebraicity of the compact Riemann surface `X₁(N)` enters.

*All levels.* For `N ≤ 3` marked curves can have automorphisms, so `Y₁(N)` is not a fine moduli
space, and forms are not given by regular functions as above. Instead, for every `N`, choose `M`
prime to `N` with `N M ≥ 4`; here `M = 4 N + 1`. A weak form `F` on `Γ₁(N)` is one on `Γ₁(N M)`, so
it is the avatar of a form `g` of level `N M`. As `F` is invariant under `Γ₁(N)`, the value of `g`
at a marked curve over `ℂ` depends only on the restriction of the marking to `μ_N`. By
`TauCeti.IsWeakArithmeticForm.apply_eq_of_forall_apply_eq` the same holds over every `ℂ`-algebra,
and `g` descends to a form of level `N` (`TauCeti.IsWeakArithmeticForm.exists_apply_restrict_eq`).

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

-- Injectivity of the avatar for `N ≥ 4`.
private theorem eq_of_analyticAvatar_eq_of_four_le (hN : 4 ≤ N) (hf : IsWeakArithmeticForm k f)
    (hg : IsWeakArithmeticForm k g) (h : analyticAvatar k f = analyticAvatar k g) : f = g := by
  have hζ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
  obtain ⟨s, rfl, -⟩ := hf.existsUnique_regularFunctionRule_eq hζ hN
  obtain ⟨t, rfl, -⟩ := hg.existsUnique_regularFunctionRule_eq hζ hN
  refine congrArg _ (eq_of_sectionValue_complexYOnePoint_eq hN fun z ↦ ?_)
  have hz := congrFun (hf.apply_eq_of_analyticAvatar_eq hg h) (z.muMarkedWeierstrassCurve N)
  rwa [regularFunctionRule_muMarkedWeierstrassCurve, regularFunctionRule_muMarkedWeierstrassCurve,
    mul_right_inj' (zpow_ne_zero k (tateNormalFormScale_pointedWeierstrassCurve_ne_zero hN z))]
    at hz

-- Surjectivity of the avatar for `N ≥ 4`.
private theorem exists_analyticAvatar_eq_of_four_le (hN : 4 ≤ N) {F : ℍ → ℂ}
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

/-! ### All levels, by descent from an auxiliary level -/

-- Let `g` be a form of level `N` whose avatar has weight `k` for `Γ₁(d)`, for a divisor `d` of `N`.
-- Its value at a marked curve over `ℂ` depends only on the restriction of the marking to `μ_d`.
private theorem apply_eq_of_restrict_eq {d : ℕ} [NeZero d] (h : d ∣ N)
    (hg : IsWeakArithmeticForm k g)
    (hF : ∀ γ ∈ Gamma1 d, analyticAvatar k g ∣[k] γ = analyticAvatar k g)
    {Y Y' : MuMarkedWeierstrassCurve ℂ N} (hY : Y.restrict h = Y'.restrict h) :
    g (.of ℂ ℂ) Y = g (.of ℂ ℂ) Y' := by
  obtain ⟨z, C, rfl⟩ := exists_smul_muMarkedWeierstrassCurve_eq Y
  obtain ⟨z', C', rfl⟩ := exists_smul_muMarkedWeierstrassCurve_eq Y'
  rw [restrict_smul, restrict_smul, restrict_muMarkedWeierstrassCurve,
    restrict_muMarkedWeierstrassCurve, ← inv_smul_eq_iff, smul_smul] at hY
  -- the two curves are related by some `γ ∈ Γ₁(d)`, under which the avatar of `g` is invariant
  obtain ⟨γ, hγ, rfl, hC⟩ := exists_mem_Gamma1_of_smul_muMarkedWeierstrassCurve_eq hY
  have hz := congrFun (hF γ hγ) z
  rw [ModularForm.SL_slash_apply, analyticAvatar_apply, analyticAvatar_apply, mul_assoc,
    mul_right_inj' (zpow_ne_zero _ two_pi_I_ne_zero)] at hz
  have hw := hg.hasWeight (.of ℂ ℂ)
  rw [← mul_inv_cancel_left C' C, hC, mul_smul, hw.apply_smul C', hw.apply_smul C', hw.apply_smul,
    ← hz]
  congr 1
  have := denom_ne_zero γ z
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, inv_zpow', neg_neg]
  rw [zpow_neg]
  field_simp

-- The auxiliary level `4 * N + 1` is prime to `N`.
private theorem coprime_four_mul_add_one (N : ℕ) : N.Coprime (4 * N + 1) := by
  simp

-- The comparison is known at level `N * (4 * N + 1)`, which is at least `4`.
private theorem four_le_mul_four_mul_add_one (N : ℕ) [NeZero N] : 4 ≤ N * (4 * N + 1) := by
  nlinarith [NeZero.one_le (n := N)]

/-- **The avatar determines a weak arithmetic modular form**: two forms of weight `k` on `Γ₁(N)`
with the same avatar agree on the marked curves over every `ℂ`-algebra. -/
theorem IsWeakArithmeticForm.eq_of_analyticAvatar_eq (hf : IsWeakArithmeticForm k f)
    (hg : IsWeakArithmeticForm k g) (h : analyticAvatar k f = analyticAvatar k g) : f = g := by
  have hdvd := dvd_mul_right N (4 * N + 1)
  have hL := eq_of_analyticAvatar_eq_of_four_le (four_le_mul_four_mul_add_one N)
    (hf.comp_restrict hdvd) (hg.comp_restrict hdvd) (by simpa using h)
  exact hf.eq_of_apply_restrict_eq (coprime_four_mul_add_one N) (.mk0 _ (NeZero.ne _)) hg
    fun A Y ↦ congrFun₂ hL A Y

/-- **Every weak form is an avatar**: a holomorphic function on `ℍ` of weight `k` for `Γ₁(N)`,
meromorphic at every cusp, is the avatar of a weak arithmetic modular form of the same weight. -/
theorem IsWeakForm.exists_analyticAvatar_eq {F : ℍ → ℂ} (hF : IsWeakForm (Gamma1 N) k F) :
    ∃ f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A,
      IsWeakArithmeticForm k f ∧ analyticAvatar k f = F := by
  have hdvd := dvd_mul_right N (4 * N + 1)
  have hcop := coprime_four_mul_add_one N
  have hM : ((4 * N + 1 : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨g, hg, rfl⟩ := exists_analyticAvatar_eq_of_four_le (four_le_mul_four_mul_add_one N)
    (hF.mono (Gamma1_le_Gamma1_of_dvd hdvd))
  obtain ⟨f, hf, hfg⟩ := hg.exists_apply_restrict_eq hcop (.mk0 _ hM) <|
    hg.apply_eq_of_forall_apply_eq hcop (NeZero.ne _) hM fun _ _ ↦
      apply_eq_of_restrict_eq hdvd hg hF.slash_eq
  refine ⟨f, hf, ?_⟩
  rw [← analyticAvatar_restrict hdvd]
  exact congrArg _ (funext fun A ↦ funext (hfg A))

/-- **The analytic comparison.** For every `N ≥ 1` and every integer `k`, the analytic avatar is an
isomorphism from the weak arithmetic modular forms of weight `k` on `Γ₁(N)` over `ℂ` to the weak
forms of weight `k` for `Γ₁(N)`. -/
noncomputable def analyticAvatarEquiv (k : ℤ) :
    weakArithmeticForms ℂ N k ≃ₗ[ℂ] weakFormCarrier (Gamma1 N) k :=
  .ofBijective (analyticAvatarHom N k)
    ⟨fun f g h ↦ Subtype.ext <| (mem_weakArithmeticForms.1 f.property).eq_of_analyticAvatar_eq
        (mem_weakArithmeticForms.1 g.property) (by simpa using congrArg Subtype.val h),
      fun F ↦
        have hF := (mem_weakFormCarrier_iff _ _ _).1 F.property
        have ⟨f, hf, h⟩ := hF.exists_analyticAvatar_eq
        ⟨⟨f, mem_weakArithmeticForms.2 hf⟩, Subtype.ext (by simpa using h)⟩⟩

/-- The weak form attached to a weak arithmetic modular form `f` is the avatar of `f`. -/
@[simp]
theorem coe_analyticAvatarEquiv_apply (f : weakArithmeticForms ℂ N k) :
    (analyticAvatarEquiv k f : ℍ → ℂ) = analyticAvatar k f.val :=
  coe_analyticAvatarHom_apply f

/-- The avatar of the weak arithmetic modular form attached to a weak form `F` is `F`. -/
@[simp]
theorem analyticAvatar_analyticAvatarEquiv_symm (F : weakFormCarrier (Gamma1 N) k) :
    analyticAvatar k ((analyticAvatarEquiv k).symm F).val = F := by
  rw [← coe_analyticAvatarEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **Modular forms are weak arithmetic modular forms.** For every `N ≥ 1` and every integer `k`, a
modular form of weight `k` for `Γ₁(N)` is the avatar of exactly one weak arithmetic modular form of
weight `k` on `Γ₁(N)` over `ℂ`. -/
theorem _root_.ModularFormClass.existsUnique_isWeakArithmeticForm {F : Type*}
    [FunLike F ℍ ℂ] [ModularFormClass F ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k]
    (h : F) : ∃! f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A,
      IsWeakArithmeticForm k f ∧ analyticAvatar k f = h := by
  obtain ⟨f, hf, hfh⟩ := (ModularFormClass.isWeakForm h).exists_analyticAvatar_eq
  exact ⟨f, ⟨hf, hfh⟩, fun g ⟨hg, hgh⟩ ↦ hg.eq_of_analyticAvatar_eq hf (hgh.trans hfh.symm)⟩

end TauCeti
