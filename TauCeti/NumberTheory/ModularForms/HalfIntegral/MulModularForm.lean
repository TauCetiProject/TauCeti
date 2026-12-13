/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.QExpansion
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Products of half-integral-weight forms with integral-weight forms

Let `θ(z) = jacobiTheta (2 * z)` and `j(γ, z) = θ(γ z) / θ(z)`. If `f` has weight `k + 1/2` on
`Γ` and `g` is a modular form of integral weight `l ≥ 0` on `Γ`, then for
`γ = (a b; c d) ∈ Γ ∩ Γ₀(4)` the theta multiplier square law `j(γ, z)² = χ₄(d) (c z + d)` gives

  `f(γ z) g(γ z) = j(γ, z)^{2k+1} (c z + d)^l f(z) g(z) = χ₄(d)^l j(γ, z)^{2(k+l)+1} f(z) g(z)`,

since `χ₄(d)² = 1` for the odd entry `d`. So `f g` transforms in weight `k + l + 1/2` with the
character `χ₄(d)^l` relative to `j`. When `Γ ≤ Γ₀(4)` and this character is trivial on `Γ` (for
instance when `l` is even, or when `Γ ≤ Γ₁(4)`) the product is a form of weight `k + l + 1/2` on
`Γ`; its cusp quotients are those of `f` times the slashes of `g`, which are bounded at every cusp
when `Γ` has finite index in `SL(2, ℤ)`. The classical basis `θ^{2k+1-4j} F^j` of the forms of
weight `k + 1/2` on `Γ₀(4)`, with `F` the weight-two Eisenstein series of level `4`, consists of
such products.

With nebentypus, for `4 ∣ N`, `f ∈ M_{k+1/2}(N, χ)` and `g ∈ M_l(Γ₁(N), ξ)`, the product lies in
`M_{k+l+1/2}(N, χ ξ χ₄^l)`, where `χ₄` is lifted to level `N`.

## Main definitions

* `TauCeti.HalfIntegralForm.mulModularForm`: the product of a form of weight `k + 1/2` and a
  modular form of weight `l` on a finite-index `Γ ≤ Γ₀(4)` on which `χ₄(d)^l` is trivial, a form
  of weight `k + l + 1/2` on `Γ`.

## Main results

* `TauCeti.HalfIntegralForm.mul_modularForm_apply_smul`: the twisted law
  `(f g)(γ z) = χ₄(d)^l j(γ, z)^{2(k+l)+1} (f g)(z)` on `Γ ∩ Γ₀(4)`.
* `TauCeti.HalfIntegralForm.BoundedAtCusps.mul_modularForm`: on a finite-index `Γ`, the cusp
  condition passes from `f` to `f g` in weight `k + l + 1/2`.
* `TauCeti.HalfIntegralForm.χ₄_pow_eq_one_of_le_Gamma1`,
  `TauCeti.HalfIntegralForm.χ₄_pow_eq_one_of_even`: the character `χ₄(d)^l` is trivial on
  `Γ ≤ Γ₁(4)`, and on `Γ ≤ Γ₀(4)` for even `l`.
* `TauCeti.HalfIntegralForm.qExpansion_mulModularForm`: on `Γ ∋ T`, the `q`-expansion of `f g` is
  the product of the `q`-expansions.
* `TauCeti.HalfIntegralForm.mulModularForm_mem_charSpace`: the product of forms with nebentypus
  `χ` and `ξ` has nebentypus `χ ξ χ₄^l`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti

namespace HalfIntegralForm

variable {k l : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### The twisted transformation law -/

/-- On `Γ ≤ Γ₁(4)` the character `χ₄(d)^l` is trivial, since `d ≡ 1 (mod 4)`. -/
theorem χ₄_pow_eq_one_of_le_Gamma1 (hΓ : Γ ≤ Gamma1 4) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    ZMod.χ₄ (γ 1 1 : ZMod 4) ^ l = 1 := by
  rw [((Gamma1_mem 4 γ).mp (hΓ hγ)).2.1, map_one, one_pow]

/-- On `Γ ≤ Γ₀(4)` the character `χ₄(d)^l` is trivial for even `l`, since `χ₄(d)² = 1` for the
odd entry `d`. -/
theorem χ₄_pow_eq_one_of_even (hΓ : Γ ≤ Gamma0 4) (hl : Even l) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) :
    ZMod.χ₄ (γ 1 1 : ZMod 4) ^ l = 1 := by
  obtain ⟨m, rfl⟩ := hl
  rw [← two_mul, pow_mul, ← kroneckerSym_neg_one_left_of_odd
    (odd_apply_one_one_of_mem_Gamma0 (by decide) (hΓ hγ)), sq_kroneckerSym_eq_one (by simp),
    one_pow]

/-- The product of a function with the law `f(γ z) = a j(γ, z)^{2k+1} f(z)` and a function with
the law `g(γ z) = b (c z + d)^l g(z)` has the law
`(f g)(γ z) = a b χ₄(d)^l j(γ, z)^{2(k+l)+1} (f g)(z)` for `γ ∈ Γ₀(4)`. -/
private theorem mul_apply_smul_of_mem_Gamma0 {f g : ℍ → ℂ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4)
    {a b : ℂ} (hf : ∀ z, f (γ • z) = a * thetaAutomorphy γ z ^ (2 * k + 1) * f z)
    (hg : ∀ z, g (γ • z) = b * denom γ z ^ l * g z) (z : ℍ) :
    (f * g) (γ • z) = a * b * (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ l *
      thetaAutomorphy γ z ^ (2 * (k + l) + 1) * (f * g) z := by
  have hχ : (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ l * (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ l = 1 := by
    rw [← mul_pow, ← sq, ← Int.cast_pow, χ₄_pow_eq_one_of_even le_rfl even_two hγ, Int.cast_one,
      one_pow]
  have hj : thetaAutomorphy γ z ^ (2 * (k + l) + 1) = thetaAutomorphy γ z ^ (2 * k + 1) *
      ((ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ l * denom γ z ^ l) := by
    rw [show 2 * (k + l) + 1 = 2 * k + 1 + 2 * l by ring, pow_add, pow_mul,
      thetaAutomorphy_sq_of_mem_Gamma0 hγ, mul_pow, ModularGroup.denom_apply]
  rw [Pi.mul_apply, Pi.mul_apply, hf, hg, hj]
  linear_combination (-(a * b * thetaAutomorphy γ z ^ (2 * k + 1) * denom γ z ^ l * f z * g z)) *
    hχ

/-- **The twisted law of a product.** For a form `f` of weight `k + 1/2` and a modular form `g`
of weight `l` on `Γ`, and `γ = (a b; c d) ∈ Γ ∩ Γ₀(4)`, the product transforms in weight
`k + l + 1/2` with the character `χ₄(d)^l`:
`(f g)(γ z) = χ₄(d)^l j(γ, z)^{2(k+l)+1} (f g)(z)`. -/
theorem mul_modularForm_apply_smul (f : HalfIntegralForm k Γ)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (hγ₀ : γ ∈ Gamma0 4)
    (z : ℍ) :
    (⇑f * ⇑g) (γ • z) = (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ l *
      thetaAutomorphy γ z ^ (2 * (k + l) + 1) * (⇑f * ⇑g) z := by
  simpa using mul_apply_smul_of_mem_Gamma0 hγ₀ (a := 1) (b := 1) (by simpa using f.apply_smul hγ)
    (fun z ↦ by rw [SlashInvariantForm.slash_action_eqn_SL'' g hγ z, zpow_natCast, one_mul]) z

/-! ### The cusp condition -/

/-- The cusp quotient of `f g` in weight `k + l + 1/2` at `A = (a b; c d)` is the cusp quotient of
`f` in weight `k + 1/2` times the norm of the weight-`l` slash of `g` by `A`. -/
theorem norm_mul_apply_smul_div (f g : ℍ → ℂ) (A : SL(2, ℤ)) (z : ℍ) :
    ‖(f * g) (A • z)‖ / ‖denom A z‖ ^ ((2 * ((k + l : ℕ) : ℝ) + 1) / 2) =
      ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) * ‖(g ∣[(l : ℤ)] A) z‖ := by
  have hD : 0 < ‖denom A z‖ := norm_pos_iff.mpr (denom_ne_zero A z)
  have he : ‖denom A z‖ ^ ((2 * ((k + l : ℕ) : ℝ) + 1) / 2) =
      ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) * ‖denom A z‖ ^ l := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hD]
    congr 1
    push_cast
    ring
  rw [SL_slash_apply, Pi.mul_apply, norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast, he]
  field_simp

/-- **The cusp condition for products.** If `f` satisfies the cusp condition in weight `k + 1/2`
and `g` is a modular form of weight `l` on a finite-index `Γ`, then `f g` satisfies the cusp
condition in weight `k + l + 1/2`. -/
theorem BoundedAtCusps.mul_modularForm [Γ.FiniteIndex] {f : ℍ → ℂ} (hf : BoundedAtCusps k f)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) : BoundedAtCusps (k + l) (f * ⇑g) :=
    boundedAtCusps_iff.mpr fun A ↦ by
  refine (Asymptotics.isBigO_of_le _ fun z ↦ ?_).trans
    ((boundedAtCusps_iff.mp hf A).mul (ModularFormClass.bdd_at_infty_slash g A).norm_left)
  rw [norm_mul_apply_smul_div, Pi.mul_apply]

/-! ### The product as a form of half-integral weight -/

/-- **The product of a form of half-integral weight and an integral-weight modular form.** For
`f` of weight `k + 1/2` and `g` a modular form of weight `l` on a finite-index `Γ ≤ Γ₀(4)` on
which the character `χ₄(d)^l` is trivial, the product `f g` is a form of weight `k + l + 1/2`
on `Γ` (`TauCeti.HalfIntegralForm.mul_modularForm_apply_smul`). -/
noncomputable def mulModularForm [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4)
    (hχ : ∀ γ ∈ Γ, ZMod.χ₄ (γ 1 1 : ZMod 4) ^ l = 1) (f : HalfIntegralForm k Γ)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) : HalfIntegralForm (k + l) Γ where
  toFun := f * g
  holo' := f.holo.mul (ModularFormClass.holo g)
  law' γ hγ z := by
    have h := mul_modularForm_apply_smul f g hγ (hΓ hγ) z
    rw [show (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ l = 1 by exact_mod_cast hχ γ hγ, one_mul] at h
    rw [h, jacobiTheta_two_mul_smul, mul_pow]
    ring
  bdd' := f.bdd.mul_modularForm g

variable [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4) (hχ : ∀ γ ∈ Γ, ZMod.χ₄ (γ 1 1 : ZMod 4) ^ l = 1)

/-- The product form is the pointwise product. -/
@[simp]
theorem coe_mulModularForm (f : HalfIntegralForm k Γ) (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    ⇑(mulModularForm hΓ hχ f g) = ⇑f * ⇑g :=
  (rfl)

/-- The values of `TauCeti.HalfIntegralForm.mulModularForm`. -/
theorem mulModularForm_apply (f : HalfIntegralForm k Γ) (g : ModularForm (Γ.map (mapGL ℝ)) l)
    (z : ℍ) : mulModularForm hΓ hχ f g z = f z * g z :=
  (rfl)

/-- `TauCeti.HalfIntegralForm.mulModularForm` is additive in the half-integral-weight factor. -/
theorem add_mulModularForm (f₁ f₂ : HalfIntegralForm k Γ)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    mulModularForm hΓ hχ (f₁ + f₂) g = mulModularForm hΓ hχ f₁ g + mulModularForm hΓ hχ f₂ g :=
  ext fun z ↦ add_mul (f₁ z) (f₂ z) (g z)

/-- `TauCeti.HalfIntegralForm.mulModularForm` is additive in the integral-weight factor. -/
theorem mulModularForm_add (f : HalfIntegralForm k Γ)
    (g₁ g₂ : ModularForm (Γ.map (mapGL ℝ)) l) :
    mulModularForm hΓ hχ f (g₁ + g₂) = mulModularForm hΓ hχ f g₁ + mulModularForm hΓ hχ f g₂ :=
  ext fun z ↦ mul_add (f z) (g₁ z) (g₂ z)

/-- `TauCeti.HalfIntegralForm.mulModularForm` commutes with scalars in the
half-integral-weight factor. -/
theorem smul_mulModularForm (c : ℂ) (f : HalfIntegralForm k Γ)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    mulModularForm hΓ hχ (c • f) g = c • mulModularForm hΓ hχ f g :=
  ext fun z ↦ mul_assoc c (f z) (g z)

/-- `TauCeti.HalfIntegralForm.mulModularForm` commutes with scalars in the integral-weight
factor. -/
theorem mulModularForm_smul (c : ℂ) (f : HalfIntegralForm k Γ)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    mulModularForm hΓ hχ f (c • g) = c • mulModularForm hΓ hχ f g :=
  ext fun z ↦ mul_left_comm (f z) c (g z)

/-- The product with the zero form of half-integral weight vanishes. -/
@[simp]
theorem zero_mulModularForm (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    mulModularForm hΓ hχ (0 : HalfIntegralForm k Γ) g = 0 :=
  ext fun z ↦ zero_mul (g z)

/-- The product with the zero modular form vanishes. -/
@[simp]
theorem mulModularForm_zero (f : HalfIntegralForm k Γ) :
    mulModularForm hΓ hχ f (0 : ModularForm (Γ.map (mapGL ℝ)) l) = 0 :=
  ext fun z ↦ mul_zero (f z)

/-- **The `q`-expansion of a product** of a form of half-integral weight and an integral-weight
modular form on a group `Γ ∋ T` is the product of their `q`-expansions. -/
theorem qExpansion_mulModularForm (hT : ModularGroup.T ∈ Γ) (f : HalfIntegralForm k Γ)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    qExpansion 1 (mulModularForm hΓ hχ f g) = qExpansion 1 f * qExpansion 1 g := by
  have h1 := (Γ.map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
  rw [Subgroup.strictWidthInfty_eq_one_of_T_mem hT] at h1
  rw [coe_mulModularForm]
  exact qExpansion_mul (f.analyticAt_cuspFunction_zero hT)
    (ModularFormClass.analyticAt_cuspFunction_zero g one_pos h1)

/-! ### Nebentypus -/

variable {N : ℕ} [NeZero N]

/-- **The nebentypus of a product.** For `4 ∣ N`, the product of `f ∈ M_{k+1/2}(N, χ)` and
`g ∈ M_l(Γ₁(N), ξ)` lies in `M_{k+l+1/2}(N, χ ξ χ₄^l)`, where `χ₄` is lifted to level `N`. -/
theorem mulModularForm_mem_charSpace (hN : 4 ∣ N) {χ ξ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) l}
    (hg : g ∈ modFormCharSpace l (MulChar.equivToUnitHom ξ)) :
    mulModularForm ((Gamma1_le_Gamma1_of_dvd hN).trans (Gamma1_le_Gamma0 4))
      (fun _ hγ ↦ χ₄_pow_eq_one_of_le_Gamma1 (Gamma1_le_Gamma1_of_dvd hN) hγ) f g ∈
      charSpace hN (k + l) (χ * ξ *
        DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ l) := by
  refine (mem_charSpace_iff_nebentypus hN).mpr fun γ hγ z ↦ ?_
  have hγ₀ : γ ∈ Gamma0 4 := Gamma0_le_Gamma0_of_dvd hN hγ
  have hgγ (z : ℍ) : g (γ • z) = ξ (γ 1 1) * denom γ z ^ l * g z := by
    -- the slash action of `γ : SL(2, ℤ)` is by definition that of its image `mapGL ℝ γ`
    have h := congr_fun ((SL_slash (f := ⇑g) (k := l) γ).trans
      ((mem_modFormCharSpace_iff_nebentypus _ _ g).mp hg ⟨γ, hγ⟩)) z
    rw [SL_slash_apply, zpow_neg, zpow_natCast,
      mul_inv_eq_iff_eq_mul₀ (pow_ne_zero l (denom_ne_zero γ z))] at h
    simp only [h, Pi.smul_apply, smul_eq_mul, MulChar.coe_equivToUnitHom,
      MonoidHom.coe_toHomUnits, Gamma0Map_apply]
    ring
  rw [MulChar.mul_apply, MulChar.mul_apply,
    DirichletCharacter.changeLevel_ringHomComp_pow_intCast_apply hN _ l
      (isCoprime_apply_one_one_of_mem_Gamma0 hγ)]
  exact mul_apply_smul_of_mem_Gamma0 hγ₀ ((mem_charSpace_iff_nebentypus hN).mp hf γ hγ)
    hgγ z

end HalfIntegralForm

end TauCeti
