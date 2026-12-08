/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.MulModularForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cusp forms with nebentypus and multiplication by `θ` in half-integral weight

Let `4 ∣ N`, let `θ(z) = jacobiTheta (2 * z)` and `j(γ, z) = θ(γ z) / θ(z)`. The cusp forms of
weight `k + 1/2` with nebentypus `χ` are

  `S_{k+1/2}(N, χ) = S_{k+1/2}(Γ₁(N)) ∩ M_{k+1/2}(N, χ)`

(`TauCeti.HalfIntegralForm.cuspCharSpace`). The slash operator by `g ∈ Γ₀(4)` carries the cusp
quotient of `f` at `A` to that of `f ∣ g` at `g⁻¹ A`, so it preserves vanishing at the cusps; in
particular every diamond operator `⟨d⟩` preserves the cusp forms on `Γ₁(N)`. Since the diamond
operators are the representation of a finite abelian group, the cusp forms on `Γ₁(N)` are then the
direct sum of the spaces `S_{k+1/2}(N, χ)`, and `S_{k+1/2}(N, χ) = 0` for odd `χ`.

**Multiplication by `θ`.** For `f ∈ M_{k+1/2}(N, χ)` and `g ∈ M_{l+1/2}(N, ξ)` and
`γ = (a b; c d) ∈ Γ₀(N)`, the laws `f(γ z) = χ(d) j(γ, z)^{2k+1} f(z)`,
`g(γ z) = ξ(d) j(γ, z)^{2l+1} g(z)` and the square law `j(γ, z)² = χ₄(d) (c z + d)` give

  `(f g) ∣[k+l+1] γ = χ(d) ξ(d) χ₄(d)^{k+l+1} f g`,

so `f g` has integral weight `k + l + 1` and nebentypus `χ ξ χ₄^{k+l+1}`, with `χ₄` lifted to
level `N`. Since `θ ∈ M_{1/2}(N, 1)`, multiplication by `θ` carries `M_{k+1/2}(N, χ)` into the
integral-weight nebentypus space `M_{k+1}(Γ₁(N), χ χ₄^{k+1})` (`TauCeti.modFormCharSpace`), and
`S_{k+1/2}(N, χ)` into `S_{k+1}(Γ₁(N), χ χ₄^{k+1})` (`TauCeti.cuspFormCharSpace`). This is the
injection through which dimensions in half-integral weight are bounded by dimensions in integral
weight. Finally, multiplying a cusp form by an integral-weight modular form gives a cusp form, with
the nebentypus of `TauCeti.HalfIntegralForm.mulModularForm_mem_charSpace`.

## Main definitions

* `TauCeti.HalfIntegralForm.cuspCharSpace hN k χ`: the space `S_{k+1/2}(N, χ)`.
* `TauCeti.HalfIntegralForm.mulThetaGamma1 hN`: multiplication by `θ`, a linear map from forms of
  weight `k + 1/2` on `Γ₁(N)` to modular forms of weight `k + 1` on `Γ₁(N)`.

## Main results

* `TauCeti.HalfIntegralForm.ZeroAtCusps.thetaSlash`,
  `TauCeti.HalfIntegralForm.IsCuspForm.diamondOp`: slashing by `g ∈ Γ₀(4)`, and in particular
  the diamond operators, preserve cusp forms.
* `TauCeti.HalfIntegralForm.iSup_cuspCharSpace_eq_cuspSpace`,
  `TauCeti.HalfIntegralForm.iSupIndep_cuspCharSpace`: the cusp forms on `Γ₁(N)` are the direct sum
  of the spaces `S_{k+1/2}(N, χ)`.
* `TauCeti.HalfIntegralForm.cuspCharSpace_eq_bot_of_odd`: `S_{k+1/2}(N, χ) = 0` for odd `χ`.
* `TauCeti.HalfIntegralForm.coe_mul_mem_functionCharSpace`: the product of forms with nebentypus
  `χ` and `ξ` transforms in weight `k + l + 1` with nebentypus `χ ξ χ₄^{k+l+1}`.
* `TauCeti.HalfIntegralForm.mulThetaGamma1_mem_modFormCharSpace`,
  `TauCeti.HalfIntegralForm.exists_mem_cuspFormCharSpace_mulThetaGamma1`: multiplication by `θ`
  maps `M_{k+1/2}(N, χ)` into `M_{k+1}(Γ₁(N), χ χ₄^{k+1})` and `S_{k+1/2}(N, χ)` into
  `S_{k+1}(Γ₁(N), χ χ₄^{k+1})`.
* `TauCeti.HalfIntegralForm.IsCuspForm.mulModularForm`,
  `TauCeti.HalfIntegralForm.mulModularForm_mem_cuspCharSpace`: products of cusp forms with
  integral-weight modular forms are cusp forms, with the product nebentypus.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §§1–3.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace TauCeti

namespace HalfIntegralForm

variable {k l : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)} {N : ℕ}

/-! ### Slashing preserves cusp forms -/

/-- **Slashing by `g ∈ Γ₀(4)` preserves vanishing at the cusps**: the cusp quotient of `f ∣ g`
at `A ∈ SL(2, ℤ)` is that of `f` at `g A` (`TauCeti.HalfIntegralForm.norm_thetaSlash_smul_div`). -/
theorem ZeroAtCusps.thetaSlash {f : ℍ → ℂ} (hf : ZeroAtCusps k f) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 4) : ZeroAtCusps k (thetaSlash k g f) := zeroAtCusps_iff.mpr fun A ↦ by
  simpa only [norm_thetaSlash_smul_div hg] using zeroAtCusps_iff.mp hf (g * A)

/-- Translation by `g ∈ Γ₀(4)` carries cusp forms on `Γ` to cusp forms on `Γ'`. -/
theorem IsCuspForm.translate {g : SL(2, ℤ)} (hg : g ∈ Gamma0 4)
    (hΓ : ∀ δ ∈ Γ', g * δ * g⁻¹ ∈ Γ) {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    IsCuspForm (translate hg hΓ f) := by
  rw [isCuspForm_iff, coe_translate]
  exact hf.zeroAtCusps.thetaSlash hg

/-- **The diamond operators preserve cusp forms.** -/
theorem IsCuspForm.diamondOp (hN : 4 ∣ N) (d : (ZMod N)ˣ) {f : HalfIntegralForm k (Gamma1 N)}
    (hf : IsCuspForm f) : IsCuspForm (diamondOp hN k d f) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  rw [isCuspForm_iff, coe_diamondOp hN g hg]
  exact hf.zeroAtCusps.thetaSlash (Gamma0_le_Gamma0_of_dvd hN g.property)

/-- A form on `Γ₁(N)` is a cusp form exactly when its image under a diamond operator is, since
`⟨d⁻¹⟩` inverts `⟨d⟩`. -/
@[simp]
theorem isCuspForm_diamondOp_iff (hN : 4 ∣ N) (d : (ZMod N)ˣ)
    {f : HalfIntegralForm k (Gamma1 N)} : IsCuspForm (diamondOp hN k d f) ↔ IsCuspForm f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diamondOp hN d⟩
  have hinv : diamondOp hN k d⁻¹ (diamondOp hN k d f) = f := by
    rw [← LinearMap.comp_apply, ← diamondOp_mul, inv_mul_cancel, diamondOp_one, LinearMap.id_apply]
  rw [← hinv]
  exact h.diamondOp hN d⁻¹

/-! ### The spaces `S_{k+1/2}(N, χ)` -/

/-- **The cusp forms with nebentypus** `S_{k+1/2}(N, χ)` for `4 ∣ N` and a Dirichlet character `χ`
modulo `N`: the cusp forms of weight `k + 1/2` on `Γ₁(N)` that lie in `M_{k+1/2}(N, χ)`. -/
noncomputable def cuspCharSpace (hN : 4 ∣ N) (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Submodule ℂ (HalfIntegralForm k (Gamma1 N)) :=
  cuspSpace k (Gamma1 N) ⊓ charSpace hN k χ

/-- `TauCeti.HalfIntegralForm.cuspCharSpace` is the intersection of the cusp forms with the
nebentypus space. -/
theorem cuspCharSpace_def (hN : 4 ∣ N) (χ : DirichletCharacter ℂ N) :
    cuspCharSpace hN k χ = cuspSpace k (Gamma1 N) ⊓ charSpace hN k χ :=
  (rfl)

/-- Membership in `S_{k+1/2}(N, χ)`: a cusp form in `M_{k+1/2}(N, χ)`. -/
@[simp]
theorem mem_cuspCharSpace (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} :
    f ∈ cuspCharSpace hN k χ ↔ IsCuspForm f ∧ f ∈ charSpace hN k χ := by
  rw [cuspCharSpace_def, Submodule.mem_inf, mem_cuspSpace]

/-- **Odd characters give the zero space**: `S_{k+1/2}(N, χ) = 0` when `χ(-1) = -1`. -/
theorem cuspCharSpace_eq_bot_of_odd (hN : 4 ∣ N) {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) :
    cuspCharSpace hN k χ = ⊥ := by
  rw [cuspCharSpace_def, charSpace_eq_bot_of_odd hN hχ, inf_bot_eq]

/-- **The spaces `S_{k+1/2}(N, χ)` span the cusp forms**: every cusp form of weight `k + 1/2` on
`Γ₁(N)` is a sum of cusp forms with characters, because the diamond operators preserve the cusp
forms. -/
theorem iSup_cuspCharSpace_eq_cuspSpace (hN : 4 ∣ N) :
    ⨆ χ : DirichletCharacter ℂ N, cuspCharSpace hN k χ = cuspSpace k (Gamma1 N) := by
  have : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero (Monoid.exponent (ZMod N)ˣ : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  have h := iSup_inf_iInf_eigenspace_unitHom_of_invariant_of_commGroup (ρ := diamondOpHom hN k)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (cuspSpace k (Gamma1 N))
    fun d _ hf ↦ by
      rw [diamondOpHom_apply, mem_cuspSpace]
      exact (mem_cuspSpace.mp hf).diamondOp hN d
  rw [← h]
  exact MulChar.equivToUnitHom.iSup_congr fun χ ↦ by
    simp only [cuspCharSpace_def, charSpace_def, MulChar.coe_equivToUnitHom]

/-- **The spaces `S_{k+1/2}(N, χ)` are independent.** -/
theorem iSupIndep_cuspCharSpace (hN : 4 ∣ N) : iSupIndep (cuspCharSpace (k := k) hN) :=
  (iSupIndep_charSpace hN).mono fun χ ↦ by
    rw [cuspCharSpace_def]
    exact inf_le_right

/-! ### The nebentypus of products -/

/-- **The nebentypus of a product.** For `4 ∣ N`, `f ∈ M_{k+1/2}(N, χ)` and
`g ∈ M_{l+1/2}(N, ξ)`, the product `f g` transforms under `Γ₀(N)` in integral weight `k + l + 1`
with the character `χ ξ χ₄^{k+l+1}`, where `χ₄` is lifted to level `N`. -/
theorem coe_mul_mem_functionCharSpace (hN : 4 ∣ N) {χ ξ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ)
    {g : HalfIntegralForm l (Gamma1 N)} (hg : g ∈ charSpace hN l ξ) :
    ⇑f * ⇑g ∈ functionCharSpace (k + l + 1) (MulChar.equivToUnitHom (χ * ξ *
      DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^
        (k + l + 1))) := by
  refine (mem_functionCharSpace_iff _ _ _).mpr fun γ ↦ ?_
  have h := mul_slash_of_apply_smul (Gamma0_le_Gamma0_of_dvd hN γ.property)
    ((mem_charSpace_iff_nebentypus hN).mp hf γ γ.property)
    ((mem_charSpace_iff_nebentypus hN).mp hg γ γ.property)
  -- the slash action of `γ : SL(2, ℤ)` is by definition that of its image `mapGL ℝ γ`
  refine (SL_slash (f := ⇑f * ⇑g) (k := k + l + 1) γ).symm.trans (h.trans ?_)
  congr 1
  simp only [MulChar.coe_equivToUnitHom, MonoidHom.coe_toHomUnits, Gamma0Map_apply,
    MulChar.mul_apply, changeLevel_χ₄_pow_apply hN _ γ.property]

/-! ### Multiplication by `θ` at level `N` -/

/-- For `4 ∣ N`, the group `Γ₁(N) ∩ Γ₁(4)` on which `TauCeti.HalfIntegralForm.mulTheta` lands
contains `Γ₁(N)`. -/
private theorem map_Gamma1_le_map_inf_Gamma1_four (hN : 4 ∣ N) :
    (Gamma1 N).map (mapGL ℝ) ≤ (Gamma1 N ⊓ Gamma1 4 : Subgroup SL(2, ℤ)).map (mapGL ℝ) :=
  Subgroup.map_mono (le_inf le_rfl (Gamma1_le_Gamma1_of_dvd hN))

/-- **Multiplication by `θ` at level `N`**, for `4 ∣ N`: the injective linear map `f ↦ f θ` from
forms of weight `k + 1/2` on `Γ₁(N)` to modular forms of weight `k + 1` on `Γ₁(N)`. It is
`TauCeti.HalfIntegralForm.mulTheta`, whose target group `Γ₁(N) ∩ Γ₁(4)` is `Γ₁(N)`. -/
noncomputable def mulThetaGamma1 (hN : 4 ∣ N) :
    HalfIntegralForm k (Gamma1 N) →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) (k + 1) :=
  (ModularForm.restrictₗ (k + 1 : ℤ) ℂ (map_Gamma1_le_map_inf_Gamma1_four hN)).comp mulTheta

/-- The values of `TauCeti.HalfIntegralForm.mulThetaGamma1`: `(f θ)(z) = f(z) θ(z)`. -/
@[simp]
theorem mulThetaGamma1_apply (hN : 4 ∣ N) (f : HalfIntegralForm k (Gamma1 N)) (z : ℍ) :
    mulThetaGamma1 hN f z = f z * jacobiTheta (2 * (z : ℂ)) := by
  simp [mulThetaGamma1]

/-- **Multiplication by `θ` at level `N` is injective**, since `θ` has no zero on `ℍ`. -/
theorem mulThetaGamma1_injective (hN : 4 ∣ N) :
    Function.Injective (mulThetaGamma1 (k := k) hN) :=
  (ModularForm.restrictₗ_injective (k + 1 : ℤ) ℂ (map_Gamma1_le_map_inf_Gamma1_four hN)).comp
    mulTheta_injective

/-- **Multiplication by `θ` and nebentypus.** For `4 ∣ N` and `f ∈ M_{k+1/2}(N, χ)`, the product
`f θ` lies in the integral-weight nebentypus space `M_{k+1}(Γ₁(N), χ χ₄^{k+1})`. -/
theorem mulThetaGamma1_mem_modFormCharSpace (hN : 4 ∣ N)
    {χ : DirichletCharacter ℂ N} {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ charSpace hN k χ) :
    mulThetaGamma1 hN f ∈ modFormCharSpace (k + 1) (MulChar.equivToUnitHom (χ *
      DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ (k + 1))) := by
  have e : ⇑(mulThetaGamma1 hN f) = ⇑f * ⇑(thetaPow 0 : HalfIntegralForm 0 (Gamma1 N)) :=
    funext fun z ↦ by simp
  have h := coe_mul_mem_functionCharSpace hN hf (thetaPow_mem_charSpace_one (k := 0) hN)
  simp only [mul_one, Nat.cast_zero, add_zero] at h
  rwa [← coe_mem_functionCharSpace_iff, e]

/-- Multiplication by `θ` at level `N` sends cusp forms to cusp forms. -/
theorem IsCuspForm.mulThetaGamma1 (hN : 4 ∣ N) {f : HalfIntegralForm k (Gamma1 N)}
    (hf : IsCuspForm f) : ModularForm.IsCuspForm (HalfIntegralForm.mulThetaGamma1 hN f) := by
  obtain ⟨F, hF⟩ := hf.mulTheta
  exact ⟨CuspForm.restrict (map_Gamma1_le_map_inf_Gamma1_four hN) F,
    ModularForm.ext fun z ↦ by simpa using DFunLike.congr_fun hF z⟩

/-- **Multiplication by `θ` on cusp forms with nebentypus.** For `4 ∣ N` and
`f ∈ S_{k+1/2}(N, χ)`, the product `f θ` is a cusp form in the integral-weight nebentypus space
`S_{k+1}(Γ₁(N), χ χ₄^{k+1})`. -/
theorem exists_mem_cuspFormCharSpace_mulThetaGamma1 (hN : 4 ∣ N)
    {χ : DirichletCharacter ℂ N} {f : HalfIntegralForm k (Gamma1 N)}
    (hf : f ∈ cuspCharSpace hN k χ) :
    ∃ F ∈ cuspFormCharSpace (k + 1) (MulChar.equivToUnitHom (χ *
      DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ (k + 1))),
      CuspForm.toModularFormₗ F = mulThetaGamma1 hN f := by
  obtain ⟨hcusp, hχ⟩ := (mem_cuspCharSpace hN).mp hf
  obtain ⟨F, hF⟩ := hcusp.mulThetaGamma1 hN
  refine ⟨F, ?_, hF⟩
  have e : ⇑F = ⇑(mulThetaGamma1 hN f) :=
    funext fun z ↦ by rw [← hF, CuspForm.toModularFormₗ_apply]
  rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, e, coe_mem_functionCharSpace_iff]
  exact mulThetaGamma1_mem_modFormCharSpace hN hχ

/-! ### Products of cusp forms with integral-weight modular forms -/

/-- **Products with a function vanishing at the cusps.** If `f` vanishes at every cusp in weight
`k + 1/2` and `g` is a modular form of weight `l` on a finite-index `Γ`, then `f g` vanishes at
every cusp in weight `k + l + 1/2`. -/
theorem ZeroAtCusps.mul_modularForm [Γ.FiniteIndex] {f : ℍ → ℂ} (hf : ZeroAtCusps k f)
    (g : ModularForm (Γ.map (mapGL ℝ)) l) : ZeroAtCusps (k + l) (f * ⇑g) :=
    zeroAtCusps_iff.mpr fun A ↦ by
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
  simp_rw [norm_mul_apply_smul_div]
  exact (zeroAtCusps_iff.mp hf A).mul_boundedAtFilter
    (ModularFormClass.bdd_at_infty_slash g A).norm_left

/-- **The product of a cusp form and an integral-weight modular form is a cusp form.** -/
theorem IsCuspForm.mulModularForm [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma0 4)
    (hχ : ∀ γ ∈ Γ, ZMod.χ₄ (γ 1 1 : ZMod 4) ^ l = 1) {f : HalfIntegralForm k Γ}
    (hf : IsCuspForm f) (g : ModularForm (Γ.map (mapGL ℝ)) l) :
    IsCuspForm (mulModularForm hΓ hχ f g) := by
  rw [isCuspForm_iff, coe_mulModularForm]
  exact hf.zeroAtCusps.mul_modularForm g

/-- **The nebentypus of the product of a cusp form and a modular form.** For `4 ∣ N`, the product
of `f ∈ S_{k+1/2}(N, χ)` and `g ∈ M_l(Γ₁(N), ξ)` lies in `S_{k+l+1/2}(N, χ ξ χ₄^l)`, where `χ₄`
is lifted to level `N`. -/
theorem mulModularForm_mem_cuspCharSpace [NeZero N] (hN : 4 ∣ N) {χ ξ : DirichletCharacter ℂ N}
    {f : HalfIntegralForm k (Gamma1 N)} (hf : f ∈ cuspCharSpace hN k χ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) l}
    (hg : g ∈ modFormCharSpace l (MulChar.equivToUnitHom ξ)) :
    mulModularForm ((Gamma1_le_Gamma1_of_dvd hN).trans (Gamma1_le_Gamma0 4))
      (fun _ hγ ↦ χ₄_pow_eq_one_of_le_Gamma1 (Gamma1_le_Gamma1_of_dvd hN) hγ) f g ∈
      cuspCharSpace hN (k + l) (χ * ξ *
        DirichletCharacter.changeLevel hN (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ^ l) := by
  obtain ⟨hcusp, hχ⟩ := (mem_cuspCharSpace hN).mp hf
  exact (mem_cuspCharSpace hN).mpr
    ⟨hcusp.mulModularForm _ _ g, mulModularForm_mem_charSpace hN hχ hg⟩

end HalfIntegralForm

end TauCeti
