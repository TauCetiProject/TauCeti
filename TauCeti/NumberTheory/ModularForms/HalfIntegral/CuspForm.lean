/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.QExpansion
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Cusp forms of half-integral weight

A form `f` of weight `k + 1/2` on `Γ` is a *cusp form* when it vanishes at every cusp: for every
`A = (a b; c d) ∈ SL(2, ℤ)`, the quotient `|f(A z)| / |c z + d|^{(2k+1)/2}` tends to `0` as
`Im z → ∞`. This is the cusp condition of `TauCeti.HalfIntegralForm` with boundedness replaced by
vanishing, and like it needs no choice of square root. The cusp forms form a submodule
`TauCeti.HalfIntegralForm.cuspSpace k Γ`.

The cusp quotients of a product of forms of weights `k + 1/2` and `l + 1/2` are the products of
their cusp quotients, so the integral-weight product `TauCeti.HalfIntegralForm.mul` of a cusp form
with any form is a cusp form of weight `k + l + 1` on `Γ ∩ Γ₁(4)`; in particular so is its product
`f θ` with `θ(z) = jacobiTheta (2 z)`. The form `θ^{2k+1}` is never a cusp form, as it tends to
`1` at `i∞`.

**Decay of cusp forms.** For `Γ` of finite index and `f` a cusp form of weight `k + 1/2`, the
function `|f(z)| Im(z)^{(2k+1)/4}` is bounded on `ℍ`. The square `f²` is a cusp form of integral
weight `2k + 1` on the finite-index group `Γ ∩ Γ₁(4)`, to which Hecke's bound
`|f(z)|² Im(z)^{(2k+1)/2} ≤ C` (Mathlib's `CuspFormClass.exists_bound`) applies. Integrating
over the horizontal line at height `1/n` then gives, when `T ∈ Γ`, the **trivial bound**
`a(n) = O(n^{(2k+1)/4})` for the Fourier coefficients; this is the argument of Mathlib's
`CuspFormClass.qExpansion_isBigO`, run on the half-integral-weight form directly.

## Main definitions

* `TauCeti.HalfIntegralForm.ZeroAtCusps k f`: the function `f` vanishes at every cusp in weight
  `k + 1/2`.
* `TauCeti.HalfIntegralForm.IsCuspForm f`: the form `f` is a cusp form.
* `TauCeti.HalfIntegralForm.cuspSpace k Γ`: the submodule of cusp forms.

## Main results

* `TauCeti.HalfIntegralForm.IsCuspForm.coeff_zero`: for `T ∈ Γ`, a cusp form has constant
  coefficient `0`.
* `TauCeti.HalfIntegralForm.not_isCuspForm_thetaPow`: `θ^{2k+1}` is not a cusp form.
* `TauCeti.HalfIntegralForm.IsCuspForm.mul_right`, `TauCeti.HalfIntegralForm.IsCuspForm.mulTheta`:
  products with cusp forms are integral-weight cusp forms.
* `TauCeti.HalfIntegralForm.IsCuspForm.exists_bound`: the decay
  `|f(z)| ≤ C Im(z)^{-(2k+1)/4}` on a finite-index group.
* `TauCeti.HalfIntegralForm.IsCuspForm.coeff_isBigO`: the trivial bound
  `a(n) = O(n^{(2k+1)/4})` on a finite-index group containing `T`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1.
-/

public section

open Complex Filter Asymptotics CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups ModularForm Manifold

namespace TauCeti

namespace HalfIntegralForm

/-! ### Vanishing at the cusps -/

/-- **Vanishing at every cusp in weight `k + 1/2`**: for every `A = (a b; c d) ∈ SL(2, ℤ)`, the
function `z ↦ |f(A z)| / |c z + d|^{(2k+1)/2}` tends to `0` as `Im z → ∞`. -/
def ZeroAtCusps (k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ A : SL(2, ℤ), IsZeroAtImInfty fun z : ℍ ↦
    ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)

variable {k l : ℕ} {f g : ℍ → ℂ}

/-- The defining condition of `TauCeti.HalfIntegralForm.ZeroAtCusps`. -/
theorem zeroAtCusps_iff : ZeroAtCusps k f ↔ ∀ A : SL(2, ℤ), IsZeroAtImInfty fun z : ℍ ↦
    ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) :=
  (Iff.rfl)

/-- A function vanishing at every cusp satisfies the cusp condition. -/
theorem ZeroAtCusps.boundedAtCusps (hf : ZeroAtCusps k f) : BoundedAtCusps k f :=
  boundedAtCusps_iff.mpr fun A ↦ (hf A).isBoundedAtImInfty

/-- The zero function vanishes at every cusp. -/
theorem zeroAtCusps_zero : ZeroAtCusps k 0 := fun _ ↦ by
  simp only [Pi.zero_apply, norm_zero, zero_div]
  exact zero_zeroAtFilter _

/-- Vanishing at every cusp is stable under addition. -/
theorem ZeroAtCusps.add (hf : ZeroAtCusps k f) (hg : ZeroAtCusps k g) :
    ZeroAtCusps k (f + g) := fun A ↦
  squeeze_zero (fun _ ↦ by positivity)
    (fun z ↦ by
      rw [Pi.add_apply, Pi.add_apply, ← add_div]
      gcongr
      exact norm_add_le _ _)
    ((hf A).add (hg A))

/-- Vanishing at every cusp is stable under multiplication by a complex constant. -/
theorem ZeroAtCusps.const_smul (hf : ZeroAtCusps k f) (c : ℂ) : ZeroAtCusps k (c • f) :=
  fun A ↦ by
    have h : (fun z : ℍ ↦ ‖(c • f) (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)) =
        ‖c‖ • fun z : ℍ ↦ ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
      ext z
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, smul_eq_mul, mul_div_assoc]
    rw [IsZeroAtImInfty, h]
    exact (hf A).smul ‖c‖

/-- Vanishing at every cusp is stable under negation. -/
theorem ZeroAtCusps.neg (hf : ZeroAtCusps k f) : ZeroAtCusps k (-f) := by
  simpa using hf.const_smul (-1)

/-- **Products with a function vanishing at the cusps.** If `f` vanishes at every cusp in weight
`k + 1/2` and `g` satisfies the cusp condition in weight `l + 1/2`, then every
`SL(2, ℤ)`-translate of `f g` in weight `k + l + 1` vanishes at `i∞`. -/
theorem ZeroAtCusps.isZeroAtImInfty_mul_slash (hf : ZeroAtCusps k f) (hg : BoundedAtCusps l g)
    (A : SL(2, ℤ)) : IsZeroAtImInfty ((f * g) ∣[(k + l + 1 : ℤ)] A) := by
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_mul_slash_apply k l]
  exact (hf A).mul_boundedAtFilter (boundedAtCusps_iff.mp hg A)

/-! ### Cusp forms -/

variable {Γ Γ' : Subgroup SL(2, ℤ)}

/-- **Cusp forms of weight `k + 1/2`**: a form vanishing at every cusp
(`TauCeti.HalfIntegralForm.ZeroAtCusps`). -/
def IsCuspForm (f : HalfIntegralForm k Γ) : Prop :=
  ZeroAtCusps k f

/-- The defining condition of `TauCeti.HalfIntegralForm.IsCuspForm`. -/
theorem isCuspForm_iff {f : HalfIntegralForm k Γ} : IsCuspForm f ↔ ZeroAtCusps k f :=
  (Iff.rfl)

/-- **The space of cusp forms** of weight `k + 1/2` on `Γ`, as a submodule of
`TauCeti.HalfIntegralForm k Γ`. -/
def cuspSpace (k : ℕ) (Γ : Subgroup SL(2, ℤ)) : Submodule ℂ (HalfIntegralForm k Γ) where
  carrier := {f | IsCuspForm f}
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, isCuspForm_iff, FunLike.coe_add]
    exact ZeroAtCusps.add hf hg
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isCuspForm_iff, FunLike.coe_zero]
    exact zeroAtCusps_zero
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq, isCuspForm_iff, FunLike.coe_smul]
    exact ZeroAtCusps.const_smul hf c

/-- Membership in `TauCeti.HalfIntegralForm.cuspSpace`. -/
@[simp]
theorem mem_cuspSpace {f : HalfIntegralForm k Γ} : f ∈ cuspSpace k Γ ↔ IsCuspForm f :=
  (Iff.rfl)

/-- A cusp form vanishes at every cusp. -/
theorem IsCuspForm.zeroAtCusps {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    ZeroAtCusps k f :=
  hf

/-- A cusp form vanishes at `i∞`: this is the vanishing condition at `A = 1`. -/
theorem IsCuspForm.isZeroAtImInfty {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    IsZeroAtImInfty f := by
  have h : IsZeroAtImInfty fun z ↦ ‖f z‖ := by simpa using hf 1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h

/-- Restriction to a subgroup neither creates nor destroys cusp forms. -/
@[simp]
theorem isCuspForm_restrict_iff (h : Γ' ≤ Γ) {f : HalfIntegralForm k Γ} :
    IsCuspForm (restrict h f) ↔ IsCuspForm f := by
  rw [isCuspForm_iff, isCuspForm_iff, coe_restrict]

/-- The cusp forms on `Γ` are exactly the forms whose restriction to `Γ' ≤ Γ` is a cusp form. -/
theorem comap_restrict_cuspSpace (h : Γ' ≤ Γ) :
    (cuspSpace k Γ').comap (restrict h) = cuspSpace k Γ :=
  Submodule.ext fun _ ↦ isCuspForm_restrict_iff h

/-- **The constant coefficient of a cusp form vanishes** when `T ∈ Γ`: the form tends both to
`a(0)` and to `0` at `i∞`. -/
theorem IsCuspForm.coeff_zero {f : HalfIntegralForm k Γ} (hf : IsCuspForm f)
    (hT : ModularGroup.T ∈ Γ) : coeff f 0 = 0 :=
  tendsto_nhds_unique (f.tendsto_atImInfty hT) hf.isZeroAtImInfty

/-- **`θ^{2k+1}` is not a cusp form**: `θ(z) = jacobiTheta (2 z)` tends to `1` at `i∞`. -/
theorem not_isCuspForm_thetaPow (k : ℕ) : ¬IsCuspForm (thetaPow k : HalfIntegralForm k Γ) := by
  intro h
  have him : Tendsto (fun z : ℍ ↦ 2 * (z : ℂ)) atImInfty (comap Complex.im atTop) :=
    tendsto_comap_iff.mpr <| ((tendsto_comap.const_mul_atTop two_pos).comp
      tendsto_coe_atImInfty).congr fun z ↦ by simp
  have hθ : Tendsto (thetaPow k : HalfIntegralForm k Γ) atImInfty (𝓝 1) := by
    rw [show ⇑(thetaPow k : HalfIntegralForm k Γ) = _ from funext (thetaPow_apply k)]
    simpa using (tendsto_jacobiTheta_comap_im_atTop.comp him).pow (2 * k + 1)
  exact one_ne_zero (tendsto_nhds_unique hθ h.isZeroAtImInfty)

/-! ### Products with cusp forms -/

/-- An integral-weight modular form on `Γ ∩ Γ₁(4)` that is pointwise the product of a function
vanishing at every cusp in weight `k + 1/2` and one satisfying the cusp condition in weight
`l + 1/2` is a cusp form. -/
private theorem isCuspForm_of_coe_eq_mul {w : ℤ}
    (F : ModularForm (Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) w) {f g : ℍ → ℂ}
    (hf : ZeroAtCusps k f) (hg : BoundedAtCusps l g) (hw : w = k + l + 1) (hF : ⇑F = f * g) :
    ModularForm.IsCuspForm F := by
  subst hw
  exact (ModularForm.isCuspForm_iff F).mpr fun hc ↦
    (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
      fun A _ ↦ hF ▸ hf.isZeroAtImInfty_mul_slash hg A

/-- **The product of a cusp form with a form is a cusp form**: for a cusp form `f` of weight
`k + 1/2` and a form `g` of weight `l + 1/2` on `Γ`, the product `f g` is a cusp form of weight
`k + l + 1` on `Γ ∩ Γ₁(4)`. -/
theorem IsCuspForm.mul_right {f : HalfIntegralForm k Γ} (hf : IsCuspForm f)
    (g : HalfIntegralForm l Γ) : ModularForm.IsCuspForm (f.mul g) :=
  isCuspForm_of_coe_eq_mul _ hf.zeroAtCusps g.bdd (by ring) (coe_mul f g)

/-- **The product of a form with a cusp form is a cusp form**: for a form `f` of weight `k + 1/2`
and a cusp form `g` of weight `l + 1/2` on `Γ`, the product `f g` is a cusp form of weight
`k + l + 1` on `Γ ∩ Γ₁(4)`. -/
theorem IsCuspForm.mul_left {g : HalfIntegralForm l Γ} (hg : IsCuspForm g)
    (f : HalfIntegralForm k Γ) : ModularForm.IsCuspForm (f.mul g) :=
  isCuspForm_of_coe_eq_mul _ hg.zeroAtCusps f.bdd (by ring)
    (by rw [coe_mul, mul_comm])

/-- **Multiplication by `θ` sends cusp forms to cusp forms**: for a cusp form `f` of weight
`k + 1/2` on `Γ`, the product `f θ` is a cusp form of weight `k + 1` on `Γ ∩ Γ₁(4)`. -/
theorem IsCuspForm.mulTheta {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    ModularForm.IsCuspForm (HalfIntegralForm.mulTheta f) :=
  isCuspForm_of_coe_eq_mul _ hf.zeroAtCusps (thetaPow 0 : HalfIntegralForm 0 Γ).bdd
    (by push_cast; ring) (funext fun z ↦ by simp)

/-! ### Decay and the trivial coefficient bound -/

/-- **Decay of cusp forms.** On a subgroup `Γ` of finite index in `SL(2, ℤ)`, a cusp form `f` of
weight `k + 1/2` satisfies `|f(z)| ≤ C Im(z)^{-(2k+1)/4}` on all of `ℍ`; that is,
`|f(z)| Im(z)^{(2k+1)/4}` is bounded. -/
theorem IsCuspForm.exists_bound [Γ.FiniteIndex] {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    ∃ C, ∀ z : ℍ, ‖f z‖ ≤ C / z.im ^ ((2 * k + 1 : ℝ) / 4) := by
  -- `f²` is an integral-weight cusp form of weight `2k + 1` on the finite-index `Γ ∩ Γ₁(4)`.
  obtain ⟨F, hF⟩ := hf.mul_right f
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound F
  refine ⟨√C, fun z ↦ ?_⟩
  have hsq : (z.im ^ ((2 * k + 1 : ℝ) / 4)) ^ 2 = z.im ^ ((k + k + 1 : ℤ) / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul z.im_pos.le]
    congr 1
    push_cast
    ring
  have hFz : F z = f z * f z := by
    rw [← CuspForm.toModularFormₗ_apply, hF, mul_apply]
  -- the squared bound `‖f z‖² Im(z)^{(2k+1)/2} ≤ C` is the bound on `F = f²`
  have hbd : (‖f z‖ * z.im ^ ((2 * k + 1 : ℝ) / 4)) ^ 2 ≤ C := by
    have hpos : 0 < z.im ^ ((k + k + 1 : ℤ) / 2 : ℝ) := Real.rpow_pos_of_pos z.im_pos _
    have h := hC z
    rw [hFz, norm_mul, le_div_iff₀ hpos] at h
    simpa only [mul_pow, hsq, ← sq] using h
  rw [le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos _)]
  exact Real.le_sqrt_of_sq_le hbd

/-- **Coefficient bound from a growth bound.** If `f : ℍ → ℂ` has period `h > 0`, is holomorphic and
bounded at `i∞`, and satisfies `|f(z)| ≤ C / Im(z)^e`, then the coefficients of its `q`-expansion
are `O(n^e)`: integrate over the horizontal line at height `1/n`. This is the estimate of Mathlib's
`qExpansion_coeff_isBigO_of_norm_isBigO`, which needs no modularity. -/
private theorem qExpansion_coeff_isBigO_of_norm_le {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    {C e : ℝ} (hC : ∀ z : ℍ, ‖f z‖ ≤ C / z.im ^ e) :
    (fun n : ℕ ↦ (qExpansion h f).coeff n) =O[atTop] fun n ↦ (n : ℝ) ^ e := by
  refine IsBigO.of_bound (Real.exp (2 * π / h) * C) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- the coefficient is the integral over the horizontal line at height `1/n`
  rw [qExpansion_coeff_eq_intervalIntegral hh hfper hfhol hfbdd n (inv_pos.mpr hn'),
    norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _), norm_div, norm_one, norm_real,
    Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (2 * π / h) * (C * (n : ℝ) ^ e)) fun u _ ↦ ?_) (by positivity)).trans_eq
    (by rw [sub_zero, abs_of_pos hh]; field_simp)
  have him : ((u : ℂ) + (n : ℝ)⁻¹ * I).im = (n : ℝ)⁻¹ := by simp
  have hq : ‖1 / Function.Periodic.qParam h ((u : ℂ) + (n : ℝ)⁻¹ * I) ^ n‖ =
      Real.exp (2 * π / h) := by
    rw [norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam, ← Real.exp_natCast_mul, him]
    simp [field, ← Real.exp_neg]
  have hbd (w : ℍ) (hw : (w : ℂ) = (u : ℂ) + (n : ℝ)⁻¹ * I) : ‖f w‖ ≤ C * (n : ℝ) ^ e := by
    have h := hC w
    rwa [← UpperHalfPlane.coe_im, hw, him, Real.inv_rpow hn'.le, div_inv_eq_mul] at h
  rw [norm_mul, hq]
  gcongr
  exact hbd _ rfl

/-- **The trivial bound for the coefficients of a cusp form.** On a subgroup `Γ` of finite index
in `SL(2, ℤ)` containing `T`, the Fourier coefficients of a cusp form of weight `k + 1/2` satisfy
`a(n) = O(n^{(2k+1)/4})`. -/
theorem IsCuspForm.coeff_isBigO [Γ.FiniteIndex] {f : HalfIntegralForm k Γ} (hf : IsCuspForm f)
    (hT : ModularGroup.T ∈ Γ) :
    (fun n : ℕ ↦ coeff f n) =O[atTop] fun n ↦ (n : ℝ) ^ ((2 * k + 1 : ℝ) / 4) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  simpa only [coeff_natCast_eq_qExpansion_coeff f hT] using
    qExpansion_coeff_isBigO_of_norm_le one_pos (f.periodic_comp_ofComplex hT) f.holo
      f.isBoundedAtImInfty hC

end HalfIntegralForm

end TauCeti
