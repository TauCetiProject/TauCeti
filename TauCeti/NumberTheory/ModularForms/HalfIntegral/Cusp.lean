/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Product
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.QExpansion

/-!
# Cusp forms of half-integral weight

A form of weight `k + 1/2` is cuspidal if its normalized absolute value tends to zero at
every rational cusp. We use the same branch-free normalization as the boundedness condition
on `HalfIntegralForm`: at a matrix `A = (a b; c d)`, divide `‖f(Az)‖` by
`‖cz + d‖ ^ ((2k + 1)/2)`.

The cusp forms form a complex subspace, and restriction preserves and reflects cuspidality.
For a group containing the translation matrix, cuspidality forces the constant Fourier
coefficient to vanish. In particular, no odd power of theta is cuspidal.

The product of a cusp form and a half-integral weight modular form is an integral-weight
cusp form on the intersection with `Γ₁(4)`. Thus multiplication by theta restricts to an
injective linear map from the half-integral cusp space to Mathlib's integral-weight cusp forms.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973), §1.
-/

public section

open Complex Filter UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm Topology

namespace TauCeti
namespace HalfIntegralForm

variable {k l : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)} {f g : ℍ → ℂ}

/-- Vanishing at every rational cusp in weight `k + 1/2`, expressed using normalized norms. -/
def ZeroAtCusps (k : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ A : SL(2, ℤ), IsZeroAtImInfty fun z : ℍ ↦
    ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2)

/-- The normalized-norm characterization of vanishing at all cusps. -/
theorem zeroAtCusps_iff : ZeroAtCusps k f ↔ ∀ A : SL(2, ℤ), IsZeroAtImInfty fun z : ℍ ↦
    ‖f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) :=
  (Iff.rfl)

/-- Vanishing at the cusps implies boundedness there. -/
theorem ZeroAtCusps.boundedAtCusps (hf : ZeroAtCusps k f) : BoundedAtCusps k f :=
  boundedAtCusps_iff.mpr fun A ↦ (zeroAtCusps_iff.mp hf A).isBoundedAtImInfty

/-- The zero function vanishes at every cusp. -/
@[simp]
theorem zeroAtCusps_zero : ZeroAtCusps k 0 := fun _ ↦ by
  simp only [Pi.zero_apply, norm_zero, zero_div]
  exact tendsto_const_nhds

/-- Vanishing at every cusp is preserved by addition. -/
theorem ZeroAtCusps.add (hf : ZeroAtCusps k f) (hg : ZeroAtCusps k g) :
    ZeroAtCusps k (f + g) := fun A ↦ by
  have hlim := (zeroAtCusps_iff.mp hf A).add (zeroAtCusps_iff.mp hg A)
  refine squeeze_zero (fun z ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    (fun z ↦ ?_) hlim
  simp only [Pi.add_apply, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Vanishing at every cusp is preserved by complex scaling. -/
theorem ZeroAtCusps.const_smul (hf : ZeroAtCusps k f) (c : ℂ) :
    ZeroAtCusps k (c • f) := fun A ↦ by
  rw [IsZeroAtImInfty, ZeroAtFilter]
  simpa only [Pi.smul_apply, norm_smul, mul_div_assoc, mul_zero] using
    (zeroAtCusps_iff.mp hf A).const_mul ‖c‖

/-- Vanishing at every cusp is preserved by negation. -/
theorem ZeroAtCusps.neg (hf : ZeroAtCusps k f) : ZeroAtCusps k (-f) := fun A ↦ by
  simpa only [Pi.neg_apply, norm_neg] using zeroAtCusps_iff.mp hf A

/-- Negation preserves and reflects vanishing at every cusp. -/
@[simp]
theorem zeroAtCusps_neg_iff : ZeroAtCusps k (-f) ↔ ZeroAtCusps k f :=
  ⟨fun hf ↦ by simpa only [neg_neg] using hf.neg, ZeroAtCusps.neg⟩

/-- Vanishing at every cusp is preserved by subtraction. -/
theorem ZeroAtCusps.sub (hf : ZeroAtCusps k f) (hg : ZeroAtCusps k g) :
    ZeroAtCusps k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A cusp form of half-integral weight is a form whose normalized norm vanishes at every cusp. -/
def IsCuspForm (f : HalfIntegralForm k Γ) : Prop := ZeroAtCusps k f

/-- Cuspidality is exactly vanishing of the normalized norm at all rational cusps. -/
theorem isCuspForm_iff (f : HalfIntegralForm k Γ) : IsCuspForm f ↔ ZeroAtCusps k f :=
  (Iff.rfl)

/-- The zero form is cuspidal. -/
@[simp]
theorem isCuspForm_zero : IsCuspForm (0 : HalfIntegralForm k Γ) :=
  zeroAtCusps_zero

/-- Cuspidality is preserved by addition. -/
theorem IsCuspForm.add {f g : HalfIntegralForm k Γ} (hf : IsCuspForm f) (hg : IsCuspForm g) :
    IsCuspForm (f + g) := by
  simpa only [isCuspForm_iff, FunLike.coe_add] using
    ((isCuspForm_iff f).mp hf).add ((isCuspForm_iff g).mp hg)

/-- Cuspidality is preserved by complex scaling. -/
theorem IsCuspForm.const_smul {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) (c : ℂ) :
    IsCuspForm (c • f) := by
  simpa only [isCuspForm_iff, FunLike.coe_smul] using
    ((isCuspForm_iff f).mp hf).const_smul c

/-- Cuspidality is preserved by negation. -/
theorem IsCuspForm.neg {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) : IsCuspForm (-f) := by
  simpa only [isCuspForm_iff, FunLike.coe_neg] using ((isCuspForm_iff f).mp hf).neg

/-- Negation preserves and reflects cuspidality. -/
@[simp]
theorem isCuspForm_neg_iff {f : HalfIntegralForm k Γ} : IsCuspForm (-f) ↔ IsCuspForm f := by
  simp only [isCuspForm_iff, FunLike.coe_neg, zeroAtCusps_neg_iff]

/-- Cuspidality is preserved by subtraction. -/
theorem IsCuspForm.sub {f g : HalfIntegralForm k Γ} (hf : IsCuspForm f) (hg : IsCuspForm g) :
    IsCuspForm (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The complex subspace of cusp forms of weight `k + 1/2` on `Γ`. -/
def cuspSpace (k : ℕ) (Γ : Subgroup SL(2, ℤ)) : Submodule ℂ (HalfIntegralForm k Γ) where
  carrier := {f | IsCuspForm f}
  zero_mem' := isCuspForm_zero
  add_mem' := IsCuspForm.add
  smul_mem' c _ hf := hf.const_smul c

/-- Membership in the cusp subspace is cuspidality. -/
@[simp]
theorem mem_cuspSpace_iff {f : HalfIntegralForm k Γ} : f ∈ cuspSpace k Γ ↔ IsCuspForm f :=
  (Iff.rfl)

/-- Restriction preserves and reflects cuspidality, since the cusp condition uses every matrix. -/
@[simp]
theorem isCuspForm_restrict_iff (h : Γ' ≤ Γ) (f : HalfIntegralForm k Γ) :
    IsCuspForm (restrict h f) ↔ IsCuspForm f := by
  simp only [isCuspForm_iff, coe_restrict]

/-- Restriction as a linear map on cusp spaces. -/
def restrictCusp (h : Γ' ≤ Γ) : cuspSpace k Γ →ₗ[ℂ] cuspSpace k Γ' :=
  (restrict h).restrict fun f hf ↦ (isCuspForm_restrict_iff h f).mpr hf

/-- Restriction on cusp forms has the original underlying form. -/
@[simp]
theorem val_restrictCusp (h : Γ' ≤ Γ) (f : cuspSpace k Γ) :
    (restrictCusp h f : HalfIntegralForm k Γ') = restrict h f :=
  (rfl)

/-- Restriction is injective on cusp forms. -/
theorem restrictCusp_injective (h : Γ' ≤ Γ) : Function.Injective (restrictCusp (k := k) h) := by
  intro f g hfg
  apply Subtype.ext
  apply restrict_injective h
  simpa only [val_restrictCusp] using congrArg Subtype.val hfg

/-- A function vanishing at every cusp tends to zero at infinity. -/
theorem ZeroAtCusps.isZeroAtImInfty (hf : ZeroAtCusps k f) : IsZeroAtImInfty f := by
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  simpa [IsZeroAtImInfty, ZeroAtFilter] using zeroAtCusps_iff.mp hf 1

/-- A cusp form tends to zero at infinity. -/
theorem IsCuspForm.isZeroAtImInfty {f : HalfIntegralForm k Γ} (hf : IsCuspForm f) :
    IsZeroAtImInfty f :=
  (isCuspForm_iff f).mp hf |>.isZeroAtImInfty

/-- The constant Fourier coefficient of a period-one cusp form vanishes. -/
theorem IsCuspForm.coeff_zero {f : HalfIntegralForm k Γ} (hf : IsCuspForm f)
    (hfper : Function.Periodic (f ∘ ofComplex) 1) : coeff f 0 = 0 :=
  (f.isZeroAtImInfty_iff_coeff_zero hfper).mp hf.isZeroAtImInfty

/-- No odd power of theta is a cusp form, on any subgroup. -/
@[simp]
theorem not_isCuspForm_thetaPow (k : ℕ) : ¬ IsCuspForm (thetaPow k : HalfIntegralForm k Γ) := by
  intro hf
  exact one_ne_zero (tendsto_nhds_unique (tendsto_thetaPow_atImInfty k) hf.isZeroAtImInfty)

/-- The product of a function vanishing at every cusp and a bounded half-integral weight
function has integral-weight slashes vanishing at infinity. -/
theorem ZeroAtCusps.isZeroAtImInfty_mul_slash (hf : ZeroAtCusps k f)
    (hg : BoundedAtCusps l g) (A : SL(2, ℤ)) :
    IsZeroAtImInfty ((f * g) ∣[(k + l + 1 : ℤ)] A) := by
  have h := (zeroAtCusps_iff.mp hf A).mul_boundedAtFilter (boundedAtCusps_iff.mp hg A)
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_mul_slash_apply k l]
  simpa only [ZeroAtFilter, Pi.mul_def] using h

/-- The product of a half-integral weight cusp form and a half-integral weight modular form
on `Γ` is an integral-weight cusp form on `Γ ∩ Γ₁(4)`. -/
noncomputable def cuspMul (f : cuspSpace k Γ) (g : HalfIntegralForm l Γ) :
    CuspForm (Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) (k + l + 1) where
  toSlashInvariantForm := (f.val.mul g).toSlashInvariantForm
  holo' := (f.val.mul g).holo'
  zero_at_cusps' hc :=
    (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
      fun A _ ↦ by
        simpa only [ModularForm.toFun_eq_coe, coe_mul] using
          f.property.isZeroAtImInfty_mul_slash g.bdd A

/-- Forgetting cuspidality recovers the modular-form product. -/
@[simp]
theorem coe_cuspMul (f : cuspSpace k Γ) (g : HalfIntegralForm l Γ) :
    (cuspMul f g : ModularForm _ _) = f.val.mul g :=
  ModularForm.ext fun _ ↦ rfl

/-- The integral-weight cusp product evaluates to the pointwise product. -/
@[simp]
theorem cuspMul_apply (f : cuspSpace k Γ) (g : HalfIntegralForm l Γ) (z : ℍ) :
    cuspMul f g z = f.val z * g z := by
  rw [← CuspForm.toModularFormₗ_apply (cuspMul f g) z,
    CuspForm.toModularFormₗ_eq_coe, coe_cuspMul, mul_apply]

/-- The cusp product is additive in the first factor. -/
theorem add_cuspMul (f₁ f₂ : cuspSpace k Γ) (g : HalfIntegralForm l Γ) :
    cuspMul (f₁ + f₂) g = cuspMul f₁ g + cuspMul f₂ g := by
  ext z
  simp only [cuspMul_apply, Submodule.coe_add, add_apply, _root_.add_mul]

/-- The cusp product is additive in the second factor. -/
theorem cuspMul_add (f : cuspSpace k Γ) (g₁ g₂ : HalfIntegralForm l Γ) :
    cuspMul f (g₁ + g₂) = cuspMul f g₁ + cuspMul f g₂ := by
  ext z
  simp only [cuspMul_apply, add_apply, _root_.mul_add]

/-- The cusp product commutes with complex scaling in the first factor. -/
theorem smul_cuspMul (c : ℂ) (f : cuspSpace k Γ) (g : HalfIntegralForm l Γ) :
    cuspMul (c • f) g = c • cuspMul f g := by
  ext z
  simp only [cuspMul_apply, Submodule.coe_smul, smul_apply, smul_eq_mul, mul_assoc]

/-- The cusp product commutes with complex scaling in the second factor. -/
theorem cuspMul_smul (c : ℂ) (f : cuspSpace k Γ) (g : HalfIntegralForm l Γ) :
    cuspMul f (c • g) = c • cuspMul f g := by
  ext z
  simp only [cuspMul_apply, smul_apply, smul_eq_mul, mul_left_comm]

/-- The cusp product with zero on the left vanishes. -/
@[simp]
theorem zero_cuspMul (g : HalfIntegralForm l Γ) : cuspMul (0 : cuspSpace k Γ) g = 0 := by
  ext z
  simp only [cuspMul_apply, Submodule.coe_zero, zero_apply, MulZeroClass.zero_mul]

/-- The cusp product with zero on the right vanishes. -/
@[simp]
theorem cuspMul_zero (f : cuspSpace k Γ) : cuspMul f (0 : HalfIntegralForm l Γ) = 0 := by
  ext z
  simp only [cuspMul_apply, zero_apply, MulZeroClass.mul_zero]

/-- Multiplication by theta on cusp forms, with values in integral-weight cusp forms. -/
noncomputable def cuspMulTheta :
    cuspSpace k Γ →ₗ[ℂ] CuspForm (Γ ⊓ Gamma1 4 : Subgroup SL(2, ℤ)) (k + 1) where
  toFun f := CuspForm.mcast (by simp) (cuspMul f (thetaPow 0))
  map_add' f g := by
    ext z
    simp only [CuspForm.mcast_apply, cuspMul_apply, Submodule.coe_add, add_apply, _root_.add_mul]
  map_smul' c f := by
    ext z
    simp only [CuspForm.mcast_apply, cuspMul_apply, Submodule.coe_smul, smul_apply,
      smul_eq_mul, mul_assoc, RingHom.id_apply]

/-- Multiplication by theta on cusp forms is pointwise multiplication. -/
@[simp]
theorem cuspMulTheta_apply (f : cuspSpace k Γ) (z : ℍ) :
    cuspMulTheta f z = f.val z * jacobiTheta (2 * (z : ℂ)) := by
  simp only [cuspMulTheta, LinearMap.coe_mk, AddHom.coe_mk, CuspForm.mcast_apply, cuspMul_apply,
    thetaPow_apply, mul_zero, zero_add, pow_one]

/-- Forgetting cuspidality recovers the modular-form theta multiplication map. -/
@[simp]
theorem coe_cuspMulTheta (f : cuspSpace k Γ) :
    (cuspMulTheta f : ModularForm _ _) = mulTheta f.val := by
  ext z
  rw [← CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_apply,
    cuspMulTheta_apply, mulTheta_apply]

/-- Multiplication by theta is injective on cusp forms. -/
theorem cuspMulTheta_injective : Function.Injective (cuspMulTheta (k := k) (Γ := Γ)) := by
  intro f g h
  apply Subtype.ext
  apply mulTheta_injective
  ext z
  simpa only [mulTheta_apply, cuspMulTheta_apply] using congrFun (congrArg DFunLike.coe h) z

end HalfIntegralForm
end TauCeti
