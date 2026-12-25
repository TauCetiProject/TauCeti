/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.Abelianization
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# The characters of `SL(2, ℤ)` and division by powers of `η²`

The character `ε²` of `SL(2, ℤ)` by which `η²` transforms in weight `1`
(`TauCeti.ModularForm.etaMultiplierSqHom`) takes the value `ε(T)² = e^{π i / 6}`, a primitive
twelfth root of unity, at the translation `T`. Since a character of `SL(2, ℤ)` with values in a
commutative group is determined by its value at `T`, and that value is a twelfth root of unity
(the abelianization of `SL(2, ℤ)` is `ℤ/12`), the characters `SL(2, ℤ) →* ℂˣ` are exactly the
powers `(ε²)ʲ`, and `(ε²)ⁱ = (ε²)ʲ` exactly when `i ≡ j (mod 12)`.

If a holomorphic weight-`k` function transforms on a subgroup by the character of `η^{2k}`,
division by `η^{2k}` gives an invariant function of weight zero. Exponential growth of all
weight-`k` translates then gives the cusp growth required of a weak form. This applies to
`E₄ / η⁸` on `Γ(3)` and to weight reduction for forms on principal congruence subgroups.

## Main results

* `TauCeti.ModularForm.isPrimitiveRoot_etaMultiplierSqHom_T`: `ε(T)²` is a primitive twelfth root
  of unity, and `TauCeti.ModularForm.orderOf_etaMultiplierSqHom`: `ε²` has order `12`.
* `TauCeti.ModularForm.exists_lt_twelve_etaMultiplierSqHom_pow_eq`: every character of
  `SL(2, ℤ)` with values in `ℂˣ` is `(ε²)ʲ` for some `0 ≤ j < 12`, and
  `TauCeti.ModularForm.etaMultiplierSqHom_zpow_eq_zpow_iff`: the exponent is unique modulo `12`.
* `TauCeti.ModularForm.isWeakForm_div_eta_zpow_two_mul`: division by `η^{2k}` gives a weight-zero
  weak form when the weight-`k` transformation law has the character of `η^{2k}`.

## References

* F. Strömberg, *Computation of Maass waveforms with non-trivial multiplier systems*,
  arXiv:math/0611146, §2.2, equations (2.3)–(2.4), for the transformation of `η` and its
  multiplier at the translation `T`.
-/

public section

open Complex UpperHalfPlane Asymptotics ModularGroup
open scoped Real MatrixGroups ModularForm Manifold

namespace TauCeti.ModularForm

/-! ### The characters of `SL(2, ℤ)` -/

/-- `ε(T)² = e^{π i / 6}` is a primitive twelfth root of unity. -/
theorem isPrimitiveRoot_etaMultiplierSqHom_T : IsPrimitiveRoot (etaMultiplierSqHom T : ℂ) 12 := by
  rw [coe_etaMultiplierSqHom, etaMultiplier_T_sq]
  convert Complex.isPrimitiveRoot_exp 12 (by norm_num) using 2
  push_cast
  ring

/-- The character `ε²` of `SL(2, ℤ)` has order `12`. -/
theorem orderOf_etaMultiplierSqHom : orderOf etaMultiplierSqHom = 12 := by
  rw [← orderOf_injective (MonoidHom.eval T) fun _ _ h ↦ TauCeti.ModularGroup.hom_ext_T h]
  exact (IsPrimitiveRoot.coe_units_iff.mp isPrimitiveRoot_etaMultiplierSqHom_T).eq_orderOf.symm

/-- **The characters of `SL(2, ℤ)`.** Every character `χ : SL(2, ℤ) →* ℂˣ` is a power `(ε²)ʲ`
of the character of `η²`, with `0 ≤ j < 12`. -/
theorem exists_lt_twelve_etaMultiplierSqHom_pow_eq (χ : SL(2, ℤ) →* ℂˣ) :
    ∃ j < 12, etaMultiplierSqHom ^ j = χ := by
  have h12 : (χ T : ℂ) ^ 12 = 1 := by
    rw [← Units.val_pow_eq_pow_val, TauCeti.ModularGroup.apply_pow_twelve_eq_one, Units.val_one]
  obtain ⟨j, hj, h⟩ := isPrimitiveRoot_etaMultiplierSqHom_T.eq_pow_of_pow_eq_one h12
  exact ⟨j, hj, TauCeti.ModularGroup.hom_ext_T (Units.ext (by simpa using h))⟩

/-- The exponent of a character of `SL(2, ℤ)` as a power of `ε²` is unique modulo `12`. -/
theorem etaMultiplierSqHom_zpow_eq_zpow_iff {i j : ℤ} :
    etaMultiplierSqHom ^ i = etaMultiplierSqHom ^ j ↔ i ≡ j [ZMOD 12] := by
  rw [zpow_eq_zpow_iff_modEq (x := etaMultiplierSqHom), orderOf_etaMultiplierSqHom,
    Nat.cast_ofNat]

/-! ### Reduction to weight zero -/

/-- Division by `η^{2k}` gives a weight-zero weak form on `Γ` when `f` is holomorphic,
its weight-`k` slash action on `Γ` has the character of `η^{2k}`, and all its weight-`k`
translates have at most exponential growth at `i∞`. -/
theorem isWeakForm_div_eta_zpow_two_mul {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ} {k : ℤ}
    (hf : MDiff f) (hslash : ∀ γ ∈ Γ, f ∣[k] γ = ((etaMultiplierSqHom ^ k) γ : ℂ) • f)
    (hgrowth : ∀ γ : SL(2, ℤ), ∃ C : ℝ,
      (f ∣[k] γ) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    IsWeakForm Γ 0 (fun τ ↦ f τ / η τ ^ (2 * k)) := by
  refine ⟨hf.div (mdifferentiable_eta_zpow _) fun τ ↦
    zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos), ?_, ?_⟩
  · intro γ hγ
    rw [SL_slash_zero]
    funext τ
    rw [div_eta_smul_zpow_two_mul, hslash γ hγ, coe_etaMultiplierSqHom_zpow_apply,
      Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      inv_mul_cancel_left₀ (zpow_ne_zero _ (etaMultiplier_ne_zero γ))]
  · intro γ
    obtain ⟨C, hC⟩ := hgrowth γ
    refine ⟨C + π * ((2 * k : ℤ) : ℝ) / 12, ?_⟩
    rw [SL_slash_zero]
    refine ((hC.mul (isBigO_eta_zpow_atImInfty (-(2 * k)))).const_mul_left
      (etaMultiplier γ ^ (2 * k))⁻¹).congr (fun τ ↦ ?_) fun τ ↦ ?_
    · rw [div_eta_smul_zpow_two_mul, zpow_neg, div_eq_mul_inv]
    · rw [← Real.exp_add]
      congr 1
      push_cast
      ring

end TauCeti.ModularForm
