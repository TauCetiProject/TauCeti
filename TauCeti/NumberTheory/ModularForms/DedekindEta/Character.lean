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

Multiplication by `η^{2j}` moves between the character `(ε²)ʲ` and the trivial character: since
`η` has no zeros on the upper half-plane, `f ∣[k] γ = (ε²)ʲ(γ) f` exactly when
`f / η^{2j}` is invariant under `γ` in weight `k - j`. As `η^{±2j}` is holomorphic and grows at
most exponentially at `i∞`, `f / η^{2j}` is a weak form of weight `k - j` for `SL(2, ℤ)` exactly
when `f` is holomorphic, transforms by `(ε²)ʲ` in weight `k`, and grows at most exponentially at
`i∞`. Together with the classification, every holomorphic function of moderate growth that
transforms in weight `k` by some character of `SL(2, ℤ)` is `η^{2j}` times a level-one weak form
of weight `k - j`. No parity condition on `k` and `j` is imposed: `-1` acts on both sides through
the same character, `(ε²)ʲ(-1) = (-1)ʲ`.

## Main results

* `TauCeti.ModularForm.isPrimitiveRoot_etaMultiplierSqHom_T`: `ε(T)²` is a primitive twelfth root
  of unity, and `TauCeti.ModularForm.orderOf_etaMultiplierSqHom`: `ε²` has order `12`.
* `TauCeti.ModularForm.exists_lt_twelve_etaMultiplierSqHom_pow_eq`: every character of
  `SL(2, ℤ)` with values in `ℂˣ` is `(ε²)ʲ` for some `0 ≤ j < 12`, and
  `TauCeti.ModularForm.etaMultiplierSqHom_zpow_eq_zpow_iff`: the exponent is unique modulo `12`.
* `TauCeti.ModularForm.slash_eq_etaMultiplierSqHom_zpow_smul_iff`: `f ∣[k] γ = (ε²)ʲ(γ) f`
  exactly when `f / η^{2j}` is invariant under `γ` in weight `k - j`.
* `TauCeti.ModularForm.isWeakForm_top_div_eta_zpow_iff`: `f / η^{2j}` is a weak form of weight
  `k - j` for `SL(2, ℤ)` exactly when `f` is holomorphic, transforms by `(ε²)ʲ` in weight `k`, and
  grows at most exponentially at `i∞`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Proposition 1.2.5 and
  §3.2, for the transformation of `η` under `S` and `T`.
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

/-- The value of `(ε²)ʲ` at `γ` is `ε(γ) ^ (2 j)`. -/
theorem coe_etaMultiplierSqHom_zpow_apply (j : ℤ) (γ : SL(2, ℤ)) :
    ((etaMultiplierSqHom ^ j) γ : ℂ) = etaMultiplier γ ^ (2 * j) := by
  rw [pow_apply, Units.val_zpow_eq_zpow_val, coe_etaMultiplierSqHom, zpow_mul]
  norm_cast

/-- The character `ε²` of `SL(2, ℤ)` has order `12`. -/
theorem orderOf_etaMultiplierSqHom : orderOf etaMultiplierSqHom = 12 := by
  let evalT : (SL(2, ℤ) →* ℂˣ) →* ℂˣ :=
    { toFun := fun χ ↦ χ T, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalT := fun _ _ h ↦ TauCeti.ModularGroup.hom_ext_T h
  rw [← orderOf_injective evalT hinj]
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
  have h12 : orderOf (etaMultiplierSqHom T) = 12 :=
    (IsPrimitiveRoot.coe_units_iff.mp isPrimitiveRoot_etaMultiplierSqHom_T).eq_orderOf.symm
  have hT : i ≡ j [ZMOD 12] ↔ etaMultiplierSqHom T ^ i = etaMultiplierSqHom T ^ j := by
    rw [zpow_eq_zpow_iff_modEq, h12, Nat.cast_ofNat]
  rw [hT]
  refine ⟨fun h ↦ by simpa [pow_apply] using DFunLike.congr_fun h T, fun h ↦ ?_⟩
  exact TauCeti.ModularGroup.hom_ext_T (by simpa [pow_apply] using h)

/-! ### Division by powers of `η²` -/

/-- **Division by `η^{2j}` removes the character `(ε²)ʲ`.** For `γ ∈ SL(2, ℤ)`,
`f ∣[k] γ = (ε²)ʲ(γ) f` exactly when `f / η^{2j}` is invariant under `γ` in weight `k - j`. -/
theorem slash_eq_etaMultiplierSqHom_zpow_smul_iff {f : ℍ → ℂ} {k j : ℤ} {γ : SL(2, ℤ)} :
    f ∣[k] γ = ((etaMultiplierSqHom ^ j) γ : ℂ) • f ↔
      (fun τ ↦ f τ / η τ ^ (2 * j)) ∣[k - j] γ = fun τ ↦ f τ / η τ ^ (2 * j) := by
  set g : ℍ → ℂ := fun τ ↦ f τ / η τ ^ (2 * j)
  set h : ℍ → ℂ := fun τ ↦ η τ ^ (2 * j)
  have hh (τ : ℍ) : h τ ≠ 0 := zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)
  have hf : f = g * h := funext fun τ ↦ (div_mul_cancel₀ _ (hh τ)).symm
  have hc : etaMultiplier γ ^ (2 * j) ≠ 0 := zpow_ne_zero _ (etaMultiplier_ne_zero γ)
  have hslash : f ∣[k] γ = (g ∣[k - j] γ) * (etaMultiplier γ ^ (2 * j) • h) := by
    rw [← eta_zpow_two_mul_slash, ← ModularForm.mul_slash_SL2, sub_add_cancel, ← hf]
  rw [hslash, coe_etaMultiplierSqHom_zpow_apply]
  constructor
  · intro H
    funext τ
    have hτ := congrFun H τ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hτ
    rw [hf, Pi.mul_apply] at hτ
    exact mul_right_cancel₀ (mul_ne_zero hc (hh τ)) (by linear_combination hτ)
  · intro H
    rw [H, hf, mul_smul_comm]

/-- **Forms with a character of `SL(2, ℤ)` are `η^{2j}` times level-one weak forms.** The quotient
`f / η^{2j}` is a weak form of weight `k - j` for `SL(2, ℤ)` exactly when `f` is holomorphic,
transforms by `(ε²)ʲ` in weight `k`, and grows at most exponentially at `i∞`. -/
theorem isWeakForm_top_div_eta_zpow_iff {f : ℍ → ℂ} {k j : ℤ} :
    IsWeakForm ⊤ (k - j) (fun τ ↦ f τ / η τ ^ (2 * j)) ↔
      MDiff f ∧ (∀ γ : SL(2, ℤ), f ∣[k] γ = ((etaMultiplierSqHom ^ j) γ : ℂ) • f) ∧
        ∃ C : ℝ, f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have hη (τ : ℍ) : η τ ^ (2 * j) ≠ 0 :=
    zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)
  have hf : f = (fun τ : ℍ ↦ f τ / η τ ^ (2 * j)) * fun τ : ℍ ↦ η τ ^ (2 * j) :=
    funext fun τ ↦ (div_mul_cancel₀ _ (hη τ)).symm
  have hg : (fun τ : ℍ ↦ f τ / η τ ^ (2 * j)) = f * fun τ : ℍ ↦ η τ ^ (-(2 * j)) :=
    funext fun τ ↦ by rw [Pi.mul_apply, zpow_neg, div_eq_mul_inv]
  refine ⟨fun H ↦ ⟨?_, fun γ ↦ slash_eq_etaMultiplierSqHom_zpow_smul_iff.mpr
      (H.slash_eq γ trivial), ?_⟩, fun ⟨hmd, hlaw, C, hC⟩ ↦ ⟨?_, fun γ _ ↦
      slash_eq_etaMultiplierSqHom_zpow_smul_iff.mp (hlaw γ), fun g ↦ ?_⟩⟩
  · rw [hf]
    exact H.mdifferentiable.mul (mdifferentiable_eta_zpow _)
  · obtain ⟨C, hC⟩ := H.exists_isBigO_exp 1
    rw [SlashAction.slash_one] at hC
    refine ⟨C + -(π * ((2 * j : ℤ) : ℝ) / 12), ?_⟩
    rw [hf]
    refine (hC.mul (isBigO_eta_zpow_atImInfty (2 * j))).congr_right fun τ ↦ ?_
    rw [← Real.exp_add]
    ring_nf
  · rw [hg]
    exact hmd.mul (mdifferentiable_eta_zpow _)
  · rw [slash_eq_etaMultiplierSqHom_zpow_smul_iff.mp (hlaw g), hg]
    refine ⟨C + -(π * ((-(2 * j) : ℤ) : ℝ) / 12), ?_⟩
    refine (hC.mul (isBigO_eta_zpow_atImInfty (-(2 * j)))).congr_right fun τ ↦ ?_
    rw [← Real.exp_add]
    ring_nf

end TauCeti.ModularForm
