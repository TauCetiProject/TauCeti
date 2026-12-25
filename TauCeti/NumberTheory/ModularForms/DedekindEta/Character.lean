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
`i∞`. Together with the classification, every holomorphic function that grows at most
exponentially at `i∞` and transforms in weight `k` by some character of `SL(2, ℤ)` is `η^{2j}`
times a level-one weak form of weight `k - j`. No parity condition on `k` and `j` is imposed:
since `(ε²)ʲ(-1) = (-1)ʲ`, the character law at `-1` reads `(-1)ᵏ f = (-1)ʲ f`, while invariance
of `f / η^{2j}` reads `(-1)ᵏ⁻ʲ (f / η^{2j}) = f / η^{2j}`. These are equivalent, and when
`k - j` is odd both force `f = 0`.

## Main results

* `TauCeti.ModularForm.isPrimitiveRoot_etaMultiplierSqHom_T`: `ε(T)²` is a primitive twelfth root
  of unity, and `TauCeti.ModularForm.orderOf_etaMultiplierSqHom`: `ε²` has order `12`.
* `TauCeti.ModularForm.exists_lt_twelve_etaMultiplierSqHom_pow_eq`: every character of
  `SL(2, ℤ)` with values in `ℂˣ` is `(ε²)ʲ` for some `0 ≤ j < 12`, and
  `TauCeti.ModularForm.etaMultiplierSqHom_zpow_eq_zpow_iff`: the exponent is unique modulo `12`.
* `TauCeti.ModularForm.slash_eq_etaMultiplierSqHom_zpow_smul_iff`: `f ∣[k] γ = (ε²)ʲ(γ) f`
  exactly when `f / η^{2j}` is invariant under `γ` in weight `k - j`.
* `TauCeti.ModularForm.isWeakForm_div_eta_zpow_iff`: on any subgroup `Γ`, `f / η^{2j}` is a
  weak form exactly when `f` is holomorphic, transforms on `Γ` by `(ε²)ʲ`, and all its
  translates have exponential growth; `TauCeti.ModularForm.isWeakForm_top_div_eta_zpow_iff`
  specializes this criterion to `SL(2, ℤ)`.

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

/-- **Division by `η^{2j}` removes a character on every subgroup.** The quotient is a weak form
of weight `k - j` on `Γ` exactly when `f` is holomorphic, transforms on `Γ` by `(ε²)ʲ` in weight
`k`, and all of its weight-`k` translates grow at most exponentially at `i∞`. -/
theorem isWeakForm_div_eta_zpow_iff {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ} {k j : ℤ} :
    IsWeakForm Γ (k - j) (fun τ ↦ f τ / η τ ^ (2 * j)) ↔
      MDiff f ∧
        (∀ γ ∈ Γ, f ∣[k] γ = ((etaMultiplierSqHom ^ j) γ : ℂ) • f) ∧
        ∀ g : SL(2, ℤ), ∃ C : ℝ,
          (f ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have hη (τ : ℍ) : η τ ^ (2 * j) ≠ 0 :=
    zpow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)
  have hf : f = (fun τ : ℍ ↦ f τ / η τ ^ (2 * j)) * fun τ : ℍ ↦ η τ ^ (2 * j) :=
    funext fun τ ↦ (div_mul_cancel₀ _ (hη τ)).symm
  have hslash (g : SL(2, ℤ)) :
      f ∣[k] g = ((fun τ : ℍ ↦ f τ / η τ ^ (2 * j)) ∣[k - j] g) *
        (etaMultiplier g ^ (2 * j) • fun τ : ℍ ↦ η τ ^ (2 * j)) := by
    rw [← eta_zpow_two_mul_slash, ← ModularForm.mul_slash_SL2, sub_add_cancel, ← hf]
  refine ⟨fun H ↦ ⟨?_, fun γ hγ ↦ slash_eq_etaMultiplierSqHom_zpow_smul_iff.mpr
      (H.slash_eq γ hγ), fun g ↦ ?_⟩, fun ⟨hmd, hlaw, hgrowth⟩ ↦ ⟨?_, fun γ hγ ↦
      slash_eq_etaMultiplierSqHom_zpow_smul_iff.mp (hlaw γ hγ), fun g ↦ ?_⟩⟩
  · rw [hf]
    exact H.mdifferentiable.mul (mdifferentiable_eta_zpow _)
  · obtain ⟨C, hC⟩ := H.exists_isBigO_exp g
    refine ⟨C - π * ((2 * j : ℤ) : ℝ) / 12, ?_⟩
    rw [hslash g]
    refine ((isBigO_mul_eta_zpow_atImInfty hC (2 * j)).const_mul_left
      (etaMultiplier g ^ (2 * j))).congr (fun τ ↦ ?_) fun _ ↦ rfl
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · exact mdifferentiable_div_eta_zpow hmd (2 * j)
  · obtain ⟨C, hC⟩ := hgrowth g
    refine ⟨C - π * ((-(2 * j) : ℤ) : ℝ) / 12, ?_⟩
    have hc : etaMultiplier g ^ (2 * j) ≠ 0 := zpow_ne_zero _ (etaMultiplier_ne_zero g)
    refine ((isBigO_mul_eta_zpow_atImInfty hC (-(2 * j))).const_mul_left
      (etaMultiplier g ^ (2 * j))⁻¹).congr (fun τ ↦ ?_) fun _ ↦ rfl
    have hs := congrFun (hslash g) τ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [hs, zpow_neg]
    field_simp
    exact mul_div_cancel_right₀ _ (hη τ)

/-- **Forms with a character of `SL(2, ℤ)` are `η^{2j}` times level-one weak forms.** The quotient
`f / η^{2j}` is a weak form of weight `k - j` for `SL(2, ℤ)` exactly when `f` is holomorphic,
transforms by `(ε²)ʲ` in weight `k`, and grows at most exponentially at `i∞`. -/
theorem isWeakForm_top_div_eta_zpow_iff {f : ℍ → ℂ} {k j : ℤ} :
    IsWeakForm ⊤ (k - j) (fun τ ↦ f τ / η τ ^ (2 * j)) ↔
      MDiff f ∧ (∀ γ : SL(2, ℤ), f ∣[k] γ = ((etaMultiplierSqHom ^ j) γ : ℂ) • f) ∧
        ∃ C : ℝ, f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  rw [isWeakForm_div_eta_zpow_iff]
  constructor
  · rintro ⟨hmd, hlaw, hgrowth⟩
    obtain ⟨C, hC⟩ := hgrowth 1
    rw [SlashAction.slash_one] at hC
    exact ⟨hmd, fun γ ↦ hlaw γ trivial, C, hC⟩
  · rintro ⟨hmd, hlaw, C, hC⟩
    refine ⟨hmd, fun γ _ ↦ hlaw γ, fun g ↦ ⟨C, ?_⟩⟩
    rw [hlaw g]
    exact hC.const_smul_left _

end TauCeti.ModularForm
