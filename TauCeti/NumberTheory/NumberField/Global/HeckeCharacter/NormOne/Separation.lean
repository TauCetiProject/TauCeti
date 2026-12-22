/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.ContinuousMonoidHom
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex

/-!
# Two characters of `U(1)` with separated algebraic values

Let `E` be a CM field with CM type `Φ`, `υ` a Hecke character of `E` and `μ` a character of the
norm-one ideles `U(1)(𝔸_E)`, trivial on the rational points. For integers `k` and `j`, the algebraic
character `θ_{k,j}(μ)` is the Hecke character `x ↦ μ(x / conj x) · υ(x)^{-k} · |x|^{j - k/2}`
(`HeckeCharacter.normOneTwist`); for `υ` the splitting character of Weil data on `E` it is the
algebraic Hecke character attached to `μ` by those data.

We show that for every `e : InfinitePlace E → ℤ` there are two such characters `μ₀`, `μ₁` with
trivial tame part and weights `c₀, c₁ ≤ e` whose algebraic characters are separated at every split
finite place `w`: `θ_{k,j}(μ₀)(ϖ_w) ≠ θ_{k,j'}(μ₁)(ϖ_w)` for all integers `k, j, j'` and every
`ϖ_w ∈ E_wˣ` that is not a unit, for instance a uniformizer
(`HeckeCharacter.exists_pair_heckeCoeff_finitePart_normOneTwist_ne`).

The weights are multiples of the number `t` of roots of unity of `E`, so that the characters exist
(`TauCeti.CMType.exists_hasWeightTamePart`); they differ by `t` at one infinite place `v₀`. Equal
values at `ϖ_w` make the base change of `μ₀ / μ₁` trivial at `ϖ_w`; a power of `ϖ_w` is then, up to
an integral unit, an element `γ ∈ E` with `(conj γ / γ) ^ t = 1`, which is impossible since `γ` has
nonzero valuation at `w` and valuation zero at `conj w ≠ w`.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.normOneTwist`: the algebraic character `θ_{k,j}(μ)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.coe_normOneTwist_apply_ofFiniteIdele`: the value of
  `θ_{k,j}(μ)` at a finite idele `y` is `μ(y / conj y) · υ(y)^{-k} · [y]^{k/2 - j}`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_pair_heckeCoeff_finitePart_normOneTwist_ne`:
  two characters whose algebraic characters are separated at every split finite place.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/GaloisRep/Main/AllRanks.lean`
(`New.AutChar.exists_pair_heckeCoeff_ne`). There `υ` is the splitting character of Weil data and
`ϖ_w` a uniformizer; here `υ` is any Hecke character and `ϖ_w` any non-unit.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The algebraic character `θ_{k,j}(μ)`: for a character `μ` of the norm-one ideles, trivial on the
principal ones, a Hecke character `υ` and integers `k`, `j`, the Hecke character
`x ↦ μ(x / conj x) · υ(x)^{-k} · |x|^{j - k/2}`. -/
noncomputable def normOneTwist (υ : HeckeCharacter E) (μ : U →ₜ* Circle)
    (hμ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) (k j : ℤ) :
    HeckeCharacter E :=
  ofNormOne (Circle.toUnitsHom.comp μ) (fun x hx ↦ by simp [hμ x hx]) * υ ^ (-k) *
    normPow E ((j : ℂ) - (k : ℂ) / 2)

/-- The value of `θ_{k,j}(μ)` at (the idele of) a finite idele `y`:
`μ(y / conj y) · υ(y)^{-k} · [y]^{k/2 - j}`, where `[y]` is the generalized index of `y`
(`NumberField.FiniteAdeleRing.genIndex`). -/
@[simp]
theorem coe_normOneTwist_apply_ofFiniteIdele (υ : HeckeCharacter E) (μ : U →ₜ* Circle)
    (hμ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) (k j : ℤ)
    (y : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    (normOneTwist υ μ hμ k j (IdeleGroup.ofFiniteIdele (𝓞 E) E y) : ℂ) =
      (ofNormOne (Circle.toUnitsHom.comp μ) (fun x hx ↦ by simp [hμ x hx])).finitePart y *
        ((υ ^ (-k)).finitePart y : ℂ) *
        (((FiniteAdeleRing.genIndex E (y : FiniteAdeleRing (𝓞 E) E) : ℝ) ^
          (-((j : ℝ) - k / 2)) : ℝ) : ℂ) := by
  rw [← finitePart_apply, normOneTwist, map_mul, map_mul, _root_.mul_apply, _root_.mul_apply,
    Units.val_mul, Units.val_mul, finitePart_normPow_apply,
    Complex.ofReal_cpow (Rat.cast_nonneg.mpr (FiniteAdeleRing.genIndex_units_pos y).le)]
  push_cast
  ring

/-- If `θ_{k,j}(μ₀)` and `θ_{k,j'}(μ₁)` agree at a finite idele `y`, so do the base changes of `μ₀`
and `μ₁`: these lie on the unit circle, and the other factors are a common nonzero value of
`υ^{-k}` and positive real numbers. -/
private theorem apply_ideleDivConj_eq_of_normOneTwist_eq {μ₀ μ₁ : U →ₜ* Circle}
    (hμ₀ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ₀ x = 1)
    (hμ₁ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ₁ x = 1)
    (υ : HeckeCharacter E) {k j j' : ℤ} {y : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (heq : ((normOneTwist υ μ₀ hμ₀ k j).finitePart y : ℂ) =
      (normOneTwist υ μ₁ hμ₁ k j').finitePart y) :
    μ₀ (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) =
      μ₁ (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E y)) := by
  rw [finitePart_apply, finitePart_apply, coe_normOneTwist_apply_ofFiniteIdele,
    coe_normOneTwist_apply_ofFiniteIdele] at heq
  have hb (μ : U →ₜ* Circle) (hμ : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      Circle.toUnitsHom.comp μ x = 1) : ‖((ofNormOne _ hμ).finitePart y : ℂ)‖ = 1 := by
    simp only [finitePart_apply, ofNormOne_apply_mk, ContinuousMonoidHom.comp_toFun,
      Circle.coe_toUnitsHom_apply, Circle.norm_coe]
  have hυ : ((υ ^ (-k)).finitePart y : ℂ) ≠ 0 := Units.ne_zero _
  have hr (l : ℤ) : 0 < (FiniteAdeleRing.genIndex E (y : FiniteAdeleRing (𝓞 E) E) : ℝ) ^
      (-((l : ℝ) - k / 2)) :=
    Real.rpow_pos_of_pos (Rat.cast_pos.mpr (FiniteAdeleRing.genIndex_units_pos y)) _
  have hnorm := congrArg norm heq
  simp only [norm_mul, hb, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _)]
    at hnorm
  rw [mul_left_cancel₀ (norm_ne_zero_iff.mpr hυ) hnorm] at heq
  have h := mul_right_cancel₀ hυ (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hr j').ne') heq)
  simp only [finitePart_apply, ofNormOne_apply_mk] at h
  exact Circle.ext (by simpa using h)

/-- **Two characters with separated algebraic values.** Let `E` be a CM field with CM type `Φ`
and `υ` a Hecke character of `E`. For every `e : InfinitePlace E → ℤ` there are characters `μ₀`,
`μ₁` of the norm-one ideles, trivial on the principal ones, with trivial tame part and weights
`c₀, c₁ ≤ e` (read in `Φ`), such that for all integers `k, j, j'`, every finite place `w` with
`conj w ≠ w` and every non-unit `ϖ_w` of `E_w`, the algebraic characters `θ_{k,j}(μ₀)` and
`θ_{k,j'}(μ₁)` take different values at `ϖ_w`. -/
theorem exists_pair_heckeCoeff_finitePart_normOneTwist_ne (Φ : CMType E) (υ : HeckeCharacter E)
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → (U →ₜ* Circle))
      (hμ : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ i x = 1)
      (c : Fin 2 → InfinitePlace E → ℤ),
      (∀ i, Φ.HasWeightTamePart (Q := ∅) (c i) 1 (μ i)) ∧ (∀ i, c i ≤ e) ∧
      ∀ (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
        {w : HeightOneSpectrum (𝓞 E)} {k j j' : ℤ}, w.conjPlace ≠ w →
        Valued.v (ϖ w : w.adicCompletion E) ≠ 1 →
        ((normOneTwist υ (μ 0) (hμ 0) k j).finitePart : _ →* ℂˣ).heckeCoeff ϖ w ≠
          ((normOneTwist υ (μ 1) (hμ 1) k j').finitePart : _ →* ℂˣ).heckeCoeff ϖ w := by
  classical
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  set t : ℤ := (Units.torsionOrder E : ℤ) with ht
  have ht_pos : 0 < t := by simpa [ht] using Units.torsionOrder_pos E
  -- The weights `c i = -t · ((-e)₊ + i · [v = v₀])`: multiples of `t`, differing by `t` at `v₀`.
  choose μ hμ hc using fun i : Fin 2 ↦ Φ.exists_hasWeightTamePart_torsionOrder_mul
    fun v ↦ -((-e v).toNat + if v = v₀ then (i : ℤ) else 0)
  refine ⟨μ, hμ, _, hc, fun i v ↦ ?_, fun ϖ w k j j' hw hϖ heq ↦ ?_⟩
  · have h0 : (0 : ℤ) ≤ if v = v₀ then (i : ℤ) else 0 := by split_ifs <;> simp
    have h1 : (0 : ℤ) ≤ ((-e v).toNat : ℤ) := by positivity
    -- The goal is the chosen weight `c i v` applied as a lambda, with `torsionOrder` spelled out:
    -- `set` only abbreviated `t` before `choose`. `change` beta-reduces it and folds `t` back in,
    -- the linear form `nlinarith` needs.
    change t * -(((-e v).toNat : ℤ) + _) ≤ e v
    nlinarith [Int.self_le_toNat (-e v), h0, h1]
  -- Equal values make the base change of `ν = μ 0 / μ 1` trivial at `ϖ_w`.
  rw [MonoidHom.heckeCoeff_def, MonoidHom.heckeCoeff_def] at heq
  have h := apply_ideleDivConj_eq_of_normOneTwist_eq (hμ 0) (hμ 1) υ
    (y := unitsOfAdicCompletion E w (ϖ w)) heq
  let ν : U →ₜ* Circle := μ 0 * (μ 1)⁻¹
  have hχν : ∀ x : U, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E →
      Circle.toUnitsHom.comp ν x = 1 :=
    fun x hx ↦ by simp [ν, hμ 0 x hx, hμ 1 x hx]
  refine ((hc 0).mul (hc 1).inv).finitePart_ofNormOne_unitsOfAdicCompletion_ne_one hχν
    (v₀ := v₀) (fun v hv ↦ ?_) ?_ hw hϖ (Units.ext ?_)
  · simp [CMType.weightToDefault_apply, hv]
  · have hx : ∀ x : ℤ, x = t → (if v₀.embedding ∈ Φ then x else -x) ≠ 0 := by
      rintro x rfl
      split_ifs <;> omega
    rw [CMType.weightToDefault_apply]
    refine hx _ ?_
    simp only [Pi.add_apply, Pi.neg_apply, ↓reduceIte, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.mod_succ, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [finitePart_apply, ofNormOne_apply_mk]
    simp [h]

end TauCeti.GlobalNumberFields.HeckeCharacter
