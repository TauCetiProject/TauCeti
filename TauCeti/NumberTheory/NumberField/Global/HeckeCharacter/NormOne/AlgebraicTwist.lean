/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Conductor
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Normalization

/-!
# Algebraic Hecke characters from characters of `U(1)`

Let `E` be a CM field, `ν` an automorphic character of the norm-one torus `U(1)` of `E`, `υ` a Hecke
character of `E`, and `k`, `j` integers. This file names the Hecke character
`θ_{k,j}(ν) : x ↦ ν(x / conj x) υ(x)^{-k} ‖x‖^{j - k/2}`
(`TauCeti.GlobalNumberFields.HeckeCharacter.normOneTwist`). If `υ` is a splitting character for the
CM type `Φ` and `ν` has weight `e`, then `θ_{k,j}(ν)` is algebraic, with exponent `j + e(w) - k` at
the embedding of `w` in `Φ` and `j - e(w)` at its conjugate, and it is unramified at a finite place
when the tame part of `ν` is trivial at both that place and its conjugate.
At a uniformiser `ϖ` of `E_w` its value is
`ν(ϖ / conj ϖ) υ_w(ϖ)^{-k} (√q_w)^{k - 2j}`, where `q_w` is the norm of `w`.

These characters describe the Hecke polynomials of theta lifts between unitary groups: the roots
which a lift to a larger group adds are their values at uniformisers.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.normOneTwist`: the Hecke character `θ_{k,j}(ν)`.

## Main results

* `TauCeti.CMType.HasWeightTamePart.infinityType_normOneTwist`: the infinity type of `θ_{k,j}(ν)`.
* `TauCeti.CMType.HasWeightTamePart.conductorExponent_normOneTwist_eq_zero`: `θ_{k,j}(ν)` is
  unramified at every place where, as at its conjugate, `ν` has no tame part.
* `HeckeCharacter.coe_finiteComponent_normOneTwist_of_valued_eq_exp_neg_one`:
  its value at a uniformiser.

## References

* Adapted from `New.AutChar.HasWeight.toAlgebraic`, `New.AutChar.HasWeight.heckeCoeff_toAlgebraic`
  and `New.AutChar.HasWeight.charUnramifiedAt_toAlgebraic` in
  `src/Lib/ClassField/Avatar/HeckeBaseChange.lean` of leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0),
  which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the character is one
  of the finite ideles and `υ` is the splitting character of Weil data.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The Hecke character `θ_{k,j}(ν) : x ↦ ν(x / conj x) υ(x)^{-k} ‖x‖^{j - k/2}` attached to an
automorphic character `ν` of `U(1)`, a Hecke character `υ` and integers `k`, `j`. -/
noncomputable def normOneTwist (υ : HeckeCharacter E) (ν : normOneAutomorphicCharacters E)
    (k j : ℤ) : HeckeCharacter E :=
  ofNormOneHom ν * υ ^ (-k) * normPow E ((j : ℂ) - (k : ℂ) / 2)

/-- The defining formula of `θ_{k,j}(ν)`. -/
theorem normOneTwist_def (υ : HeckeCharacter E) (ν : normOneAutomorphicCharacters E) (k j : ℤ) :
    normOneTwist υ ν k j =
      ofNormOneHom ν * υ ^ (-k) * normPow E ((j : ℂ) - (k : ℂ) / 2) :=
  (rfl)

/-- On an idele representative, the twist is the base change times the two power factors. -/
@[simp]
theorem normOneTwist_apply_mk (υ : HeckeCharacter E) (ν : normOneAutomorphicCharacters E)
    (k j : ℤ) (x : IdeleGroup (𝓞 E) E) :
    normOneTwist υ ν k j (QuotientGroup.mk x) =
      ν.val (ideleDivConj x) * υ (QuotientGroup.mk x) ^ (-k) *
        normPow E ((j : ℂ) - (k : ℂ) / 2) (QuotientGroup.mk x) := by
  rw [normOneTwist_def, mul_apply, mul_apply, ofNormOneHom_apply_mk]
  simp

/-- **The value of `θ_{k,j}(ν)` at a uniformiser** `ϖ` of `E_w` is
`ν(ϖ / conj ϖ) υ_w(ϖ)^{-k} (√q_w)^{k - 2j}`, where `q_w` is the norm of `w`. -/
theorem coe_finiteComponent_normOneTwist_of_valued_eq_exp_neg_one (υ : HeckeCharacter E)
    (ν : normOneAutomorphicCharacters E) (k j : ℤ) (w : HeightOneSpectrum (𝓞 E))
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) :
    ((normOneTwist υ ν k j).finiteComponent w ϖ : ℂ) =
      (ν.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ)) : ℂ) *
        (υ.finiteComponent w ϖ : ℂ) ^ (-k) *
          (Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal)) : ℂ) ^ (k - 2 * j) := by
  have hq : (0 : ℝ) < Nat.card (𝓞 E ⧸ w.asIdeal) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.natCard_quotient_ne_zero)
  have h_norm : ((normPow E ((j : ℂ) - (k : ℂ) / 2)).finiteComponent w ϖ : ℂ) =
      (Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal)) : ℂ) ^ (k - 2 * j) := by
    rw [coe_finiteComponent_normPow_of_valued_eq_exp_neg_one _ w hϖ,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h_exp : -((j : ℂ) - (k : ℂ) / 2) = (((k / 2 : ℝ) - j : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity),
      ← Complex.ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
    congr 2
    push_cast
    ring
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, normOneTwist_apply_mk,
    Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val]
  simpa only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply] using
    congrArg (ν.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w ϖ)) *
      (υ.finiteComponent w ϖ : ℂ) ^ (-k) * ·) h_norm

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType.HasWeightTamePart

open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {Q : Finset (HeightOneSpectrum (𝓞 E))} {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {υ : HeckeCharacter E}

open scoped Classical in
/-- **`θ_{k,j}(ν)` is algebraic.** If `ν` has weight `e` and `υ` is a splitting character for the CM
type `Φ`, the infinity type of `θ_{k,j}(ν)` is algebraic, with exponent `j + e(w) - k` at the
embedding of `w` in `Φ` and `j - e(w)` at the conjugate embedding. -/
theorem infinityType_normOneTwist (h : Φ.HasWeightTamePart e ψ ν) (hυ : υ.IsSplitting Φ)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1) (k j : ℤ) :
    (normOneTwist υ (circleNormOneAutomorphicCharacter ν hprin) k j).infinityType =
      AlgebraicInfinityType.toContinuous (fun φ ↦
        if φ ∈ Φ then j + e (InfinitePlace.mk φ) - k else j - e (InfinitePlace.mk φ)) := by
  have hν : (ofNormOneHom (circleNormOneAutomorphicCharacter ν hprin)).infinityType =
      (normOneInfinityType (Φ.weightToDefault e)).toContinuous := by
    rw [ofNormOneHom_apply]
    exact infinityType_ofNormOne_eq_toContinuous _
      (coe_circleNormOneAutomorphicCharacter_apply_of_toFiniteIdele_eq_one
        h.apply_of_toFiniteIdele_eq_one hprin)
  rw [normOneTwist_def, hυ.infinityType_mul_zpow_mul_normPow hν]
  congr 1
  funext φ
  obtain ⟨w, rfl | rfl⟩ := exists_eq_embedding_or_conjugate φ
  · by_cases hw : w.embedding ∈ Φ <;> simp [weightToDefault_apply, hw] <;> ring
  · have hc : ComplexEmbedding.conjugate w.embedding ∈ Φ ↔ w.embedding ∉ Φ :=
      Φ.star_mem_iff w.embedding
    by_cases hw : w.embedding ∈ Φ <;>
      simp [weightToDefault_apply, hw, hc, mk_conjugate_eq] <;> ring

/-- **`θ_{k,j}(ν)` is unramified outside `Q ∪ conj Q`.** If `ν` has a tame part on `Q` and `υ`
is a splitting character, the conductor exponent vanishes when both `v` and its conjugate lie
outside `Q`. -/
theorem conductorExponent_normOneTwist_eq_zero (h : Φ.HasWeightTamePart e ψ ν)
    (hυ : υ.IsSplitting Φ)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1) (k j : ℤ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ Q) (hvc : v.conjPlace ∉ Q) :
    (normOneTwist υ (circleNormOneAutomorphicCharacter ν hprin) k j).conductorExponent v = 0 := by
  rw [normOneTwist_def, hυ.conductorExponent_mul_zpow_mul_normPow]
  exact h.conductorExponent_ofNormOneHom_eq_zero hprin hv hvc

end TauCeti.CMType.HasWeightTamePart
