/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.Algebra.Star.Unitary.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Idele
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder

/-!
# The ideles of the lower theta chain

Let `D` be admissible data with host `E`, `(j, α, υ)` Weil data of `E` and `ϖ_M` the auxiliary
idele, and let `m = 2 ^ D.e` be the length of the chain. For stages `j < m`, the glued basis of
the `j`-th lower space of the theta chain is built from three finite ideles:

* the *chain idele* `a = α / conj ϖ_M`;
* the *level idele* `π_N` (`TauCeti.OneSidedBound.AdmissibleData.levelIdele` in
  `OneSidedBound/Place/LevelPrime/Idele.lean`), the principal idele of the stored norm witness
  `π_N` of the level prime, satisfying `π_N * conj π_N = N`;
* the *scale* `u_j = (a / ā) ^ ⌈(m - j) / 2⌉` of the `j`-th lower space, where `m - j` is
  truncated natural subtraction (so `u_j = (a / ā) ^ ⌈(m - j) / 2⌉` for `j < m` and `u_j = 1`
  for `j ≥ m`), a finite idele of norm one.

The finite frame of the `j`-th lower space (`j < m`) is obtained from this glued basis by right
multiplication by an integral invertible matrix congruent to the identity at the chosen places.

This file defines `chainIdele` and `chainScale`; the level idele lives in
`OneSidedBound/Place/LevelPrime/Idele.lean` so callers can use it without importing Weil data or
the auxiliary idele.

## Main definitions and results

* `TauCeti.OneSidedBound.AdmissibleData.chainIdele`: the idele `a = α / conj ϖ_M`.
* `TauCeti.OneSidedBound.AdmissibleData.chainIdele_def`: defining quotient of `chainIdele`.
* `TauCeti.OneSidedBound.AdmissibleData.valued_weilData_α_mul_star`: `α (conj α)` has the
  valuations of `a ā · p₀ p₁`.
* `TauCeti.OneSidedBound.AdmissibleData.valued_neg_inv_mul_mul_eq_chainIdele_mul_star`: for any
  generator `δ` of the absolute different of `E`, `-(W.j * (p₀ * p₁ * δ))⁻¹` has the valuations of
  `a ā`.
* `TauCeti.OneSidedBound.AdmissibleData.chainScale`: the scale `u_j`.
* `TauCeti.OneSidedBound.AdmissibleData.coe_chainScale`: underlying finite adele of `chainScale`.
* `TauCeti.OneSidedBound.AdmissibleData.chainScale_eq_one_of_le`: `u_j = 1` for `m ≤ j`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Objects/Rows.lean`, declarations `New.Data.ideleA` and
`New.Data.latticeScale`, and file `grh/src/New/UpperBound/Seesaw/LevelIdeles.lean`, declarations
`New.Data.v_alpha_mul_star_eq_ideleA_norm_mul_M` and
`New.Data.v_gradingY_genericConst_eq_ideleA_mul_star`.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

local notation "m" => (2 ^ D.e : ℕ)

/-- The chain idele `a = α / conj ϖ_M` of Weil data `W`, with `ϖ_M` the auxiliary idele. -/
def chainIdele (W : WeilData (P.hostCMType (22 * D.e))) : 𝔸ᶠ[E]ˣ :=
  W.α / star D.auxiliaryIdele

/-- The chain idele is the quotient of the Weil idele `W.α` by the conjugate of the auxiliary
idele `D.auxiliaryIdele`. -/
theorem chainIdele_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.chainIdele W = W.α / star D.auxiliaryIdele :=
  (rfl)

/-- At every finite place `w`, the norm `α (conj α)` of the Weil idele has the valuation of
`a ā · (p₀ p₁)`, where `a = α / conj ϖ_M` is the chain idele. -/
theorem valued_weilData_α_mul_star (W : WeilData (P.hostCMType (22 * D.e)))
    (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (((W.α : 𝔸ᶠ[E]) * star (W.α : 𝔸ᶠ[E])) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) *
        w.valuation E ((D.p₀ : E) * D.p₁) := by
  have hα : (W.α : 𝔸ᶠ[E]) = (D.chainIdele W : 𝔸ᶠ[E]) * star (D.auxiliaryIdele : 𝔸ᶠ[E]) := by
    rw [chainIdele_def, ← Units.coe_star, ← Units.val_mul, div_mul_cancel]
  have hconj : w.conjPlace.intValuation D.auxiliaryLevelFactor =
      w.intValuation (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM) := by
    rw [← HeightOneSpectrum.intValuation_conjPlace w.conjPlace,
      HeightOneSpectrum.conjPlace_conjPlace,
      D.ringOfIntegersComplexConj_auxiliaryLevelFactor]
  have hnorm : Valued.v (((D.auxiliaryIdele : 𝔸ᶠ[E]) * star (D.auxiliaryIdele : 𝔸ᶠ[E])) w) =
      w.valuation E ((D.p₀ : E) * D.p₁) := by
    simp only [FiniteAdeleRing.mul_apply, map_mul, FiniteAdeleRing.valued_star_apply,
      D.valued_auxiliaryIdele, hconj]
    calc
      w.intValuation D.auxiliaryLevelFactor *
          w.intValuation (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM)
        = w.intValuation ((D.p₀ : 𝓞 E) * D.p₁) := by
          rw [← map_mul, D.auxiliaryLevelFactor_mul]
      _ = w.valuation E (D.p₀ : E) * w.valuation E (D.p₁ : E) := by
          simp [← w.valuation_of_algebraMap (K := E)]
  rw [hα, star_mul, star_star, ← hnorm, ← map_mul, ← FiniteAdeleRing.mul_apply]
  congr 2
  ring

/-- For any generator `δ` of the absolute different of `E`, the element
`-(W.j * (p₀ * p₁ * δ))⁻¹` has the same valuation as `a ā` at every finite place `w`. -/
theorem valued_neg_inv_mul_mul_eq_chainIdele_mul_star (W : WeilData (P.hostCMType (22 * D.e)))
    {δ : 𝓞 E} (hδ : differentIdeal ℤ (𝓞 E) = Ideal.span {δ}) (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (algebraMap E 𝔸ᶠ[E] (-(W.j * ((D.p₀ : E) * D.p₁ * (δ : E)))⁻¹) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) := by
  have hlhs : Valued.v (algebraMap E 𝔸ᶠ[E] (-(W.j * ((D.p₀ : E) * D.p₁ * (δ : E)))⁻¹) w) =
      (w.valuation E W.j * (w.valuation E ((D.p₀ : E) * D.p₁) * w.valuation E (δ : E)))⁻¹ := by
    rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      Valuation.map_neg, map_inv₀, map_mul, map_mul]
  rw [hlhs]
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    w.valuation E W.j * (w.valuation E ((D.p₀ : E) * D.p₁) * w.valuation E (δ : E)) *
        Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w)
      = w.valuation E W.j *
          (Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) *
            w.valuation E ((D.p₀ : E) * D.p₁)) * w.valuation E (δ : E) := by
          ac_rfl
    _ = w.valuation E W.j * Valued.v (((W.α : 𝔸ᶠ[E]) * star (W.α : 𝔸ᶠ[E])) w) *
          w.valuation E (δ : E) := by
          rw [D.valued_weilData_α_mul_star W w]
    _ = Valued.v ((W.scaleIdele : 𝔸ᶠ[E]) w) * w.valuation E (δ : E) := by
          simp [WeilData.coe_scaleIdele, FiniteAdeleRing.mul_apply, map_mul,
            FiniteAdeleRing.algebraMap_apply, mul_assoc]
    _ = 1 := W.valued_scaleIdele_mul_valuation_eq_one hδ w

/-- The scale `u_j = (a / ā) ^ ⌈(m - j) / 2⌉` of the `j`-th lower space, where `a` is the chain
idele and `m - j` is truncated natural subtraction (so `u_j = 1` for `m ≤ j`). -/
def chainScale (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) : unitary 𝔸ᶠ[E] :=
  unitarySubgroupUnitsEquiv
    ((MonoidHom.id (𝔸ᶠ[E]ˣ)).mulStarInv (fun a b ↦ Commute.all a (star b)) (D.chainIdele W)) ^
    ((m - j) ⌈/⌉ 2)

/-- The underlying finite adele of the unitary scale `chainScale`. -/
@[simp]
theorem coe_chainScale (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.chainScale W j : 𝔸ᶠ[E]) =
      (D.chainIdele W * ((star (D.chainIdele W))⁻¹ : 𝔸ᶠ[E]ˣ)) ^ ((m - j) ⌈/⌉ 2) := by
  rw [chainScale, SubmonoidClass.coe_pow]
  simp

/-- The scale is trivial from the terminal stage on. -/
@[simp]
theorem chainScale_eq_one_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : m ≤ j) :
    D.chainScale W j = 1 := by
  simp [chainScale, Nat.sub_eq_zero_of_le hj]

end TauCeti.OneSidedBound.AdmissibleData
