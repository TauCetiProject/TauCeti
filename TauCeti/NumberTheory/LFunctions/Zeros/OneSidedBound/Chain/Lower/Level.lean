/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.GluedLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ModEq

/-!
# The grading constant, glued lattice, and level compatibility of the lower theta chain

For admissible data `D` with cyclotomic host `E` and Weil data `W = (j, α, υ)`, let
`a = α / conj ϖ_M` be the chain idele (`TauCeti.OneSidedBound.AdmissibleData.chainIdele`) and
`M = p₀ p₁` the product of the two auxiliary primes. The lower spaces `Y_j` (`lowerChainSpace`)
carry a common grading constant `c_Y = -(j · M · δ_E)⁻¹`, where `δ_E` is a purely imaginary
generator of the absolute different of `E` (`Parameters.exists_differentIdeal_hostField_eq_span`).
Since `j α (conj α)` generates the inverse different and `ϖ_M (conj ϖ_M)` has the valuations of
`M`, the constant `c_Y` is nonzero, fixed by complex conjugation, and has the same finite
valuations as `a ā` at every finite place.

On the lattice side, splitting off the last coordinate of the definite block via
`lowerChainGluedEquiv` presents `Y_j` as a graded hermitian space (`lowerChainGluedGrading`) that
spans the glued lattice for `u_j`, `a`, and `π_N` (`spansGluedLattice_lowerChainSpace`). Because
`π_N` is a split squarefree witness along `levelPrimePlaces` and the auxiliary places and their
conjugates are disjoint from `levelPrimePlaces`, the Bessel Levi embedding sends integral finite
points of the definite block that reduce to `1` at the auxiliary places and whose last row is
congruent to `1` modulo `π_N` into the auxiliary residue level of `Y_j`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainConst`: the grading constant
  `c_Y = -(W.j * (p₀ * p₁) * δ_E)⁻¹`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGluedGrading`: the grading of `Y_j` with the
  last coordinate of the definite block split off, in the layout of `gradedGluedBasis`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.valued_weilData_α_mul_star`: `α (conj α)` has the
  valuations of `a ā · p₀ p₁`.
* `TauCeti.OneSidedBound.AdmissibleData.valued_neg_inv_mul_mul_eq_chainIdele_mul_star`: for any
  generator `δ` of the absolute different of `E`, `-(W.j * (p₀ * p₁ * δ))⁻¹` has the valuations
  of `a ā`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainConst_ne_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.complexConj_lowerChainConst`,
  `TauCeti.OneSidedBound.AdmissibleData.valued_lowerChainConst`: basic properties of `c_Y`.
* `TauCeti.OneSidedBound.AdmissibleData.spansGluedLattice_lowerChainSpace`: `Y_j` spans the glued
  lattice for `u_j`, `a`, and `π_N`.
* `TauCeti.OneSidedBound.AdmissibleData.finitePart_besselLeviSection_mem_residueLevel` and its
  row-level corollary `finitePart_besselLeviSection_mem_residueLevel_of_mem_rowUnitaryLevel`:
  the Bessel Levi embedding maps the upper level into the auxiliary residue level of `Y_j`.

## References

Adapted from `New.Data.v_alpha_mul_star_eq_ideleA_norm_mul_M`,
`New.Data.v_gradingY_genericConst_eq_ideleA_mul_star`, and `New.Data.spansLattice_gradingY` in
`New/UpperBound/Seesaw/LevelIdeles.lean`, the grading constant of `New.Data.gradingY` in
`New/UpperBound/Seesaw/EdgePairEvaluation.lean`, and `New.Data.inclXFin_mem_chosenLevel` in
`New/UpperBound/Seesaw/UnfoldingStages.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/LevelIdeles.lean
-/

public section

open Ideal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  NumberField.IsCMField TauCeti TauCeti.adelicUnitaryGroup
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-! ### Valuations of the chain idele and the grading constant -/

/-- At every finite place `w`, the norm `α (conj α)` of the Weil idele has the valuation of
`a ā · (p₀ p₁)`, where `a = α / conj ϖ_M` is the chain idele. -/
theorem valued_weilData_α_mul_star (W : WeilData (P.hostCMType (22 * D.e)))
    (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (((W.α : 𝔸ᶠ[E]) * star (W.α : 𝔸ᶠ[E])) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) *
        w.valuation E ((D.p₀ : E) * D.p₁) := by
  have hα : (W.α : 𝔸ᶠ[E]) = (D.chainIdele W : 𝔸ᶠ[E]) * star (D.auxiliaryIdele : 𝔸ᶠ[E]) := by
    rw [chainIdele_def, ← Units.coe_star, ← Units.val_mul, div_mul_cancel]
  have haux_conj : ringOfIntegersComplexConj E D.auxiliaryLevelFactor =
      algebraMap (𝓞 P.baseField) (𝓞 E) D.πM := by
    refine RingOfIntegers.ext ?_
    rw [coe_ringOfIntegersComplexConj, D.coe_auxiliaryLevelFactor,
      ← complexConj_algebraMap, complexConj_apply_apply,
      RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E,
      ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) (𝓞 E) E]
  have hval_conj : w.conjPlace.intValuation D.auxiliaryLevelFactor =
      w.intValuation (algebraMap (𝓞 P.baseField) (𝓞 E) D.πM) := by
    let : FiniteDimensional ℚ E := (P.instNumberFieldHostField _).to_finiteDimensional
    let : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
    have hmap : w.asIdeal = Ideal.map (ringOfIntegersComplexConj E) w.conjPlace.asIdeal := by
      rw [map_ringOfIntegersComplexConj_eq_smul, ← HeightOneSpectrum.asIdeal_conjPlace,
        HeightOneSpectrum.conjPlace_conjPlace]
    have h := HeightOneSpectrum.intValuation_ringEquiv
      (ringOfIntegersComplexConj E).toRingEquiv hmap D.auxiliaryLevelFactor
    rw [AlgEquiv.coe_toRingEquiv, haux_conj] at h
    exact h.symm
  have hnorm : Valued.v (((D.auxiliaryIdele : 𝔸ᶠ[E]) * star (D.auxiliaryIdele : 𝔸ᶠ[E])) w) =
      w.valuation E ((D.p₀ : E) * D.p₁) := by
    rw [FiniteAdeleRing.mul_apply, map_mul, valued_star_apply, D.valued_auxiliaryIdele w,
      D.valued_auxiliaryIdele w.conjPlace, hval_conj, ← map_mul, D.auxiliaryLevelFactor_mul,
      ← w.valuation_of_algebraMap (K := E)]
    simp only [map_mul, map_natCast]
  rw [hα, star_mul, star_star]
  have hmul :
      ((D.chainIdele W : 𝔸ᶠ[E]) * star (D.auxiliaryIdele : 𝔸ᶠ[E])) *
        ((D.auxiliaryIdele : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) =
      ((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) *
        ((D.auxiliaryIdele : 𝔸ᶠ[E]) * star (D.auxiliaryIdele : 𝔸ᶠ[E])) := by
    ring
  rw [hmul, FiniteAdeleRing.mul_apply, map_mul, hnorm]

/-- For any generator `δ` of the absolute different of `E`, the element
`-(W.j * (p₀ * p₁ * δ))⁻¹` has the same valuation as `a ā` at every finite place `w`. -/
theorem valued_neg_inv_mul_mul_eq_chainIdele_mul_star (W : WeilData (P.hostCMType (22 * D.e)))
    {δ : 𝓞 E} (hδ : differentIdeal ℤ (𝓞 E) = Ideal.span {δ}) (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (algebraMap E 𝔸ᶠ[E] (-(W.j * ((D.p₀ : E) * D.p₁ * (δ : E)))⁻¹) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) := by
  have hδ_ne : (δ : E) ≠ 0 := by
    intro h
    have h0 : δ = 0 := RingOfIntegers.coe_eq_zero_iff.mp h
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hδ
    exact differentIdeal_ne_bot hδ
  have hunit : Valued.v ((W.scaleIdele : 𝔸ᶠ[E]) w) * w.valuation E (δ : E) = 1 := by
    let uδ : 𝔸ᶠ[E]ˣ := unitEmbedding (𝓞 E) E (Units.mk0 (δ : E) hδ_ne)
    have hprod : toFractionalIdeal (W.scaleIdele * uδ) = 1 := by
      refine Units.ext ?_
      rw [map_mul, W.toFractionalIdeal_scaleIdele, toFractionalIdeal_unitEmbedding, Units.val_mul,
        Units.val_mk0, Units.val_one, coe_toPrincipalIdeal, Units.val_mk0,
        RingOfIntegers.coe_eq_algebraMap, ← FractionalIdeal.coeIdeal_span_singleton, ← hδ,
        coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (B := 𝓞 E) E,
        mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
    have h1 : Valued.v (((W.scaleIdele * uδ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) w) = 1 :=
      valued_coe_units_apply_eq_one_of_toFractionalIdeal_eq (N := ⊤) top_ne_bot
        (hprod.trans (Units.ext (by simp)))
        (fun h ↦ w.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp h)))
    simpa [uδ, FiniteAdeleRing.mul_apply, map_mul, unitEmbedding_apply,
      FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      using h1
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
    _ = 1 := hunit

/-- **The grading constant `c_Y = -(j · M · δ_E)⁻¹`** of the lower theta chain for Weil data `W`,
where `δ_E` is a purely imaginary generator of the absolute different of `E`
(`Parameters.exists_differentIdeal_hostField_eq_span`) and `M = p₀ p₁`. The generator `δ_E` is a
choice, so callers should use `lowerChainConst_ne_zero`, `complexConj_lowerChainConst`, and
`valued_lowerChainConst` rather than unfolding the definition. -/
noncomputable def lowerChainConst (W : WeilData (P.hostCMType (22 * D.e))) : E :=
  -(W.j * ((D.p₀ : E) * D.p₁ *
    ((P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose : E)))⁻¹

/-- The grading constant `c_Y` is nonzero. -/
theorem lowerChainConst_ne_zero (W : WeilData (P.hostCMType (22 * D.e))) :
    D.lowerChainConst W ≠ 0 := by
  have hδ := (P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose_spec.1
  have hδ_ne : ((P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose : E) ≠ 0 := by
    intro h
    have h0 : (P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose = 0 :=
      RingOfIntegers.coe_eq_zero_iff.mp h
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hδ
    exact differentIdeal_ne_bot hδ
  rw [lowerChainConst, neg_ne_zero]
  exact inv_ne_zero <| mul_ne_zero W.j_ne_zero
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr D.prime_p₀.ne_zero)
      (Nat.cast_ne_zero.mpr D.prime_p₁.ne_zero)) hδ_ne)

/-- The grading constant `c_Y` is fixed by complex conjugation, since `W.j` and `δ_E` are both
purely imaginary. -/
@[simp]
theorem complexConj_lowerChainConst (W : WeilData (P.hostCMType (22 * D.e))) :
    complexConj E (D.lowerChainConst W) = D.lowerChainConst W := by
  have hconj := (P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose_spec.2.1
  rw [← star_eq_complexConj, lowerChainConst, star_neg, star_inv₀, star_mul, star_mul, star_mul,
    W.star_j, star_natCast, star_natCast, star_eq_complexConj, hconj]
  ring

/-- At every finite place `w`, the grading constant `c_Y` has the valuation of `a ā`. -/
theorem valued_lowerChainConst (W : WeilData (P.hostCMType (22 * D.e)))
    (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (algebraMap E 𝔸ᶠ[E] (D.lowerChainConst W) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) :=
  D.valued_neg_inv_mul_mul_eq_chainIdele_mul_star W
    (P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose_spec.1 w

/-! ### The glued lattice and level compatibility of the lower chain -/

/-- **The glued grading of `Y_j`**: the lower space `Y_j` presented with the last coordinate of
the definite block split off (`lowerChainGluedEquiv`), in the layout of `gradedGluedBasis`. -/
noncomputable def lowerChainGluedGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) :
    (D.lowerChainSpace W j).gram.Grading
      (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) (D.lowerChainStringLength j) (D.N : E) c where
  indexEquiv := D.lowerChainGluedEquiv j
  gram_eq := by
    rw [D.gram_lowerChainSpace W j, D.lowerChainGram_eq_submatrix E j]

@[simp]
theorem lowerChainGluedGrading_indexEquiv (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) : (D.lowerChainGluedGrading W j c).indexEquiv = D.lowerChainGluedEquiv j :=
  (rfl)

/-- **The lower space `Y_j` spans the glued lattice** for `u_j = D.chainScale W j`,
`a = D.chainIdele W`, and `π = D.levelIdele`. -/
theorem spansGluedLattice_lowerChainSpace (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) :
    (D.lowerChainSpace W j).SpansGluedLattice (D.lowerChainGluedGrading W j c)
      (D.chainScale W j) (D.chainIdele W) D.levelIdele := by
  obtain ⟨k, -, hk⟩ := D.exists_frame_snd_lowerChainSpace_eq W j
  refine FramedHermitianSpace.spansGluedLattice_iff.mpr ⟨k, ?_⟩
  rw [hk, lowerChainGluedGrading_indexEquiv, lowerChainBasis_def, submatrix_mul_equiv]
  simp [Matrix.submatrix_submatrix]

/-- Neither an auxiliary prime place nor its conjugate belongs to `levelPrimePlaces`, because
`p₀, p₁ < N`. -/
theorem notMem_levelPrimePlaces_of_mem_auxiliaryPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) :
    w ∉ D.levelPrimePlaces ∧ w.conjPlace ∉ D.levelPrimePlaces := by
  have hb : 1 < D.b := by
    by_contra! h
    have h1 : D.b ^ 11 ≤ 1 := pow_le_one₀ (Nat.zero_le _) h
    have h2 := D.prime_p₀.one_lt
    have h3 := D.p₀_mem.2
    omega
  have hp₀N : D.p₀ < D.N :=
    (D.p₀_mem.2.trans_lt (Nat.pow_lt_pow_right hb (by decide : 11 < 101))).trans_le
      D.pow_101_le_level
  have hp₁N : D.p₁ < D.N :=
    (D.p₁_mem.2.trans_lt (Nat.pow_lt_pow_right hb (by decide : 11 < 101))).trans_le
      D.pow_101_le_level
  have hnorm_lt : w.asIdeal.absNorm < D.N := by
    rcases D.absNorm_eq_p₀_or_eq_p₁_of_auxiliaryLevelFactor_mem
      (D.mem_auxiliaryPrimePlaces_iff.mp hw) with h | h <;> rw [h]
    · exact hp₀N
    · exact hp₁N
  have hne : ∀ u : HeightOneSpectrum (𝓞 E), u.asIdeal.absNorm = w.asIdeal.absNorm →
      u ∉ D.levelPrimePlaces := fun u hu hmem ↦ by
    have huN := D.absNorm_eq_of_mem_levelPrimePlaces hmem
    omega
  exact ⟨hne w rfl, hne w.conjPlace (HeightOneSpectrum.absNorm_asIdeal_conjPlace w)⟩

/-- **Level compatibility of the Bessel Levi embedding on `Y_j`.** For an integral finite point
`h` of the definite block that reduces to `1` at the auxiliary places and whose last row is
congruent to `1` modulo `π_N`, the finite part of `besselLeviSection` lies in the auxiliary
residue level of `Y_j`. -/
theorem finitePart_besselLeviSection_mem_residueLevel (W : WeilData (P.hostCMType (22 * D.e)))
    (j : ℕ) (c : E)
    {h : finiteAdelicUnitaryGroup E (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)}
    (hh : h ∈ residueLevel E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)
    (hrow : ∀ i, ((D.levelIdele⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) *
      ((h : GL (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) 𝔸ᶠ[E]).val - 1) (.inr ()) i ∈
      integralAdeles (𝓞 E) E) :
    finitePart E (D.lowerChainSign j)
        ((D.lowerChainSpace W j).besselLeviSection (D.lowerChainGluedGrading W j c)
          (ofFinite E 1 h)) ∈
      residueLevel E (D.LowerChainIndex j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ :=
  (D.spansGluedLattice_lowerChainSpace W j c).finitePart_besselLeviSection_mem_residueLevel
    D.isSplitSquarefree_levelIdele
    (fun w ↦ D.notMem_levelPrimePlaces_of_mem_auxiliaryPrimePlaces w.property) hh hrow

/-- **Row-level form of `finitePart_besselLeviSection_mem_residueLevel`**: if `h` lies in the row
unitary level for the auxiliary level factor and `π_N` at the split-off coordinate `.inr ()`, then
the finite part of `besselLeviSection` lies in the auxiliary residue level of `Y_j`. -/
theorem finitePart_besselLeviSection_mem_residueLevel_of_mem_rowUnitaryLevel
    (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E)
    {h : finiteAdelicUnitaryGroup E (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)}
    (hh : h ∈ rowUnitaryLevel E (span {D.auxiliaryLevelFactor}) (span {D.πN}) (.inr ())) :
    finitePart E (D.lowerChainSign j)
        ((D.lowerChainSpace W j).besselLeviSection (D.lowerChainGluedGrading W j c)
          (ofFinite E 1 h)) ∈
      residueLevel E (D.LowerChainIndex j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ := by
  refine D.finitePart_besselLeviSection_mem_residueLevel W j c ?_ ?_
  · exact principalUnitaryLevel_le_residueLevel
      (fun w ↦ Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (D.mem_auxiliaryPrimePlaces_iff.mp w.property)))
      (rowUnitaryLevel_le_principalUnitaryLevel _ _ _ hh)
  · obtain ⟨H, hH, -, hrow⟩ := mem_rowUnitaryLevel_iff.mp hh
    intro i
    have hentry :
        ((h : GL (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) 𝔸ᶠ[E]).val - 1) (.inr ()) i =
        (((H : Matrix (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)
            (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) (integralAdeles (𝓞 E) E)) (.inr ()) i -
          (1 : Matrix (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)
            (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) (integralAdeles (𝓞 E) E)) (.inr ()) i :
            integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) := by
      have hval : (h : GL _ 𝔸ᶠ[E]).val = (integralGL E _ H : GL _ 𝔸ᶠ[E]).val :=
        congrArg Units.val hH.symm
      rw [hval]
      rcases i with i | i <;> simp [integralGL_apply]
    have hdiv := (modEq_iff_inv_mul_mem (K := E) D.πN_ne_zero).mp
      ((modEq_iff_sub_mem_completedIdeal _ _).mpr (hrow i))
    have hinv : ((D.levelIdele⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) =
        algebraMap E 𝔸ᶠ[E] (algebraMap (𝓞 E) E D.πN)⁻¹ := by
      rw [levelIdele_def, ← map_inv, unitEmbedding_apply, Units.val_inv_eq_inv_val, Units.val_mk0,
        RingOfIntegers.coe_eq_algebraMap]
    rw [hentry, hinv]
    exact hdiv

end TauCeti.OneSidedBound.AdmissibleData
