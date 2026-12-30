/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LatticeShift
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Induced
import TauCeti.Analysis.Normed.Ring.IntegralScalars
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Factorization
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Ultrametric
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AggregateWeight
import TauCeti.RingTheory.Valuation.ColengthDvd

/-!
# Colength of shifted integral source forms at the level prime

Fix an embedding `j : ℂ →+* F` into an ultrametric normed field over `ℚ_[N]`, where `N` is the
level prime of an admissible datum `D`, and let `𝒪 = {z : ℂ | ‖j z‖ ≤ 1}` be the valuation ring of
`j`-integral complex numbers. Let `Σ_N = D.conjInducedLevelPlaces j` be the set of conjugates of
the primes above `N` induced by `j` at the cyclotomic labels, and let `δ₀` and `δ₀^∨` be the direct
and mirror lattice shifts `D.levelLatticeShift Σ_N D.sourceRow` and
`D.levelLatticeDualShift Σ_N D.sourceRow`.

This file compares three `𝒪`-modules of source forms: the ordinary integral source forms `𝒜_ι`
(at base point `1`), the mirror-shifted integral source forms `𝒜^∨` (at `δ₀^∨`), and the
directly shifted integral source forms `𝒜^L` (at `δ₀`):

* `𝒜_ι ≤ 𝒜^∨`, because the inverse of `δ₀^∨` acts integrally at every place of `Σ_N` and the
  source weight is polynomial.
* Conjugating the source level by `δ₀` keeps it integral at `Σ_N`, because the row congruence
  modulo `πN` absorbs the factor `N⁻¹` on the marked row at the places of `Σ_N` dividing `πN`.
* Evaluating at class representatives adapted simultaneously to `δ₀^∨` and `δ₀` by weak
  approximation, a form in `𝒜^∨` lies in `𝒜^L` whenever each tableau coordinate is divisible by
  `N` to its degree in the marked row. Over the valuation ring `𝒪`, this gives
  `𝒜^∨ ⊸_{N ^ l} 𝒜^L`, where `l = D.sumSourceDegree D.sourceRow` is the total degree in the
  marked row across all classes and basis tableaux.
* By symmetry of tableau weights across rows, `n₀ · l ≤ dim(sourceForms) · f · x · b`. Iterating
  along any complex endomorphism `T` of the source forms that maps `𝒜^L` into `𝒜^∨` (such as the
  level operator `Up`) yields `𝒜_ι ⊸_{N ^ (l * (i + 1))} (T ^ i)⁻¹(𝒜^L)`, and at `i = m / 2` the
  exponent fits within `m · f · b · dim(sourceForms)`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.sumSourceDegree`: the sum of the degrees in a coordinate
  row over all classes of the source level and all basis tableaux of the source weight.
* `TauCeti.OneSidedBound.AdmissibleData.integralSourceFormsAt`: the `𝒪`-module of source forms of
  gauge at most `1` at a base point `d`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mul_sumSourceDegree_eq`,
  `TauCeti.OneSidedBound.AdmissibleData.sumSourceDegree_eq`,
  `TauCeti.OneSidedBound.AdmissibleData.mul_sumSourceDegree_le`: symmetry across rows and the
  mean-degree bound.
* `TauCeti.OneSidedBound.AdmissibleData.integralSourceForms_le_levelLatticeDualShift`: `𝒜_ι ≤ 𝒜^∨`.
* `TauCeti.OneSidedBound.AdmissibleData.inv_levelLatticeShift_mul_mul_mem_integralOn`:
  `δ₀⁻¹ * k * δ₀` is integral at `Σ_N` for every `k ∈ D.sourceLevel`.
* `TauCeti.OneSidedBound.AdmissibleData.colengthDvd_integralSourceFormsAt_levelLatticeShift`:
  `𝒜^∨ ⊸_{N ^ l} 𝒜^L`.
* `TauCeti.OneSidedBound.AdmissibleData.colengthDvd_comap_pow_of_mapsTo` and
  `TauCeti.OneSidedBound.AdmissibleData.exists_colengthDvd_comap_pow_of_mapsTo`: the iterated
  colength bound and the `m · f · b · dim(sourceForms)` budget at `m / 2`.

## Provenance

Adapted from `grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
declarations `New.Data.sumDegreeOf`, `New.Data.sumDegreeOf_eq`, `New.Data.mul_sumDegreeOf_le`,
`New.Data.integralFormsAt_one_le`, `New.Data.colengthDvd_integralFormsAt_diagPointN`,
`New.Data.colengthDvd_comap_upOperator_pow`, and
`New.Data.exists_colengthDvd_upIntegralForms_pow`.
-/

public section
noncomputable section

open Finset IsDedekindDomain Matrix Module NumberField TauCeti.DualWeylModule
open TauCeti.finiteAdelicUnitaryGroup
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "Φ" => P.hostCMType (22 * D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

section Degree

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

/-- The sum of the degrees in row `a` over all pairs of a rational class of `D.sourceLevel` and
a basis tableau tuple of the source weight. -/
def sumSourceDegree (a : Fin n₀) : ℕ :=
  Nat.card (DoubleCoset.Quotient
      ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel) *
    ∑ T : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ),
      ∑ τ : InfinitePlace E, (T τ).weight a

/-- The defining formula of `sumSourceDegree`. -/
theorem sumSourceDegree_def (a : Fin n₀) :
    D.sumSourceDegree a =
      Nat.card (DoubleCoset.Quotient
          ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel) *
        ∑ T : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ),
          ∑ τ : InfinitePlace E, (T τ).weight a :=
  (rfl)

/-- The total degree `sumSourceDegree a` is independent of the row `a`. -/
theorem sumSourceDegree_eq (a b : Fin n₀) : D.sumSourceDegree a = D.sumSourceDegree b := by
  have hpos : 0 < n₀ := Nat.zero_lt_of_lt D.one_lt_sourceRank
  have ha := BoundedSSYT.card_mul_sum_prod_sum_weight_apply (C := Unit) D.sourceWeightDiagram a
  have hb := BoundedSSYT.card_mul_sum_prod_sum_weight_apply (C := Unit) D.sourceWeightDiagram b
  simp only [Fintype.card_prod, Fintype.card_unique, one_mul, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton] at ha hb
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [sumSourceDegree_def, sumSourceDegree_def,
    mul_left_comm, mul_left_comm n₀, ha, hb])

variable [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- Multiplying `sumSourceDegree a` by the source rank gives the dimension of the source forms
times the total number of boxes in the source weight diagrams. -/
theorem mul_sumSourceDegree_eq (a : Fin n₀) :
    n₀ * D.sumSourceDegree a =
      finrank ℂ D.sourceForms * ∑ τ : InfinitePlace E, (D.sourceWeightDiagram τ).card := by
  have htab := BoundedSSYT.card_mul_sum_prod_sum_weight_apply (C := Unit) D.sourceWeightDiagram a
  simp only [Fintype.card_prod, Fintype.card_unique, one_mul, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton] at htab
  rw [sumSourceDegree_def, mul_left_comm, htab, ← mul_assoc, D.finrank_sourceForms]

/-- **Mean-degree bound.** The source rank times `sumSourceDegree a` is at most
`finrank ℂ D.sourceForms * (f * (x * D.b))`. -/
theorem mul_sumSourceDegree_le (a : Fin n₀) :
    n₀ * D.sumSourceDegree a ≤
      finrank ℂ D.sourceForms * (Fintype.card (InfinitePlace E) * (x * D.b)) := by
  rw [D.mul_sumSourceDegree_eq]
  refine Nat.mul_le_mul_left _ ?_
  calc ∑ τ : InfinitePlace E, (D.sourceWeightDiagram τ).card
      ≤ ∑ _τ : InfinitePlace E, (x * D.b) := Finset.sum_le_sum fun τ _ ↦ by
        rw [D.sourceWeightDiagram_def, YoungDiagram.card_rect, one_mul]
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
    _ = Fintype.card (InfinitePlace E) * (x * D.b) := by simp

/-- The total degree multiplied by `2 ^ (D.e - 1) + 1` fits within
`2 ^ D.e * f * D.b * finrank ℂ D.sourceForms`. -/
theorem sumSourceDegree_mul_le_budget (a : Fin n₀) :
    D.sumSourceDegree a * (2 ^ (D.e - 1) + 1) ≤
      2 ^ D.e * Fintype.card (InfinitePlace E) * D.b * finrank ℂ D.sourceForms := by
  have hpos : 0 < n₀ := Nat.zero_lt_of_lt D.one_lt_sourceRank
  have hhalf : 2 ^ (D.e - 1) + 1 ≤ 2 ^ D.e := by
    have h1 : 1 ≤ 2 ^ (D.e - 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 * 2 ^ (D.e - 1) = 2 ^ D.e := by
      rw [← pow_succ', Nat.sub_add_cancel D.e_pos]
    omega
  have hx_le : x ≤ n₀ := by
    have hx3 : 3 ≤ x := (by decide : 3 ≤ 3 ^ 8).trans D.three_pow_eight_le_cutoff
    have hxx : 2 * x ≤ x ^ 5 := by
      have h1 : 2 ≤ x ^ 4 := (by decide : 2 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left hx3 4)
      calc 2 * x ≤ x ^ 4 * x := Nat.mul_le_mul_right x h1
        _ = x ^ 5 := by ring
    have hm : 2 ^ D.e ≤ x := D.chainLength_le_cutoff
    have hr : x ^ 5 ≤ 3 ^ D.e' := D.rank_mem.1
    omega
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc n₀ * (D.sumSourceDegree a * (2 ^ (D.e - 1) + 1))
      = (n₀ * D.sumSourceDegree a) * (2 ^ (D.e - 1) + 1) := (mul_assoc _ _ _).symm
    _ ≤ (finrank ℂ D.sourceForms * (Fintype.card (InfinitePlace E) * (x * D.b))) * 2 ^ D.e :=
        Nat.mul_le_mul (D.mul_sumSourceDegree_le a) hhalf
    _ = x * (2 ^ D.e * Fintype.card (InfinitePlace E) * D.b * finrank ℂ D.sourceForms) := by ring
    _ ≤ n₀ * (2 ^ D.e * Fintype.card (InfinitePlace E) * D.b * finrank ℂ D.sourceForms) :=
        Nat.mul_le_mul_right _ hx_le

end Degree

section ShiftedIntegral

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- The `𝒪`-module of **source forms integral at a base point `d`**: those whose value at every
finite adelic point `g` has Weyl gauge at most `1` at `g * d`. -/
abbrev integralSourceFormsAt (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
    (d : finiteAdelicUnitaryGroup E (Fin n₀)) :
    Submodule (RingHom.integralScalarSubring j) D.sourceForms :=
  ((Φ).integralFormsAt D.sourceWeightDiagram 0 p j d).comap
    (D.sourceForms.subtype.restrictScalars (RingHom.integralScalarSubring j))

/-- At the base point `1`, `integralSourceFormsAt` is `integralSourceForms`. -/
@[simp]
theorem integralSourceFormsAt_one (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F) :
    D.integralSourceFormsAt p j 1 = D.integralSourceForms p j := by
  ext φ
  simp [integralSourceFormsAt, integralSourceForms]

/-- Membership in `integralSourceFormsAt` is the Weyl gauge bound at `g * d` for all `g`. -/
theorem mem_integralSourceFormsAt {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {j : ℂ →+* F}
    {d : finiteAdelicUnitaryGroup E (Fin n₀)} {φ : D.sourceForms} :
    φ ∈ D.integralSourceFormsAt p j d ↔
      ∀ g, weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
        (padicComponents p fun τ ↦ j.comp (ComplexEmbedding.conjugate ((Φ).embedding τ)))
        (g * d) (φ.val.val g).coords ≤ 1 := by
  simp [integralSourceFormsAt]

end ShiftedIntegral

section LevelShiftHelpers

variable {F : Type*} [NormedDivisionRing F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F]
  (j : ℂ →+* F)

local notation "Σ_N" => D.conjInducedLevelPlaces j
local notation "δ₀" => D.levelLatticeShift Σ_N D.sourceRow
local notation "δ₀ᵛ" => D.levelLatticeDualShift Σ_N D.sourceRow

/-- The prime induced by `j ∘ conj ∘ Φ_τ` belongs to `Σ_N = D.conjInducedLevelPlaces j`. -/
private theorem padicPrime_conj_embedding_mem (τ : InfinitePlace E) :
    (j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ))).padicPrime
      D.N ∈ Σ_N := by
  rw [D.mem_conjInducedLevelPlaces_iff]
  refine ⟨P.hostPlaceEquiv (22 * D.e) τ, ?_⟩
  rw [D.conjPlace_hostPadicPrime, P.embedding_hostCMType]

/-- The set of primes induced by `j ∘ conj ∘ Φ_τ` is contained in `Σ_N`. -/
private theorem range_padicPrime_subset_conjInducedLevelPlaces :
    Set.range (fun τ : InfinitePlace E ↦
      (j.comp (ComplexEmbedding.conjugate
        (CMType.embedding (P.hostCMType (22 * D.e)) τ))).padicPrime D.N) ⊆
      (Σ_N : Set _) := by
  rintro _ ⟨τ, rfl⟩
  exact D.padicPrime_conj_embedding_mem j τ

open Classical in
/-- The inverse of `δ₀^∨` is the diagonal modification by `N` on `Σ_N \ D.levelPrimePlaces`. -/
private theorem levelLatticeDualShift_inv_eq :
    δ₀ᵛ⁻¹ = diagonalModification (Σ_N \ D.levelPrimePlaces)
      (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow := by
  refine finiteAdelicUnitaryGroup.ext_proj fun w ↦ ?_
  rw [map_inv]
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, D.coe_proj_levelLatticeDualShift, coe_proj_diagonalModification,
    Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Units.val_mk0, Rat.cast_natCast]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = D.sourceRow
    · subst ha
      simp only [ite_true]
      by_cases h1 : w ∈ Σ_N \ D.levelPrimePlaces <;>
        by_cases h2 : w.conjPlace ∈ Σ_N \ D.levelPrimePlaces <;>
        simp [h1, h2, Nat.cast_ne_zero.mpr D.prime_N.ne_zero]
    · simp [ha]
  · simp [hab]

/-- The ratio of the mirror shift and direct shift is the uniform diagonal modification by `N⁻¹`
on `Σ_N`: `δ₀^∨ * d⁻¹ = δ₀`. -/
private theorem levelLatticeDualShift_mul_inv_eq_levelLatticeShift :
    δ₀ᵛ * (diagonalModification Σ_N
      (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow)⁻¹ = δ₀ := by
  classical
  have hN_ne (w : HeightOneSpectrum (𝓞 E)) : (D.N : w.adicCompletion E) ≠ 0 :=
    Nat.cast_ne_zero.mpr D.prime_N.ne_zero
  refine finiteAdelicUnitaryGroup.ext_proj fun w ↦ ?_
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  refine (Units.ext ?_).symm
  rw [Units.val_mul, D.coe_proj_levelLatticeShift, coe_proj_diagonalModification,
    D.coe_proj_levelLatticeDualShift, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Units.val_inv_eq_inv_val, Units.val_mk0, Rat.cast_inv,
    Rat.cast_natCast]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = D.sourceRow
    · subst ha
      simp only [ite_true]
      by_cases hw : w ∈ Σ_N
      · have hwc : w.conjPlace ∉ Σ_N := D.conjPlace_notMem_conjInducedLevelPlaces hw
        by_cases hπ : w ∈ D.levelPrimePlaces <;> simp [hw, hwc, hπ, hN_ne w]
      · by_cases hwc : w.conjPlace ∈ Σ_N
        · by_cases hπ : w.conjPlace ∈ D.levelPrimePlaces <;> simp [hw, hwc, hπ, hN_ne w]
        · simp [hw, hwc]
    · simp [ha]
  · simp [hab]

omit [Fact D.N.Prime] in
/-- Helper: off-diagonal entry in `D.sourceRow` of `N⁻¹ * proj w k` is integral at
`w ∈ D.levelPrimePlaces` for `k ∈ D.sourceLevel`. -/
private theorem inv_N_mul_proj_sourceRow_mem_integers
    {k : finiteAdelicUnitaryGroup E (Fin n₀)} (hk : k ∈ D.sourceLevel)
    {w : HeightOneSpectrum (𝓞 E)} (hπ : w ∈ D.levelPrimePlaces) {b : Fin n₀}
    (hb : b ≠ D.sourceRow) :
    (D.N : w.adicCompletion E)⁻¹ *
      (proj E (Fin n₀) w k : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) D.sourceRow b ∈
        w.adicCompletionIntegers E := by
  have hrow := algebraMap_inv_mul_sub_one_mem_of_mem_rowUnitaryLevel (D.sourceLevel_def ▸ hk) b
  have hrow_w : (algebraMap (𝓞 E) (w.adicCompletion E) D.πN)⁻¹ *
      (proj E (Fin n₀) w k : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) D.sourceRow b ∈
        w.adicCompletionIntegers E := by
    have hcomp := FiniteAdeleRing.mem_integralAdeles.mp hrow w
    have halg : (algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E D.πN)⁻¹) w =
        (algebraMap (𝓞 E) (w.adicCompletion E) D.πN)⁻¹ := by
      have h1 : (algebraMap E (FiniteAdeleRing (𝓞 E) E) (algebraMap (𝓞 E) E D.πN)⁻¹) w =
          algebraMap E (w.adicCompletion E) (algebraMap (𝓞 E) E D.πN)⁻¹ := rfl
      rw [h1, map_inv₀, ← IsScalarTower.algebraMap_apply (𝓞 E) E (w.adicCompletion E)]
    simpa only [FiniteAdeleRing.mul_apply, halg, Matrix.sub_apply,
      Matrix.one_apply_ne (Ne.symm hb), sub_zero, proj_apply] using hcomp
  let πN' : 𝓞 E := IsCMField.ringOfIntegersComplexConj E D.πN
  have hstar_notMem : πN' ∉ w.asIdeal := fun hmem ↦
    D.conjPlace_notMem_levelPrimePlaces hπ (D.mem_levelPrimePlaces_iff.mpr (by
      simpa only [HeightOneSpectrum.mem_asIdeal_conjPlace_iff, πN'] using hmem))
  have hstar_val : Valued.v (algebraMap (𝓞 E) (w.adicCompletion E) πN') = 1 :=
    (w.notMem_asIdeal_iff_valued_algebraMap_eq_one (K := E)).mp hstar_notMem
  have hstar_inv_mem : (algebraMap (𝓞 E) (w.adicCompletion E) πN')⁻¹ ∈
      w.adicCompletionIntegers E := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hstar_val, inv_one]
  have hN_eq : (D.N : w.adicCompletion E) =
      algebraMap (𝓞 E) (w.adicCompletion E) D.πN *
        algebraMap (𝓞 E) (w.adicCompletion E) πN' := by
    rw [← map_mul, D.πN_mul_conj, map_natCast]
  rw [hN_eq, _root_.mul_inv_rev, mul_assoc]
  exact Subring.mul_mem _ hstar_inv_mem hrow_w

/-- Helper: at `w ∈ Σ_N ∩ D.levelPrimePlaces`, `proj w δ₀⁻¹` is the diagonal matrix scaling
`D.sourceRow` by `N⁻¹`. -/
private theorem coe_proj_levelLatticeShift_inv_of_mem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ Σ_N) (hπ : w ∈ D.levelPrimePlaces) :
    (proj E (Fin n₀) w δ₀⁻¹ : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) =
      Matrix.diagonal fun i ↦ if i = D.sourceRow then (D.N : w.adicCompletion E)⁻¹ else 1 := by
  classical
  have hwc : w.conjPlace ∉ Σ_N := D.conjPlace_notMem_conjInducedLevelPlaces hw
  have hN_ne : (D.N : w.adicCompletion E) ≠ 0 := Nat.cast_ne_zero.mpr D.prime_N.ne_zero
  have hδ : (proj E (Fin n₀) w δ₀ : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) =
      Matrix.diagonal fun i ↦ if i = D.sourceRow then (D.N : w.adicCompletion E) else 1 := by
    rw [D.coe_proj_levelLatticeShift]; congr 1; funext i; simp [hw, hwc, hπ]
  have hunit : (proj E (Fin n₀) w δ₀)⁻¹ =
      Matrix.GeneralLinearGroup.diagonal fun i ↦
        if i = D.sourceRow then (Units.mk0 (D.N : w.adicCompletion E) hN_ne)⁻¹ else 1 := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, hδ, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.diagonal_mul_diagonal]
    ext i i'; simp only [Matrix.diagonal_apply]
    by_cases hii : i = i'
    · subst hii; by_cases hi : i = D.sourceRow <;> simp [hi, hN_ne]
    · simp [hii]
  rw [map_inv, hunit, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  congr 1; funext i; split_ifs <;> simp

/-- Helper: every entry of `proj w (δ₀⁻¹ * k * δ₀)` is integral at `w ∈ Σ_N` for
`k ∈ D.sourceLevel`. -/
private theorem proj_inv_levelLatticeShift_mul_mul_mem_integers
    {k : finiteAdelicUnitaryGroup E (Fin n₀)} (hk : k ∈ D.sourceLevel)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ Σ_N) (a b : Fin n₀) :
    (proj E (Fin n₀) w (δ₀⁻¹ * k * δ₀) : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) a b ∈
      w.adicCompletionIntegers E := by
  classical
  have hwc : w.conjPlace ∉ Σ_N := D.conjPlace_notMem_conjInducedLevelPlaces hw
  have hk_entry (i i' : Fin n₀) :
      (proj E (Fin n₀) w k : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) i i' ∈
        w.adicCompletionIntegers E := by
    obtain ⟨u, hu⟩ := mem_integralOn_iff.mp (integralAdelicUnitaryGroup_le_integralOn _
      (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup hk)) w (Set.mem_univ w)
    rw [← hu]
    exact ((u : Matrix (Fin n₀) (Fin n₀) (w.adicCompletionIntegers E)) i i').property
  by_cases hπ : w ∈ D.levelPrimePlaces
  · have hN_ne : (D.N : w.adicCompletion E) ≠ 0 := Nat.cast_ne_zero.mpr D.prime_N.ne_zero
    have hδ : (proj E (Fin n₀) w δ₀ : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) =
        Matrix.diagonal fun i ↦ if i = D.sourceRow then (D.N : w.adicCompletion E) else 1 := by
      rw [D.coe_proj_levelLatticeShift]; congr 1; funext i; simp [hw, hwc, hπ]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul,
      D.coe_proj_levelLatticeShift_inv_of_mem j hw hπ, hδ, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases ha : a = D.sourceRow
    · by_cases hb : b = D.sourceRow
      · subst ha hb; simp only [ite_true]
        rw [mul_right_comm, inv_mul_cancel₀ hN_ne, one_mul]; exact hk_entry _ _
      · subst ha; simp only [ite_true, hb, ite_false, mul_one]
        exact D.inv_N_mul_proj_sourceRow_mem_integers hk hπ hb
    · by_cases hb : b = D.sourceRow
      · subst hb; simp only [ha, ite_false, one_mul, ite_true]
        exact Subring.mul_mem _ (hk_entry _ _) (natCast_mem _ D.N)
      · simp only [ha, hb, ite_false, one_mul, mul_one]; exact hk_entry _ _
  · have hδ : proj E (Fin n₀) w δ₀ = 1 := by
      refine Units.ext ?_; rw [D.coe_proj_levelLatticeShift]
      ext i i'; simp [hw, hwc, hπ, Matrix.diagonal_apply, Matrix.one_apply]
    simp only [map_mul, map_inv, hδ, inv_one, one_mul, mul_one]
    exact hk_entry _ _

/-- **Integrality of the conjugated source level at `Σ_N`.** For every `k ∈ D.sourceLevel`,
`δ₀⁻¹ * k * δ₀` is integral at every place of `Σ_N`. -/
theorem inv_levelLatticeShift_mul_mul_mem_integralOn {k : finiteAdelicUnitaryGroup E (Fin n₀)}
    (hk : k ∈ D.sourceLevel) :
    δ₀⁻¹ * k * δ₀ ∈ integralOn E (Fin n₀) (Σ_N : Set _) := by
  rw [mem_integralOn_iff]
  intro w hw
  set u := proj E (Fin n₀) w (δ₀⁻¹ * k * δ₀)
  have h1 : ∀ a b, (u : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) a b ∈
      w.adicCompletionIntegers E :=
    D.proj_inv_levelLatticeShift_mul_mul_mem_integers j hk hw
  have h2 : ∀ a b, ((u⁻¹ : GL (Fin n₀) (w.adicCompletion E)) :
      Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) a b ∈ w.adicCompletionIntegers E := by
    intro a b
    have hinv_eq : u⁻¹ = proj E (Fin n₀) w (δ₀⁻¹ * k⁻¹ * δ₀) := by
      rw [← map_inv]; congr 1; group
    rw [hinv_eq]
    exact D.proj_inv_levelLatticeShift_mul_mul_mem_integers j (inv_mem hk) hw a b
  refine ⟨⟨Matrix.of fun a b ↦ ⟨_, h1 a b⟩, Matrix.of fun a b ↦ ⟨_, h2 a b⟩, ?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun a b ↦ Subtype.ext ?_
    have hmul : (u.val * u⁻¹.val) a b = (1 : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) a b :=
      congrFun (congrFun (Units.mul_inv u) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Subtype.val] using hmul
  · refine Matrix.ext fun a b ↦ Subtype.ext ?_
    have hmul : (u⁻¹.val * u.val) a b = (1 : Matrix (Fin n₀) (Fin n₀) (w.adicCompletion E)) a b :=
      congrFun (congrFun (Units.inv_mul u) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Subtype.val] using hmul
  · apply Units.ext; refine Matrix.ext fun a b ↦ ?_; simp [GeneralLinearGroup.map_apply]

end LevelShiftHelpers

section LevelColength

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [Fact D.N.Prime]
  [NormedAlgebra ℚ_[D.N] F] (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j
local notation "Σ_N" => D.conjInducedLevelPlaces j
local notation "δ₀" => D.levelLatticeShift Σ_N D.sourceRow
local notation "δ₀ᵛ" => D.levelLatticeDualShift Σ_N D.sourceRow

open Classical in
omit [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  [IsUltrametricDist F] in
/-- The `N`-adic component of a diagonal modification by `a : ℚˣ` on `S ⊆ Σ_N` at `τ` is the
diagonal matrix scaling `D.sourceRow` by `a` if `conj w_τ ∈ S` and `1` otherwise. -/
private theorem padicComponents_diagonalModification_of_subset
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : S ⊆ Σ_N) (a : ℚˣ) (τ : InfinitePlace E) :
    (padicComponents D.N
        (fun τ : InfinitePlace E ↦
          j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
        (diagonalModification S a D.sourceRow) τ : Matrix (Fin n₀) (Fin n₀) F) =
      Matrix.diagonal fun i ↦ if i = D.sourceRow then
        if (j.comp (ComplexEmbedding.conjugate
            (CMType.embedding (P.hostCMType (22 * D.e)) τ))).padicPrime D.N ∈ S
        then ((a : ℚ) : F) else 1
      else 1 := by
  let w := (j.comp (ComplexEmbedding.conjugate
    (CMType.embedding (P.hostCMType (22 * D.e)) τ))).padicPrime D.N
  have hw : w ∈ Σ_N := D.padicPrime_conj_embedding_mem j τ
  have hwc : w.conjPlace ∉ S := fun h ↦ D.conjPlace_notMem_conjInducedLevelPlaces hw (hS h)
  ext i k
  rw [padicComponents_apply, GeneralLinearGroup.map_apply, RingHom.finiteAdeleRingExtension_apply]
  have hproj := congrFun (congrFun (coe_proj_diagonalModification S a D.sourceRow w) i) k
  simp only [proj_apply, Matrix.diagonal_apply, hwc, ite_false, div_one] at hproj
  rw [hproj, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- **Inclusion of ordinary integral source forms in mirror-shifted integral source forms.**
Every source form integral at `1` is integral at `δ₀^∨`: the inverse of `δ₀^∨` acts integrally
at every place of `Σ_N`, and the source weight has untwisted determinant. -/
theorem integralSourceForms_le_levelLatticeDualShift :
    D.integralSourceForms D.N j ≤ D.integralSourceFormsAt D.N j δ₀ᵛ := by
  classical
  let σ : InfinitePlace E → E →+* F := fun τ ↦
    j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ))
  intro φ hφ
  rw [D.mem_integralSourceFormsAt]
  intro g
  have hφg : weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ) g
      (φ.val.val g).coords ≤ 1 :=
    ((Φ).mem_integralFormsOfLevel ..).mp hφ g
  have hentry (τ : InfinitePlace E) (a b : Fin n₀) :
      ‖(padicComponents D.N σ δ₀ᵛ⁻¹ τ).val a b‖ ≤ 1 := by
    rw [D.levelLatticeDualShift_inv_eq j,
      D.padicComponents_diagonalModification_of_subset j Finset.sdiff_subset _ τ,
      Matrix.diagonal_apply]
    split_ifs
    · simpa only [Units.val_mk0, Rat.cast_natCast] using IsUltrametricDist.norm_natCast_le_one F D.N
    · simp
    · simp
    · simp
  rw [weylGauge_apply, _root_.mul_inv_rev, map_mul, map_mul, Units.val_mul, ← mulVec_mulVec]
  have hprod : (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
      (padicComponents D.N σ δ₀ᵛ⁻¹)).val =
      kroneckerPi fun τ ↦ schurMatrix (D.sourceWeightDiagram τ)
        (padicComponents D.N σ δ₀ᵛ⁻¹ τ).val := by
    rw [coe_prodSchurRep_eq_kroneckerPi]
    congr 1
    funext τ
    simp only [coe_schurRep_apply, Pi.zero_apply, zpow_zero, Units.val_one, one_smul]
  rw [hprod]
  exact (norm_kroneckerPi_schurMatrix_mulVec_le hentry _).trans
    (by simpa only [weylGauge_apply] using hφg)

omit [IsUltrametricDist F] in
/-- Helper: the product Schur representation of the uniform `N⁻¹` diagonal modification on `Σ_N`
scales each tableau coordinate `T` by `(N⁻¹) ^ ∑ τ, (T τ).weight D.sourceRow`. -/
private theorem prodSchurRep_uniform_inv_diagonalModification :
    (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
      (padicComponents D.N
        (fun τ : InfinitePlace E ↦
          j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
        (diagonalModification Σ_N
          (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow))).val =
      Matrix.diagonal fun T : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ) ↦
        ((D.N : F)⁻¹) ^ ∑ τ, (T τ).weight D.sourceRow := by
  have hschur : (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
      (padicComponents D.N
        (fun τ : InfinitePlace E ↦
          j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
        (diagonalModification Σ_N
          (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow))).val =
      prodSchurMatrix (N := fun _ ↦ n₀) D.sourceWeightDiagram fun _ ↦
        Matrix.diagonal fun i ↦ if i = D.sourceRow then (D.N : F)⁻¹ else 1 := by
    simp only [coe_prodSchurRep_apply, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
      Units.val_one, one_smul]
    congr 1
    funext τ
    have hcomp := D.padicComponents_diagonalModification_of_subset j Subset.rfl
      (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ τ
    rw [hcomp]
    congr 1; funext i
    split_ifs with hi hmem
    · simp
    · exact (hmem (D.padicPrime_conj_embedding_mem j τ)).elim
    · rfl
  rw [hschur, prodSchurMatrix_diagonal]
  congr 1
  funext T
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Finset.prod_eq_single D.sourceRow]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [IsUltrametricDist F] in
/-- Helper: the gauge of a source form at `g * δ₀` equals its gauge at `d⁻¹` evaluated at an
adapted representative `r` of the same class. -/
private theorem weylGauge_at_levelLatticeShift_eq_of_rep
    (φ : D.sourceForms) {r g c₀ : finiteAdelicUnitaryGroup E (Fin n₀)}
    {γ₀ δ : unitaryGroupOf (X₀).gram} {k : D.sourceLevel}
    (hr : r = (X₀).finiteRationalEmbedding γ₀ * c₀)
    (hg : (X₀).finiteRationalEmbedding δ * c₀ * k = g)
    (hd : diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow *
        (r * δ₀) ∈ integralOn E (Fin n₀) (Σ_N : Set _)) :
    weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
      (padicComponents D.N fun τ ↦
        j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
      (g * δ₀) (φ.val.val g).coords =
    weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
      (padicComponents D.N fun τ ↦
        j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
      (diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow)⁻¹
      (φ.val.val r).coords := by
  let σ : InfinitePlace E → E →+* F := fun τ ↦
    j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ))
  let d : finiteAdelicUnitaryGroup E (Fin n₀) :=
    diagonalModification Σ_N (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹
      D.sourceRow
  have hφ_g : (φ.val.val g).coords =
      (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0 fun τ ↦
        GeneralLinearGroup.map (ComplexEmbedding.conjugate ((Φ).embedding τ))
          (δ : GL (Fin n₀) E)).val *ᵥ (φ.val.val c₀).coords := by
    rw [← hg, (D.mem_sourceForms_iff.mp φ.property) k, Representation.mem_coindV.mp φ.val.property,
      (Φ).coords_coefficientRep_schurWeightRep_standard]
  have hφ_r : (φ.val.val r).coords =
      (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0 fun τ ↦
        GeneralLinearGroup.map (ComplexEmbedding.conjugate ((Φ).embedding τ))
          (γ₀ : GL (Fin n₀) E)).val *ᵥ (φ.val.val c₀).coords := by
    rw [hr, Representation.mem_coindV.mp φ.val.property,
      (Φ).coords_coefficientRep_schurWeightRep_standard]
  have hpt : d * (r * (k.val * δ₀)) ∈ integralOn E (Fin n₀) (Σ_N : Set _) := by
    rw [show d * (r * (k.val * δ₀)) = (d * (r * δ₀)) * (δ₀⁻¹ * k.val * δ₀) by group]
    exact mul_mem hd (D.inv_levelLatticeShift_mul_mul_mem_integralOn j k.property)
  calc weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ) (g * δ₀)
          (φ.val.val g).coords
      = weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ)
          (c₀ * (k.val * δ₀)) (φ.val.val c₀).coords := by
        rw [hφ_g, ← hg, mul_assoc, mul_assoc,
          weylGauge_padicComponents_finiteRationalEmbedding_mul]
    _ = weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ)
          (r * (k.val * δ₀)) (φ.val.val r).coords := by
        rw [hφ_r, hr, mul_assoc, weylGauge_padicComponents_finiteRationalEmbedding_mul]
    _ = weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ) d⁻¹
          (φ.val.val r).coords := by
        rw [← inv_mul_cancel_left d (r * (k.val * δ₀)),
          weylGauge_padicComponents_mul D.N σ d⁻¹
            (integralOn_antitone (D.range_padicPrime_subset_conjInducedLevelPlaces j) hpt)]

/-- Helper: if `φ` is a source form whose value at an adapted class representative `r` has each
tableau coordinate `T` divisible by `N ^ ∑ τ, (T τ).weight D.sourceRow` in `𝒪`, then `φ` has gauge
at most `1` at `g * δ₀` for every `g` in the class of `r`. -/
private theorem weylGauge_le_one_at_levelLatticeShift_of_dvd
    (φ : D.sourceForms) {r g c₀ : finiteAdelicUnitaryGroup E (Fin n₀)}
    {γ₀ δ : unitaryGroupOf (X₀).gram} {k : D.sourceLevel}
    (hr : r = (X₀).finiteRationalEmbedding γ₀ * c₀)
    (hg : (X₀).finiteRationalEmbedding δ * c₀ * k = g)
    (hd : diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow *
        (r * δ₀) ∈ integralOn E (Fin n₀) (Σ_N : Set _))
    (y : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) → 𝒪)
    (hy : ∀ T, (φ.val.val r).coords T =
      (((D.N : 𝒪) ^ (∑ τ, (T τ).weight D.sourceRow) * y T : 𝒪) : ℂ)) :
    weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
      (padicComponents D.N fun τ ↦
        j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
      (g * δ₀) (φ.val.val g).coords ≤ 1 := by
  rw [D.weylGauge_at_levelLatticeShift_eq_of_rep j φ hr hg hd, weylGauge_apply, inv_inv,
    D.prodSchurRep_uniform_inv_diagonalModification j, pi_norm_le_iff_of_nonneg zero_le_one]
  intro T
  have hN_ne : (D.N : F) ≠ 0 := by
    rw [← map_natCast j]
    exact (map_ne_zero j).mpr (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)
  rw [Matrix.mulVec_diagonal]
  simp only [Function.comp_apply, hy T, Subring.coe_mul, SubmonoidClass.coe_pow,
    SubringClass.coe_natCast, map_mul, map_pow, map_natCast, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ hN_ne)]
  exact RingHom.mem_integralScalarSubring.mp (y T).property

/-- **Colength of directly shifted integral source forms inside mirror-shifted integral source
forms.** Over `𝒪`, the colength of `𝒜^L` in `𝒜^∨` divides `N ^ D.sumSourceDegree D.sourceRow`. -/
theorem colengthDvd_integralSourceFormsAt_levelLatticeShift :
    (D.integralSourceFormsAt D.N j δ₀ᵛ).ColengthDvd
      (D.integralSourceFormsAt D.N j δ₀)
      ((D.N : 𝒪) ^ D.sumSourceDegree D.sourceRow) := by
  classical
  let Classes := DoubleCoset.Quotient
    ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
    (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
  let : Fintype Classes := Fintype.ofFinite Classes
  let J := Classes × (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ))
  let d := diagonalModification Σ_N
    (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))⁻¹ D.sourceRow
  choose γ hγ h_dual h_diag using fun c : Classes ↦
    (X₀).exists_mem_finiteRationalPoints_mul_mem_integralOn (Σ_N.finite_toSet) (c.out * δ₀ᵛ) d
  let r (c : Classes) := γ c * c.out
  let ev : D.sourceForms →ₗ[𝒪] (J → ℂ) :=
    { toFun := fun φ i ↦ (φ.val.val (r i.1)).coords i.2
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [WeylCoord.coords_add]
      map_smul' := fun a φ ↦ funext fun i ↦ by
        rw [Pi.smul_apply, RingHom.id_apply, ← algebraMap_smul ℂ a φ, Submodule.coe_smul,
          Submodule.coe_smul, Pi.smul_apply, WeylCoord.coords_smul, Pi.smul_apply,
          Algebra.algebraMap_ofSubsemiring_apply]; rfl }
  let incl : (J → 𝒪) →ₗ[𝒪] (J → ℂ) := (Algebra.linearMap 𝒪 ℂ).compLeft J
  let A : Matrix J J 𝒪 := Matrix.diagonal fun i ↦ (D.N : 𝒪) ^ ∑ τ, (i.2 τ).weight D.sourceRow
  have hdet : A.det = (D.N : 𝒪) ^ D.sumSourceDegree D.sourceRow := by
    rw [det_diagonal, Finset.prod_pow_eq_pow_sum, sumSourceDegree_def, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]; congr 1
  refine ((Submodule.ColengthDvd.of_det_dvd (A := A) (by rw [hdet]) le_rfl).map incl le_sup_left
    le_rfl).comap ev ?_ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨fun i ↦ ⟨_, RingHom.mem_integralScalarSubring.mpr ?_⟩, Submodule.mem_top, rfl⟩
    exact (weylGauge_padicComponents_le_one_iff D.N _
      (integralOn_antitone (D.range_padicPrime_subset_conjInducedLevelPlaces j)
        (by simpa only [r, mul_assoc] using h_dual i.1))
      (φ.val.val (r i.1)).coords).mp ((D.mem_integralSourceFormsAt.mp hφ) (r i.1)) i.2
  · rintro φ ⟨-, ⟨_, ⟨y, rfl⟩, hy⟩⟩
    rw [D.mem_integralSourceFormsAt]; intro g
    let c : Classes := DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel g
    obtain ⟨γ₀, hγ₀⟩ := (X₀).mem_finiteRationalPoints_iff.mp (hγ c)
    have hγc : (X₀).finiteRationalEmbedding γ₀ = γ c :=
      Subtype.ext (by rw [FramedHermitianSpace.coe_finiteRationalEmbedding, hγ₀])
    exact D.weylGauge_le_one_at_levelLatticeShift_of_dvd j φ (r := r c) (γ₀ := γ₀)
      (by simp only [r, hγc, c])
      ((X₀).finiteRationalEmbedding_classRationalPart_mul_rep_mul D.sourceLevel
        (c := Quotient.out) (fun q ↦ q.out_eq') g)
      (by simpa only [r, ← D.levelLatticeDualShift_mul_inv_eq_levelLatticeShift j, mul_assoc] using
        h_diag c)
      (fun T ↦ y (c, T)) fun T ↦ by
        simpa only [incl, LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply,
          Algebra.algebraMap_ofSubsemiring_apply, A, Matrix.mulVecLin_apply,
          Matrix.mulVec_diagonal, ev, LinearMap.coe_mk, AddHom.coe_mk] using
          (congrFun hy (c, T)).symm

/-- **Iterated colength for an operator mapping `𝒜^L` to `𝒜^∨`.** For any complex endomorphism
`T` of `D.sourceForms` carrying `𝒜^L` into `𝒜^∨`, the preimage of `𝒜^L` under `T ^ i` has
colength dividing `N ^ (D.sumSourceDegree D.sourceRow * (i + 1))` in `D.integralSourceForms`. -/
theorem colengthDvd_comap_pow_of_mapsTo (T : Module.End ℂ D.sourceForms)
    (hT : ∀ φ ∈ D.integralSourceFormsAt D.N j δ₀, T φ ∈ D.integralSourceFormsAt D.N j δ₀ᵛ)
    (i : ℕ) :
    (D.integralSourceForms D.N j).ColengthDvd
      ((D.integralSourceFormsAt D.N j δ₀).comap ((T ^ i).restrictScalars 𝒪))
      ((D.N : 𝒪) ^ (D.sumSourceDegree D.sourceRow * (i + 1))) := by
  induction i with
  | zero =>
    rw [zero_add, mul_one]
    refine (D.colengthDvd_integralSourceFormsAt_levelLatticeShift j).comap LinearMap.id ?_ ?_
    · rw [Submodule.map_id]
      exact D.integralSourceForms_le_levelLatticeDualShift j
    · intro φ hφ
      have h2 : φ ∈ D.integralSourceFormsAt D.N j δ₀ := hφ.2
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, pow_zero, Module.End.one_eq_id,
        LinearMap.id_apply]
      exact h2
  | succ i ih =>
    rw [mul_add_one, pow_add (D.N : 𝒪)]
    refine ih.trans ((D.colengthDvd_integralSourceFormsAt_levelLatticeShift j).comap
      ((T ^ (i + 1)).restrictScalars 𝒪) ?_ fun _ h ↦ h.2)
    rintro _ ⟨φ, hφ, rfl⟩
    simpa only [LinearMap.restrictScalars_apply, pow_succ', mul_apply_eq_comp] using hT _ hφ

/-- **Level-prime colength budget.** For any complex endomorphism `T` of `D.sourceForms` carrying
`𝒜^L` into `𝒜^∨`, there is a natural number `e ≤ 2 ^ D.e * f * D.b * finrank ℂ D.sourceForms`
such that the preimage of `𝒜^L` under `T ^ (2 ^ (D.e - 1))` has colength dividing `N ^ e` in
`D.integralSourceForms`. -/
theorem exists_colengthDvd_comap_pow_of_mapsTo (T : Module.End ℂ D.sourceForms)
    (hT : ∀ φ ∈ D.integralSourceFormsAt D.N j δ₀, T φ ∈ D.integralSourceFormsAt D.N j δ₀ᵛ) :
    ∃ e : ℕ,
      e ≤ 2 ^ D.e * Fintype.card (InfinitePlace E) * D.b * finrank ℂ D.sourceForms ∧
      (D.integralSourceForms D.N j).ColengthDvd
        ((D.integralSourceFormsAt D.N j δ₀).comap ((T ^ (2 ^ (D.e - 1))).restrictScalars 𝒪))
        ((D.N : 𝒪) ^ e) :=
  ⟨D.sumSourceDegree D.sourceRow * (2 ^ (D.e - 1) + 1),
    D.sumSourceDegree_mul_le_budget D.sourceRow,
    D.colengthDvd_comap_pow_of_mapsTo j T hT (2 ^ (D.e - 1))⟩

end LevelColength

end TauCeti.OneSidedBound.AdmissibleData
