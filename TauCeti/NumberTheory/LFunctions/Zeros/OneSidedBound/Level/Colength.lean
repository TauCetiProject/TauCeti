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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MarkedRow.IntegralVectors
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.WeylEquiv
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.AggregateWeight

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

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mul_sumSourceDegree_eq`,
  `TauCeti.OneSidedBound.AdmissibleData.sumSourceDegree_eq`,
  `TauCeti.OneSidedBound.AdmissibleData.mul_sumSourceDegree_le`: symmetry across rows and the
  mean-degree bound.
* `TauCeti.OneSidedBound.AdmissibleData.integralSourceForms_le_levelLatticeDualShift`: `𝒜_ι ≤ 𝒜^∨`.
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
open scoped NNReal NumberField TensorProduct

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

/-- Helper: multiplying the sum of row-`a` weights over all source-weight tableau tuples by the
source rank equals the number of tableau tuples times the total diagram size. -/
private theorem sourceRank_mul_sum_weight (a : Fin n₀) :
    n₀ * ∑ T : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ),
        ∑ τ : InfinitePlace E, (T τ).weight a =
      Fintype.card (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) *
        ∑ τ : InfinitePlace E, (D.sourceWeightDiagram τ).card := by
  simpa only [Fintype.card_prod, Fintype.card_unique, one_mul, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton] using
    BoundedSSYT.card_mul_sum_prod_sum_weight_apply (C := Unit) D.sourceWeightDiagram a

/-- The total degree `sumSourceDegree a` is independent of the row `a`. -/
theorem sumSourceDegree_eq (a b : Fin n₀) : D.sumSourceDegree a = D.sumSourceDegree b := by
  have hpos : 0 < n₀ := Nat.zero_lt_of_lt D.one_lt_sourceRank
  exact Nat.eq_of_mul_eq_mul_left hpos (by
    rw [sumSourceDegree_def, sumSourceDegree_def, mul_left_comm, mul_left_comm n₀,
      D.sourceRank_mul_sum_weight a, D.sourceRank_mul_sum_weight b])

variable [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- Multiplying `sumSourceDegree a` by the source rank gives the dimension of the source forms
times the total number of boxes in the source weight diagrams. -/
theorem mul_sumSourceDegree_eq (a : Fin n₀) :
    n₀ * D.sumSourceDegree a =
      finrank ℂ D.sourceForms * ∑ τ : InfinitePlace E, (D.sourceWeightDiagram τ).card := by
  rw [sumSourceDegree_def, mul_left_comm, D.sourceRank_mul_sum_weight a, ← mul_assoc,
    D.finrank_sourceForms]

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
    rw [D.levelLatticeDualShift_inv,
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
/-- Helper: the gauge of a source form at `g * δ₀` equals its gauge at the uniform diagonal
modification by `N` on `Σ_N` evaluated at an adapted representative `r` of the same class. -/
private theorem weylGauge_at_levelLatticeShift_eq_of_rep
    (φ : D.sourceForms) {r g c₀ : finiteAdelicUnitaryGroup E (Fin n₀)}
    {γ₀ δ : unitaryGroupOf (X₀).gram} {k : D.sourceLevel}
    (hr : r = (X₀).finiteRationalEmbedding γ₀ * c₀)
    (hg : (X₀).finiteRationalEmbedding δ * c₀ * k = g)
    (hd : (diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow)⁻¹ *
        (r * δ₀) ∈ integralOn E (Fin n₀) (Σ_N : Set _)) :
    weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
      (padicComponents D.N fun τ ↦
        j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
      (g * δ₀) (φ.val.val g).coords =
    weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
      (padicComponents D.N fun τ ↦
        j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
      (diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow)
      (φ.val.val r).coords := by
  let σ : InfinitePlace E → E →+* F := fun τ ↦
    j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ))
  let d : finiteAdelicUnitaryGroup E (Fin n₀) :=
    diagonalModification Σ_N (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero))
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
  have hpt : d⁻¹ * (r * (k.val * δ₀)) ∈ integralOn E (Fin n₀) (Σ_N : Set _) := by
    rw [show d⁻¹ * (r * (k.val * δ₀)) = (d⁻¹ * (r * δ₀)) * (δ₀⁻¹ * k.val * δ₀) by group]
    exact mul_mem hd (D.inv_levelLatticeShift_mul_mul_mem_integralOn
      (fun _ ↦ D.conjPlace_notMem_conjInducedLevelPlaces)
      (by rw [← D.sourceLevel_def]; exact k.property))
  calc weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ) (g * δ₀)
          (φ.val.val g).coords
      = weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ)
          (c₀ * (k.val * δ₀)) (φ.val.val c₀).coords := by
        rw [hφ_g, ← hg, mul_assoc, mul_assoc,
          weylGauge_padicComponents_finiteRationalEmbedding_mul]
    _ = weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ)
          (r * (k.val * δ₀)) (φ.val.val r).coords := by
        rw [hφ_r, hr, mul_assoc, weylGauge_padicComponents_finiteRationalEmbedding_mul]
    _ = weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0 (padicComponents D.N σ) d
          (φ.val.val r).coords := by
        rw [← mul_inv_cancel_left d (r * (k.val * δ₀)),
          weylGauge_padicComponents_mul D.N σ d
            (integralOn_antitone (Set.range_subset_iff.2 (D.padicPrime_conj_embedding_mem j))
              hpt)]

/-- Helper: the gauge at the uniform `N`-diagonal modification on `Σ_N` is at most `1` whenever
the `N⁻¹`-scaled marked-row coordinates lie in `𝒪`. -/
private theorem weylGauge_diagonalModification_le_one_of_markedRowScale
    (v : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) → ℂ)
    (hv : ∀ T, (Basis.piTensorProduct fun τ ↦
        Pi.basisFun ℂ (BoundedSSYT n₀ (D.sourceWeightDiagram τ))).repr
      (markedRowScale D.sourceWeightDiagram (fun _ ↦ D.sourceRow) (fun _ ↦ (D.N : ℂ)⁻¹)
        (prodSchurRepEquivPiExternalTensor (R := ℂ) (N := fun _ ↦ n₀)
          D.sourceWeightDiagram 0 v)) T ∈ 𝒪) :
    weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
      (padicComponents D.N fun τ ↦
        j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ)))
      (diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow) v ≤ 1 := by
  let σ : InfinitePlace E → E →+* F := fun τ ↦
    j.comp (ComplexEmbedding.conjugate (CMType.embedding (P.hostCMType (22 * D.e)) τ))
  have hmat : (prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
      (padicComponents D.N σ (diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow)⁻¹)).val =
      prodSchurMatrix (N := fun _ ↦ n₀) D.sourceWeightDiagram fun _ ↦
        Matrix.diagonal fun i ↦ if i = D.sourceRow then (D.N : F)⁻¹ else 1 := by
    simp only [coe_prodSchurRep_apply, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
      Units.val_one, one_smul, diagonalModification_inv]
    congr 1; funext τ
    rw [D.padicComponents_diagonalModification_of_subset j Subset.rfl _ τ]
    congr 1; funext i
    split_ifs with hi hmem
    · simp
    · exact (hmem (D.padicPrime_conj_embedding_mem j τ)).elim
    · rfl
  rw [weylGauge_apply, hmat, prodSchurMatrix_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro T
  have hT := RingHom.mem_integralScalarSubring.mp (hv T)
  rw [repr_markedRowScale, repr_prodSchurRepEquivPiExternalTensor_apply, map_mul, map_prod] at hT
  rw [Matrix.mulVec_diagonal, Function.comp_apply]
  convert hT using 3
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Finset.prod_eq_single D.sourceRow]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  [NormedField F] [IsUltrametricDist F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F] in
/-- Helper: summing row-`a` weights over the product of double-coset classes and basis tableau
tuples yields `D.sumSourceDegree a`. -/
private theorem sum_prod_weight_eq_sumSourceDegree
    [Fintype (DoubleCoset.Quotient
      ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
      (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))))] (a : Fin n₀) :
    ∑ p : DoubleCoset.Quotient
        ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
        (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))) ×
        (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)),
      ∑ τ : InfinitePlace E, (p.2 τ).weight a = D.sumSourceDegree a := by
  rw [sumSourceDegree_def, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- Helper: if a source form has `𝒪`-integral `N⁻¹`-scaled marked-row coordinates at adapted
class representatives `r c`, then it lies in `D.integralSourceFormsAt D.N j δ₀`. -/
private theorem mem_integralSourceFormsAt_levelLatticeShift_of_markedRowIntegralVectors
    (γ : DoubleCoset.Quotient
      ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
      (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))) →
      finiteAdelicUnitaryGroup E (Fin n₀))
    (hγ : ∀ c, γ c ∈ (X₀).finiteRationalPoints)
    (h_diag : ∀ c,
      (diagonalModification Σ_N
        (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow)⁻¹ *
        (γ c * (c.out * δ₀ᵛ)) *
        (diagonalModification Σ_N
          (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow)⁻¹⁻¹ ∈
        integralOn E (Fin n₀) (Σ_N : Set _))
    (e : DoubleCoset.Quotient
      ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
      (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))) →
      D.sourceForms →ₗ[ℂ]
        ⨂[ℂ] τ : InfinitePlace E, (BoundedSSYT n₀ (D.sourceWeightDiagram τ) → ℂ))
    (he : ∀ c φ, e c φ = prodSchurRepEquivPiExternalTensor (R := ℂ) (N := fun _ ↦ n₀)
      D.sourceWeightDiagram 0 (φ.val.val (γ c * c.out)).coords)
    {φ : D.sourceForms}
    (hφ : φ ∈ markedRowIntegralVectors D.sourceWeightDiagram (fun _ ↦ D.sourceRow) 𝒪 e
      (fun _ ↦ (D.N : ℂ)⁻¹)) :
    φ ∈ D.integralSourceFormsAt D.N j δ₀ := by
  classical
  rw [D.mem_integralSourceFormsAt]
  intro g
  let c := DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel g
  obtain ⟨γ₀, hγ₀⟩ := (X₀).mem_finiteRationalPoints_iff.mp (hγ c)
  have hratio : δ₀ᵛ * diagonalModification Σ_N
      (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow = δ₀ :=
    D.levelLatticeDualShift_mul_diagonalModification_eq_levelLatticeShift Σ_N D.sourceRow
  rw [D.weylGauge_at_levelLatticeShift_eq_of_rep j φ (r := γ c * c.out) (γ₀ := γ₀)
    (by simp only [c, show (X₀).finiteRationalEmbedding γ₀ = γ c from
      Subtype.ext (by rw [FramedHermitianSpace.coe_finiteRationalEmbedding, hγ₀])])
    ((X₀).finiteRationalEmbedding_classRationalPart_mul_rep_mul D.sourceLevel
      (c := Quotient.out) (fun q ↦ q.out_eq') g)
    (by simpa only [← hratio, inv_inv, mul_assoc] using h_diag c)]
  exact D.weylGauge_diagonalModification_le_one_of_markedRowScale j _
    (by simpa only [he c φ] using (mem_markedRowIntegralVectors_iff ..).mp hφ c)

/-- **Colength of directly shifted integral source forms inside mirror-shifted integral source
forms.** Over `𝒪`, the colength of `𝒜^L` in `𝒜^∨` divides `N ^ D.sumSourceDegree D.sourceRow`. -/
theorem colengthDvd_integralSourceFormsAt_levelLatticeShift :
    (D.integralSourceFormsAt D.N j δ₀ᵛ).ColengthDvd
      (D.integralSourceFormsAt D.N j δ₀)
      ((D.N : 𝒪) ^ D.sumSourceDegree D.sourceRow) := by
  classical
  -- Choose class representatives `r c = γ c * c.out` simultaneously adapted to `δ₀ᵛ` and `δ₀`.
  let Classes := DoubleCoset.Quotient
    ((X₀).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
    (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
  let : Fintype Classes := Fintype.ofFinite Classes
  let d := diagonalModification Σ_N
    (Units.mk0 (D.N : ℚ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)) D.sourceRow
  choose γ hγ h_dual h_diag using fun c : Classes ↦
    (X₀).exists_mem_finiteRationalPoints_mul_mem_integralOn (Σ_N.finite_toSet) (c.out * δ₀ᵛ) d⁻¹
  let r (c : Classes) := γ c * c.out
  let e (c : Classes) : D.sourceForms →ₗ[ℂ]
      ⨂[ℂ] τ : InfinitePlace E, (BoundedSSYT n₀ (D.sourceWeightDiagram τ) → ℂ) :=
    (prodSchurRepEquivPiExternalTensor (R := ℂ) (N := fun _ ↦ n₀)
      D.sourceWeightDiagram 0).toLinearMap.comp
      ({ toFun := fun φ ↦ (φ.val.val (r c)).coords
         map_add' := fun _ _ ↦ funext fun _ ↦ by simp [WeylCoord.coords_add]
         map_smul' := fun a φ ↦ funext fun _ ↦ by simp [WeylCoord.coords_smul] } :
        D.sourceForms →ₗ[ℂ] _)
  -- Apply the marked-row colength theorem with scalar `p = N` and scaling `N⁻¹`.
  let p : ℂˣ := Units.mk0 (D.N : ℂ) (Nat.cast_ne_zero.mpr D.prime_N.ne_zero)
  have hp : (p : ℂ) ∈ 𝒪 := RingHom.mem_integralScalarSubring.mpr
    (by simpa [p] using IsUltrametricDist.norm_natCast_le_one F D.N)
  have hcol := colengthDvd_markedRowIntegralVectors D.sourceWeightDiagram
    (fun _ ↦ D.sourceRow) 𝒪 e p hp (fun _ ↦ (D.N : ℂ)⁻¹)
  rw [D.sum_prod_weight_eq_sumSourceDegree D.sourceRow,
    show (⟨(p : ℂ), hp⟩ : 𝒪) = (D.N : 𝒪) from Subtype.ext (by simp [p])] at hcol
  -- Sandwich `𝒜^∨` and `𝒜^L` between the unscaled and `N⁻¹`-scaled marked-row lattices.
  refine hcol.mono (fun φ hφ ↦ (mem_markedRowIntegralVectors_iff ..).mpr fun c T ↦ ?_)
    (fun _ hφ ↦ D.mem_integralSourceFormsAt_levelLatticeShift_of_markedRowIntegralVectors j
      γ hγ h_diag e (fun _ _ ↦ rfl) hφ)
  have hpu : (fun _ : InfinitePlace E ↦ (p : ℂ) * (D.N : ℂ)⁻¹) = 1 :=
    funext fun _ ↦ by simp [p, Nat.cast_ne_zero.mpr D.prime_N.ne_zero]
  rw [hpu, markedRowScale_one, LinearMap.id_apply]
  simp only [e, LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, repr_prodSchurRepEquivPiExternalTensor_apply]
  exact RingHom.mem_integralScalarSubring.mpr <| (weylGauge_padicComponents_le_one_iff D.N _
    (integralOn_antitone (Set.range_subset_iff.2 (D.padicPrime_conj_embedding_mem j))
      (by simpa only [r, mul_assoc] using h_dual c))
    (φ.val.val (r c)).coords).mp ((D.mem_integralSourceFormsAt D.N j).mp hφ (r c)) T

/-- **Iterated colength for an operator mapping `𝒜^L` to `𝒜^∨`.** For any complex endomorphism
`T` of `D.sourceForms` carrying `𝒜^L` into `𝒜^∨`, the preimage of `𝒜^L` under `T ^ i` has
colength dividing `N ^ (D.sumSourceDegree D.sourceRow * (i + 1))` in `D.integralSourceForms`. -/
theorem colengthDvd_comap_pow_of_mapsTo (T : Module.End ℂ D.sourceForms)
    (hT : ∀ φ ∈ D.integralSourceFormsAt D.N j δ₀, T φ ∈ D.integralSourceFormsAt D.N j δ₀ᵛ)
    (i : ℕ) :
    (D.integralSourceForms D.N j).ColengthDvd
      ((D.integralSourceFormsAt D.N j δ₀).comap ((T ^ i).restrictScalars 𝒪))
      ((D.N : 𝒪) ^ (D.sumSourceDegree D.sourceRow * (i + 1))) := by
  have hpow : (T ^ i).restrictScalars 𝒪 = (T.restrictScalars 𝒪) ^ i := by
    induction i with
    | zero => ext; simp
    | succ i ih => ext φ; simp [pow_succ', mul_apply_eq_comp, ← ih]
  rw [pow_mul, hpow]
  exact (D.colengthDvd_integralSourceFormsAt_levelLatticeShift j).comap_pow
    (D.integralSourceForms_le_levelLatticeDualShift j) (T.restrictScalars 𝒪) hT i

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
