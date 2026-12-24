/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifiedSourceForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.ShortSpan
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Ramified

/-!
# Short source forms span

Let `f` be the number of infinite places of the host and `u_E = f x b (log b)³`. Call a source
form `B`-short if it is integral at every `p`-adic embedding of `ℂ` and every conjugate of each of
its values has squared Gram norm at most `B`. The `exp(u_E) / 4^f`-short source forms span the
source forms: the free-level short-basis threshold for the source weight fits this budget. Taking
the difference with the translate by the chosen scaling at each of the `f` places of the selected
level factor costs a factor of four in the squared norm and keeps integrality, so the
`exp(u_E)`-short ramified source forms span the ramified source forms.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.shortSourceForms`: the `B`-short source forms.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.span_shortSourceForms_eq_top`: the
  `exp(u_E) / 4^f`-short source forms span the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.span_ramifiedSourceForms_inter_shortSourceForms_eq`: the
  `exp(u_E)`-short ramified source forms span the ramified source forms.

## Provenance

These are `New.Data.span_isShort_eq_top` and `New.Data.span_isShort_ramifiedSourceForms_eq_top`
in `grh/src/New/UpperBound/Size/ShortColumns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Matrix Module NumberField Real TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
open scoped NNReal ComplexOrder

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "f" => Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
local notation "W" => WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦
  (3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) D.sourceWeightDiagram

/-- The free-level short-basis threshold `∏_τ (k! Cᵏ)² (k (kC)²)^{c_τ}` with `C = m k N`, where `m`
is the number of places, is at most `(6N(mk)²)^(6M)` with `M = mk + ∑_τ c_τ`. -/
private theorem prod_shortBasisBound_le {ι : Type*} [Fintype ι] [Nonempty ι] {k N : ℕ}
    (hk : 1 ≤ k) (hN : 1 ≤ N) (c : ι → ℕ) :
    ∏ τ, (((k.factorial : ℝ) * ((2 * Fintype.card ι : ℕ) * k * N / 2 : ℝ) ^ k) ^ 2 *
      ((k : ℝ) * ((k : ℝ) * ((2 * Fintype.card ι : ℕ) * k * N / 2)) ^ 2) ^ c τ) ≤
      (6 * (N : ℝ) * ((Fintype.card ι : ℝ) * k) ^ 2) ^ (6 * (Fintype.card ι * k + ∑ τ, c τ)) := by
  set m := Fintype.card ι with hm
  have hC : ((2 * m : ℕ) * k * N / 2 : ℝ) = m * k * N := by push_cast; ring
  simp only [hC]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hf' : (1 : ℝ) ≤ m := by exact_mod_cast Fintype.card_pos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set β := 6 * (N : ℝ) * ((m : ℝ) * k) ^ 2
  -- `1 ≤ k ≤ kC ≤ β`.
  have ha : (k : ℝ) * (m * k * N) ≤ β := calc
    (k : ℝ) * (m * k * N) = (m * k ^ 2 * N) * 1 := by ring
    _ ≤ (m * k ^ 2 * N) * (6 * m) := by gcongr; linarith
    _ = β := by ring
  have hka : (k : ℝ) ≤ k * (m * k * N) := le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf' hk') hN')
  have hβ : 1 ≤ β := hk'.trans (hka.trans ha)
  calc _ ≤ ∏ τ, β ^ (2 * k + 6 * c τ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ ?_
        rw [pow_add, mul_comm 2 k, pow_mul, pow_mul]
        gcongr
        · calc (k.factorial : ℝ) * (m * k * N) ^ k ≤ (k : ℝ) ^ k * (m * k * N) ^ k := by
                gcongr; exact_mod_cast Nat.factorial_le_pow k
            _ = (k * (m * k * N)) ^ k := (mul_pow _ _ _).symm
            _ ≤ β ^ k := by gcongr
        · calc (k : ℝ) * (k * (m * k * N)) ^ 2 ≤ β * β ^ 2 := by gcongr; exact hka.trans ha
            _ = β ^ 3 := by ring
            _ ≤ β ^ 6 := pow_le_pow_right₀ hβ (by norm_num)
    _ = β ^ (∑ τ, (2 * k + 6 * c τ)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := by
      refine pow_le_pow_right₀ hβ ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.mul_sum,
        smul_eq_mul, ← hm]
      have : m * (2 * k) = 2 * (m * k) := by ring
      omega

/-- The free-level short-basis threshold of the source weight is at most `exp(u_E) / 4^f`. -/
private theorem prod_shortBasisBound_le_budget :
    ∏ τ, (((Nat.factorial n₀ : ℝ) *
        (finrank ℚ E * (n₀ : ℕ) * (P.d * P.q₁ (22 * D.e) : ℕ) / 2 : ℝ) ^ n₀) ^ 2 *
      (((n₀ : ℕ) : ℝ) * (((n₀ : ℕ) : ℝ) *
        (finrank ℚ E * (n₀ : ℕ) * (P.d * P.q₁ (22 * D.e) : ℕ) / 2)) ^ 2) ^
          (D.sourceWeightDiagram τ).card) ≤
      exp ((f : ℝ) * x * D.b * log D.b ^ 3) / (4 : ℝ) ^ f := by
  have : IsCMField E := IsCMField.of_isAbelianGalois E
  have hrank : finrank ℚ E = 2 * f := IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace E
  have hshort (τ : InfinitePlace E) : ((D.sourceWeightDiagram τ).cells.filter fun c ↦
      (D.sourceWeightDiagram τ).colLen c.2 < n₀) = (D.sourceWeightDiagram τ).cells :=
    Finset.filter_eq_self.mpr fun c hc ↦ by
      rw [D.colLen_sourceWeightDiagram_of_mem ((YoungDiagram.mem_cells c).mp hc)]
      exact D.one_lt_sourceRank
  have hb := D.sourceWeightThreshold_le_budget
  simp only [hshort] at hb
  rw [hrank]
  refine (prod_shortBasisBound_le D.one_lt_sourceRank.le
    (Nat.mul_pos P.prime_d.pos (P.q₁_pos _)) fun τ ↦ (D.sourceWeightDiagram τ).card).trans ?_
  simpa only [Nat.cast_mul] using hb

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The `B`-short source forms: integral at every `p`-adic embedding of `ℂ`, with every conjugate
of every value of squared Gram norm at most `B`. -/
def shortSourceForms (B : ℝ) : Set D.sourceForms :=
  {φ | (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), φ ∈ D.integralSourceForms p j) ∧
    ∀ (σ : ℂ →+* ℂ) g, ‖star (σ ∘ (φ.val.val g).coords) ⬝ᵥ
      (prodGramMatrix ℂ (fun _ ↦ n₀) D.sourceWeightDiagram *ᵥ (σ ∘ (φ.val.val g).coords))‖ ≤ B}

theorem mem_shortSourceForms {B : ℝ} {φ : D.sourceForms} : φ ∈ D.shortSourceForms B ↔
    (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), φ ∈ D.integralSourceForms p j) ∧
      ∀ (σ : ℂ →+* ℂ) g, ‖star (σ ∘ (φ.val.val g).coords) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ n₀) D.sourceWeightDiagram *ᵥ (σ ∘ (φ.val.val g).coords))‖ ≤ B :=
  Iff.rfl

/-- **Short source forms span.** The source forms that are integral at every `p`-adic embedding
of `ℂ` and whose values have every conjugate of squared Gram norm at most
`exp(f x b (log b)³) / 4^f` span the source forms. -/
theorem span_shortSourceForms_eq_top :
    Submodule.span ℂ (D.shortSourceForms (exp ((f : ℝ) * x * D.b * log D.b ^ 3) / (4 : ℝ) ^ f)) =
      ⊤ :=
  (P.hostCMType (22 * D.e)).span_short_integralFormsOfLevel_eq_top D.sourceWeightDiagram 0
    D.isUnitaryLevel_sourceLevel D.mackeySubgroup_sourceLevel_eq_bot
    (Nat.mul_pos P.prime_d.pos (P.q₁_pos _)).ne'
    D.natCast_d_mul_q₁_mem_differentIdeal D.prod_shortBasisBound_le_budget

/-- The values at `g` that are integral at every `p`-adic embedding of `ℂ`. -/
private noncomputable def integralValuesAt (g : finiteAdelicUnitaryGroup E (Fin n₀)) :
    AddSubgroup W where
  carrier := {w | ∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), weylGauge (N := fun _ ↦ n₀) j
    D.sourceWeightDiagram 0 (padicComponents p fun τ ↦
      j.comp (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))) g w.coords ≤ 1}
  zero_mem' p _ j := by simp
  add_mem' hv hw p _ j := by
    simpa using (isNonarchimedean_weylGauge _ _ _).trans (max_le (hv p j) (hw p j))
  neg_mem' hv p _ j := by simpa using hv p j

/-- The Gram norm of the conjugate of a value by `σ`. -/
private noncomputable def gramSeminorm (σ : ℂ →+* ℂ) : AddGroupSeminorm W where
  toFun w := ‖(WeylCoord.toCoords _ _).symm (σ ∘ w.coords)‖
  map_zero' := by
    have h : σ ∘ (0 : W).coords = 0 := funext fun _ ↦ by simp [WeylCoord.coords_zero]
    rw [h, map_zero, norm_zero]
  add_le' v w := by
    simp only [WeylCoord.coords_add, Function.comp_def, Pi.add_apply, map_add, ← Pi.add_def]
    exact norm_add_le _ _
  neg' w := by
    simp only [WeylCoord.coords_neg, Function.comp_def, Pi.neg_apply, map_neg, ← Pi.neg_def]
    exact norm_neg _

omit [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))] in
private theorem gramSeminorm_sq (σ : ℂ →+* ℂ) (w : W) :
    D.gramSeminorm σ w ^ 2 = ‖star (σ ∘ w.coords) ⬝ᵥ
      (prodGramMatrix ℂ (fun _ ↦ n₀) D.sourceWeightDiagram *ᵥ (σ ∘ w.coords))‖ := by
  have hG := (posDef_prodGramMatrix_complex (N := fun _ ↦ n₀)
    D.sourceWeightDiagram).posSemidef.dotProduct_mulVec_nonneg (σ ∘ w.coords)
  -- `gramSeminorm σ w` is by definition the `WeylCoord` norm of `σ ∘ w.coords`; the coercion of
  -- an `AddGroupSeminorm` structure has no simp lemma unfolding it to this field.
  change ‖(WeylCoord.toCoords _ _).symm (σ ∘ w.coords)‖ ^ 2 = _
  rw [WeylCoord.norm_sq_eq, LinearEquiv.apply_symm_apply]
  exact (congrArg Complex.re (Complex.norm_of_nonneg' hG)).symm.trans (Complex.ofReal_re _)

private theorem short_iff (B : ℝ) (φ : D.sourceForms) :
    ((∀ g, φ.val.val g ∈ D.integralValuesAt g) ∧
      ∀ σ g, D.gramSeminorm σ (φ.val.val g) ^ 2 ≤ B) ↔ φ ∈ D.shortSourceForms B := by
  simp only [gramSeminorm_sq, mem_shortSourceForms, CMType.mem_integralFormsOfLevel]
  exact and_congr ⟨fun h p _ j g ↦ h g p j, fun h g p _ j ↦ h p j g⟩ Iff.rfl

/-- **Short ramified source forms span.** The ramified source forms that are integral at every
`p`-adic embedding of `ℂ` and whose values have every conjugate of squared Gram norm at most
`exp(f x b (log b)³)` span the ramified source forms. -/
theorem span_ramifiedSourceForms_inter_shortSourceForms_eq :
    Submodule.span ℂ (D.ramifiedSourceForms ∩
      D.shortSourceForms (exp ((f : ℝ) * x * D.b * log D.b ^ 3))) = D.ramifiedSourceForms := by
  classical
  let l := (Finset.univ : Finset D.levelPrimePlaces).toList.map D.sourceScaling
  have hN : D.N - 1 ≠ 0 := by have := D.prime_N.two_le; omega
  have hspan : Submodule.span ℂ {φ : D.sourceForms | (∀ g, φ.val.val g ∈ D.integralValuesAt g) ∧
      ∀ σ g, D.gramSeminorm σ (φ.val.val g) ^ 2 ≤
        exp ((f : ℝ) * x * D.b * log D.b ^ 3) / (4 : ℝ) ^ f} = ⊤ := by
    simpa only [D.short_iff, Set.ofPred_mem_eq] using D.span_shortSourceForms_eq_top
  have h := FramedHermitianSpace.span_short_eq_iInf_ker_centralizer_geom_sum _ D.sourceWeightRep 1
    l (List.pairwise_map.2 (List.pairwise_of_forall fun v w ↦ ?_)) (Nat.cast_ne_zero.2 hN).isUnit
    (fun z hz ↦ ?_)
    D.integralValuesAt (fun z hz g w hw p _ j ↦ ?_) D.gramSeminorm hspan
  · have hl : l.length = f := by simp [l, D.card_levelPrimePlaces]
    have hU : (⨅ z ∈ l, LinearMap.ker (∑ k ∈ Finset.range (D.N - 1),
        (FramedHermitianSpace.standard E (Fin n₀)).algebraicModularFormsOfLevelCentralizerAction
          D.sourceWeightRep 1 z ^ k)) = D.ramifiedSourceForms := by
      ext φ
      simp only [l, Submodule.mem_iInf, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
        forall_const, ramifiedSourceForms_def, scalingAction_def]
    dsimp only at h
    rw [hU, hl, mul_div_cancel₀ _ (by positivity)] at h
    simpa only [D.short_iff, Set.inter_def, SetLike.mem_coe] using h
  · rw [← Submonoid.commute_coe_coe, coe_sourceScaling, coe_sourceScaling]
    exact commute_integralScalar _ _
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    refine ⟨?_, rfl⟩
    rw [coe_sourceScaling, integralScalar_scalingGenerator_pow_mem_sourceLevel_iff]
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz
    have h := hw p j
    rwa [coe_sourceScaling, weylGauge_padicComponents_mul p _ _
      (integralAdelicUnitaryGroup_le_integralOn _
        (integralScalar_mem_integralAdelicUnitaryGroup _))] at h

end TauCeti.OneSidedBound.AdmissibleData
