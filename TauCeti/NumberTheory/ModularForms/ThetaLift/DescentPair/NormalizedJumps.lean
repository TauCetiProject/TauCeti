/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.NumberField.CMType.WeightJumps
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.GaloisCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicTwist
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Normalizing character and normalized Hodge–Tate jumps of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) over a CM field `E` with CM type `Φ`,
relating a hermitian space `W` of rank `r_O = card r` (with `r₋ = O.negCount` minus signs) to the
standard definite space `V` of rank `n > r_O`, and let `t_O = n - r_O`.

Given Weil data `W` with splitting character `υ`, the **normalizing Hecke character** of `O`
(`TauCeti.ThetaLift.DescentPair.normalizingHeckeChar`) is the algebraic Hecke character
`y ↦ ν_W(y / conj y)⁻¹ · υ(y)^{r_O} · ‖y‖^{r_O / 2}`, where `ν_W = O.charW W = υ^{r₋}`. It is
everywhere unramified
(`TauCeti.ThetaLift.DescentPair.conductorExponent_normalizingHeckeChar_eq_zero`)
and has algebraic infinity type `O.normalizingInfinityType` equal to `r_O - r₋` on `Φ` and `r₋`
off `Φ` (`TauCeti.ThetaLift.DescentPair.infinityType_normalizingHeckeChar`). Its `p`-adic Galois
character is the **normalizing avatar** `χ_O`
(`TauCeti.ThetaLift.DescentPair.normalizingAvatar`).

The **normalized Hodge–Tate jumps** `J_O` of `O`
(`TauCeti.ThetaLift.DescentPair.normalizedJumps`) are the jumps of the weight
`columnEmbeddingWeight n O.columnWeight O.detWeight` of `O` on `V`, lowered at each complex
embedding `σ : E →+* ℂ` by `O.normalizingInfinityType σ`. They consist of `n` pairwise distinct
integers (`TauCeti.ThetaLift.DescentPair.card_normalizedJumps`,
`TauCeti.ThetaLift.DescentPair.nodup_normalizedJumps`), satisfy conjugate self-duality with twist
`t_O` (`TauCeti.ThetaLift.DescentPair.normalizedJumps_apply_star`), and are expressed in terms of
the doubled Harish-Chandra parameter `O.paramV`
(`TauCeti.ThetaLift.DescentPair.normalizedJumps_eq_map_paramV`). When `n` is even and a doubled
parameter `l` on `W` fits `O` (`TauCeti.ThetaLift.DescentPair.FitsParams`), `J_O(σ)` splits as
`0, 1, …, t_O - 1` together with the `(t_O - 1 ∓ (l_c(v) - 2 w_O(v))) / 2` over `c : r`, with
exact division by `2` (`TauCeti.ThetaLift.DescentPair.FitsParams.normalizedJumps_eq_range_add_map`).

## Main definitions

* `TauCeti.ThetaLift.DescentPair.normalizingInfinityType`: the infinity type `r_O - r₋` on `Φ`
  and `r₋` off `Φ`.
* `TauCeti.ThetaLift.DescentPair.normalizingHeckeChar`: the algebraic Hecke character
  `y ↦ ν_W(y / conj y)⁻¹ · υ(y)^{r_O} · ‖y‖^{r_O / 2}`.
* `TauCeti.ThetaLift.DescentPair.normalizingAvatar`: the `p`-adic Galois character `χ_O`.
* `TauCeti.ThetaLift.DescentPair.normalizedJumps`: the normalized Hodge–Tate jumps `J_O`.

## Main results

* `TauCeti.ThetaLift.DescentPair.infinityType_normalizingHeckeChar`,
  `TauCeti.ThetaLift.DescentPair.conductorExponent_normalizingHeckeChar_eq_zero`,
  `TauCeti.ThetaLift.DescentPair.coe_finiteComponent_normalizingHeckeChar`,
  `TauCeti.ThetaLift.DescentPair.coe_normalizingAvatar_frob`: infinity type, everywhere
  unramifiedness, and Frobenius value of `normalizingHeckeChar` and `normalizingAvatar`.
* `TauCeti.ThetaLift.DescentPair.card_normalizedJumps`,
  `TauCeti.ThetaLift.DescentPair.nodup_normalizedJumps`,
  `TauCeti.ThetaLift.DescentPair.normalizedJumps_apply_star`: cardinality, distinctness, and
  conjugate self-duality of `normalizedJumps`.
* `TauCeti.ThetaLift.DescentPair.normalizedJumps_eq_map_paramV`: formula in terms of `O.paramV`.
* `TauCeti.ThetaLift.DescentPair.normalizedJumps_eq_range_add_map_of_image_eq` and
  `TauCeti.ThetaLift.DescentPair.FitsParams.normalizedJumps_eq_range_add_map`: decomposition of
  `normalizedJumps` for even `n` and a fitting parameter `l`.

## Attribution

Adapted from `New.Selmer.normalizingAvatar`
(`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`) and
`New.Selmer.normalisedJumps`, `New.Selmer.normalisedJumps_eq_map_hcParameter`, and
`New.Selmer.normalisedJumps_eq_range_add_map`
(`src/New/Congruences/GaloisRepresentations/BaseLevelOfLabel.lean`) of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.DiscreteSeries TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped WithZero

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-! ### Normalizing character and its `p`-adic avatar -/

open scoped Classical in
/-- The algebraic infinity type of the normalizing character of `O`: `card r - O.negCount` on `Φ`
and `O.negCount` off `Φ`. -/
def normalizingInfinityType : AlgebraicInfinityType E :=
  fun σ ↦ if σ ∈ Φ then (Fintype.card r : ℤ) - O.negCount else O.negCount

/-- On the CM type `Φ`, `normalizingInfinityType` is `card r - O.negCount`. -/
theorem normalizingInfinityType_of_mem {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    O.normalizingInfinityType σ = (Fintype.card r : ℤ) - O.negCount :=
  ite_eq_left hσ

/-- Off the CM type `Φ`, `normalizingInfinityType` is `O.negCount`. -/
theorem normalizingInfinityType_of_notMem {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    O.normalizingInfinityType σ = O.negCount :=
  ite_eq_right hσ

/-- At conjugate embeddings, `normalizingInfinityType` sums to `card r`. -/
theorem normalizingInfinityType_add_star (σ : E →+* ℂ) :
    O.normalizingInfinityType σ + O.normalizingInfinityType (star σ) = Fintype.card r := by
  by_cases hσ : σ ∈ Φ
  · rw [O.normalizingInfinityType_of_mem hσ,
      O.normalizingInfinityType_of_notMem (by rwa [Φ.star_mem_iff, not_not])]
    ring
  · rw [O.normalizingInfinityType_of_notMem hσ,
      O.normalizingInfinityType_of_mem ((Φ.star_mem_iff σ).2 hσ)]
    ring

/-- The **normalizing Hecke character** of `O` for Weil data `W`: the algebraic Hecke character
`y ↦ ν_W(y / conj y)⁻¹ · υ(y)^{r_O} · ‖y‖^{r_O / 2}`. -/
def normalizingHeckeChar (W : WeilData Φ) : HeckeCharacter E :=
  normOneTwist W.υ (O.charWAut W)⁻¹ (-(Fintype.card r : ℤ)) 0

/-- Unfolding lemma for `normalizingHeckeChar`. -/
theorem normalizingHeckeChar_def (W : WeilData Φ) :
    O.normalizingHeckeChar W =
      normOneTwist W.υ (O.charWAut W)⁻¹ (-(Fintype.card r : ℤ)) 0 :=
  (rfl)

/-- The infinity type of `normalizingHeckeChar` is `normalizingInfinityType`. -/
@[simp]
theorem infinityType_normalizingHeckeChar (W : WeilData Φ) :
    (O.normalizingHeckeChar W).infinityType = O.normalizingInfinityType.toContinuous := by
  obtain ⟨hinv_prin, hinv_eq⟩ := O.charWAut_inv_eq W
  rw [normalizingHeckeChar_def, hinv_eq]
  have h := (O.hasWeightTamePart_charW (Q := ∅) W).inv.infinityType_normOneTwist W.isSplitting
    hinv_prin (-(Fintype.card r : ℤ)) 0
  rw [h]
  congr 1
  funext σ
  by_cases hσ : σ ∈ Φ
  · rw [ite_eq_left hσ, O.normalizingInfinityType_of_mem hσ]
    simp only [Pi.neg_apply]
    ring
  · rw [ite_eq_right hσ, O.normalizingInfinityType_of_notMem hσ]
    simp only [Pi.neg_apply]
    ring

/-- The normalizing Hecke character is unramified at every finite place. -/
@[simp]
theorem conductorExponent_normalizingHeckeChar_eq_zero (W : WeilData Φ)
    (v : HeightOneSpectrum (𝓞 E)) :
    (O.normalizingHeckeChar W).conductorExponent v = 0 := by
  obtain ⟨hinv_prin, hinv_eq⟩ := O.charWAut_inv_eq W
  rw [normalizingHeckeChar_def, hinv_eq]
  exact (O.hasWeightTamePart_charW (Q := ∅) W).inv.conductorExponent_normOneTwist_eq_zero
    W.isSplitting hinv_prin (-(Fintype.card r : ℤ)) 0
    (Finset.notMem_empty v) (Finset.notMem_empty v.conjPlace)

/-- At a uniformiser `ϖ` of `E_w`, the finite component of `normalizingHeckeChar` is the inverse
of `W.frobeniusValue (O.charW W) (Fintype.card r) w ϖ`. -/
theorem coe_finiteComponent_normalizingHeckeChar (W : WeilData Φ)
    (w : HeightOneSpectrum (𝓞 E)) (ϖ : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (u : w.adicCompletion E)}) :
    ((O.normalizingHeckeChar W).finiteComponent w ϖ.val : ℂ) =
      (W.frobeniusValue (O.charW W) (Fintype.card r) w ϖ)⁻¹ := by
  rw [normalizingHeckeChar_def,
    coe_finiteComponent_normOneTwist_of_valued_eq_exp_neg_one _ _ _ _ _
      (isUniformizer_adicCompletion_iff.mp ϖ.prop),
    W.frobeniusValue_def]
  simp only [Subgroup.coe_inv, inv_apply, O.charWAut_apply, Units.val_inv_eq_inv_val,
    Circle.toUnits_apply, Units.val_mk0, neg_neg, zpow_natCast, mul_zero, sub_zero, zpow_neg,
    mul_inv_rev, inv_pow, inv_inv]
  ring

/-- The **normalizing avatar** `χ_O` of `O`: the `p`-adic Galois character attached to
`O.normalizingHeckeChar W` through `ι : ℂ →+* ℚ_pᵃˡᵍ`. -/
def normalizingAvatar (W : WeilData Φ) {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p) :
    Field.absoluteGaloisGroup E →ₜ* (PadicAlgCl p)ˣ :=
  galoisCharacter (O.normalizingHeckeChar W) (O.infinityType_normalizingHeckeChar W) ι

/-- Unfolding lemma for `normalizingAvatar`. -/
theorem normalizingAvatar_def (W : WeilData Φ) {p : ℕ} [Fact p.Prime] (ι : ℂ →+* PadicAlgCl p) :
    O.normalizingAvatar W ι =
      galoisCharacter (O.normalizingHeckeChar W) (O.infinityType_normalizingHeckeChar W) ι :=
  (rfl)

/-- **Frobenius value of the normalizing avatar away from `p`.** At a Frobenius datum `y` whose
place does not divide `p`, the normalizing avatar evaluates at `y.frob` to the inverse of the
`ι`-image of `W.frobeniusValue (O.charW W) (Fintype.card r) y.place ϖ` for any uniformiser `ϖ`. -/
theorem coe_normalizingAvatar_frob (W : WeilData Φ) {p : ℕ} [Fact p.Prime]
    (ι : ℂ →+* PadicAlgCl p) {y : TauCeti.GaloisRep.FrobeniusDatum E}
    (hp : (p : 𝓞 E) ∉ y.place.asIdeal)
    (ϖ : {u : (y.place.adicCompletion E)ˣ //
      (Valued.v : Valuation (y.place.adicCompletion E) ℤᵐ⁰).IsUniformizer
        (u : y.place.adicCompletion E)}) :
    (O.normalizingAvatar W ι y.frob : PadicAlgCl p) =
      (ι (W.frobeniusValue (O.charW W) (Fintype.card r) y.place ϖ))⁻¹ := by
  rw [normalizingAvatar_def,
    coe_galoisCharacter_frob_of_notMem _ _ ι hp
      (O.conductorExponent_normalizingHeckeChar_eq_zero W y.place)
      (isUniformizer_adicCompletion_iff.mp ϖ.prop),
    O.coe_finiteComponent_normalizingHeckeChar W y.place ϖ, map_inv₀]

/-! ### Normalized Hodge–Tate jumps -/

/-- The **normalized Hodge–Tate jumps** `J_O` of `O`: the jumps of the weight
`columnEmbeddingWeight n O.columnWeight O.detWeight` on `V`, lowered at each embedding `σ` by the
infinity type `O.normalizingInfinityType σ` of the normalizing character. -/
def normalizedJumps (σ : E →+* ℂ) : Multiset ℤ :=
  (Φ.weightJumps (columnEmbeddingWeight n O.columnWeight O.detWeight) σ).map
    (· - O.normalizingInfinityType σ)

/-- Unfolding lemma for `normalizedJumps`. -/
theorem normalizedJumps_def (σ : E →+* ℂ) :
    O.normalizedJumps σ =
      (Φ.weightJumps (columnEmbeddingWeight n O.columnWeight O.detWeight) σ).map
        (· - O.normalizingInfinityType σ) :=
  (rfl)

/-- Membership in `normalizedJumps` shifts membership in `weightJumps` by
`normalizingInfinityType`. -/
@[simp]
theorem mem_normalizedJumps {σ : E →+* ℂ} {u : ℤ} :
    u ∈ O.normalizedJumps σ ↔
      u + O.normalizingInfinityType σ ∈
        Φ.weightJumps (columnEmbeddingWeight n O.columnWeight O.detWeight) σ := by
  simp only [normalizedJumps, Multiset.mem_map, sub_eq_iff_eq_add, exists_eq_right]

/-- There are `n` normalized Hodge–Tate jumps at every complex embedding. -/
@[simp]
theorem card_normalizedJumps (σ : E →+* ℂ) : (O.normalizedJumps σ).card = n := by
  simp [normalizedJumps]

/-- The normalized Hodge–Tate jumps at every complex embedding are pairwise distinct. -/
theorem nodup_normalizedJumps (σ : E →+* ℂ) : (O.normalizedJumps σ).Nodup :=
  (Φ.nodup_weightJumps _ σ).map fun _ _ h ↦ sub_left_inj.1 h

/-- Conjugate self-duality of the normalized jumps with twist `t_O = n - card r`: replacing `σ`
by `star σ` sends every normalized jump `u` to `(n - card r) - 1 - u`. -/
theorem normalizedJumps_apply_star (σ : E →+* ℂ) :
    O.normalizedJumps (star σ) =
      (O.normalizedJumps σ).map fun u ↦ ((n - Fintype.card r : ℕ) : ℤ) - 1 - u := by
  have hlt : Fintype.card r < n := O.card_lt
  have hsum := O.normalizingInfinityType_add_star σ
  rw [normalizedJumps, Φ.weightJumps_apply_star, normalizedJumps, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun u _ ↦ ?_
  simp only [Function.comp_apply]
  omega

open scoped Classical in
/-- The numerator in the `paramV` formula for `normalizedJumps` is even at every index `p : Fin n`,
so the division by `2` in `normalizedJumps_eq_map_paramV` is exact. -/
theorem even_rankDiff_sub_one_sub_paramV (σ : E →+* ℂ) (p : Fin n) :
    Even (((n - Fintype.card r : ℕ) : ℤ) - 1 -
      (if σ ∈ Φ then (1 : ℤ) else -1) *
        (O.paramV (InfinitePlace.mk σ) p - 2 * O.negCount + Fintype.card r)) := by
  have hlt : Fintype.card r < n := O.card_lt
  rw [O.paramV_eq (InfinitePlace.mk σ) p, Int.even_iff]
  split_ifs <;> omega

open scoped Classical in
/-- Explicit formula for `normalizedJumps` in terms of the doubled Harish-Chandra parameter
`O.paramV`: at `σ` over `v = InfinitePlace.mk σ`, the jumps are
`(t_O - 1 ∓ (O.paramV v p - 2 r₋ + r_O)) / 2` for `p : Fin n`, with the minus sign when `σ ∈ Φ`
and the plus sign otherwise (the division is exact by `even_rankDiff_sub_one_sub_paramV`). -/
theorem normalizedJumps_eq_map_paramV (σ : E →+* ℂ) :
    O.normalizedJumps σ = (Finset.univ : Finset (Fin n)).val.map fun p : Fin n ↦
      (((n - Fintype.card r : ℕ) : ℤ) - 1 -
        (if σ ∈ Φ then (1 : ℤ) else -1) *
          (O.paramV (InfinitePlace.mk σ) p - 2 * O.negCount + Fintype.card r)) / 2 := by
  have hlt : Fintype.card r < n := O.card_lt
  rw [normalizedJumps, ← Φ.map_weightExponent _ σ, Multiset.map_map]
  by_cases hσ : σ ∈ Φ
  · refine Multiset.map_congr rfl fun p _ ↦ ?_
    rw [Function.comp_apply, Φ.weightExponent_of_mem _ hσ, O.normalizingInfinityType_of_mem hσ,
      O.paramV_eq, ite_eq_left hσ]
    omega
  · -- Off `Φ`, `weightExponent` reads `p.rev`, so reindex `Fin n` by `Fin.revPerm`.
    conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, Fin.revPerm_apply,
      Φ.weightExponent_of_notMem _ hσ, Fin.rev_rev, Fin.val_rev,
      O.normalizingInfinityType_of_notMem hσ, O.paramV_eq, ite_eq_right hσ]
    omega

open scoped Classical in
/-- **Decomposition of the normalized jumps for even `n`.** Suppose `n` is even and the shifted
entries of `O.paramV` at `v = InfinitePlace.mk σ` are the shifted entries of `l : r → ℤ` (for
shift `n / 2 + e`) together with `doubledBlock (n - card r)`. Then `O.normalizedJumps σ` consists
of `0, 1, …, (n - card r) - 1` and `(n - card r - 1 ∓ (l c - 2 e)) / 2` over `c : r`, with the
minus sign when `σ ∈ Φ` and the plus sign otherwise. -/
theorem normalizedJumps_eq_range_add_map_of_image_eq (h_even : Even n) (σ : E →+* ℂ)
    {e : ℤ} {l : r → ℤ}
    (h_img : Finset.univ.image (shiftedEntry O.negCount (Fintype.card r)
        (O.paramV (InfinitePlace.mk σ))) =
      Finset.univ.image (shiftedEntry ((n / 2 : ℕ) + e) n l) ∪
        doubledBlock (n - Fintype.card r)) :
    O.normalizedJumps σ =
      (Multiset.range (n - Fintype.card r)).map (Nat.cast : ℕ → ℤ) +
        (Finset.univ : Finset r).val.map fun c : r ↦
          (((n - Fintype.card r : ℕ) : ℤ) - 1 -
            (if σ ∈ Φ then (1 : ℤ) else -1) * (l c - 2 * e)) / 2 := by
  have hlt : Fintype.card r < n := O.card_lt
  obtain ⟨m, hm⟩ := h_even
  have hdiv : 2 * (n / 2 : ℕ) = n := by omega
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (O.nodup_normalizedJumps σ)).2
    fun u hu ↦ ?_) ?_
  · rw [O.normalizedJumps_eq_map_paramV] at hu
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hu
    have hs : shiftedEntry O.negCount (Fintype.card r) (O.paramV (InfinitePlace.mk σ)) p ∈
        Finset.univ.image (shiftedEntry ((n / 2 : ℕ) + e) n l) ∪
          doubledBlock (n - Fintype.card r) := by
      rw [← h_img]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_range]
    rcases Finset.mem_union.1 hs with h_entry | h_block
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h_entry
      have h_shift : O.paramV (InfinitePlace.mk σ) p - 2 * O.negCount + Fintype.card r =
          l c - 2 * e := by
        simp only [shiftedEntry_def] at hc
        omega
      exact .inr ⟨c, Finset.mem_univ_val c, by rw [h_shift]⟩
    · rw [doubledBlock_def] at h_block
      obtain ⟨b, hb, h_eq⟩ := Finset.mem_image.1 h_block
      rw [Finset.mem_range] at hb
      simp only [shiftedEntry_def] at h_eq
      rw [← h_eq]
      by_cases hσ : σ ∈ Φ
      · exact .inl ⟨b, hb, by rw [ite_eq_left hσ]; omega⟩
      · exact .inl ⟨n - Fintype.card r - 1 - b, Nat.sub_one_sub_lt hb,
          by rw [ite_eq_right hσ]; omega⟩
  · simp only [card_normalizedJumps, Multiset.card_add, Multiset.card_map, Multiset.card_range,
      Finset.card_val, Finset.card_univ]
    omega

namespace FitsParams

variable {O} {l : InfinitePlace E → r → ℤ}

open scoped Classical in
/-- For even `n` and a fitting parameter `l`, the numerator in
`FitsParams.normalizedJumps_eq_range_add_map` is even at every index `c : r`, so the division
by `2` is exact. -/
theorem even_rankDiff_sub_one_sub_weight (h_even : Even n) (h_fits : O.FitsParams l)
    (σ : E →+* ℂ) (c : r) :
    Even (((n - Fintype.card r : ℕ) : ℤ) - 1 -
      (if σ ∈ Φ then (1 : ℤ) else -1) *
        (l (InfinitePlace.mk σ) c - 2 * O.weight (InfinitePlace.mk σ))) := by
  have hlt : Fintype.card r < n := O.card_lt
  obtain ⟨m, hm⟩ := h_even
  have hpar := (h_fits.isBlockRule (InfinitePlace.mk σ)).left.parity c
  rw [Int.even_iff] at hpar ⊢
  split_ifs <;> omega

open scoped Classical in
/-- **Normalized jumps for a fitting parameter.** When `n` is even and `l` fits `O`, the
normalized jumps `O.normalizedJumps σ` at `σ` over `v = InfinitePlace.mk σ` consist of
`0, 1, …, (n - card r) - 1` and `(n - card r - 1 ∓ (l v c - 2 O.weight v)) / 2` over `c : r`,
with the minus sign when `σ ∈ Φ` and the plus sign otherwise (the division is exact by
`even_rankDiff_sub_one_sub_weight`). -/
theorem normalizedJumps_eq_range_add_map (h_even : Even n) (h_fits : O.FitsParams l)
    (σ : E →+* ℂ) :
    O.normalizedJumps σ =
      (Multiset.range (n - Fintype.card r)).map (Nat.cast : ℕ → ℤ) +
        (Finset.univ : Finset r).val.map fun c : r ↦
          (((n - Fintype.card r : ℕ) : ℤ) - 1 - (if σ ∈ Φ then (1 : ℤ) else -1) *
            (l (InfinitePlace.mk σ) c - 2 * O.weight (InfinitePlace.mk σ))) / 2 :=
  O.normalizedJumps_eq_range_add_map_of_image_eq h_even σ <| by
    simpa only [Fintype.card_fin] using
      (h_fits.isBlockRule (InfinitePlace.mk σ)).entries_of_le (by simpa using O.card_lt.le)

end FitsParams

end TauCeti.ThetaLift.DescentPair
