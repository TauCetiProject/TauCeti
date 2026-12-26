/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Log.SoftMaximum.WithBot
public import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
public import TauCeti.LinearAlgebra.CoordTensor.FlexiblePrice
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-!
# Local prices of tensors over a valued field, and cut prices

Let `K` be a field, `v` a nonarchimedean absolute value on `K` and `X` a set of sites. A *width
function* on `X` is a function `W` on the finite subsets of `X` that is nonnegative on nonempty
sets and vanishes on single points. A *local price* for `v` at the width `W`,
`TauCeti.IsLocalPrice v W F`, is a flexible price `F` for `v` on `X` (`TauCeti.IsFlexiblePrice`)
with the exact direct-sum law

`F(T₁ + ⋯ + T_m) = soft_(W S)(F T₁, …, F T_m)`

for every block family `T₁, …, T_m` (`TauCeti.CoordTensor.IsBlockFamily`) of tensors on every
nonempty finite set `S` of sites, where `soft_w` is the soft maximum `TauCeti.softMax`. The law
holds for block families indexed by any finite type (`TauCeti.IsLocalPrice.map_sum_of_fintype`).

The *cut prices* are the basic examples. For `A ⊆ X` and `g ≥ 0`, the cut price
`TauCeti.cutPrice A g` gives a nonzero tensor on `S` the value `g · log₂` of its flattening rank
across the sites of `S` lying in `A`, and the value `-∞` to zero tensors. It is a local price for
the trivial absolute value at the cut width `TauCeti.cutWidth A g`, which is `g` on the sets
meeting both `A` and its complement and `0` on the others (`TauCeti.isLocalPrice_cutPrice`). The
flattening rank is multiplicative under `⊗`, invariant under nonzero scaling and padding, and does
not increase under restriction. When `S` meets both sides of the cut, the members of a block family
on `S` have disjoint rows and disjoint columns in the flattening, so their ranks add, as the soft
maximum at width `g` asks of `2 ^ (F / g)`; when `S` lies on one side, all the ranks are at most
`1` and the law is the maximum. A cut price is not a flexible price for any absolute value that
differs from `1` at a nonzero element (`TauCeti.abv_eq_one_of_isFlexiblePrice_cutPrice`).

The entry size `e_v(T) = log₂ max_x v(T_x)` is the other basic example: the nonzero coordinates of
the sum of a block family are coordinates of single members
(`TauCeti.CoordTensor.IsBlockFamily.entrySize_sum`), so it is a local price at width `0`.
It is a local price at no other width function (`TauCeti.isLocalPrice_entrySize_iff`), since a
label `Δ_S(2)` and the two members of its block family all have entry size `0`.

## Main definitions

* `TauCeti.IsLocalPrice`: local prices for an absolute value at a width function.
* `TauCeti.cutWidth`: the cut width of a set of sites.
* `TauCeti.cutPrice`: the cut price across a set of sites.

## Main results

* `TauCeti.IsLocalPrice.map_sum_of_fintype`: the direct-sum law for block families indexed by any
  finite type.
* `TauCeti.cutWidth_of_mem_of_notMem`, `TauCeti.cutWidth_of_forall`: the two values of the cut
  width.
* `TauCeti.cutPrice_of_coeff_eq_zero`, `TauCeti.cutPrice_of_coeff_ne_zero`,
  `TauCeti.cutPrice_eq_bot_iff`: the values of the cut price.
* `TauCeti.cutPrice_of_forall`: on a set of sites on one side of the cut, the cut price of a
  nonzero tensor is `0`.
* `TauCeti.cutPrice_zero`: for `g = 0`, the cut price of a nonzero tensor is `0`.
* `TauCeti.cutPrice_mul`, `TauCeti.cutPrice_smul`, `TauCeti.cutPrice_le_of_restrictLE`,
  `TauCeti.cutPrice_pad`: the cut price is additive under `⊗`, invariant under nonzero scaling and
  padding, and for `g ≥ 0` does not increase under restriction.
* `TauCeti.cutPrice_sum_of_isBlockFamily`: the direct-sum law of cut prices at the cut width.
* `TauCeti.isLocalPrice_cutPrice`: the cut price is a local price for the trivial absolute value at
  the cut width.
* `TauCeti.abv_eq_one_of_isFlexiblePrice_cutPrice`: a cut price is a flexible price only for an
  absolute value that is `1` at every nonzero element.
* `TauCeti.isLocalPrice_entrySize_iff`: the entry size is a local price exactly at the width
  functions vanishing on nonempty sets.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. Section A1 and
  Theorem A.1 (1)–(2), pp. 5–6: direct sums on a set of points and the direct-sum rule of the price
  functionals, there with the mean-width diversity of the plane as width function. That paper uses
  natural logarithms.
-/

public section

namespace TauCeti

open CoordTensor Finset

variable {K X : Type*}

section CutWidth

/-- The cut width of `A ⊆ X` with value `g`: `g` on the finite sets that meet both `A` and its
complement, `0` on the others. -/
noncomputable def cutWidth (A : Set X) (g : ℝ) (S : Finset X) : ℝ := by
  classical exact if (∃ a ∈ S, a ∈ A) ∧ ∃ b ∈ S, b ∉ A then g else 0

variable {A : Set X} {g : ℝ} {S : Finset X}

/-- On a set meeting both `A` and its complement, the cut width is `g`. -/
theorem cutWidth_of_mem_of_notMem {a b : X} (ha : a ∈ S) (haA : a ∈ A) (hb : b ∈ S)
    (hbA : b ∉ A) : cutWidth A g S = g :=
  ite_eq_left ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩

/-- On a set lying in `A` or in its complement, the cut width is `0`. -/
theorem cutWidth_of_forall (h : (∀ s ∈ S, s ∈ A) ∨ ∀ s ∈ S, s ∉ A) : cutWidth A g S = 0 := by
  refine ite_eq_right ?_
  rintro ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩
  exact h.elim (fun h => hbA (h b hb)) fun h => h a ha haA

/-- The cut width vanishes on single points. -/
@[simp]
theorem cutWidth_singleton (a : X) : cutWidth A g {a} = 0 :=
  cutWidth_of_forall <| (em (a ∈ A)).imp (fun h _ hs => (mem_singleton.1 hs) ▸ h)
    fun h _ hs => (mem_singleton.1 hs) ▸ h

/-- For `g ≥ 0`, the cut width is nonnegative. -/
theorem cutWidth_nonneg (hg : 0 ≤ g) : 0 ≤ cutWidth A g S := by
  unfold cutWidth
  split_ifs
  exacts [hg, le_rfl]

end CutWidth

variable [Field K] [DecidableEq X]

section CutPrice

variable {A : Set X} {g : ℝ} {S : Finset X}

/-- The cut price across `A ⊆ X` with value `g`: `g · log₂` of the flattening rank, across the
sites lying in `A`, of a nonzero tensor, and `-∞` at zero tensors. -/
noncomputable def cutPrice (A : Set X) (g : ℝ) (S : Finset X) (T : CoordTensor K S) :
    WithBot ℝ := by
  classical exact
    if T.coeff = 0 then ⊥
    else ((g * Real.logb 2 (T.flatRank (univ.filter fun s : S => (s : X) ∈ A)) : ℝ) : WithBot ℝ)

variable {T : CoordTensor K S}

/-- The cut price of a zero tensor is `-∞`. -/
theorem cutPrice_of_coeff_eq_zero (hT : T.coeff = 0) : cutPrice A g S T = ⊥ := by
  simp [cutPrice, hT]

open scoped Classical in
/-- The cut price of a nonzero tensor is `g · log₂` of its flattening rank across the sites lying
in `A`. -/
theorem cutPrice_of_coeff_ne_zero (hT : T.coeff ≠ 0) :
    cutPrice A g S T =
      ((g * Real.logb 2 (T.flatRank (univ.filter fun s : S => (s : X) ∈ A)) : ℝ) : WithBot ℝ) := by
  rw [cutPrice, ite_eq_right hT]

/-- The cut price is `-∞` exactly at zero tensors. -/
@[simp]
theorem cutPrice_eq_bot_iff : cutPrice A g S T = ⊥ ↔ T.coeff = 0 := by
  by_cases hT : T.coeff = 0
  · simp [cutPrice_of_coeff_eq_zero hT, hT]
  · exact iff_of_false (by rw [cutPrice_of_coeff_ne_zero hT]; exact WithBot.coe_ne_bot) hT

/-- On a set of sites lying in `A` or in its complement, the cut price of a nonzero tensor is `0`:
its flattening rank is `1`. -/
theorem cutPrice_of_forall (h : (∀ s ∈ S, s ∈ A) ∨ ∀ s ∈ S, s ∉ A) (hT : T.coeff ≠ 0) :
    cutPrice A g S T = 0 := by
  classical
  have hle : T.flatRank (univ.filter fun s : S => (s : X) ∈ A) ≤ 1 := h.elim
    (fun h => flatRank_le_one_of_forall_mem T fun s => by simpa using h s s.property)
    fun h => flatRank_le_one_of_forall_notMem T fun s => by simpa using h s s.property
  have h1 : T.flatRank (univ.filter fun s : S => (s : X) ∈ A) = 1 :=
    le_antisymm hle (Nat.one_le_iff_ne_zero.2 (mt flatRank_eq_zero_iff.1 hT))
  rw [cutPrice_of_coeff_ne_zero hT, h1, Nat.cast_one, Real.logb_one, mul_zero, WithBot.coe_zero]

/-- For `g = 0`, the cut price of a nonzero tensor is `0`. -/
theorem cutPrice_zero (hT : T.coeff ≠ 0) : cutPrice A 0 S T = 0 := by
  rw [cutPrice_of_coeff_ne_zero hT, zero_mul, WithBot.coe_zero]

open scoped Classical in
/-- For `g > 0`, `2 ^ (F / g)` of the cut price `F` of a tensor, read as `0` at `-∞`, is its
flattening rank: the summand of the soft maximum at width `g`. -/
private theorem unbotD_map_cutPrice (hg : 0 < g) (T : CoordTensor K S) :
    ((cutPrice A g S T).map fun a => (2 : ℝ) ^ (a / g)).unbotD 0 =
      T.flatRank (univ.filter fun s : S => (s : X) ∈ A) := by
  by_cases hT : T.coeff = 0
  · rw [cutPrice_of_coeff_eq_zero hT, flatRank_eq_zero_iff.2 hT]
    simp
  · rw [cutPrice_of_coeff_ne_zero hT, WithBot.map_coe, WithBot.unbotD_coe,
      mul_div_cancel_left₀ _ hg.ne', Real.rpow_logb two_pos (by norm_num)
        (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt flatRank_eq_zero_iff.1 hT)))]

/-- **Cut prices are additive under `⊗`**, since the flattening rank is multiplicative. -/
theorem cutPrice_mul (T U : CoordTensor K S) :
    cutPrice A g S (T * U) = cutPrice A g S T + cutPrice A g S U := by
  classical
  have hz (T : CoordTensor K S) :
      T.flatRank (univ.filter fun s : S => (s : X) ∈ A) = 0 ↔ T.coeff = 0 :=
    flatRank_eq_zero_iff
  have hmul := flatRank_mul (univ.filter fun s : S => (s : X) ∈ A) T U
  by_cases hT : T.coeff = 0
  · have hTU : (T * U).coeff = 0 := by rw [← hz, hmul, (hz T).2 hT, zero_mul]
    rw [cutPrice_of_coeff_eq_zero hTU, cutPrice_of_coeff_eq_zero hT, WithBot.bot_add]
  by_cases hU : U.coeff = 0
  · have hTU : (T * U).coeff = 0 := by rw [← hz, hmul, (hz U).2 hU, mul_zero]
    rw [cutPrice_of_coeff_eq_zero hTU, cutPrice_of_coeff_eq_zero hU, WithBot.add_bot]
  have hT' := mt (hz T).1 hT
  have hU' := mt (hz U).1 hU
  have hTU : (T * U).coeff ≠ 0 := fun h => mul_ne_zero hT' hU' (hmul ▸ (hz _).2 h)
  rw [cutPrice_of_coeff_ne_zero hTU, cutPrice_of_coeff_ne_zero hT, cutPrice_of_coeff_ne_zero hU,
    hmul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 hT') (Nat.cast_ne_zero.2 hU'), mul_add,
    WithBot.coe_add]

/-- Multiplying every coordinate by `c ≠ 0` does not change the cut price. -/
theorem cutPrice_smul (T : CoordTensor K S) {c : K} (hc : c ≠ 0) :
    cutPrice A g S ⟨T.dim, c • T.coeff⟩ = cutPrice A g S T := by
  by_cases hT : T.coeff = 0
  · rw [cutPrice_of_coeff_eq_zero hT, cutPrice_of_coeff_eq_zero (by simp [hT])]
  · rw [cutPrice_of_coeff_ne_zero hT, cutPrice_of_coeff_ne_zero (by simpa [hc] using hT),
      flatRank_smul T _ hc]

/-- For `g ≥ 0`, the cut price does not increase under restriction. -/
theorem cutPrice_le_of_restrictLE (hg : 0 ≤ g) {U T : CoordTensor K S} (h : U.restrictLE T) :
    cutPrice A g S U ≤ cutPrice A g S T := by
  classical
  by_cases hU : U.coeff = 0
  · rw [cutPrice_of_coeff_eq_zero hU]
    exact bot_le
  have hle := h.flatRank_le (univ.filter fun s : S => (s : X) ∈ A)
  have hU' := Nat.pos_of_ne_zero (mt (flatRank_eq_zero_iff (S := univ.filter
    fun s : S => (s : X) ∈ A)).1 hU)
  have hT : T.coeff ≠ 0 := mt (flatRank_eq_zero_iff (S := univ.filter
    fun s : S => (s : X) ∈ A)).2 (hU'.trans_le hle).ne'
  rw [cutPrice_of_coeff_ne_zero hU, cutPrice_of_coeff_ne_zero hT, WithBot.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 hU')
    (Nat.cast_le.2 hle)) hg

omit [DecidableEq X] in
/-- For a nonempty finite set `S` of sites, a family of values each `-∞` or `0` according as the
member `f i` of a block family on `S` is zero or not has maximum `-∞` or `0` according as the sum
of the family is zero or not. -/
private theorem sup_eq_of_isBlockFamily (hS : S.Nonempty) {d : S → ℕ} {κ : Type*} [Fintype κ]
    {f : κ → (∀ s, Fin (d s)) → K} (hf : IsBlockFamily f) {c : κ → WithBot ℝ}
    (hc₀ : ∀ i, f i = 0 → c i = ⊥) (hc₁ : ∀ i, f i ≠ 0 → c i = 0) {b : WithBot ℝ}
    (hb₀ : ∑ i, f i = 0 → b = ⊥) (hb₁ : ∑ i, f i ≠ 0 → b = 0) : b = univ.sup c := by
  have : Nonempty S := hS.to_subtype
  by_cases hf0 : ∀ i, f i = 0
  · rw [hb₀ (hf.sum_eq_zero_iff.2 hf0)]
    exact ((Finset.sup_eq_bot_iff _ _).2 fun i _ => hc₀ i (hf0 i)).symm
  · obtain ⟨j, hj⟩ := not_forall.1 hf0
    rw [hb₁ (mt hf.sum_eq_zero_iff.1 hf0)]
    refine le_antisymm (le_sup_of_le (mem_univ j) (hc₁ j hj).ge) (Finset.sup_le fun i _ => ?_)
    by_cases hi : f i = 0
    · simp [hc₀ i hi]
    · exact (hc₁ i hi).le

/-- **The direct-sum law of cut prices.** For `g ≥ 0` and a block family on a nonempty finite set
`S` of sites, the cut price of the sum is the soft maximum, at the cut width of `S`, of the cut
prices of the members. -/
theorem cutPrice_sum_of_isBlockFamily (hg : 0 ≤ g) (hS : S.Nonempty) {d : S → ℕ} {κ : Type*}
    [Fintype κ] {f : κ → (∀ s, Fin (d s)) → K} (hf : IsBlockFamily f) :
    cutPrice A g S ⟨d, ∑ i, f i⟩ = softMax (cutWidth A g S) fun i => cutPrice A g S ⟨d, f i⟩ := by
  classical
  have : Nonempty S := hS.to_subtype
  by_cases hcut : (∃ a ∈ S, a ∈ A) ∧ ∃ b ∈ S, b ∉ A
  · -- `S` meets both sides of the cut: the flattening ranks of the members add up.
    obtain ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩ := hcut
    rw [cutWidth_of_mem_of_notMem ha haA hb hbA]
    rcases hg.eq_or_lt with rfl | hg
    · rw [softMax_zero]
      exact sup_eq_of_isBlockFamily hS hf (fun i hi => cutPrice_of_coeff_eq_zero hi)
        (fun i hi => cutPrice_zero hi) (fun h => cutPrice_of_coeff_eq_zero h)
        (fun h => cutPrice_zero h)
    have hsum := hf.flatRank_sum (S := univ.filter fun s : S => (s : X) ∈ A)
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (by simpa using haA) (by simpa using hbA)
    rw [softMax_of_pos hg]
    simp only [unbotD_map_cutPrice hg]
    rw [← Nat.cast_sum, ← hsum]
    have hz : ((CoordTensor.mk d (∑ i, f i)).flatRank
        (univ.filter fun s : S => (s : X) ∈ A) : ℝ) = 0 ↔ ∑ i, f i = 0 := by
      rw [Nat.cast_eq_zero, flatRank_eq_zero_iff]
    by_cases h0 : (∑ i, f i) = 0
    · rw [cutPrice_of_coeff_eq_zero h0, ite_eq_left (hz.2 h0)]
    · rw [cutPrice_of_coeff_ne_zero h0, ite_eq_right (mt hz.1 h0)]
  · -- `S` lies on one side of the cut: every value is `-∞` or `0`.
    have hside : (∀ s ∈ S, s ∈ A) ∨ ∀ s ∈ S, s ∉ A := by
      by_cases hall : ∀ s ∈ S, s ∈ A
      · exact Or.inl hall
      · obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by simpa using hall
        exact Or.inr fun a ha haA => hcut ⟨⟨a, ha, haA⟩, ⟨b, hb, hbA⟩⟩
    rw [cutWidth_of_forall hside, softMax_zero]
    exact sup_eq_of_isBlockFamily hS hf (fun i hi => cutPrice_of_coeff_eq_zero hi)
      (fun i hi => cutPrice_of_forall hside hi) (fun h => cutPrice_of_coeff_eq_zero h)
      (fun h => cutPrice_of_forall hside h)

end CutPrice

/-- A local price for the nonarchimedean absolute value `v` at the width function `W` (nonnegative
on nonempty sets, `0` on single points): a flexible price with the exact direct-sum law
`F(T₁ + ⋯ + T_m) = soft_(W S)(F T₁, …, F T_m)` for every block family on every nonempty finite set
`S` of sites. -/
structure IsLocalPrice (v : AbsoluteValue K ℝ) (W : Finset X → ℝ)
    (F : (S : Finset X) → CoordTensor K S → WithBot ℝ) : Prop extends IsFlexiblePrice v F where
  /-- The width function is nonnegative on nonempty sets. -/
  width_nonneg : ∀ S : Finset X, S.Nonempty → 0 ≤ W S
  /-- The width function vanishes on single points. -/
  width_singleton : ∀ a : X, W {a} = 0
  /-- The exact direct-sum law for block families. -/
  map_sum : ∀ S : Finset X, S.Nonempty → ∀ (d : S → ℕ) (m : ℕ)
    (f : Fin m → (∀ s, Fin (d s)) → K), IsBlockFamily f →
      F S ⟨d, ∑ i, f i⟩ = softMax (W S) fun i => F S ⟨d, f i⟩

/-- The direct-sum law of a local price holds for block families indexed by any finite type. -/
theorem IsLocalPrice.map_sum_of_fintype {v : AbsoluteValue K ℝ} {W : Finset X → ℝ}
    {F : (S : Finset X) → CoordTensor K S → WithBot ℝ} (hF : IsLocalPrice v W F) {S : Finset X}
    (hS : S.Nonempty) (d : S → ℕ) {κ : Type*} [Fintype κ] {f : κ → (∀ s, Fin (d s)) → K}
    (hf : IsBlockFamily f) :
    F S ⟨d, ∑ i, f i⟩ = softMax (W S) fun i => F S ⟨d, f i⟩ := by
  let e := Fintype.equivFin κ
  have h := hF.map_sum S hS d _ (f ∘ e.symm) (hf.comp e.symm.injective)
  rw [Function.comp_def, e.symm.sum_comp] at h
  rw [h, ← softMax_comp_equiv e.symm, Function.comp_def]

section EntrySize

/-- A nonzero tensor whose nonzero coordinates are all `1` has entry size `0`. -/
private theorem entrySize_eq_zero_of_forall {ι : Type*} [Finite ι] {T : CoordTensor K ι}
    (v : AbsoluteValue K ℝ) {x₀ : ∀ s, Fin (T.dim s)} (hx₀ : T.coeff x₀ = 1)
    (h : ∀ x, T.coeff x ≠ 0 → T.coeff x = 1) : T.entrySize v = 0 := by
  refine le_antisymm (entrySize_le_iff.2 fun x hx => ?_) ?_
  · rw [h x hx, map_one, Real.logb_one, WithBot.coe_zero]
  · have := logb_abv_coeff_le_entrySize (v := v) (T := T) (x := x₀) (by simp [hx₀])
    simpa [hx₀] using this

/-- **The entry size is a local price exactly at width `0`.** The entry size
`e_v(T) = log₂ max_x v(T_x)` is a local price for `v` at the width function `W` exactly when `v` is
nonarchimedean and `W` vanishes on nonempty sets: the label `Δ_S(2)`, of entry size `0`, is the sum
of a block family of two members of entry size `0`, and the direct-sum law asks
`0 = W S · log₂ 2`. -/
theorem isLocalPrice_entrySize_iff {v : AbsoluteValue K ℝ} {W : Finset X → ℝ} :
    IsLocalPrice v W (fun _ T => T.entrySize v) ↔
      IsNonarchimedean v ∧ ∀ S : Finset X, S.Nonempty → W S = 0 := by
  refine ⟨fun hF => ⟨hF.nonarchimedean, fun S hS => ?_⟩, fun ⟨hv, hW⟩ => ?_⟩
  · -- The terms `⊗_s e_j`, `j < 2`, of the label `Δ_S(2)` form a block family.
    have : Nonempty S := hS.to_subtype
    have hf := isBlockFamily_diagonal (ι := S) fun _ : Fin 2 => (1 : K)
    have h := hF.map_sum S hS _ 2 _ hf
    have hmem (j : Fin 2) : (⟨fun _ => 2, fun x => if ∀ s, x s = j then (1 : K) else 0⟩ :
        CoordTensor K S).entrySize v = 0 :=
      entrySize_eq_zero_of_forall v (x₀ := fun _ => j) (by simp) fun x hx => by
        simpa using hx
    have hsum : (⟨fun _ => 2, ∑ j : Fin 2, fun x => if ∀ s, x s = j then (1 : K) else 0⟩ :
        CoordTensor K S).entrySize v = 0 := by
      refine entrySize_eq_zero_of_forall v (x₀ := fun _ => 0) ?_ fun x hx => ?_
      · dsimp only
        rw [hf.sum_apply (i := 0) (by simp)]
        simp
      · dsimp only at hx ⊢
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, (if ∀ s, x s = i then (1 : K) else 0) ≠ 0 := by
          by_contra! h
          exact hx (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ => h i)
        rw [hf.sum_apply hi]
        simpa using hi
    simp only [hmem, hsum] at h
    rw [softMax_const (hF.width_nonneg S hS), zero_add, Fintype.card_fin, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two, mul_one] at h
    exact_mod_cast h.symm
  · exact
    { toIsFlexiblePrice := isFlexiblePrice_entrySize hv
      width_nonneg := fun S hS => (hW S hS).ge
      width_singleton := fun a => hW {a} (singleton_nonempty a)
      map_sum := fun S hS d m f hf => by
        have : Nonempty S := hS.to_subtype
        rw [hW S hS, softMax_zero, hf.entrySize_sum v] }

end EntrySize

section CutPriceLocal

variable {A : Set X} {g : ℝ} {S : Finset X}

/-- Padding with sites of dimension `1` does not change the cut price. -/
@[simp]
theorem cutPrice_pad {S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S) :
    cutPrice A g S' (pad h T) = cutPrice A g S T := by
  classical
  by_cases hT : T.coeff = 0
  · rw [cutPrice_of_coeff_eq_zero hT, cutPrice_of_coeff_eq_zero ((coeff_pad_eq_zero_iff h T).2 hT)]
  · rw [cutPrice_of_coeff_ne_zero hT,
      cutPrice_of_coeff_ne_zero (mt (coeff_pad_eq_zero_iff h T).1 hT),
      flatRank_pad h T (C := univ.filter fun s : S => (s : X) ∈ A)
        (C' := univ.filter fun s : S' => (s : X) ∈ A) fun s => by simp]

/-- **Cut prices are local prices.** For `A ⊆ X` and `g ≥ 0`, the cut price across `A` with value
`g` is a local price for the trivial absolute value at the cut width. -/
theorem isLocalPrice_cutPrice [DecidableEq K] (A : Set X) {g : ℝ} (hg : 0 ≤ g) :
    IsLocalPrice (AbsoluteValue.trivial : AbsoluteValue K ℝ) (cutWidth A g)
      (cutPrice (K := K) A g) where
  nonarchimedean := AbsoluteValue.isNonarchimedean_trivial
  eq_bot_iff _ _ := cutPrice_eq_bot_iff
  map_mul _ := cutPrice_mul
  map_smul _ T c hc := by
    rw [AbsoluteValue.trivial_apply hc, Real.logb_one, WithBot.coe_zero, zero_add,
      cutPrice_smul T hc]
  mono _ _ _ h := cutPrice_le_of_restrictLE hg h.restrictLE
  map_pad h T := cutPrice_pad h T
  width_nonneg _ _ := cutWidth_nonneg hg
  width_singleton := cutWidth_singleton
  map_sum _ hS _ _ _ hf := cutPrice_sum_of_isBlockFamily hg hS hf

/-- A cut price is a flexible price only for an absolute value that is `1` at every nonzero
element: scaling a nonzero tensor by `c ≠ 0` does not change its flattening rank, while a flexible
price moves by `log₂ v(c)`. So a cut price is no local price for a nontrivial absolute value. -/
theorem abv_eq_one_of_isFlexiblePrice_cutPrice {v : AbsoluteValue K ℝ}
    (hF : IsFlexiblePrice v (cutPrice (K := K) A g)) {c : K} (hc : c ≠ 0) : v c = 1 := by
  have h1 : (1 : CoordTensor K (∅ : Finset X)).coeff ≠ 0 := by
    rw [Ne, funext_iff, not_forall]
    exact ⟨fun _ => ⟨0, by simp⟩, by simp⟩
  have h := hF.map_smul ∅ 1 c hc
  rw [cutPrice_of_coeff_ne_zero h1, cutPrice_of_coeff_ne_zero (by simpa [hc] using h1),
    flatRank_smul _ _ hc, ← WithBot.coe_add, WithBot.coe_inj] at h
  have hl : Real.logb 2 (v c) = 0 := by linarith
  rw [← Real.rpow_logb two_pos (by norm_num) (v.pos hc), hl, Real.rpow_zero]

end CutPriceLocal

end TauCeti
