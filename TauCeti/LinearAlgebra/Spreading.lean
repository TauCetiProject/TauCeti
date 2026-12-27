/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Spreading families of linear maps

A family `(B s)_{s ∈ Θ}` of linear maps `V → W` *spreads with error `η`* if for every subspace
`F ⊆ W`, of share `α = dim F / dim W` (with `α = 0` when `W = 0`), the preimage of `F` under some
`B s` has dimension at most `((1 + α) / 2 + η) dim V`. A spreading family is a supply of maps whose
images keep adding new directions: a greedy choice of logarithmically many of them spans almost
all of `W`. This is the linear algebra behind the "few translates" step of second-moment
arguments, where the family consists of the translates of one map by a finite group.

Throughout, `dim` is `Module.finrank`, which is `0` on an infinite-dimensional space; the notions
and bounds are meant for finite-dimensional `V` and `W`.

## Main definitions and results

* `TauCeti.IsSpread B η`: the family `B` spreads with error `η`.
* `TauCeti.IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_range`: if `V` is
  finite-dimensional and nonzero (`0 < dim V`) and `B` spreads with error `3ε/2`, where
  `0 < ε < 1/16`, then the images of a set `t` of maps with
  `#t dim V ≤ (5/2) (1 + log (1 / (16 ε))) dim W` together span at least `(1 - 16 ε) dim W`
  dimensions.

* `TauCeti.IsSpread.exists_card_le_and_codim_biSup_map_le`: selecting restricted images
  directly yields geometric decay of the codimension above a fixed threshold.
* `TauCeti.IsSpread.exists_card_mul_finrank_le_and_codim_biSup_map_le`: with budget
  `2 L dim W`, one can reduce the missing share to `2 (η + δ) + exp (-L)` when
  `L ≥ 2` and the budget covers one map. Here `δ` bounds the missing source share.

## References

The greedy covering with a logarithmic loss is that of L. A. Wolsey, *An analysis of the greedy
algorithm for the submodular set covering problem*, Combinatorica 2 (1982), 385–393, here for the
dimension of a sum of images.

These results are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic PBC), file `src/New/Spanning/SecondMoment/FewTranslates.lean`
(`New.IsSpread`, `New.IsSpread.exists_codim_le`, `New.IsSpread.exists_codim_le_max`,
`New.IsSpread.exists_few_le_finrank_iSup_range`), where they are stated for complex vector
spaces; here they hold over any division ring. `TauCeti.IsSpread.comp_linearEquiv` is from
TauCetiProject/TauCeti#50604 by sqrt-of-2.
-/

public section

open Module Finset Submodule LinearMap

namespace TauCeti


variable {K V W Θ : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A family `(B s)_{s ∈ Θ}` of linear maps *spreads with error `η`* if for every subspace `F` of
the target, of share `α = dim F / dim W` (with `α = 0` when `dim W = 0`), the preimage of `F`
under some `B s` has dimension at most `((1 + α) / 2 + η) dim V`. Here `dim` is
`Module.finrank`, which is `0` on an infinite-dimensional space, so the notion is meant for
finite-dimensional `V` and `W`. -/
def IsSpread (B : Θ → V →ₗ[K] W) (η : ℝ) : Prop :=
  ∀ F : Submodule K W, ∃ s : Θ,
    (finrank K (F.comap (B s)) : ℝ) ≤ ((1 + finrank K F / finrank K W) / 2 + η) * finrank K V

theorem isSpread_iff {B : Θ → V →ₗ[K] W} {η : ℝ} :
    IsSpread B η ↔ ∀ F : Submodule K W, ∃ s : Θ,
      (finrank K (F.comap (B s)) : ℝ) ≤ ((1 + finrank K F / finrank K W) / 2 + η) * finrank K V :=
  Iff.rfl

/-- A family that spreads with some error spreads with any larger error. -/
theorem IsSpread.mono {B : Θ → V →ₗ[K] W} {η η' : ℝ} (hB : IsSpread B η) (h : η ≤ η') :
    IsSpread B η' := fun F ↦ (hB F).imp fun _ hs ↦ hs.trans (by gcongr)

/-- A nonempty family on a finite-dimensional source spreads with any error `η ≥ 1/2`: every
preimage has dimension at most `dim V`. -/
theorem isSpread_of_one_half_le [Nonempty Θ] [FiniteDimensional K V] (B : Θ → V →ₗ[K] W)
    {η : ℝ} (hη : 1 / 2 ≤ η) : IsSpread B η := by
  refine fun F ↦ ⟨Classical.arbitrary Θ, ?_⟩
  have h₁ : (finrank K (F.comap (B (Classical.arbitrary Θ))) : ℝ) ≤ finrank K V := by
    exact_mod_cast Submodule.finrank_le _
  have h₂ : (0 : ℝ) ≤ finrank K F / finrank K W := by positivity
  calc _ ≤ (finrank K V : ℝ) := h₁
    _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)

/-- Changing coordinates in the source preserves the spreading error. -/
theorem IsSpread.comp_linearEquiv {V' : Type*} [AddCommGroup V'] [Module K V']
    {B : Θ → V →ₗ[K] W} {η : ℝ} (hB : IsSpread B η) (e : V' ≃ₗ[K] V) :
    IsSpread (fun s ↦ (B s).comp e.toLinearMap) η := by
  intro F
  obtain ⟨s, hs⟩ := hB F
  refine ⟨s, ?_⟩
  have hdim : finrank K ((F.comap (B s)).comap e.toLinearMap) =
      finrank K (F.comap (B s)) := by
    rw [Submodule.comap_equiv_eq_map_symm, e.symm.finrank_map_eq]
  simpa only [Submodule.comap_comp, hdim, e.finrank_eq] using hs

variable {B : Θ → V →ₗ[K] W} {ε : ℝ}

/-- One step of the greedy choice. If the maps `B s` spread with error `3ε/2` and `F` misses more
than a share `16 ε` of the dimensions of `W`, then adding some image `range (B s)` to `F`
multiplies the codimension by at most `1 - 2 dim V / (5 dim W)`. -/
theorem IsSpread.exists_codim_sup_range_le
    (h_spread : IsSpread B (3 / 2 * ε)) (F : Submodule K W)
    (hF : 16 * ε * finrank K W < (finrank K W - finrank K F : ℝ)) :
    ∃ s : Θ, (finrank K W - finrank K ↥(F ⊔ range (B s)) : ℝ) ≤
      (1 - 2 * finrank K V / (5 * finrank K W)) * (finrank K W - finrank K F) := by
  -- For `dim W = 0` the hypothesis `hF` would read `0 < -dim F`.
  have hW' : (0 : ℝ) < finrank K W := by
    refine (Nat.cast_nonneg _).lt_of_ne fun h0 ↦ ?_
    rw [← h0, mul_zero, zero_sub, Left.neg_pos_iff] at hF
    exact hF.not_ge (Nat.cast_nonneg _)
  have : FiniteDimensional K W := .of_finrank_pos (by exact_mod_cast hW')
  obtain ⟨s, hs⟩ := h_spread F
  refine ⟨s, ?_⟩
  by_cases hV : FiniteDimensional K V
  swap
  · -- For `dim V = 0` the bound says that the codimension does not grow.
    rw [finrank_of_not_finite hV]
    have hmono : (finrank K F : ℝ) ≤ finrank K ↥(F ⊔ range (B s)) := by
      exact_mod_cast Submodule.finrank_mono le_sup_left
    simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, one_mul]
    linarith
  set α : ℝ := finrank K F / finrank K W
  have hα : (finrank K F : ℝ) = α * finrank K W := (div_mul_cancel₀ _ hW'.ne').symm
  have hα_le : α ≤ 1 := (div_le_one hW').2 (by exact_mod_cast F.finrank_le)
  have h_share : 16 * ε < 1 - α := lt_of_mul_lt_mul_right (by linarith) hW'.le
  have h_added : (finrank K ↥(F ⊔ range (B s)) : ℝ) + finrank K (F.comap (B s)) =
      finrank K F + finrank K V := by exact_mod_cast (B s).finrank_sup_range_add_finrank_comap F
  -- The image adds at least `(1/2 - 3/32) (1 - α) dim V ≥ (2/5) (1 - α) dim V` dimensions.
  have h_gain : ((1 + α) / 2 + 3 / 2 * ε) * finrank K V ≤ (1 - 2 / 5 * (1 - α)) * finrank K V := by
    gcongr
    linarith
  have h_factor : (1 - 2 * finrank K V / (5 * finrank K W)) * (finrank K W - finrank K F : ℝ) =
      finrank K W - finrank K F - 2 / 5 * (1 - α) * finrank K V := by
    rw [hα]
    field_simp
  rw [h_factor]
  linarith

/-- The greedy choice after `l` steps. If the maps `B s : V → W` spread with error `3ε/2`, then the
span of the images of at most `l` of them misses at most a share
`max (16 ε) (exp (-l · rate))` of the dimensions of `W`, where `rate = 2 dim V / (5 dim W)`. -/
theorem IsSpread.exists_card_le_and_codim_le_max
    (h_spread : IsSpread B (3 / 2 * ε)) (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧ (finrank K W - finrank K ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
      max (16 * ε) (Real.exp (-(l * (2 * finrank K V / (5 * finrank K W))))) * finrank K W := by
  classical
  by_cases hWfin : FiniteDimensional K W
  swap
  · exact ⟨∅, by simp, by simp [finrank_of_not_finite hWfin]⟩
  have hW : (0 : ℝ) ≤ finrank K W := Nat.cast_nonneg _
  set rate : ℝ := 2 * finrank K V / (5 * finrank K W)
  let codim (t : Finset Θ) : ℝ := finrank K W - finrank K ↥(⨆ s ∈ t, range (B s))
  -- Restate the goal through `codim` (the `let` unfolds definitionally), so that the induction
  -- hypothesis and each step speak about the one quantity `codim t`.
  change ∃ t : Finset Θ, #t ≤ l ∧ codim t ≤ max (16 * ε) (Real.exp (-(l * rate))) * finrank K W
  induction l with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    calc codim ∅ ≤ finrank K W := sub_le_self _ (Nat.cast_nonneg _)
      _ ≤ max (16 * ε) (Real.exp (-((0 : ℕ) * rate))) * finrank K W :=
          le_mul_of_one_le_left hW (le_max_of_le_right (by simp))
  | succ l ih =>
    obtain ⟨t, h_card, h_codim⟩ := ih
    obtain h_done | h_more := le_or_gt (codim t) (16 * ε * finrank K W)
    · exact ⟨t, h_card.trans l.le_succ,
        h_done.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)⟩
    obtain ⟨s, h_step⟩ := h_spread.exists_codim_sup_range_le _ h_more
    have h_exp : codim t ≤ Real.exp (-(l * rate)) * finrank K W := by
      rw [max_mul_of_nonneg _ _ hW, le_max_iff] at h_codim
      exact h_codim.resolve_left h_more.not_ge
    refine ⟨insert s t, (card_insert_le s t).trans (by omega), ?_⟩
    have h_insert : ⨆ i ∈ insert s t, range (B i) = (⨆ i ∈ t, range (B i)) ⊔ range (B s) := by
      rw [Finset.iSup_insert, sup_comm]
    calc codim (insert s t)
        ≤ (1 - rate) * codim t := by rwa [← h_insert] at h_step
      _ ≤ Real.exp (-rate) * (Real.exp (-(l * rate)) * finrank K W) := by
          gcongr
          · exact sub_nonneg.2 (by exact_mod_cast Submodule.finrank_le _)
          · exact Real.one_sub_le_exp_neg rate
      _ = Real.exp (-((l + 1 : ℕ) * rate)) * finrank K W := by
          rw [← mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf
      _ ≤ max (16 * ε) (Real.exp (-((l + 1 : ℕ) * rate))) * finrank K W :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hW

/-- At the zero subspace, the spreading condition forces some map to have rank at least
`(1/2 - η) dim V`. Hence that many dimensions must fit in the target. -/
theorem IsSpread.mul_finrank_le {η : ℝ} (hB : IsSpread B η) (hW : 0 < finrank K W) :
    (1 / 2 - η) * finrank K V ≤ (finrank K W : ℝ) := by
  have : FiniteDimensional K W := .of_finrank_pos hW
  rcases (finrank K V).eq_zero_or_pos with hv | hv
  · simp [hv]
  have : FiniteDimensional K V := .of_finrank_pos hv
  obtain ⟨s, hs⟩ := hB ⊥
  rw [finrank_bot, Nat.cast_zero, zero_div, add_zero, comap_bot] at hs
  have he : (finrank K (range (B s)) : ℝ) + finrank K (ker (B s)) = finrank K V := by
    exact_mod_cast (B s).finrank_range_add_finrank_ker
  have hi : (finrank K (range (B s)) : ℝ) ≤ finrank K W := by
    exact_mod_cast Submodule.finrank_le _
  linarith

/-- One restricted image adds at least the dimension predicted by spreading, less the
codimension of the restriction. Subtracting the limiting deficit `2 (η + δ) dim W`
leaves a multiplicative recurrence. -/
private theorem IsSpread.exists_codim_sup_map_le [FiniteDimensional K V] [FiniteDimensional K W]
    {η δ : ℝ} (hB : IsSpread B η) (hW : 0 < finrank K W)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤ δ * finrank K V)
    (F : Submodule K W) :
    ∃ s, (finrank K W : ℝ) - finrank K ↥(F ⊔ U.map (B s)) - 2 * (η + δ) * finrank K W ≤
      (1 - finrank K V / (2 * finrank K W)) *
        (finrank K W - finrank K F - 2 * (η + δ) * finrank K W) := by
  obtain ⟨s, hs⟩ := hB F
  refine ⟨s, ?_⟩
  let A := (B s).comp U.subtype
  have hpre : finrank K (F.comap A) ≤ finrank K (F.comap (B s)) := by
    rw [show F.comap A = (F.comap (B s)).comap U.subtype from rfl, finrank_comap_subtype]
    exact finrank_mono inf_le_left
  have hdim : finrank K F + finrank K U ≤
      finrank K ↥(F ⊔ U.map (B s)) + finrank K (F.comap (B s)) := by
    have he : range A = U.map (B s) := by
      unfold A
      rw [range_comp, U.range_subtype]
    rw [← he, ← A.finrank_sup_range_add_finrank_comap F]
    exact Nat.add_le_add_left hpre _
  have hdim' : (finrank K F : ℝ) + finrank K U ≤
      finrank K ↥(F ⊔ U.map (B s)) + (finrank K (F.comap (B s)) : ℝ) := by
    exact_mod_cast hdim
  have ident : (finrank K V : ℝ) / (2 * finrank K W) *
      (finrank K W - finrank K F - 2 * (η + δ) * finrank K W) =
      (1 - ((1 + finrank K F / finrank K W) / 2 + η) - δ) * finrank K V := by
    field_simp
    ring
  rw [sub_mul, one_mul, ident]
  linarith only [hdim', hs, hU]

/-- After at most `l` choices the missing dimension above the threshold
`2 (η + δ) dim W` decays geometrically. Here `η` is the spreading error and `δ` bounds
the missing share of the source. Selecting the images of `U` directly avoids a loss
proportional to the number of maps. -/
theorem IsSpread.exists_card_le_and_codim_biSup_map_le {η δ : ℝ} (hB : IsSpread B η)
    (U : Submodule K V) (hU : (finrank K V : ℝ) - finrank K U ≤ δ * finrank K V) (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧
      (finrank K W : ℝ) - finrank K ↥(⨆ s ∈ t, U.map (B s)) - 2 * (η + δ) * finrank K W ≤
        max 0 (1 - (finrank K V : ℝ) / (2 * finrank K W)) ^ l *
          (finrank K W - 2 * (η + δ) * finrank K W) := by
  classical
  rcases (finrank K W).eq_zero_or_pos with hw | hw
  · exact ⟨∅, by simp, by simp [hw]⟩
  rcases (finrank K V).eq_zero_or_pos with hv | hv
  · exact ⟨∅, by simp, by simp [hv]⟩
  have := Module.finite_of_finrank_pos hw
  have := Module.finite_of_finrank_pos hv
  let r := (finrank K V : ℝ) / (2 * finrank K W)
  let q := max 0 (1 - r)
  let d := 2 * (η + δ) * finrank K W
  let D (t : Finset Θ) : ℝ := finrank K W - finrank K ↥(⨆ s ∈ t, U.map (B s)) - d
  have hq : 0 ≤ q := le_max_left _ _
  change ∃ t : Finset Θ, #t ≤ l ∧ D t ≤ q ^ l * (finrank K W - d)
  induction l with
  | zero => exact ⟨∅, le_rfl, by simp [D]⟩
  | succ l ih =>
    obtain ⟨t, ht, hd⟩ := ih
    have hnext : q * D t ≤ q ^ (l + 1) * (finrank K W - d) := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hd hq
    rcases le_total (D t) 0 with h | h
    · refine ⟨t, ht.trans l.le_succ, le_trans ?_ hnext⟩
      have hq₁ : q ≤ 1 := max_le zero_le_one (sub_le_self _ (by unfold r; positivity))
      simpa using mul_le_mul_of_nonpos_right hq₁ h
    obtain ⟨s, hs⟩ := hB.exists_codim_sup_map_le hw U hU (⨆ i ∈ t, U.map (B i))
    refine ⟨insert s t, (card_insert_le s t).trans (by omega), le_trans ?_ hnext⟩
    have he : D (insert s t) ≤ (1 - r) * D t := by
      unfold D
      rwa [Finset.iSup_insert, sup_comm]
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h)

-- The quadratic improvement over 1 - r ≤ exp (-r) pays for rounding down one step.
private theorem pow_floor_div_le_exp_neg {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    (hL : 2 ≤ L) : max 0 (1 - r) ^ ⌊L / r⌋₊ ≤ Real.exp (-L) := by
  obtain h | h := le_or_gt 1 r
  · have hl : 0 < ⌊L / r⌋₊ := Nat.floor_pos.mpr ((one_le_div hr).mpr hrL)
    rw [max_eq_left (sub_nonpos.mpr h), zero_pow hl.ne']
    exact (Real.exp_pos _).le
  have h₁ := sub_pos.mpr h
  rw [max_eq_right h₁.le, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hlog : 2 * r / (2 - r) ≤ -Real.log (1 - r) := by
    rw [← Real.log_inv]
    have he : (1 - r)⁻¹ = 1 + r / (1 - r) := by field_simp; ring
    rw [he]
    refine le_trans (le_of_eq ?_) (Real.le_log_one_add_of_nonneg (by positivity))
    have hh : 0 < 2 - r := by linarith
    field_simp
    ring
  have hf : L < (⌊L / r⌋₊ + 1 : ℝ) * r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have hb : L ≤ (⌊L / r⌋₊ : ℝ) * (2 * r / (2 - r)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 2 - r)]
    nlinarith
  linarith only [hb.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))]

/-- **Logarithmic budget for restricted images.** At cost `2 L dim W` one can miss at
most a share `2 (η + δ) + exp (-L)` of the target. The cost counts every selected map
at the dimension of the full source. If a nonzero span is required, the budget must
cover at least one map, as in `hbudget`. -/
theorem IsSpread.exists_card_mul_finrank_le_and_codim_biSup_map_le {η δ L : ℝ}
    (hB : IsSpread B η) (hV : 0 < finrank K V) (U : Submodule K V)
    (hU : (finrank K V : ℝ) - finrank K U ≤ δ * finrank K V)
    (hL : 2 ≤ L) (hbudget : (finrank K V : ℝ) ≤ 2 * L * finrank K W) :
    ∃ t : Finset Θ, #t * finrank K V ≤ 2 * L * finrank K W ∧
      (finrank K W : ℝ) - finrank K ↥(⨆ s ∈ t, U.map (B s)) ≤
        (2 * (η + δ) + Real.exp (-L)) * finrank K W := by
  have hv : (0 : ℝ) < finrank K V := by exact_mod_cast hV
  have hw : (0 : ℝ) < finrank K W := by
    refine (Nat.cast_nonneg _).lt_of_ne fun h ↦ ?_
    rw [← h, mul_zero] at hbudget
    exact hv.not_ge hbudget
  have : FiniteDimensional K V := .of_finrank_pos hV
  have hd : 0 ≤ η + δ := by
    obtain ⟨s, hs⟩ := hB ⊤
    rw [comap_top, finrank_top, finrank_top, div_self hw.ne'] at hs
    have hu : (finrank K U : ℝ) ≤ finrank K V := by exact_mod_cast U.finrank_le
    apply nonneg_of_mul_nonneg_left _ hv
    linarith
  set r := (finrank K V : ℝ) / (2 * finrank K W) with hr
  have hr₀ : 0 < r := by positivity
  have hrL : r ≤ L := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨t, ht, h⟩ := hB.exists_card_le_and_codim_biSup_map_le U hU ⌊L / r⌋₊
  refine ⟨t, ?_, ?_⟩
  · have htr : (#t : ℝ) * r ≤ L :=
      (le_div_iff₀ hr₀).mp ((Nat.cast_le.mpr ht).trans
        (Nat.floor_le (div_nonneg (by linarith) hr₀.le)))
    rw [hr, ← mul_div_assoc, div_le_iff₀ (by positivity)] at htr
    linarith
  · have he := pow_floor_div_le_exp_neg hr₀ hrL hL
    have hs : (finrank K W : ℝ) - 2 * (η + δ) * finrank K W ≤ finrank K W :=
      sub_le_self _ (by positivity)
    have hfinal := h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    linarith only [hfinal, mul_le_mul_of_nonneg_right he hw.le]

/-- The first greedy step shows that a family spreading with error `3ε/2`, where `ε < 1/16`, has
`2 dim V / (5 dim W) ≤ 1`. For `dim W = 0` the quotient is `0`. -/
private theorem IsSpread.two_mul_finrank_le
    (h_spread : IsSpread B (3 / 2 * ε)) (hε_lt : ε < 1 / 16) :
    2 * finrank K V / (5 * finrank K W) ≤ (1 : ℝ) := by
  rcases (finrank K W).eq_zero_or_pos with h0 | hW
  · simp [h0]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h_spread.mul_finrank_le hW, mul_le_mul_of_nonneg_right
    (show (2 : ℝ) / 5 ≤ 1 / 2 - 3 / 2 * ε by linarith) (Nat.cast_nonneg (finrank K V))]

/-- **Few maps span almost everything** (the case of a nonzero target). -/
private theorem IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_range_of_pos
    (h_spread : IsSpread B (3 / 2 * ε))
    (hV : 0 < finrank K V) (hW : 0 < finrank K W) (hε : 0 < ε) (hε_lt : ε < 1 / 16) :
    ∃ t : Finset Θ,
      #t * finrank K V ≤ 5 / 2 * (1 + Real.log (16 * ε)⁻¹) * finrank K W ∧
      (1 - 16 * ε) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, range (B s)) := by
  -- While more than a share `16 ε` is missing, each step multiplies the missing share by at most
  -- `1 - rate ≤ exp (-rate)`; stop at the least `l` with `l rate ≥ log (1 / (16 ε))`.
  set rate : ℝ := 2 * finrank K V / (5 * finrank K W) with h_rate
  have h_rate_pos : 0 < rate := by positivity
  have h_rate_le : rate ≤ 1 := h_spread.two_mul_finrank_le hε_lt
  have h_log : 0 ≤ Real.log (16 * ε)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ (by positivity)).2 (by linarith))
  set l : ℕ := ⌈Real.log (16 * ε)⁻¹ / rate⌉₊
  have hl_ge : Real.log (16 * ε)⁻¹ ≤ l * rate := (div_le_iff₀ h_rate_pos).1 (Nat.le_ceil _)
  have hl_le : l * rate ≤ 1 + Real.log (16 * ε)⁻¹ :=
    calc l * rate ≤ (Real.log (16 * ε)⁻¹ / rate + 1) * rate := by
          gcongr
          exact (Nat.ceil_lt_add_one (by positivity)).le
      _ = rate + Real.log (16 * ε)⁻¹ := by field_simp; ring
      _ ≤ 1 + Real.log (16 * ε)⁻¹ := by gcongr
  obtain ⟨t, h_card, h_codim⟩ := h_spread.exists_card_le_and_codim_le_max l
  have h_exp : Real.exp (-(l * rate)) ≤ 16 * ε := by
    rwa [← Real.le_log_iff_exp_le (by positivity), _root_.neg_le, ← Real.log_inv]
  rw [max_eq_left h_exp] at h_codim
  refine ⟨t, ?_, by linarith⟩
  calc (#t * finrank K V : ℝ) ≤ l * finrank K V := by gcongr
    _ = 5 / 2 * (l * rate) * finrank K W := by rw [h_rate]; field_simp
    _ ≤ 5 / 2 * (1 + Real.log (16 * ε)⁻¹) * finrank K W := by gcongr

/-- **Few maps of a spreading family span almost everything.** Let `V` be finite-dimensional and
nonzero (`0 < finrank K V`), let `0 < ε < 1/16`, and let the maps `B s : V → W` spread with error
`3ε/2`. Then there is a finite set `t` of indices with
`#t dim V ≤ (5/2) (1 + log (1 / (16 ε))) dim W` whose images together span at least
`(1 - 16 ε) dim W` dimensions. Here `dim W` is `finrank K W`, which is `0` for an
infinite-dimensional `W`, so the bound says something only for finite-dimensional `W`. -/
theorem IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_range
    (h_spread : IsSpread B (3 / 2 * ε)) (hV : 0 < finrank K V) (hε : 0 < ε)
    (hε_lt : ε < 1 / 16) :
    ∃ t : Finset Θ,
      #t * finrank K V ≤ 5 / 2 * (1 + Real.log (16 * ε)⁻¹) * finrank K W ∧
      (1 - 16 * ε) * finrank K W ≤ finrank K ↥(⨆ s ∈ t, range (B s)) := by
  obtain hW | hW := (Nat.zero_le (finrank K W)).eq_or_lt
  · -- For `dim W = 0` the empty set does.
    refine ⟨∅, ?_, ?_⟩ <;> simp [← hW]
  exact h_spread.exists_card_mul_finrank_le_and_le_finrank_biSup_range_of_pos hV hW hε hε_lt

end TauCeti
