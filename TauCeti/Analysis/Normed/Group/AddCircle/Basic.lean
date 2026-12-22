/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.Constructions
import TauCeti.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Metric bounds and circular packing on `UnitAddCircle`

This file records elementary metric and geometric estimates on the unit additive circle
`UnitAddCircle = ℝ / ℤ`:

* `Real.norm_unitAddCircle_sub_le_abs_sub_round`: circle norm of `a - b` is at most the distance
  between centered rounded representatives `(a - round a) - (b - round b)`.
* `UnitAddTorus.norm_coe_pi_of_abs_le`: on vectors with coordinates in `[-1/2, 1/2]`, the
  quotient map to the torus `UnitAddTorus ι = (ℝ / ℤ)^ι` preserves the sup norm, and
  `UnitAddTorus.exists_coe_pi_eq`: every point of the torus lifts to such a vector.
* `UnitAddTorus.exists_nsmul_eq_and_norm_eq_div`: every point `x` of the torus is `n • y` with
  `‖y‖ = ‖x‖ / n`, so a step of length at most `n t` is `n` times a step of length at most `t`.
* `TauCeti.card_filter_floor_norm_unitAddCircle_div_le_two`: circular radial bin-packing bound
  showing that at most two points of a `δ`-separated finite family lie in each shell
  `m δ ≤ ‖(c - x j : UnitAddCircle)‖ < (m + 1) δ`.
* `TauCeti.card_le_one_of_half_lt_of_unitAddCircle_separated`: since every point of `UnitAddCircle`
  has norm at most `1 / 2`, a `δ`-separated finite family with `1 / 2 < δ` has at most one element.
* `TauCeti.one_div_mul_le_norm_div_sub_div`: distinct reduced fractions `a / p` and `b / q` in
  `[0, 1)` are at circular distance at least `1 / (p q)`.

## References

* E. Bombieri, *A note on the large sieve*, Acta Arithmetica **18** (1971), 401–404, p. 404
  (the radial intervals `I_m` and the at-most-two-points-per-interval claim; here taken half-open
  `[m δ, (m + 1) δ)` via `⌊· / δ⌋₊ = m` so that adjacent endpoints do not overlap).
* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 16, §16.1 (the separation of the
  fractions `a / q` with `q ≤ Q`).
-/

public section

namespace Real

/-- For any `a b : ℝ`, the norm of `((a - b : ℝ) : UnitAddCircle)` is at most the distance
between the centered fractional representatives `(a - round a) - (b - round b)`. -/
theorem norm_unitAddCircle_sub_le_abs_sub_round (a b : ℝ) :
    ‖((a - b : ℝ) : UnitAddCircle)‖ ≤ |(a - round a) - (b - round b)| := by
  have hcoe : ((a - b : ℝ) : UnitAddCircle) =
      (((a - round a) - (b - round b) : ℝ) : UnitAddCircle) := by
    have hsub : (a - round a) - (b - round b) = (a - b) + (round b - round a : ℤ) • (1 : ℝ) := by
      simp only [zsmul_eq_mul, mul_one, Int.cast_sub]; ring
    rw [hsub, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hcoe, UnitAddCircle.norm_eq]
  simpa using round_le ((a - round a) - (b - round b)) 0

end Real

namespace UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-- On vectors with coordinates in `[-1/2, 1/2]`, the quotient map `ℝ^ι → (ℝ / ℤ)^ι` preserves
the sup norm. -/
theorem norm_coe_pi_of_abs_le {t : ι → ℝ} (ht : ∀ i, |t i| ≤ 1 / 2) :
    ‖(fun i ↦ (t i : UnitAddCircle) : UnitAddTorus ι)‖ = ‖t‖ := by
  have hi (i : ι) : ‖(t i : UnitAddCircle)‖ = ‖t i‖ := by
    rw [Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ht i)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · exact (hi i).trans_le (norm_le_pi_norm t i)
  · exact (hi i).symm.trans_le (norm_le_pi_norm (fun i ↦ (t i : UnitAddCircle)) i)

/-- Every point of the torus `(ℝ / ℤ)^ι` is the image of a vector with coordinates in
`[-1/2, 1/2]` and the same sup norm. -/
theorem exists_coe_pi_eq (d : UnitAddTorus ι) :
    ∃ t : ι → ℝ, (fun i ↦ (t i : UnitAddCircle)) = d ∧ (∀ i, |t i| ≤ 1 / 2) ∧ ‖t‖ = ‖d‖ := by
  choose t ht hn using fun i ↦ (d i).exists_coe_eq_and_abs_eq_norm
  have habs (i : ι) : |t i| ≤ 1 / 2 := by
    simpa [hn i] using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero (x := d i)
  have hcoe : (fun i ↦ (t i : UnitAddCircle)) = d := funext ht
  exact ⟨t, hcoe, habs, by rw [← norm_coe_pi_of_abs_le habs, hcoe]⟩

/-- Every point `x` of the torus `(ℝ / ℤ)^ι` is `n` times a point of sup norm `‖x‖ / n`, for
`n ≠ 0`. -/
theorem exists_nsmul_eq_and_norm_eq_div (x : UnitAddTorus ι) {n : ℕ} (hn : n ≠ 0) :
    ∃ y : UnitAddTorus ι, n • y = x ∧ ‖y‖ = ‖x‖ / n := by
  choose y hy hny using fun i ↦ (x i).exists_nsmul_eq_and_norm_eq_div hn
  have hmul : n • (y : UnitAddTorus ι) = x := funext hy
  refine ⟨y, hmul, le_antisymm ?_ (TauCeti.norm_div_le_of_nsmul_eq hmul)⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [hny]
  exact div_le_div_of_nonneg_right (norm_le_pi_norm x i) n.cast_nonneg

end UnitAddTorus

namespace TauCeti

/-- Coordinatewise quotient to the unit torus preserves an upper bound on the maximum norm. -/
theorem norm_coe_unitAddTorus_lt {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : ℝ} (h : ‖x‖ < r) :
    ‖fun i ↦ (x i : UnitAddCircle)‖ < r := by
  have hr := (norm_nonneg x).trans_lt h
  refine (pi_norm_lt_iff hr).2 fun i ↦ ?_
  exact QuotientAddGroup.norm_mk_le_norm.trans_lt ((pi_norm_lt_iff hr).1 h i)

/-- Circular radial bin-packing bound: around any center `c : ℝ`, each radial bin
`⌊‖c - x j‖ / δ⌋₊ = m` of a `δ`-separated finite family in `UnitAddCircle` contains at most two
indices `j ∈ s` (at most one on each side of `c`). -/
theorem card_filter_floor_norm_unitAddCircle_div_le_two {ι : Type*}
    {s : Finset ι} {x : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖)
    (c : ℝ) (m : ℕ) :
    (s.filter fun j ↦ ⌊‖((c - x j : ℝ) : UnitAddCircle)‖ / δ⌋₊ = m).card ≤ 2 := by
  classical
  let B : Finset ι :=
    s.filter fun j ↦ ⌊‖((c - x j : ℝ) : UnitAddCircle)‖ / δ⌋₊ = m
  let u : ι → ℝ := fun j ↦ (c - x j) - round (c - x j)
  have hbin : ∀ j ∈ B, (m : ℝ) * δ ≤ |u j| ∧ |u j| < ((m : ℝ) + 1) * δ := by
    intro j hj
    have hm : ⌊‖((c - x j : ℝ) : UnitAddCircle)‖ / δ⌋₊ = m := (Finset.mem_filter.mp hj).2
    rw [← UnitAddCircle.norm_eq (x := c - x j)]
    exact ⟨(le_div_iff₀ hδ).mp (hm ▸ Nat.floor_le (by positivity)),
      (div_lt_iff₀ hδ).mp (hm ▸ Nat.lt_floor_add_one _)⟩
  -- Split the radial shell `B` (`m * δ ≤ |u j| < (m + 1) * δ`) into its nonnegative (`0 ≤ u j`)
  -- and negative (`u j < 0`) halves. Two distinct indices in the same half satisfy
  -- `|u j₂ - u j₁| = |(|u j₂| - |u j₁|)| < δ`, contradicting `δ`-separation via
  -- `Real.norm_unitAddCircle_sub_le_abs_sub_round`.
  have hside : ∀ (P : ℝ → Prop) [DecidablePred P],
      (∀ r₁ r₂, P r₁ → P r₂ → |r₂ - r₁| = |(|r₂| - |r₁|)|) →
      (B.filter fun j ↦ P (u j)).card ≤ 1 := by
    intro P _ hP
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    by_contra hne
    rcases Finset.mem_filter.mp hj₁ with ⟨hj₁B, hP₁⟩
    rcases Finset.mem_filter.mp hj₂ with ⟨hj₂B, hP₂⟩
    have hb₁ := hbin j₁ hj₁B
    have hb₂ := hbin j₂ hj₂B
    have hlt : |u j₂ - u j₁| < δ := by
      rw [hP (u j₁) (u j₂) hP₁ hP₂, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hdiff := Real.norm_unitAddCircle_sub_le_abs_sub_round (c - x j₂) (c - x j₁)
    have hsub : (c - x j₂) - (c - x j₁) = x j₁ - x j₂ := by ring
    rw [hsub] at hdiff
    linarith [hsep j₁ (Finset.mem_filter.mp hj₁B).1 j₂ (Finset.mem_filter.mp hj₂B).1 hne]
  have hpos_card := hside (0 ≤ ·) fun r₁ r₂ h₁ h₂ ↦ by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
  have hneg_card := hside (¬ 0 ≤ ·) fun r₁ r₂ h₁ h₂ ↦ by
    rw [abs_of_neg (lt_of_not_ge h₁), abs_of_neg (lt_of_not_ge h₂), ← abs_neg (r₂ - r₁)]
    congr 1; ring
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun j ↦ 0 ≤ u j)
  dsimp only [B] at hpart hpos_card hneg_card
  omega

/-- Because every point of `UnitAddCircle` has norm at most `1 / 2`, a `δ`-separated finite family
with `1 / 2 < δ` has cardinality at most `1`. -/
theorem card_le_one_of_half_lt_of_unitAddCircle_separated {ι : Type*} {s : Finset ι}
    {x : ι → ℝ} {δ : ℝ} (hδ : 1 / 2 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) :
    s.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hne
  have hle : ‖((x i - x j : ℝ) : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero
      (x := ((x i - x j : ℝ) : UnitAddCircle))
  linarith [hsep i hi j hj hne]

/-- **Circular separation of reduced fractions.** If `a / p` and `b / q` are reduced fractions in
`[0, 1)` with `(a, p) ≠ (b, q)`, their images in `UnitAddCircle` are at distance at least
`1 / (p q)`. In particular the Farey fractions with denominators at most `Q` are
`1 / Q ^ 2`-separated in `UnitAddCircle`. -/
theorem one_div_mul_le_norm_div_sub_div {a b p q : ℕ} (hap : a < p) (hbq : b < q)
    (ha : a.Coprime p) (hb : b.Coprime q) (hne : (a, p) ≠ (b, q)) :
    1 / ((p : ℝ) * q) ≤ ‖((a / p - b / q : ℝ) : UnitAddCircle)‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le a).trans_lt hap
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le b).trans_lt hbq
  set x : UnitAddCircle := ((a / p - b / q : ℝ) : UnitAddCircle) with hx_def
  -- `x ≠ 0`: an integer strictly between `-1` and `1` is zero, and reduced fractions are unique.
  have hx : x ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    rw [zsmul_one] at hz
    have h1 : (a : ℝ) / p < 1 := (div_lt_one hp).2 (by exact_mod_cast hap)
    have h2 : (b : ℝ) / q < 1 := (div_lt_one hq).2 (by exact_mod_cast hbq)
    have h3 : 0 ≤ (a : ℝ) / p := by positivity
    have h4 : 0 ≤ (b : ℝ) / q := by positivity
    have hz1 : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
    have hz2 : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
    obtain rfl : z = 0 := by omega
    have heq : ((a : ℤ) : ℚ) / (p : ℤ) = ((b : ℤ) : ℚ) / (q : ℤ) := by
      refine Rat.cast_injective (α := ℝ) ?_
      push_cast at hz ⊢
      linarith
    obtain ⟨hab, hpq⟩ :=
      Rat.div_int_inj (by omega) (by omega) (by simpa using ha) (by simpa using hb) heq
    exact hne (by rw [Int.ofNat_inj.1 hab, Int.ofNat_inj.1 hpq])
  -- `x` is killed by `p q`, so its additive order is at most `p q`, and a nonzero point of finite
  -- order `n` in `UnitAddCircle` has norm at least `1 / n`.
  have hfin : (p * q) • x = 0 := by
    rw [hx_def, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨a * q - b * p, ?_⟩
    rw [nsmul_eq_mul, zsmul_one]
    push_cast
    field_simp
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hpos : 0 < p * q :=
    Nat.mul_pos ((Nat.zero_le a).trans_lt hap) ((Nat.zero_le b).trans_lt hbq)
  have hle : addOrderOf x ≤ p * q := addOrderOf_le_of_nsmul_eq_zero hpos hfin
  have h1 := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p * q, hpos, hfin⟩) hx
  rw [nsmul_eq_mul] at h1
  rw [div_le_iff₀ (by positivity), mul_comm]
  calc (1 : ℝ) ≤ addOrderOf x * ‖x‖ := h1
    _ ≤ (p * q : ℕ) * ‖x‖ := by gcongr
    _ = _ := by push_cast; ring

end TauCeti
