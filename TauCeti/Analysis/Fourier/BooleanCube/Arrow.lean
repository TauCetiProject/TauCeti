/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability

/-!
# Kalai's formula and Arrow's theorem on the Boolean cube

Let `n` voters each rank three candidates `a`, `b`, `c`. A voter's ranking gives three bits,
saying whether `a` is above `b`, whether `b` is above `c` and whether `c` is above `a`; these three
bits are never all equal, and every triple of bits that are not all equal comes from exactly one
ranking. So a profile of `n` rankings is a triple `(x, y, z)` of points of the cube
`ι → ZMod 2` such that at no coordinate the three entries are all equal; these triples form the
finite set `naeProfiles ι` of the *not-all-equal profiles*, which has `6 ^ n` elements.

A rule `f` with values `±1` decides each of the three pairwise contests, and the outcome of the
election is *rational* (it comes from a ranking of the candidates) exactly when `f x`, `f y` and
`f z` are not all equal. *Kalai's formula* says that the fraction of the profiles giving a
rational outcome is `3/4 - 3/4 * noiseStability (-1/3) f`. The reason is that the profiles,
projected to two of their three points, are distributed like a pair of points correlated with
parameter `-1/3`. From the spectral formula for the noise stability one obtains *Arrow's
theorem* for three candidates: if every profile gives a rational outcome, then `f` is a
dictatorship, a coordinate function `walsh {i}`, or the negative of one.

## Main definitions

* `TauCeti.naeProfiles ι`: the triples of points of the cube that at no coordinate have three
  equal entries.

## Main results

* `TauCeti.card_filter_mem_naeProfiles`: for fixed `x` and `y` there are `2 ^ k` points `z`
  completing a profile `(x, y, z)`, where `k` is the number of coordinates where `x` and `y`
  differ.
* `TauCeti.card_naeProfiles`: there are `6 ^ n` not-all-equal profiles.
* `TauCeti.expect_naeProfiles_mul`: the mean of `f x * g y` over the profiles `(x, y, z)` is
  `𝔼 x, f x * noise (-1 / 3) g x`.
* `TauCeti.card_filter_naeProfiles_div`: **Kalai's formula**.
* `TauCeti.card_filter_naeProfiles_div_le`: the fraction of rational outcomes is at most
  `7/9 + 2/9 * ∑ i, walshCoeff f {i} ^ 2`.
* `TauCeti.exists_eq_walsh_singleton_of_forall_naeProfiles`,
  `TauCeti.forall_naeProfiles_iff_exists_eq_walsh_singleton`: **Arrow's theorem** for three
  candidates and one rule deciding the three pairwise contests: the rule gives a rational outcome
  on every profile exactly when it is `walsh {i}` or `-walsh {i}` for some `i`.
* `TauCeti.exists_eq_walsh_singleton_of_forall_naeProfiles_of_apply_zero`: if moreover `f 0 = 1`,
  then `f` is a coordinate function `walsh {i}`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Section 2.5: Theorem 2.56, Corollary 2.59 and Arrow's Theorem.
* G. Kalai, *A Fourier-theoretic perspective on the Condorcet paradox and Arrow's theorem*,
  Adv. in Appl. Math. 29 (2002).
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Not-all-equal profiles -/

variable (ι) in
/-- The **not-all-equal profiles**: the triples `(x, y, z)` of points of the cube `ι → ZMod 2`
such that for no coordinate `i` the entries `x i`, `y i` and `z i` are all equal. They are the
profiles of rankings of three candidates by voters indexed by `ι`, each ranking recorded by its
three pairwise comparisons. -/
def naeProfiles : Finset ((ι → ZMod 2) × (ι → ZMod 2) × (ι → ZMod 2)) :=
  {p | ∀ i, ¬(p.1 i = p.2.1 i ∧ p.2.1 i = p.2.2 i)}

/-- Membership in the not-all-equal profiles. -/
@[simp] lemma mem_naeProfiles {p : (ι → ZMod 2) × (ι → ZMod 2) × (ι → ZMod 2)} :
    p ∈ naeProfiles ι ↔ ∀ i, ¬(p.1 i = p.2.1 i ∧ p.2.1 i = p.2.2 i) := by
  simp [naeProfiles]

/-- The not-all-equal profiles are invariant under the cyclic shift `(x, y, z) ↦ (y, z, x)`. -/
lemma mk_mem_naeProfiles_rotate {x y z : ι → ZMod 2} :
    (y, z, x) ∈ naeProfiles ι ↔ (x, y, z) ∈ naeProfiles ι := by
  simp only [mem_naeProfiles]
  refine forall_congr' fun i ↦ not_congr ?_
  grind

/-- For fixed `x` and `y`, the number of points `z` that complete a not-all-equal profile
`(x, y, z)` is `2` to the number of coordinates where `x` and `y` differ: at such a coordinate
`z i` is free, and where they agree `z i` must differ from both. -/
theorem card_filter_mem_naeProfiles (x y : ι → ZMod 2) :
    #{z | (x, y, z) ∈ naeProfiles ι} = 2 ^ #{i | x i ≠ y i} := by
  have hpi : ({z | (x, y, z) ∈ naeProfiles ι} : Finset (ι → ZMod 2)) =
      Fintype.piFinset fun i ↦ {c | ¬(x i = y i ∧ y i = c)} := by
    ext z
    simp
  have hcoord (a b : ZMod 2) : #{c | ¬(a = b ∧ b = c)} = if a ≠ b then 2 else 1 := by
    revert a b
    decide
  rw [hpi, Fintype.card_piFinset, ← prod_const, prod_filter]
  exact prod_congr rfl fun i _ ↦ hcoord (x i) (y i)

omit [DecidableEq ι] in
/-- Two to the number of coordinates where `x` and `y` differ is `3 ^ n` times the noise
kernel at `-1/3`. -/
private lemma two_pow_card_ne_eq_three_pow_mul_noiseKernel (x y : ι → ZMod 2) :
    (2 : ℝ) ^ #{i | x i ≠ y i} = 3 ^ Fintype.card ι * noiseKernel (-1 / 3) x y := by
  rw [noiseKernel_eq_prod_ite, ← prod_const, ← card_univ, ← prod_const, ← prod_mul_distrib,
    prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h] <;> norm_num

/-- The sum of `f x * g y` over the not-all-equal profiles `(x, y, z)` is `6 ^ n` times the
correlation of `f` with the image of `g` under the noise operator at `-1/3`. -/
private lemma sum_naeProfiles_mul (f g : (ι → ZMod 2) → ℝ) :
    ∑ p ∈ naeProfiles ι, f p.1 * g p.2.1 =
      6 ^ Fintype.card ι * 𝔼 x, f x * noise (-1 / 3) g x := by
  have hcube : (Fintype.card (ι → ZMod 2) : ℝ) = 2 ^ Fintype.card ι := by simp [ZMod.card]
  -- Sum first over `z`, which leaves the number of completions of `(x, y)`.
  have hxy (x y : ι → ZMod 2) :
      ∑ z, (if (x, y, z) ∈ naeProfiles ι then f x * g y else 0) =
        3 ^ Fintype.card ι * (f x * (noiseKernel (-1 / 3) x y * g y)) := by
    rw [← sum_filter, sum_const, card_filter_mem_naeProfiles, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, two_pow_card_ne_eq_three_pow_mul_noiseKernel]
    ring
  rw [← univ_inter (naeProfiles ι), ← sum_ite_mem]
  simp only [Fintype.sum_prod_type, hxy, ← mul_sum, noise_def, Fintype.expect_eq_sum_div_card,
    hcube]
  rw [show (6 : ℝ) ^ Fintype.card ι = 3 ^ Fintype.card ι * 2 ^ Fintype.card ι by
    rw [← mul_pow]; norm_num]
  field_simp

/-- There are `6 ^ n` not-all-equal profiles: each voter has six rankings of three candidates. -/
@[simp] theorem card_naeProfiles : #(naeProfiles ι) = 6 ^ Fintype.card ι := by
  have h := sum_naeProfiles_mul (ι := ι) (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, noise_const, Fintype.expect_one] at h
  exact_mod_cast h

/-- The mean of `f x * g y` over the not-all-equal profiles `(x, y, z)` is the correlation of `f`
with the image of `g` under the noise operator at `-1/3`: the first two points of a uniformly
random profile are a uniformly random pair of points whose coordinates agree independently with
probability `1/3`. -/
theorem expect_naeProfiles_mul (f g : (ι → ZMod 2) → ℝ) :
    𝔼 p ∈ naeProfiles ι, f p.1 * g p.2.1 = 𝔼 x, f x * noise (-1 / 3) g x := by
  rw [expect_eq_sum_div_card, sum_naeProfiles_mul, card_naeProfiles]
  push_cast
  field_simp

/-! ### Kalai's formula -/

/-- For three signs, the indicator that they are not all equal is
`3/4 - (u * v + v * w + w * u) / 4`. -/
private lemma ite_not_and_eq {u v w : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hw : w = 1 ∨ w = -1) :
    (if ¬(u = v ∧ v = w) then 1 else 0 : ℝ) = 3 / 4 - (u * v + v * w + w * u) / 4 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num

/-- The sums of `F x * F y`, `F y * F z` and `F z * F x` over the not-all-equal profiles agree. -/
private lemma sum_naeProfiles_mul_rotate (F : (ι → ZMod 2) → ℝ) :
    ∑ p ∈ naeProfiles ι, F p.2.1 * F p.2.2 = ∑ p ∈ naeProfiles ι, F p.1 * F p.2.1 ∧
      ∑ p ∈ naeProfiles ι, F p.2.2 * F p.1 = ∑ p ∈ naeProfiles ι, F p.1 * F p.2.1 := by
  constructor
  · exact sum_nbij' (fun p ↦ (p.2.1, p.2.2, p.1)) (fun p ↦ (p.2.2, p.1, p.2.1))
      (fun p hp ↦ mk_mem_naeProfiles_rotate.2 hp) (fun p hp ↦ mk_mem_naeProfiles_rotate.1 hp)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · exact sum_nbij' (fun p ↦ (p.2.2, p.1, p.2.1)) (fun p ↦ (p.2.1, p.2.2, p.1))
      (fun p hp ↦ mk_mem_naeProfiles_rotate.1 hp) (fun p hp ↦ mk_mem_naeProfiles_rotate.2 hp)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Kalai's formula.** For a sign-valued `f`, the fraction of the not-all-equal profiles
`(x, y, z)` at which `f x`, `f y` and `f z` are not all equal is
`3/4 - 3/4 * noiseStability (-1/3) f`. -/
theorem card_filter_naeProfiles_div {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (#{p ∈ naeProfiles ι | ¬(f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2)} : ℝ) / #(naeProfiles ι) =
      3 / 4 - 3 / 4 * noiseStability (-1 / 3) f := by
  obtain ⟨hB, hC⟩ := sum_naeProfiles_mul_rotate (ι := ι) f
  have hA := sum_naeProfiles_mul f f
  rw [← noiseStability_def] at hA
  rw [natCast_card_filter,
    sum_congr rfl fun p _ ↦ ite_not_and_eq (hf p.1) (hf p.2.1) (hf p.2.2), sum_sub_distrib,
    sum_const, nsmul_eq_mul, ← sum_div, sum_add_distrib, sum_add_distrib, hB, hC, hA,
    card_naeProfiles]
  push_cast
  field_simp
  ring

/-- For `k ≠ 1`, `(-1/3) ^ k` is at least `-1/27`. -/
private lemma neg_one_div_twenty_seven_le_pow {k : ℕ} (hk : k ≠ 1) :
    -1 / 27 ≤ (-1 / 3 : ℝ) ^ k := by
  rcases Nat.lt_or_gt_of_ne hk with hk | hk
  · obtain rfl : k = 0 := by omega
    norm_num
  rcases Nat.lt_or_ge k 3 with hk' | hk'
  · obtain rfl : k = 2 := by omega
    norm_num
  calc -1 / 27 = -(1 / 3 : ℝ) ^ 3 := by norm_num
    _ ≤ -|(-1 / 3 : ℝ) ^ k| := by
        rw [neg_le_neg_iff, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos three_pos]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'
    _ ≤ (-1 / 3 : ℝ) ^ k := neg_abs_le _

/-- The sum of `walshCoeff f S ^ 2` over the sets with one element is the sum over the
coordinates of `walshCoeff f {i} ^ 2`. -/
private lemma sum_filter_card_eq_one_sq_walshCoeff (f : (ι → ZMod 2) → ℝ) :
    ∑ S with #S = 1, walshCoeff f S ^ 2 = ∑ i, walshCoeff f {i} ^ 2 := by
  have hfilter : ({S | #S = 1} : Finset (Finset ι)) = univ.map ⟨_, singleton_injective⟩ := by
    rw [← powersetCard_one, powersetCard_eq_filter, powerset_univ]
  rw [hfilter, sum_map]
  rfl

/-- For a sign-valued `f`, the fraction of the not-all-equal profiles at which `f` gives a
rational outcome is at most `7/9 + 2/9 * ∑ i, walshCoeff f {i} ^ 2`. -/
theorem card_filter_naeProfiles_div_le {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (#{p ∈ naeProfiles ι | ¬(f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2)} : ℝ) / #(naeProfiles ι) ≤
      7 / 9 + 2 / 9 * ∑ i, walshCoeff f {i} ^ 2 := by
  -- Termwise, `(-1/3) ^ #S ≥ -1/27 - 8/27 * [#S = 1]`.
  have hterm (S : Finset ι) :
      (-1 / 27 - 8 / 27 * (if #S = 1 then 1 else 0)) * walshCoeff f S ^ 2 ≤
        (-1 / 3 : ℝ) ^ #S * walshCoeff f S ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with h
    · rw [h]
      norm_num
    · simpa using neg_one_div_twenty_seven_le_pow h
  have hstab := sum_le_sum fun S (_ : S ∈ univ) ↦ hterm S
  rw [← noiseStability_eq_sum] at hstab
  simp only [mul_ite, mul_one, mul_zero, sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, zero_mul,
    ← sum_filter, sum_sq_walshCoeff_eq_one hf, sum_filter_card_eq_one_sq_walshCoeff] at hstab
  rw [card_filter_naeProfiles_div hf]
  linarith

/-! ### Arrow's theorem -/

/-- **Arrow's theorem** for three candidates and one rule deciding the three pairwise contests.
If a sign-valued `f` gives a rational outcome on every not-all-equal profile, that is, `f x`,
`f y` and `f z` are not all equal whenever `(x, y, z)` is such a profile, then `f` is a
coordinate function `walsh {i}` or the negative of one. -/
theorem exists_eq_walsh_singleton_of_forall_naeProfiles {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (h : ∀ p ∈ naeProfiles ι, ¬(f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2)) :
    ∃ i, f = walsh {i} ∨ f = -walsh {i} := by
  -- By Kalai's formula the noise stability at `-1/3` is `-1/3`.
  have hstab : noiseStability (-1 / 3) f = -1 / 3 := by
    have hk := card_filter_naeProfiles_div hf
    rw [filter_true_of_mem h, div_self (by simp)] at hk
    linarith
  -- So `∑ S, ((-1/3) ^ #S + 1/3) * walshCoeff f S ^ 2 = 0`, a sum of nonnegative terms.
  have hsum : ∑ S, ((-1 / 3 : ℝ) ^ #S + 1 / 3) * walshCoeff f S ^ 2 = 0 := by
    simp_rw [add_mul, sum_add_distrib, ← mul_sum, sum_sq_walshCoeff_eq_one hf,
      ← noiseStability_eq_sum, hstab]
    norm_num
  have hpos {k : ℕ} (hk : k ≠ 1) : 0 < (-1 / 3 : ℝ) ^ k + 1 / 3 := by
    linarith [neg_one_div_twenty_seven_le_pow hk]
  have hzero (S : Finset ι) (hS : #S ≠ 1) : walshCoeff f S = 0 := by
    have hterm := (sum_eq_zero_iff_of_nonneg fun T _ ↦ ?_).1 hsum S (mem_univ S)
    · exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hterm).resolve_left (hpos hS).ne')
    · by_cases hT : #T = 1
      · rw [hT]
        norm_num
      · exact mul_nonneg (hpos hT).le (sq_nonneg _)
  -- Hence `f` has degree at most one, and is `± walsh T` with `#T ≤ 1`.
  obtain ⟨T, hT, hfT⟩ := (forall_walshCoeff_eq_zero_iff_exists_eq_walsh hf).1
    fun S hS ↦ hzero S (by omega)
  -- The constants `±1` have noise stability `1`, so `T` is a singleton.
  have hne : #T ≠ 0 := by
    intro hT0
    rw [card_eq_zero.1 hT0] at hfT
    rcases hfT with rfl | rfl <;>
      simp only [noiseStability_neg, noiseStability_walsh, card_empty, pow_zero] at hstab <;>
      norm_num at hstab
  obtain ⟨i, rfl⟩ := card_eq_one.1 (show #T = 1 by omega)
  exact ⟨i, hfT⟩

/-- A coordinate function `walsh {i}` gives a rational outcome on every not-all-equal profile. -/
private lemma walsh_singleton_not_all_eq {i : ι} {p : (ι → ZMod 2) × (ι → ZMod 2) × (ι → ZMod 2)}
    (hp : p ∈ naeProfiles ι) :
    ¬(walsh {i} p.1 = walsh {i} p.2.1 ∧ walsh {i} p.2.1 = walsh {i} p.2.2) := by
  simp only [walsh_singleton_eq_walsh_singleton_iff]
  exact mem_naeProfiles.1 hp i

/-- **Arrow's theorem**, with its converse. A sign-valued `f` gives a rational outcome on every
not-all-equal profile if and only if it is a coordinate function `walsh {i}` or the negative of
one. -/
theorem forall_naeProfiles_iff_exists_eq_walsh_singleton {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∀ p ∈ naeProfiles ι, ¬(f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2)) ↔
      ∃ i, f = walsh {i} ∨ f = -walsh {i} := by
  refine ⟨exists_eq_walsh_singleton_of_forall_naeProfiles hf, ?_⟩
  rintro ⟨i, rfl | rfl⟩ p hp
  · exact walsh_singleton_not_all_eq hp
  · simpa only [Pi.neg_apply, neg_inj] using walsh_singleton_not_all_eq hp

/-- **Arrow's theorem**, normalized. If a sign-valued `f` with `f 0 = 1` gives a rational outcome
on every not-all-equal profile, then `f` is a coordinate function `walsh {i}`. -/
theorem exists_eq_walsh_singleton_of_forall_naeProfiles_of_apply_zero
    {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) (h0 : f 0 = 1)
    (h : ∀ p ∈ naeProfiles ι, ¬(f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2)) :
    ∃ i, f = walsh {i} := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_walsh_singleton_of_forall_naeProfiles hf h
  · exact ⟨i, rfl⟩
  · norm_num at h0

end TauCeti
