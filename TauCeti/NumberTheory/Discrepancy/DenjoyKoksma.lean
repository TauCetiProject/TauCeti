/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

/-!
# The Denjoy–Koksma inequality

Let `f : ℝ → ℝ` have period `1` and bounded variation on `[0, 1]`, and let `p / q` be a fraction
in lowest terms with `|α - p / q| ≤ 1 / q ^ 2`. Over `q` consecutive points `x + j α` of an orbit
of the rotation by `α`, the sum of `f` differs from `q ∫₀¹ f` by at most the variation of `f`
over a period:

`|∑_{j < q} f (x + j α) - q ∫₀¹ f| ≤ Var(f, [0, 1])`.

* `TauCeti.denjoyKoksma` is this inequality.
* `TauCeti.denjoyKoksma_convDen` is the case of the convergents `p / q = ξ.convergent k` of an
  arbitrary real number.

The proof is Herman's: the points `x + j p / q`, `j < q`, are one from
each class of `x + ℤ / q` modulo `1`, and `x + j α` is displaced from `x + j p / q` by
`j (α - p / q)`, which has constant sign and absolute value at most `1 / q`. So the arcs of
length `1 / q` between consecutive points of `x + ℤ / q`, shifted back by `1 / q` when
`α < p / q`, contain one orbit point each, and on each arc `f` differs from its mean by at most
its variation there.

## References

* M. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. IHÉS 49 (1979), VI.3.
-/

public section

open Finset intervalIntegral
open Set (Icc InjOn Ioc_subset_Icc_self Icc_subset_Icc image_add_const_Icc mem_univ uIcc_of_le
  uIoc_of_le univ univ_inter)

namespace TauCeti

/-- On an interval `[a, b]`, a function of bounded variation differs from its mean by at most
its variation. -/
private theorem abs_sub_inv_mul_integral_le {f : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hf : BoundedVariationOn f (Icc a b)) (hy : y ∈ Icc a b) :
    |f y - (b - a)⁻¹ * ∫ t in a..b, f t| ≤ (eVariationOn f (Icc a b)).toReal := by
  have hba := sub_pos.2 hab
  have heq : f y - (b - a)⁻¹ * ∫ t in a..b, f t = (b - a)⁻¹ * ∫ t in a..b, (f y - f t) := by
    rw [integral_sub intervalIntegrable_const
      (hf.intervalIntegrable (by rw [uIcc_of_le hab.le])), integral_const, smul_eq_mul]
    field_simp
  rw [heq, abs_mul, abs_inv, abs_of_pos hba, inv_mul_le_iff₀ hba, mul_comm]
  have hb := norm_integral_le_of_norm_le_const (a := a) (b := b) (C :=
    (eVariationOn f (Icc a b)).toReal) (f := fun t ↦ f y - f t) fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      rw [Real.norm_eq_abs, ← Real.dist_eq, dist_edist]
      exact ENNReal.toReal_mono hf (eVariationOn.edist_le f hy (Ioc_subset_Icc_self ht))
  rwa [abs_of_pos hba] at hb

/-- For `p` coprime to `q > 0`, the residues `j p mod q`, `j < q`, run through `range q` once
each. -/
private theorem sum_toNat_emod_mul {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : 0 < q)
    (g : ℕ → ℝ) : ∑ j ∈ range q, g ((j * p) % q).toNat = ∑ k ∈ range q, g k := by
  set r : ℕ → ℕ := fun j ↦ ((j * p) % q).toNat
  have hr_cast : ∀ j : ℕ, ((r j : ℤ) : ℤ) = (j * p) % q := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
  have hr_lt : ∀ j, r j < q := fun j ↦ by
    have := Int.emod_lt_of_pos ((j : ℤ) * p) (by exact_mod_cast hq : (0 : ℤ) < q)
    have := hr_cast j
    omega
  have hr_inj : ∀ i ∈ range q, ∀ j ∈ range q, r i = r j → i = j := by
    intro i hi j hj hij
    simp only [mem_range] at hi hj
    have hmod : (i * p) % (q : ℤ) = (j * p) % q := by rw [← hr_cast, ← hr_cast, hij]
    have hdvd : (q : ℤ) ∣ (i - j) * p := by
      rw [sub_mul]; exact Int.ModEq.dvd hmod.symm
    have := Int.eq_zero_of_abs_lt_dvd (hpq.symm.dvd_of_dvd_mul_right hdvd) (by
      rw [abs_lt]; constructor <;> omega)
    omega
  have hr_image : (range q).image r = range q :=
    eq_of_subset_of_card_le (fun _ h ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.1 h; exact mem_range.2 (hr_lt j))
      (by rw [card_image_of_injOn hr_inj])
  rw [← sum_image (f := g) hr_inj, hr_image]

/-- The core of the Denjoy–Koksma inequality: if `r` permutes `range q` and each `y j` lies in
the arc `[x₀ + r j / q, x₀ + (r j + 1) / q]`, then `∑_{j < q} f (y j)` is within the variation of
`f` over `[x₀, x₀ + 1]` of `q` times the integral of `f` over that interval. -/
private theorem abs_sum_sub_integral_le_of_mem_arcs {q : ℕ} (hq : 0 < q) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : BoundedVariationOn f (Icc x₀ (x₀ + 1)))
    {r : ℕ → ℕ} (hr_lt : ∀ j, r j < q)
    (hreindex : ∀ g : ℕ → ℝ, ∑ j ∈ range q, g (r j) = ∑ k ∈ range q, g k) {y : ℕ → ℝ}
    (hy : ∀ j < q, y j ∈ Icc (x₀ + r j / q) (x₀ + (r j + 1 : ℕ) / q)) :
    |∑ j ∈ range q, f (y j) - q * ∫ t in x₀..x₀ + 1, f t| ≤
      (eVariationOn f (Icc x₀ (x₀ + 1))).toReal := by
  have hq' := (Nat.cast_pos (α := ℝ)).2 hq
  set a : ℕ → ℝ := fun k ↦ x₀ + k / q
  have ha : ∀ ⦃i j⦄, i ≤ j → a i ≤ a j := fun i j h ↦ by
    simp only [a]; gcongr
  have ha0 : a 0 = x₀ := by simp [a]
  have haq : a q = x₀ + 1 := by simp [a, hq'.ne']
  have hBV : ∀ k < q, BoundedVariationOn f (Icc (a k) (a (k + 1))) := fun k hk ↦
    ne_top_of_le_ne_top (by rw [ha0, haq]; exact hf)
      (eVariationOn.mono f (Icc_subset_Icc (ha (Nat.zero_le k)) (ha (show k + 1 ≤ q by omega))))
  have harc : ∀ j < q, |f (y j) - q * ∫ t in a (r j)..a (r j + 1), f t| ≤
      (eVariationOn f (Icc (a (r j)) (a (r j + 1)))).toReal := by
    intro j hj
    have hlen : a (r j + 1) - a (r j) = 1 / q := by
      simp only [a]; push_cast; ring
    have hlt : a (r j) < a (r j + 1) := by
      have : (0 : ℝ) < 1 / q := by positivity
      linarith
    have := abs_sub_inv_mul_integral_le hlt (hBV _ (hr_lt j)) (hy j hj)
    rwa [hlen, one_div, inv_inv] at this
  have hint_sum : ∑ k ∈ range q, (q : ℝ) * ∫ t in a k..a (k + 1), f t =
      q * ∫ t in x₀..x₀ + 1, f t := by
    rw [← mul_sum, sum_integral_adjacent_intervals fun k hk ↦
      (hBV k hk).intervalIntegrable (by rw [uIcc_of_le (ha k.le_succ)]), ha0, haq]
  have hvar_sum : ∑ k ∈ range q, (eVariationOn f (Icc (a k) (a (k + 1)))).toReal =
      (eVariationOn f (Icc x₀ (x₀ + 1))).toReal := by
    rw [← ENNReal.toReal_sum fun k hk ↦ hBV k (mem_range.1 hk), eVariationOn.sum' f ha, ha0, haq]
  calc |∑ j ∈ range q, f (y j) - q * ∫ t in x₀..x₀ + 1, f t|
      = |∑ j ∈ range q, (f (y j) - q * ∫ t in a (r j)..a (r j + 1), f t)| := by
        rw [sum_sub_distrib, hreindex fun k ↦ (q : ℝ) * ∫ t in a k..a (k + 1), f t, hint_sum]
    _ ≤ ∑ j ∈ range q, |f (y j) - q * ∫ t in a (r j)..a (r j + 1), f t| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range q, (eVariationOn f (Icc (a (r j)) (a (r j + 1)))).toReal :=
        sum_le_sum fun j hj ↦ harc j (mem_range.1 hj)
    _ = (eVariationOn f (Icc x₀ (x₀ + 1))).toReal := by
        rw [hreindex fun k ↦ (eVariationOn f (Icc (a k) (a (k + 1)))).toReal, hvar_sum]

/-- The periodic form of `abs_sum_sub_integral_le_of_mem_arcs`: for `f` of period `1`, both the
integral and the variation of `f` over `[x₀, x₀ + 1]` are those over `[0, 1]`. -/
private theorem abs_sum_sub_le_of_mem_arcs {q : ℕ} (hq : 0 < q) {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hf : BoundedVariationOn f (Icc 0 1)) (x₀ : ℝ)
    {r : ℕ → ℕ} (hr_lt : ∀ j, r j < q)
    (hreindex : ∀ g : ℕ → ℝ, ∑ j ∈ range q, g (r j) = ∑ k ∈ range q, g k) {y : ℕ → ℝ}
    (hy : ∀ j < q, y j ∈ Icc (x₀ + r j / q) (x₀ + (r j + 1 : ℕ) / q)) :
    |∑ j ∈ range q, f (y j) - q * ∫ t in (0 : ℝ)..1, f t| ≤
      (eVariationOn f (Icc 0 1)).toReal := by
  have hvar : eVariationOn f (Icc x₀ (x₀ + 1)) = eVariationOn f (Icc 0 1) := by
    have shift : ∀ (n : ℤ) (a b : ℝ),
        eVariationOn f (Icc (a + n) (b + n)) = eVariationOn f (Icc a b) := by
      intro n a b
      have hfun : f ∘ (· + (n : ℝ)) = f := funext fun t ↦ by
        simpa using (hper.int_mul n) t
      rw [← image_add_const_Icc, ← eVariationOn.comp_eq_of_monotoneOn f _
        (fun _ _ _ _ h ↦ by simpa using h), hfun]
    set n := ⌊x₀⌋
    have hsplit := eVariationOn.Icc_add_Icc f (s := univ) (a := x₀) (b := n + 1) (c := x₀ + 1)
      (by linarith [Int.lt_floor_add_one x₀]) (by linarith [Int.floor_le x₀]) (mem_univ _)
    have hsplit' := eVariationOn.Icc_add_Icc f (s := univ) (sub_nonneg.2 (Int.floor_le x₀))
      (by linarith [Int.lt_floor_add_one x₀] : x₀ - n ≤ 1) (mem_univ _)
    simp only [univ_inter] at hsplit hsplit'
    rw [← hsplit, ← hsplit', add_comm]
    congr 1
    · convert shift (n + 1) 0 (x₀ - n) using 3 <;> push_cast <;> ring
    · convert shift n (x₀ - n) 1 using 3 <;> ring
  have key := abs_sum_sub_integral_le_of_mem_arcs hq (by rw [BoundedVariationOn, hvar]; exact hf)
    hr_lt hreindex hy
  rwa [hvar, hper.intervalIntegral_add_eq x₀ 0, zero_add] at key

/-- **The Denjoy–Koksma inequality.** Let `p / q` be a fraction in lowest terms with
`|α - p / q| ≤ 1 / q ^ 2`, and let `f` have period `1` and bounded variation on `[0, 1]`. Then
for every `x`, the sum of `f` over the `q` points `x + j α`, `j < q`, differs from `q ∫₀¹ f` by
at most the variation of `f` on `[0, 1]`. For `q = 0` the left side is `0`. -/
theorem denjoyKoksma {α : ℝ} {p : ℤ} {q : ℕ} (hpq : IsCoprime p q)
    (hα : |α - p / q| ≤ 1 / (q : ℝ) ^ 2) {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : BoundedVariationOn f (Icc 0 1)) (x : ℝ) :
    |∑ j ∈ range q, f (x + j * α) - q * ∫ t in (0 : ℝ)..1, f t| ≤
      (eVariationOn f (Icc 0 1)).toReal := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' := (Nat.cast_pos (α := ℝ)).2 hq
  set δ := α - p / q
  -- The base point of the arcs and the offsets of the orbit points within them.
  set x₀ := if 0 ≤ δ then x else x - 1 / q
  set e : ℕ → ℝ := fun j ↦ if 0 ≤ δ then j * δ else 1 / q + j * δ
  have he : ∀ j < q, e j ∈ Set.Icc (0 : ℝ) (1 / q) := by
    intro j hj
    have hjδ : |j * δ| ≤ 1 / q := by
      rw [abs_mul, Nat.abs_cast]
      calc (j : ℝ) * |δ| ≤ q * (1 / q ^ 2) :=
            mul_le_mul (by exact_mod_cast hj.le) hα (abs_nonneg _) hq'.le
        _ = 1 / q := by field_simp
    rw [abs_le] at hjδ
    simp only [e]
    split_ifs with h
    · exact ⟨mul_nonneg j.cast_nonneg h, hjδ.2⟩
    · exact ⟨by linarith, by nlinarith [not_le.1 h, j.cast_nonneg (α := ℝ)]⟩
  -- Write `j p = q k_j + r_j`; then `x + j α ≡ x₀ + r_j / q + e_j` modulo `1`.
  set r : ℕ → ℕ := fun j ↦ ((j * p) % q).toNat
  have hr_cast : ∀ j : ℕ, ((r j : ℤ) : ℤ) = (j * p) % q := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
  have hfr : ∀ j : ℕ, f (x + j * α) = f (x₀ + r j / q + e j) := by
    intro j
    have h := Int.emod_add_mul_ediv ((j : ℤ) * p) q
    rw [← hr_cast] at h
    have h' : ((r j : ℤ) : ℝ) + ((q : ℤ) : ℝ) * (((j * p : ℤ) / q : ℤ) : ℝ) =
        (((j : ℤ) * p : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have : x + j * α = x₀ + r j / q + e j + ((j * p : ℤ) / q : ℤ) * 1 := by
      simp only [x₀, e, δ]
      split_ifs <;> field_simp <;> linear_combination -h'
    rw [this, hper.int_mul _ _]
  rw [sum_congr rfl fun j _ ↦ hfr j]
  refine abs_sum_sub_le_of_mem_arcs hq hper hf x₀ (r := r) (fun j ↦ ?_)
    (sum_toNat_emod_mul hpq hq) fun j hj ↦ ⟨by linarith [(he j hj).1], ?_⟩
  · have := Int.emod_lt_of_pos ((j : ℤ) * p) (by exact_mod_cast hq : (0 : ℤ) < q)
    have := hr_cast j
    omega
  · have := (he j hj).2
    push_cast
    linarith [show ((r j : ℝ) + 1) / q = r j / q + 1 / q by ring]

/-- **The Denjoy–Koksma inequality at the convergent denominators.** For every real `ξ` and
every `k`, with `q = ξ.convDen k`, the sum of a `1`-periodic function `f` of bounded variation
over the `q` points `x + j ξ`, `j < q`, differs from `q ∫₀¹ f` by at most the variation of `f`
on `[0, 1]`. -/
theorem denjoyKoksma_convDen (ξ : ℝ) (k : ℕ) {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hf : BoundedVariationOn f (Icc 0 1)) (x : ℝ) :
    |∑ j ∈ range (ξ.convDen k), f (x + j * ξ) - ξ.convDen k * ∫ t in (0 : ℝ)..1, f t| ≤
      (eVariationOn f (Icc 0 1)).toReal := by
  have hq := ξ.cast_convDen_pos k
  refine denjoyKoksma (ξ.isCoprime_convNum_convDen k) ?_ hper hf x
  have h1 := ξ.abs_sub_convergent_le k
  rw [← Real.convDen_def, ← Real.convDen_def, Real.convergent_eq_convNum_div_convDen] at h1
  push_cast at h1
  have h2 : (ξ.convDen k : ℝ) ≤ ξ.convDen (k + 1) := by
    exact_mod_cast ξ.monotone_convDen k.le_succ
  refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left h2 hq.le

end TauCeti
