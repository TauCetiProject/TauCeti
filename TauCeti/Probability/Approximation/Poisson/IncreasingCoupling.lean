/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Approximation.Poisson.ChenStein

/-!
# Poisson approximation by increasing couplings

Let `ξ` be the law of a finite family of indicators, `W` the number of indicators that are `true`,
`pᵢ` the probability of the `i`-th indicator and `λ = ∑ pᵢ` the mean of `W`. Suppose that for
every `i` with `pᵢ ≠ 0` the law `ξ` and the conditioned law `ξ[· | xᵢ = true]` admit a coupling
under which, almost surely, no indicator `j ≠ i` decreases. Then the law of `W` is within
`2 (1 - e^(-λ)) / λ · (Var W - λ + 2 ∑ pᵢ²)` of the Poisson law with mean `λ`.

Such couplings exist for positively related indicators, for instance the triangle indicators of
the binomial random graph, where adding the edges of a fixed triangle can only create triangles.
For independent indicators `Var W - λ + 2 ∑ pᵢ² = ∑ pᵢ²`, and the bound is that of Barbour and
Hall.
For negatively related indicators, whose couplings make no indicator `j ≠ i` increase, see
`TauCeti.Probability.tvDist_le_of_monotoneCoupling`.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`, twice the total variation distance of Ross's survey.

## Main statements

* `TauCeti.Probability.abs_integral_stein_le_of_increasingCoupling`: for every `f : ℕ → ℝ` with
  Lipschitz constant `D`, the mean of the Poisson Stein operator `λ f(W + 1) - W f(W)` is at most
  `D (Var W - λ + 2 ∑ pᵢ²)` in absolute value.
* `TauCeti.Probability.tvDist_le_of_increasingCoupling`: the total variation bound.

## Implementation notes

Write `pᵢ` for the probability that the `i`-th indicator is `true`. Under the coupling `γ` for the
index `i`, with pairs `(x, y)`, the identity `E[xᵢ g] = pᵢ E[g | xᵢ = true]` gives
`E[pᵢ f(W + 1) - xᵢ f(W)] = pᵢ E_γ[f(W(x) + 1) - f(W(y))]`. Since `yᵢ = true` and `xⱼ ≤ yⱼ` for
`j ≠ i`, the difference `W(x) + 1 - W(y)` is at most `xᵢ`, so its absolute value is at most
`W(y) - W(x) - 1 + 2 xᵢ`. With the Lipschitz constant `D` of `f` each summand is therefore at most
`D (2 pᵢ² - (pᵢ (λ + 1) - E[xᵢ W]))` in absolute value. The terms `pᵢ (λ + 1) - E[xᵢ W]` add up
to `λ - Var W` (`TauCeti.Probability.sum_measureReal_mul_sub_integral_eq`), and the Chen-Stein
reduction `TauCeti.Probability.tvDist_le_of_abs_integral_stein_le` turns the bound into the bound
on `tvDist`.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.14 (arXiv:1109.1880v1), after A. D. Barbour, L. Holst and S. Janson, *Poisson
  approximation* (1992). We keep the Lipschitz constant `(1 - e^(-λ)) / λ` of the Stein solution.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- If `y i = true` and `x j ≤ y j` for every `j ≠ i`, then `x` has at most
`occurrences y - 1 + (x i).toNat` occurrences. -/
private theorem occurrences_add_one_le_add_toNat {x y : ι → Bool} {i : ι} (hi : y i = true)
    (hle : ∀ j, j ≠ i → x j ≤ y j) :
    occurrences x + 1 ≤ occurrences y + (x i).toNat := by
  classical
  have hsub : insert i (Finset.univ.filter fun j ↦ x j = true) ⊆
      Finset.univ.filter fun j ↦ y j = true := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · exact hji ▸ hi
    · exact Bool.le_iff_imp.1 (hle j hji) (hj.resolve_left hji)
  have hcard := Finset.card_le_card hsub
  rw [occurrences_def, occurrences_def]
  cases hx : x i
  · rw [Finset.card_insert_of_notMem (by simp [hx])] at hcard
    simpa using hcard
  · rw [Finset.insert_eq_of_mem (by simp [hx])] at hcard
    simpa using hcard

/-- The Chen-Stein bound for one index `i` under an increasing coupling, for a function `f` with
Lipschitz constant `D`. -/
private theorem abs_integral_stein_summand_le_of_increasing {ξ : Measure (ι → Bool)}
    [IsProbabilityMeasure ξ] {i : ι}
    (hc : ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.1 j ≤ z.2 j)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) - (x i).toNat * f (occurrences x)) ∂ξ| ≤
      D * (2 * ξ.real {x | x i = true} ^ 2 - (ξ.real {x | x i = true} * (intensity ξ + 1) -
        ∫ x, ((x i).toNat : ℝ) * occurrences x ∂ξ)) := by
  have hL : ∫ x, (ξ.real {x | x i = true} * f (occurrences x + 1) -
      (x i).toNat * f (occurrences x)) ∂ξ = ξ.real {x | x i = true} *
        (∫ x, f (occurrences x + 1) ∂ξ - ∫ x, f (occurrences x) ∂ξ[|{x | x i = true}]) := by
    rw [integral_sub .of_finite .of_finite, integral_const_mul,
      integral_toNat_mul_eq_measureReal_mul_integral_cond, mul_sub]
  have hR : D * (2 * ξ.real {x | x i = true} ^ 2 - (ξ.real {x | x i = true} * (intensity ξ + 1) -
      ∫ x, ((x i).toNat : ℝ) * occurrences x ∂ξ)) = ξ.real {x | x i = true} *
        (D * (∫ x, (occurrences x : ℝ) ∂ξ[|{x | x i = true}] - ∫ x, (occurrences x : ℝ) ∂ξ - 1 +
          2 * ∫ x, ((x i).toNat : ℝ) ∂ξ)) := by
    rw [integral_toNat_mul_eq_measureReal_mul_integral_cond ξ i fun x ↦ (occurrences x : ℝ),
      integral_occurrences ξ, integral_toNat_apply]
    ring
  rw [hL, hR, abs_mul, abs_of_nonneg measureReal_nonneg]
  rcases eq_or_ne (ξ {x | x i = true}) 0 with h0 | h0
  · simp [measureReal_def, h0]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  obtain ⟨γ, hγ, hle⟩ := hc h0
  have := hγ.isProbabilityMeasure
  have hD : 0 ≤ D := by simpa using (abs_nonneg _).trans (hf 1 0)
  have hi : ∀ᵐ z ∂γ, z.2 i = true := hγ.measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_cond_mem (Set.toFinite _).measurableSet)
  -- Transfer the five means to the coupling `γ`, where the pairs can be compared pointwise.
  have e₁ : ∫ z, f (occurrences z.1 + 1) ∂γ = ∫ x, f (occurrences x + 1) ∂ξ :=
    hγ.integral_comp_fst (f := fun x ↦ f (occurrences x + 1)) .of_discrete
  have e₂ : ∫ z, f (occurrences z.2) ∂γ = ∫ x, f (occurrences x) ∂ξ[|{x | x i = true}] :=
    hγ.integral_comp_snd (f := fun x ↦ f (occurrences x)) .of_discrete
  have e₃ : ∫ z, (occurrences z.2 : ℝ) ∂γ = ∫ x, (occurrences x : ℝ) ∂ξ[|{x | x i = true}] :=
    hγ.integral_comp_snd (f := fun x ↦ (occurrences x : ℝ)) .of_discrete
  have e₄ : ∫ z, (occurrences z.1 : ℝ) ∂γ = ∫ x, (occurrences x : ℝ) ∂ξ :=
    hγ.integral_comp_fst (f := fun x ↦ (occurrences x : ℝ)) .of_discrete
  have e₅ : ∫ z, ((z.1 i).toNat : ℝ) ∂γ = ∫ x, ((x i).toNat : ℝ) ∂ξ :=
    hγ.integral_comp_fst (f := fun x ↦ ((x i).toNat : ℝ)) .of_discrete
  have hmean : ∫ z, D * ((occurrences z.2 : ℝ) - occurrences z.1 - 1 + 2 * (z.1 i).toNat) ∂γ =
      D * (∫ z, (occurrences z.2 : ℝ) ∂γ - ∫ z, (occurrences z.1 : ℝ) ∂γ - 1 +
        2 * ∫ z, ((z.1 i).toNat : ℝ) ∂γ) := by
    simp [integral_const_mul, integral_sub, integral_add, Integrable.of_finite]
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅, ← hmean, ← integral_sub .of_finite .of_finite]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae .of_finite .of_finite ?_)
  filter_upwards [hi, hle] with z hzi hz
  have hcount : ((occurrences z.1 + 1 : ℕ) : ℝ) ≤ occurrences z.2 + (z.1 i).toNat := by
    exact_mod_cast occurrences_add_one_le_add_toNat hzi hz
  have habs : |((occurrences z.1 + 1 : ℕ) : ℝ) - occurrences z.2| ≤
      occurrences z.2 - occurrences z.1 - 1 + 2 * (z.1 i).toNat := by
    push_cast at hcount ⊢
    exact abs_le.2 ⟨by linarith, by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (z.1 i).toNat)]⟩
  exact (hf _ _).trans (mul_le_mul_of_nonneg_left habs hD)

variable (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
  (hc : ∀ i, ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
    IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.1 j ≤ z.2 j)

include hc

/-- **The Stein bound for increasing couplings.** Suppose that for every `i` with `pᵢ ≠ 0` some
coupling of `ξ` with `ξ[· | xᵢ = true]` makes, almost surely, no indicator `j ≠ i` decrease. Then
for every `f : ℕ → ℝ` with Lipschitz constant `D`, the mean of the Poisson Stein operator
`λ f(W + 1) - W f(W)` is at most `D (Var W - λ + 2 ∑ pᵢ²)` in absolute value. -/
theorem abs_integral_stein_le_of_increasingCoupling {f : ℕ → ℝ} {D : ℝ}
    (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    |∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ| ≤
      D * (variance (fun x ↦ (occurrences x : ℝ)) ξ - intensity ξ +
        2 * ∑ i, ξ.real {x | x i = true} ^ 2) := by
  have hsum : variance (fun x ↦ (occurrences x : ℝ)) ξ - intensity ξ +
      2 * ∑ i, ξ.real {x | x i = true} ^ 2 = ∑ i, (2 * ξ.real {x | x i = true} ^ 2 -
        (ξ.real {x | x i = true} * (intensity ξ + 1) -
          ∫ x, ((x i).toNat : ℝ) * occurrences x ∂ξ)) := by
    rw [Finset.sum_sub_distrib, sum_measureReal_mul_sub_integral_eq, ← Finset.mul_sum]
    ring
  rw [hsum, Finset.mul_sum]
  exact abs_integral_stein_le_sum fun i ↦ abs_integral_stein_summand_le_of_increasing (hc i) hf

/-- **Poisson approximation by increasing couplings.** Let `ξ` be the law of a family of
indicators, and suppose that for every `i` with `pᵢ ≠ 0` some coupling of `ξ` with the conditioned
law `ξ[· | xᵢ = true]` makes, almost surely, no indicator `j ≠ i` decrease. Then the law of the
number `W` of occurrences is within `2 (1 - e^(-λ)) / λ · (Var W - λ + 2 ∑ pᵢ²)` of the Poisson
law with mean `λ`, the intensity of `ξ`. -/
theorem tvDist_le_of_increasingCoupling :
    tvDist (ξ.map occurrences) (poissonMeasure (intensity ξ)) ≤
      2 * ((1 - Real.exp (-(intensity ξ : ℝ))) / intensity ξ) *
        (variance (fun x ↦ (occurrences x : ℝ)) ξ - intensity ξ +
          2 * ∑ i, ξ.real {x | x i = true} ^ 2) :=
  tvDist_le_of_abs_integral_stein_le ξ fun _ hf ↦
    abs_integral_stein_le_of_increasingCoupling ξ hc hf

end TauCeti.Probability
