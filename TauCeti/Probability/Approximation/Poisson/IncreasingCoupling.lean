/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Approximation.Poisson.LocalDependence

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

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`, twice the total variation distance of Ross's survey.

## Main statements

* `TauCeti.Probability.integral_stein_le_of_increasingCoupling`: for every `f : ℕ → ℝ` with
  Lipschitz constant `D`, the mean of the Poisson Stein operator `λ f(W + 1) - W f(W)` is at most
  `D (Var W - λ + 2 ∑ pᵢ²)`.
* `TauCeti.Probability.tvDist_le_of_increasingCoupling`: the total variation bound.

## Implementation notes

Under the coupling `γ` for the index `i`, with pair of coordinates `(x, y)`, the identity
`E[W f(W)] = ∑ᵢ pᵢ E[f(W) | xᵢ = true]` gives
`E[λ f(W + 1) - W f(W)] = ∑ᵢ pᵢ E_γ[f(W(x) + 1) - f(W(y))]`. Since `yᵢ = true` and `xⱼ ≤ yⱼ` for
`j ≠ i`, the difference `W(x) + 1 - W(y)` is at most `xᵢ`, so its absolute value is at most
`W(y) - W(x) - 1 + 2 xᵢ`, whose mean is `E[W | xᵢ = true] - λ - 1 + 2 pᵢ`. Summing with the weights
`pᵢ` gives `E W² - λ² - λ + 2 ∑ pᵢ²`.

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
    · have h := hle j hji
      rw [hj.resolve_left hji] at h
      exact top_le_iff.1 h
  have hcard := Finset.card_le_card hsub
  rw [occurrences_def, occurrences_def]
  cases hx : x i
  · rw [Finset.card_insert_of_notMem (by simp [hx])] at hcard
    simpa using hcard
  · rw [Finset.insert_eq_of_mem (by simp [hx])] at hcard
    simpa using hcard

/-- The bound for one index `i`: if `γ` couples `ξ` with `ξ[· | xᵢ = true]` so that no indicator
`j ≠ i` decreases, then for `f` with Lipschitz constant `D`,
`E f(W + 1) - E[f(W) | xᵢ = true] ≤ D (E[W | xᵢ = true] - λ - 1 + 2 pᵢ)`. -/
private theorem integral_sub_integral_cond_le {ξ : Measure (ι → Bool)} [IsProbabilityMeasure ξ]
    {i : ι} {γ : Measure ((ι → Bool) × (ι → Bool))}
    (hγ : IsCoupling γ ξ (ξ[|{x | x i = true}]))
    (hle : ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.1 j ≤ z.2 j)
    {f : ℕ → ℝ} {D : ℝ} (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    ∫ x, f (occurrences x + 1) ∂ξ - ∫ x, f (occurrences x) ∂ξ[|{x | x i = true}] ≤
      D * (∫ x, (occurrences x : ℝ) ∂ξ[|{x | x i = true}] - intensity ξ - 1 +
        2 * ξ.real {x | x i = true}) := by
  have := hγ.isProbabilityMeasure
  have hD : 0 ≤ D := by simpa using (abs_nonneg _).trans (hf 1 0)
  have hi : ∀ᵐ z ∂γ, z.2 i = true := hγ.measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_cond_mem (Set.toFinite _).measurableSet)
  have hpt : ∀ᵐ z ∂γ, f (occurrences z.1 + 1) - f (occurrences z.2) ≤
      D * ((occurrences z.2 : ℝ) - occurrences z.1 - 1 + 2 * (z.1 i).toNat) := by
    filter_upwards [hi, hle] with z hzi hz
    have hcount : ((occurrences z.1 + 1 : ℕ) : ℝ) ≤ occurrences z.2 + (z.1 i).toNat := by
      exact_mod_cast occurrences_add_one_le_add_toNat hzi hz
    have habs : |((occurrences z.1 + 1 : ℕ) : ℝ) - occurrences z.2| ≤
        occurrences z.2 - occurrences z.1 - 1 + 2 * (z.1 i).toNat := by
      push_cast at hcount ⊢
      exact abs_le.2 ⟨by linarith, by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (z.1 i).toNat)]⟩
    exact (le_abs_self _).trans ((hf _ _).trans (mul_le_mul_of_nonneg_left habs hD))
  have key := integral_mono_ae .of_finite .of_finite hpt
  have h₁ : ∫ z, f (occurrences z.1 + 1) ∂γ = ∫ x, f (occurrences x + 1) ∂ξ :=
    hγ.integral_comp_fst (f := fun x ↦ f (occurrences x + 1)) .of_discrete
  have h₂ : ∫ z, f (occurrences z.2) ∂γ = ∫ x, f (occurrences x) ∂ξ[|{x | x i = true}] :=
    hγ.integral_comp_snd (f := fun x ↦ f (occurrences x)) .of_discrete
  have h₃ : ∫ z, (occurrences z.2 : ℝ) ∂γ = ∫ x, (occurrences x : ℝ) ∂ξ[|{x | x i = true}] :=
    hγ.integral_comp_snd (f := fun x ↦ (occurrences x : ℝ)) .of_discrete
  have h₄ : ∫ z, (occurrences z.1 : ℝ) ∂γ = intensity ξ :=
    (hγ.integral_comp_fst (f := fun x ↦ (occurrences x : ℝ)) .of_discrete).trans
      (integral_occurrences ξ)
  have h₅ : ∫ z, ((z.1 i).toNat : ℝ) ∂γ = ξ.real {x | x i = true} :=
    (hγ.integral_comp_fst (f := fun x ↦ ((x i).toNat : ℝ)) .of_discrete).trans
      (integral_toNat_apply ξ i)
  rwa [integral_sub .of_finite .of_finite, integral_const_mul, integral_add .of_finite .of_finite,
    integral_sub .of_finite (integrable_const _), integral_sub .of_finite .of_finite,
    integral_const_mul, integral_const, probReal_univ, one_smul, h₁, h₂, h₃, h₄, h₅] at key

variable (ξ : Measure (ι → Bool)) [IsProbabilityMeasure ξ]
  (hc : ∀ i, ξ {x | x i = true} ≠ 0 → ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
    IsCoupling γ ξ (ξ[|{x | x i = true}]) ∧ ∀ᵐ z ∂γ, ∀ j, j ≠ i → z.1 j ≤ z.2 j)

include hc

/-- **The Stein bound for increasing couplings.** Suppose that for every `i` with `pᵢ ≠ 0` some
coupling of `ξ` with `ξ[· | xᵢ = true]` makes, almost surely, no indicator `j ≠ i` decrease. Then
for every `f : ℕ → ℝ` with Lipschitz constant `D`, the mean of the Poisson Stein operator
`λ f(W + 1) - W f(W)` is at most `D (Var W - λ + 2 ∑ pᵢ²)`. -/
theorem integral_stein_le_of_increasingCoupling {f : ℕ → ℝ} {D : ℝ}
    (hf : ∀ m n : ℕ, |f m - f n| ≤ D * |(m : ℝ) - n|) :
    ∫ x, ((intensity ξ : ℝ) * f (occurrences x + 1) - occurrences x * f (occurrences x)) ∂ξ ≤
      D * (variance (fun x ↦ (occurrences x : ℝ)) ξ - intensity ξ +
        2 * ∑ i, ξ.real {x | x i = true} ^ 2) := by
  have hWf := integral_occurrences_smul_eq_sum_integral_cond ξ fun x ↦ f (occurrences x)
  have hW2 := integral_occurrences_smul_eq_sum_integral_cond ξ fun x ↦ (occurrences x : ℝ)
  simp only [smul_eq_mul] at hWf hW2
  have hvar : variance (fun x ↦ (occurrences x : ℝ)) ξ =
      ∫ x, (occurrences x : ℝ) * occurrences x ∂ξ - intensity ξ * intensity ξ := by
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq .of_discrete).2 .of_finite),
      integral_occurrences]
    simp [sq]
  rw [integral_sub .of_finite .of_finite, integral_const_mul, hWf, hvar, hW2]
  have hlam := coe_intensity ξ
  set p : ι → ℝ := fun i ↦ ξ.real {x | x i = true}
  set m : ι → ℝ := fun i ↦ ∫ x, (occurrences x : ℝ) ∂ξ[|{x | x i = true}]
  have hterm : ∀ i, p i * (∫ x, f (occurrences x + 1) ∂ξ -
      ∫ x, f (occurrences x) ∂ξ[|{x | x i = true}]) ≤
        D * (p i * m i - p i * intensity ξ - p i + 2 * p i ^ 2) := fun i ↦ by
    by_cases hi : ξ {x | x i = true} = 0
    · simp [p, measureReal_def, hi]
    obtain ⟨γ, hγ, hle⟩ := hc i hi
    exact (mul_le_mul_of_nonneg_left (integral_sub_integral_cond_le hγ hle hf)
      measureReal_nonneg).trans_eq (by ring)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [← Finset.mul_sum, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← hlam] at hsum
  linarith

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
  tvDist_le_of_integral_stein_le ξ fun _ A ↦
    integral_stein_le_of_increasingCoupling ξ hc (abs_poissonSteinSolution_sub_le _ A)

end TauCeti.Probability
