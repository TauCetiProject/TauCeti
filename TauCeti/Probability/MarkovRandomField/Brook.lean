/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovRandomField.FullConditional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Brook's lemma and uniqueness of a law given its full conditionals

**Brook's lemma** recovers ratios of a density from its full conditionals: for sites
`0, …, n - 1` and configurations `x`, `y`, writing `w_i` for the configuration that agrees with
`x` before site `i` and with `y` from site `i` on,

`π x / π y = ∏ i, π_i(x_i ∣ w_i) / π_i(y_i ∣ w_i)`,

provided the configurations on the path from `y` to `x` have positive mass and the normalizers
along it are nonzero and finite (Brook, 1964; Besag, 1974, (2.2)). As a consequence, two laws
with the same full conditionals and the same nonzero finite total mass coincide when one is
positive and has nonzero finite normalizers. On countable state spaces with counting measures,
two laws with the same full conditionals and the same finite total mass coincide when one
satisfies the positivity condition.

## Main results

* `TauCeti.brook_factorization`: Brook's lemma for densities against reference measures.
* `TauCeti.brook_factorization_of_satisfiesPositivity`: Brook's lemma on countable state spaces
  for a law of finite mass satisfying the positivity condition.
* `TauCeti.mul_eq_mul_of_fullConditional_eq_piecewise`: two laws with the same full
  conditionals satisfy `π' x π y = π x π' y` when every configuration `A.piecewise x y` has
  positive `π`-mass and nonzero finite normalizers.
* `TauCeti.eq_of_fullConditional_eq`: a positive density with nonzero finite normalizers is
  determined by its full conditionals and its nonzero finite total mass.
* `TauCeti.eq_of_fullConditional_eq_of_satisfiesPositivity`: on countable state spaces, a law of
  finite mass satisfying the positivity condition is determined by its full conditionals and
  its total mass.

## References

* D. Brook, On the distinction between the conditional probability and the joint probability
  approaches in the specification of nearest-neighbour systems, *Biometrika* 51 (1964),
  481–483.
* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236.

The proofs follow `MSSS/Lattice/MarkovField.lean` of https://github.com/bjbraams/lean-MSSS
(`brook_factorization`, `eq_of_fullConditional_eq`), recast for densities with values in `ℝ≥0∞`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- **Brook's lemma.** Let `w_i` agree with `x` before site `i` and with `y` from site `i` on.
If `π y ≠ 0`, every `w_i` has positive mass and every normalizer at `(i, w_i)` is nonzero and
finite, then `π x / π y` is the product over the sites of the ratios of the full conditionals of
`x i` and `y i` given `w_i`. -/
theorem brook_factorization {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (x y : ∀ i, E i) (hy : π y ≠ 0)
    (hmid : ∀ i, π (Function.update (fun j ↦ if j < i then x j else y j) i (y i)) ≠ 0)
    (hZ : ∀ i, siteNormalizer ρ π i (fun j ↦ if j < i then x j else y j) ≠ 0 ∧
      siteNormalizer ρ π i (fun j ↦ if j < i then x j else y j) ≠ ∞) :
    (π x : ℝ≥0∞) / π y =
      ∏ i, fullConditional ρ π i (fun j ↦ if j < i then x j else y j) (x i) /
        fullConditional ρ π i (fun j ↦ if j < i then x j else y j) (y i) := by
  -- The path from `y` to `x`, indexed by the number of coordinates already taken from `x`.
  set p : ℕ → ∀ j, E j := fun k j ↦ if (j : ℕ) < k then x j else y j with hp
  set a : ℕ → ℝ≥0∞ := fun k ↦ π (p k) with ha
  have hw (i : Fin n) : (fun j ↦ if j < i then x j else y j) = p i := by
    funext j
    simp only [hp, Fin.val_fin_lt]
  have hstep (i : Fin n) : Function.update (p i) i (x i) = p (i + 1) := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [hp]
    · have : (j : ℕ) ≠ i := Fin.val_ne_of_ne hji
      simp only [hp, Function.update_of_ne hji]
      split_ifs <;> first | rfl | omega
  have hfac (i : Fin n) :
      fullConditional ρ π i (fun j ↦ if j < i then x j else y j) (x i) /
        fullConditional ρ π i (fun j ↦ if j < i then x j else y j) (y i) =
      a (i + 1) / a i := by
    rw [fullConditional_div_fullConditional (hZ i).1 (hZ i).2, hw, hstep]
    have : y i = p i i := by simp [hp]
    rw [this, Function.update_eq_self]
  have hpos (k : ℕ) (hk : k < n) : a k ≠ 0 := by
    have := hmid ⟨k, hk⟩
    have hyk : y ⟨k, hk⟩ = p k ⟨k, hk⟩ := by simp [hp]
    rw [hw, hyk, Function.update_eq_self] at this
    exact ENNReal.coe_ne_zero.mpr this
  have h0 : a 0 = π y := by simp [ha, hp]
  have hn : a n = π x := by simp [ha, hp]
  have tele : ∀ m ≤ n, ∏ k ∈ Finset.range m, a (k + 1) / a k = a m / a 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.prod_range_zero, ENNReal.div_self (h0 ▸ ENNReal.coe_ne_zero.mpr hy)
        ENNReal.coe_ne_top]
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ih (by omega), mul_comm,
        ENNReal.div_mul_div_cancel (hpos m (by omega)) ENNReal.coe_ne_top]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i,
    Fin.prod_univ_eq_prod_range (fun k ↦ a (k + 1) / a k), tele n le_rfl, h0, hn]

/-- **Brook's lemma under the positivity condition.** On countable state spaces with counting
measures, if `π` has finite total mass, satisfies the positivity condition and `π y ≠ 0`, then
`π x / π y` is the product over the sites of the ratios of the full conditionals of `x i` and
`y i` given the configuration that agrees with `x` before site `i` and with `y` from site `i`
on. -/
theorem brook_factorization_of_satisfiesPositivity {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
    {π : (∀ i, E i) → ℝ≥0} (hpos : SatisfiesPositivity π) (hfin : ∑' x, (π x : ℝ≥0∞) ≠ ∞)
    {x y : ∀ i, E i} (hy : π y ≠ 0) :
    (π x : ℝ≥0∞) / π y =
      ∏ i, fullConditional (fun _ ↦ Measure.count) π i
          (fun j ↦ if j < i then x j else y j) (x i) /
        fullConditional (fun _ ↦ Measure.count) π i
          (fun j ↦ if j < i then x j else y j) (y i) := by
  by_cases hx : π x = 0
  · -- Both sides vanish: the factor at the last site has numerator `π x = 0`.
    rcases n with _ | n
    · exact absurd hx (Subsingleton.elim x y ▸ hy)
    refine (by simp [hx] : (π x : ℝ≥0∞) / π y = 0).trans (Finset.prod_eq_zero
      (Finset.mem_univ (Fin.last n)) ?_).symm
    have hlast : Function.update (fun j ↦ if j < Fin.last n then x j else y j) (Fin.last n)
        (x (Fin.last n)) = x := by
      funext j
      rcases eq_or_ne j (Fin.last n) with rfl | hj
      · simp
      · simp [Function.update_of_ne hj, Fin.lt_last_iff_ne_last.mpr hj]
    simp [fullConditional_def, hlast, hx]
  have hmid (i : Fin n) :
      π (Function.update (fun j ↦ if j < i then x j else y j) i (y i)) ≠ 0 := by
    apply hpos.ne_zero_of_forall_eq_or_eq hx hy
    intro j
    by_cases hji : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne hji]
      split_ifs <;> simp
  refine brook_factorization _ π x y hy hmid fun i ↦ ⟨?_, siteNormalizer_count_ne_top hfin⟩
  rw [← siteNormalizer_update (y i)]
  exact siteNormalizer_count_ne_zero (hmid i)

/-- Two densities with `π' x * π y = π x * π' y` for every `x`, where `π y ≠ 0`, and with the
same nonzero finite integral against a measure `μ`, are equal. -/
theorem eq_of_forall_mul_eq_mul_of_lintegral_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {π π' : α → ℝ≥0} {y : α}
    (hy : π y ≠ 0) (hprop : ∀ x, π' x * π y = π x * π' y)
    (hmass : ∫⁻ x, (π x : ℝ≥0∞) ∂μ = ∫⁻ x, (π' x : ℝ≥0∞) ∂μ)
    (hmass₀ : ∫⁻ x, (π x : ℝ≥0∞) ∂μ ≠ 0) (hmass₁ : ∫⁻ x, (π x : ℝ≥0∞) ∂μ ≠ ∞) : π = π' := by
  set c : ℝ≥0 := π' y / π y
  have hc (x : α) : π' x = c * π x := by
    rw [div_mul_eq_mul_div, eq_div_iff hy, hprop, mul_comm]
  have hint : ∫⁻ x, (π' x : ℝ≥0∞) ∂μ = c * ∫⁻ x, (π x : ℝ≥0∞) ∂μ := by
    simp only [hc, ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have hc1 : (c : ℝ≥0∞) = 1 := by
    refine (ENNReal.mul_left_inj hmass₀ hmass₁).mp ?_
    rw [one_mul, ← hint, ← hmass]
  funext x
  rw [hc x, ENNReal.coe_eq_one.mp hc1, one_mul]

section Uniqueness

variable {S : Type*} [DecidableEq S] {E : S → Type*} [∀ i, MeasurableSpace (E i)]
  {ρ : ∀ i, Measure (E i)} {π π' : (∀ i, E i) → ℝ≥0}

/-- **Equal full conditionals give proportional densities along a path.** If `π` and `π'` have
the same full conditionals, every configuration `A.piecewise x y` (equal to `x` on `A` and to
`y` off `A`) has positive `π`-mass and every normalizer of `π` there is nonzero and finite, then
`π' x * π y = π x * π' y`. -/
theorem mul_eq_mul_of_fullConditional_eq_piecewise [Finite S] {x y : ∀ i, E i}
    (hpath : ∀ A : Finset S, π (A.piecewise x y) ≠ 0)
    (hZ : ∀ (A : Finset S) i, siteNormalizer ρ π i (A.piecewise x y) ≠ 0 ∧
      siteNormalizer ρ π i (A.piecewise x y) ≠ ∞)
    (h : ∀ i z, fullConditional ρ π i z = fullConditional ρ π' i z) :
    π' x * π y = π x * π' y := by
  have := Fintype.ofFinite S
  suffices key : ∀ A : Finset S, π' (A.piecewise x y) * π y = π (A.piecewise x y) * π' y by
    simpa using key Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp [mul_comm]
  | insert a A _ ih =>
    rw [Finset.piecewise_insert]
    have hloc := mul_eq_mul_of_fullConditional_eq (hZ A a).1 (hZ A a).2 (h a _) (x a)
    refine mul_right_cancel₀ (hpath A) ?_
    calc π' (Function.update (A.piecewise x y) a (x a)) * π y * π (A.piecewise x y)
        = π' (Function.update (A.piecewise x y) a (x a)) * π (A.piecewise x y) * π y := by
          ring
      _ = π (Function.update (A.piecewise x y) a (x a)) * (π' (A.piecewise x y) * π y) := by
          rw [hloc]; ring
      _ = π (Function.update (A.piecewise x y) a (x a)) * π' y * π (A.piecewise x y) := by
          rw [ih]; ring

/-- **A positive density is determined by its full conditionals.** Two densities with the same
full conditionals and the same nonzero finite total mass against `Measure.pi ρ` are equal,
provided the first is positive and its normalizers are nonzero and finite. -/
theorem eq_of_fullConditional_eq [Fintype S] (ρ : ∀ i, Measure (E i)) {π π' : (∀ i, E i) → ℝ≥0}
    (hπ : ∀ x, π x ≠ 0) (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    (hmass : ∫⁻ x, (π x : ℝ≥0∞) ∂Measure.pi ρ = ∫⁻ x, (π' x : ℝ≥0∞) ∂Measure.pi ρ)
    (hmass₀ : ∫⁻ x, (π x : ℝ≥0∞) ∂Measure.pi ρ ≠ 0)
    (hmass₁ : ∫⁻ x, (π x : ℝ≥0∞) ∂Measure.pi ρ ≠ ∞)
    (h : ∀ i x, fullConditional ρ π i x = fullConditional ρ π' i x) : π = π' := by
  rcases isEmpty_or_nonempty (∀ i, E i) with hE | ⟨⟨y⟩⟩
  · exact funext fun x ↦ isEmptyElim x
  exact eq_of_forall_mul_eq_mul_of_lintegral_eq _ (hπ y)
    (fun x ↦ mul_eq_mul_of_fullConditional_eq_piecewise (fun _ ↦ hπ _) (fun _ i ↦ hZ i _) h)
    hmass hmass₀ hmass₁

/-- **A law satisfying the positivity condition is determined by its full conditionals.** On
countable state spaces with counting measures, two laws with the same full conditionals and the
same finite total mass are equal, provided the first satisfies the positivity condition. -/
theorem eq_of_fullConditional_eq_of_satisfiesPositivity [Finite S]
    [∀ i, MeasurableSingletonClass (E i)] {π π' : (∀ i, E i) → ℝ≥0} (hpos : SatisfiesPositivity π)
    (hmass : ∑' x, (π x : ℝ≥0∞) = ∑' x, (π' x : ℝ≥0∞)) (hfin : ∑' x, (π x : ℝ≥0∞) ≠ ∞)
    (h : ∀ i x, fullConditional (fun _ ↦ Measure.count) π i x =
      fullConditional (fun _ ↦ Measure.count) π' i x) : π = π' := by
  by_cases hzero : ∀ y, π y = 0
  · have hπ' : ∑' x, (π' x : ℝ≥0∞) = 0 := by simp [← hmass, hzero]
    funext x
    rw [hzero x, eq_comm, ← ENNReal.coe_eq_zero]
    exact tsum_eq_zero_iff.mp hπ' x
  push Not at hzero
  obtain ⟨y, hy⟩ := hzero
  have hfin' : ∑' x, (π' x : ℝ≥0∞) ≠ ∞ := hmass ▸ hfin
  -- The two supports agree, as the full conditional at a point of positive mass is positive.
  have hsupp (x : ∀ i, E i) (hx : π' x ≠ 0) : π x ≠ 0 := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨i⟩⟩
    · exact Subsingleton.elim y x ▸ hy
    exact ne_zero_of_fullConditional_eq (siteNormalizer_count_ne_top hfin') (h i x).symm hx
  have hprop (x : ∀ i, E i) : π' x * π y = π x * π' y := by
    by_cases hx : π x = 0
    · have : π' x = 0 := by
        by_contra hx'
        exact hsupp x hx' hx
      simp [hx, this]
    have hpath (A : Finset S) : π (A.piecewise x y) ≠ 0 :=
      hpos.ne_zero_of_forall_eq_or_eq hx hy fun j ↦ by
        by_cases hj : j ∈ A <;> simp [hj]
    exact mul_eq_mul_of_fullConditional_eq_piecewise hpath
      (fun A _ ↦ ⟨siteNormalizer_count_ne_zero (hpath A), siteNormalizer_count_ne_top hfin⟩) h
  refine eq_of_forall_mul_eq_mul_of_lintegral_eq Measure.count hy hprop ?_ ?_ ?_
  · rwa [lintegral_count, lintegral_count]
  · rw [lintegral_count]
    exact ((ENNReal.coe_ne_zero.mpr hy).bot_lt.trans_le
      (le_tsum (fun x ↦ (π x : ℝ≥0∞)) y)).ne'
  · rwa [lintegral_count]

end Uniqueness

end TauCeti
