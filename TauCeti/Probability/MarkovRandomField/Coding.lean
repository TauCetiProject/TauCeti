/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.Probability.MarkovRandomField.Block
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Data.Finset.Update

/-!
# Coding sets and the pseudolikelihood of a Markov random field

For a density `π : (∀ i, E i) → ℝ≥0` against a product of reference measures `ρ i`, the
pseudolikelihood of `π` at `x` over a finite window `D` of sites is the product
`TauCeti.pseudoLikelihood ρ π D x = ∏_{i ∈ D} π_i(x_i ∣ x_{-i})` of the full conditionals.

A *coding set* of a graph `G` is a set of pairwise non-adjacent sites, Mathlib's
`SimpleGraph.IsIndepSet`. For a measurable everywhere positive Markov random field with nonzero
finite site normalizers, the coordinates in a finite coding set `C` are conditionally
independent given the others, with the full conditionals as their laws:
`π_C(z_C ∣ x_{S ∖ C}) = ∏_{i ∈ C} π_i(z_i ∣ x_{-i})`. In particular the pseudolikelihood over a
coding set, Besag's coding likelihood, is the conditional density of `x_C` given `x_{S ∖ C}`.

The proof uses the Markov property one site at a time instead of a clique factorization: for
`i ∈ C`, changing the coordinates in `C ∖ {i}` does not change the full conditional at `i`, so
`π(z on C, x off C) π(x)^{|C|} = π(x) ∏_{i ∈ C} π(x with x_i := z_i)`; the block normalizer then
factors into site normalizers by Tonelli's theorem. The set of sites may be infinite, and the
reference measures need not be assumed σ-finite: a finite site normalizer of a positive
measurable density makes `ρ i` σ-finite
(`TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`).

## Main definitions

* `TauCeti.pseudoLikelihood ρ π D x`: the pseudolikelihood over the window `D`.

## Main statements

* `TauCeti.apply_mul_pow_card_eq_of_isIndepSet`: the product identity
  `π(z on C, x off C) π(x)^{|C|} = π(x) ∏_{i ∈ C} π(x with x_i := z_i)` on a coding set `C`.
* `TauCeti.setConditional_eq_prod_of_isIndepSet`: on a coding set, the block conditional is the
  product of the full conditionals, and the coding likelihood is the block conditional at `x`.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §6.1, p. 211.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, §5.4.2, pp. 191–194.

The pseudolikelihood and the coding identity are adapted from B. Braams, `lean-MSSS`,
`MSSS/Lattice/MarkovField.lean` (<https://github.com/bjbraams/lean-MSSS>;
`setConditional_codingSet`), recast for densities against a product of reference measures with
values in `ℝ≥0∞`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [DecidableEq S] {E : S → Type*} [∀ i, MeasurableSpace (E i)]

/-- The pseudolikelihood `∏_{i ∈ D} π_i(x_i ∣ x_{-i})` of `π` at `x` over the window `D`; over a
coding set it is Besag's coding likelihood. -/
def pseudoLikelihood (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (D : Finset S)
    (x : ∀ i, E i) : ℝ≥0∞ :=
  ∏ i ∈ D, fullConditional ρ π i x (x i)

variable {ρ : ∀ i, Measure (E i)} {G : SimpleGraph S} {π : (∀ i, E i) → ℝ≥0}

/-- The pseudolikelihood is the product of the full conditionals at the coordinates of `x`. -/
theorem pseudoLikelihood_def (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (D : Finset S)
    (x : ∀ i, E i) : pseudoLikelihood ρ π D x = ∏ i ∈ D, fullConditional ρ π i x (x i) :=
  (rfl)

/-- The pseudolikelihood over the empty window is `1`. -/
@[simp]
theorem pseudoLikelihood_empty (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0)
    (x : ∀ i, E i) : pseudoLikelihood ρ π ∅ x = 1 :=
  prod_empty

/-- The pseudolikelihood over a single site is the full conditional there. -/
@[simp]
theorem pseudoLikelihood_singleton (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (i : S)
    (x : ∀ i, E i) : pseudoLikelihood ρ π {i} x = fullConditional ρ π i x (x i) :=
  prod_singleton _ _

/-- **The product identity on a coding set.** For a Markov random field with nonzero
finite site normalizers and a finite set `C` of pairwise non-adjacent sites,
`π(z on C, x off C) π(x)^{|C|} = π(x) ∏_{i ∈ C} π(x with x_i := z_i)`. -/
theorem apply_mul_pow_card_eq_of_isIndepSet (hG : IsMarkovRandomField ρ G π)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    {C : Finset S} (hC : G.IsIndepSet (C : Set S)) (x z : ∀ i, E i) :
    π (fun j ↦ if j ∈ C then z j else x j) * π x ^ C.card =
      π x * ∏ i ∈ C, π (Function.update x i (z i)) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert i C hi ih =>
    have hC' : G.IsIndepSet (C : Set S) := hC.mono (by simp)
    set y : ∀ i, E i := fun j ↦ if j ∈ C then z j else x j
    have hy : (fun j ↦ if j ∈ insert i C then z j else x j) = Function.update y i (z i) :=
      C.piecewise_insert z x i
    have hnb : ∀ j, G.Adj i j → y j = x j := fun j hij ↦ by
      have hjC : j ∉ C := fun hjC ↦ hC (by simp) (by simp [hjC]) hij.ne hij
      simp [y, hjC]
    have hyi : Function.update y i (x i) = y :=
      C.update_piecewise_self_of_notMem z x hi
    have key := hG.apply_update_mul_apply hnb (hZ i y) (hZ i x) (z i)
    rw [hyi] at key
    rw [hy, card_insert_of_notMem hi, prod_insert hi, pow_succ]
    calc
      π (Function.update y i (z i)) * (π x ^ C.card * π x) =
          (π (Function.update y i (z i)) * π x) * π x ^ C.card := by ring
      _ = π (Function.update x i (z i)) * (π y * π x ^ C.card) := by rw [key]; ring
      _ = π (Function.update x i (z i)) *
          (π x * ∏ j ∈ C, π (Function.update x j (z j))) := by rw [ih hC']
      _ = π x * (π (Function.update x i (z i)) *
          ∏ j ∈ C, π (Function.update x j (z j))) := by ring

/-- **Coding sets.** For a measurable everywhere positive Markov random field with nonzero
finite site normalizers and a finite set `C` of pairwise non-adjacent sites, the conditional
density of the coordinates in `C` given the others is the product of the full conditionals, so
these coordinates are conditionally independent with the full conditionals as their laws; in
particular the coding likelihood `pseudoLikelihood ρ π C x` is the conditional density
`setConditional ρ π C x x`. -/
theorem setConditional_eq_prod_of_isIndepSet (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S)
    {π : (∀ i, E i) → ℝ≥0} (hπm : Measurable π) (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    (hG : IsMarkovRandomField ρ G π) {C : Finset S} (hC : G.IsIndepSet (C : Set S)) :
    (∀ x z, setConditional ρ π C x z = ∏ i ∈ C, fullConditional ρ π i x (z i)) ∧
      ∀ x, pseudoLikelihood ρ π C x = setConditional ρ π C x x := by
  have hset (x z : ∀ i, E i) :
      setConditional ρ π C x z = ∏ i ∈ C, fullConditional ρ π i x (z i) := by
    -- A positive density with a finite site normalizer makes `ρ i` σ-finite.
    have : ∀ i, SigmaFinite (ρ i) := fun i ↦ by
      have h := sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top
        (f := fun a : E i ↦ (π (Function.update x i a) : ℝ≥0∞))
        (hπm.comp (measurable_update x)).coe_nnreal_ennreal.aemeasurable
        (p := 1) zero_lt_one (by
          simpa only [ENNReal.rpow_one, siteNormalizer_def] using (hZ i x).2)
      have hs : {a : E i | 0 < (π (Function.update x i a) : ℝ≥0∞)} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ (ENNReal.coe_ne_zero.2 (hπ _)).bot_lt
      rwa [hs, Measure.restrict_univ] at h
    have hp0 : (π x : ℝ≥0∞) ^ C.card ≠ 0 := pow_ne_zero _ (ENNReal.coe_ne_zero.2 (hπ x))
    have hptop : (π x : ℝ≥0∞) ^ C.card ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hprod (z : ∀ i, E i) := congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
      (apply_mul_pow_card_eq_of_isIndepSet hG hZ hC x z)
    push_cast at hprod
    -- The block normalizer times `π(x)^{|C|}` is `π(x)` times the product of site normalizers.
    have hN : blockNormalizer ρ π C x * (π x : ℝ≥0∞) ^ C.card =
        π x * ∏ i ∈ C, siteNormalizer ρ π i x := by
      rw [blockNormalizer_def, ← lintegral_mul_const' _ _ hptop]
      have hint (w : ∀ j : C, E j) :
          (π fun j ↦ if h : j ∈ C then w ⟨j, h⟩ else x j : ℝ≥0∞) * (π x : ℝ≥0∞) ^ C.card =
            π x * ∏ i : C, (π (Function.update x i (w i)) : ℝ≥0∞) := by
        have h := hprod fun j ↦ if h : j ∈ C then w ⟨j, h⟩ else x j
        rw [← prod_coe_sort C] at h
        convert h using 3
        · exact congrArg π (funext fun j ↦ by split_ifs <;> rfl)
        · simp
      simp_rw [hint, ← prod_coe_sort C (fun i ↦ siteNormalizer ρ π i x), siteNormalizer_def]
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact congrArg _ (lintegral_fintype_prod_eq_prod _ fun i ↦
        (hπm.comp (measurable_update x)).coe_nnreal_ennreal)
    rw [setConditional_def]
    calc
      (π (fun j ↦ if j ∈ C then z j else x j) : ℝ≥0∞) / blockNormalizer ρ π C x =
          ((π (fun j ↦ if j ∈ C then z j else x j) : ℝ≥0∞) * (π x : ℝ≥0∞) ^ C.card) /
            (blockNormalizer ρ π C x * (π x : ℝ≥0∞) ^ C.card) :=
        (ENNReal.mul_div_mul_right _ _ hp0 hptop).symm
      _ = ((π x : ℝ≥0∞) * ∏ i ∈ C, (π (Function.update x i (z i)) : ℝ≥0∞)) /
          ((π x : ℝ≥0∞) * ∏ i ∈ C, siteNormalizer ρ π i x) := by rw [hprod z, hN]
      _ = (∏ i ∈ C, (π (Function.update x i (z i)) : ℝ≥0∞)) /
          ∏ i ∈ C, siteNormalizer ρ π i x :=
        ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.2 (hπ x)) ENNReal.coe_ne_top
      _ = ∏ i ∈ C, (π (Function.update x i (z i)) : ℝ≥0∞) / siteNormalizer ρ π i x :=
        (ENNReal.prod_div_distrib_of_ne_top fun i _ ↦ (hZ i x).2).symm
      _ = ∏ i ∈ C, fullConditional ρ π i x (z i) := by simp only [fullConditional_def]
  exact ⟨hset, fun x ↦ (hset x x).symm⟩

end TauCeti
