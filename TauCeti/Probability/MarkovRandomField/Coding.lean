/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.Probability.MarkovRandomField.Block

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
`π(z on C, x off C) π(x)^{|C| - 1} = ∏_{i ∈ C} π(x with x_i := z_i)`; the block normalizer then
factors into site normalizers by Tonelli's theorem. The set of sites may be infinite, and the
reference measures need not be assumed σ-finite: the site normalizers of a positive measurable
density are finite, which makes them σ-finite.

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

/-- A reference measure `ρ i` is σ-finite as soon as some fibre of a positive measurable density
through it has a finite site normalizer. -/
theorem sigmaFinite_of_siteNormalizer_ne_top (hπm : Measurable π) {i : S} {x : ∀ i, E i}
    (hπ : ∀ a, π (Function.update x i a) ≠ 0) (htop : siteNormalizer ρ π i x ≠ ∞) :
    SigmaFinite (ρ i) := by
  set f : E i → ℝ≥0∞ := fun a ↦ π (Function.update x i a)
  have hf : Measurable f := (hπm.comp (measurable_update x)).coe_nnreal_ennreal
  have : IsFiniteMeasure ((ρ i).withDensity f) :=
    isFiniteMeasure_withDensity (by rwa [siteNormalizer_def] at htop)
  have : SigmaFinite (((ρ i).withDensity f).withDensity fun a ↦ (f a)⁻¹) :=
    SigmaFinite.withDensity_of_ne_top' fun a ↦ ENNReal.inv_ne_top.2 (by simpa [f] using hπ a)
  rwa [withDensity_inv_same hf (ae_of_all _ fun a ↦ by simpa [f] using hπ a)
    (ae_of_all _ fun _ ↦ ENNReal.coe_ne_top)] at this

/-- **One-site Markov exchange.** For a Markov random field with nonzero finite site
normalizers, if `u` and `x` agree at the neighbours of `i`, then
`π(u with u_i := a) π(x) = π(x with x_i := a) π(u with u_i := x_i)`. -/
theorem IsMarkovRandomField.apply_update_mul_apply (hG : IsMarkovRandomField ρ G π)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    {i : S} {u x : ∀ i, E i} (h : ∀ j, G.Adj i j → u j = x j) (a : E i) :
    π (Function.update u i a) * π x =
      π (Function.update x i a) * π (Function.update u i (x i)) := by
  have hfc : fullConditional ρ π i x =
      fullConditional ρ (fun w ↦ π (Function.update u i (w i))) i x := by
    rw [← isMarkovRandomField_iff.1 hG i u x h (hZ i u).1 (hZ i u).2 (hZ i x).1 (hZ i x).2]
    exact fullConditional_congr fun y ↦ by simp
  simpa using mul_eq_mul_of_fullConditional_eq (hZ i x).1 (hZ i x).2 hfc a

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
    have hy : (fun j ↦ if j ∈ insert i C then z j else x j) = Function.update y i (z i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [y, hj]
    have hnb : ∀ j, G.Adj i j → y j = x j := fun j hij ↦ by
      have hjC : j ∉ C := fun hjC ↦ hC (by simp) (by simp [hjC]) hij.ne hij
      simp [y, hjC]
    have hyi : Function.update y i (x i) = y := by
      rw [Function.update_eq_iff]
      simp [y, hi]
    have key := hG.apply_update_mul_apply hZ hnb (z i)
    rw [hyi] at key
    rw [hy, card_insert_of_notMem hi, prod_insert hi, pow_succ, ← mul_assoc, mul_right_comm,
      key, mul_assoc, ih hC']
    ring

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
    have : ∀ i, SigmaFinite (ρ i) := fun i ↦
      sigmaFinite_of_siteNormalizer_ne_top hπm (fun _ ↦ hπ _) (hZ i x).2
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
    rw [setConditional_def, ← ENNReal.mul_div_mul_right _ _ hp0 hptop, hprod z, hN,
      ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.2 (hπ x)) ENNReal.coe_ne_top,
      ← ENNReal.prod_div_distrib_of_ne_top fun i _ ↦ (hZ i x).2]
    simp only [fullConditional_def]
  exact ⟨hset, fun x ↦ (hset x x).symm⟩

end TauCeti
