/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.MarkovRandomField.Basic
public import TauCeti.Probability.MarkovRandomField.CanonicalPotential
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Finset.Update

/-!
# Markov random fields and the Hammersley–Clifford theorem

The state space at a site `i` of `S` is a measurable space `E i` with a reference measure
`ρ i`, and a law is given by a density `π : (∀ i, E i) → ℝ≥0`, not necessarily normalized, with
the full conditionals `TauCeti.fullConditional ρ π i x` of
`TauCeti.Probability.MarkovRandomField.FullConditional`. The predicate
`TauCeti.IsMarkovRandomField ρ G π` of `TauCeti.Probability.MarkovRandomField.Basic` says that
`π` is a **Markov random field** for a simple graph `G` on `S`: the full conditional at every site
`i` depends on the other coordinates only through the neighbours of `i`, wherever the normalizers
are nonzero and finite (Besag, §3, p. 196; Gaetan and Guyon, Definition 2.2, p. 65; van Lieshout,
p. 60). Finiteness of `S` is needed for reconstruction over all subsets or cliques and for the
equivalences. The finite-product implication holds for any site type.

## Main results

* `TauCeti.IsMarkovRandomField.canonicalPotential_eq_zero`: with positive density and proper
  normalizers on the configurations involved, the canonical potential of a Markov random field
  vanishes on every set that is not a clique.
* `TauCeti.isMarkovRandomField_finset_prod`: a finite product of nonnegative clique factors is a
  Markov random field, for any site type.
* `TauCeti.isMarkovRandomField_of_factorization`: without positivity, every product of
  nonnegative functions of the cliques is a Markov random field.
* `TauCeti.eq_prod_exp_canonicalPotential`: at a configuration of positive density where the
  potential vanishes off the cliques, the density is the product of the factors `exp V_C`.
* `TauCeti.isMarkovRandomField_iff_factorization`: the **Hammersley–Clifford theorem**: a
  positive density with nonzero finite normalizers is a Markov random field for `G` if and only
  if it is a product of positive functions of the cliques of `G`.
* `TauCeti.isMarkovRandomField_iff_canonicalPotential_eq_zero_on_noncliques`: equivalently,
  its canonical potential relative to any reference configuration vanishes on every set that
  is not a clique.

## Implementation notes

For `i ∈ A` the canonical potential `V_A` is a signed sum over `B ⊆ A ∖ {i}` of the differences
of logarithms `log π(x^B with x_i) - log π(x^B with a_i)`
(`TauCeti.canonicalPotential_eq_sum_log_sub_log`). For a positive density with nonzero finite
normalizers these are log ratios of full conditionals. If distinct `i, j ∈ A` are not adjacent,
the Markov property at `i` makes these log ratios independent of `x_j`, and the terms of `B` and
`B ∪ {j}`, for `B ⊆ A ∖ {i, j}`, cancel. For finite `S` and an everywhere-positive density,
`π = ∏_A exp V_A`. In the full conditional of a clique product at `i`, the factors not containing
`i` cancel; where they vanish, so does the normalizer.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §3, pp. 196–198.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press,
  2019, (3.6), p. 56, and Theorem 3.4, p. 60.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Theorem 2.1,
  pp. 65–66.

The statements and the cancellation argument are adapted from `IsMarkovRandomField`,
`isMarkovRandomField_iff_factorization`, `isMarkovRandomField_iff_canonicalPotential`,
`isMarkovRandomField_of_factorization` and their helpers in `MSSS/Lattice/MarkovField.lean` of
B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>), recast from real densities on
countable state spaces to `ℝ≥0`-valued densities against reference measures, with full
conditionals and normalizers in `ℝ≥0∞`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [DecidableEq S] {E : S → Type*}

variable [∀ i, MeasurableSpace (E i)]
variable {ρ : ∀ i, Measure (E i)} {G : SimpleGraph S} {π : (∀ i, E i) → ℝ≥0}

/-- **With positive density on the inspected configurations and proper normalizers on their
fibres, a Markov random field has no canonical potential off the cliques.** If `A` is not a
clique of `G`, `π (x^B) ≠ 0` for every `B ⊆ A`, and the normalizer at every `i ∈ A` of every
`x^B` with `B ⊆ A ∖ {i}` is nonzero and finite, then `V_A(x) = 0`; here `x^B` agrees with `x`
on `B` and with `a` off `B`. -/
theorem IsMarkovRandomField.canonicalPotential_eq_zero (hG : IsMarkovRandomField ρ G π)
    (a : ∀ i, E i) {A : Finset S} (hA : ¬ G.IsClique (A : Set S)) (x : ∀ i, E i)
    (hπ : ∀ B ⊆ A, π (B.piecewise x a) ≠ 0)
    (hZ : ∀ i ∈ A, ∀ B ⊆ A.erase i, siteNormalizer ρ π i (B.piecewise x a) ≠ 0 ∧
      siteNormalizer ρ π i (B.piecewise x a) ≠ ∞) :
    canonicalPotential π a A x = 0 := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, hnon⟩ := (SimpleGraph.not_isClique_iff G).mp hA
  have hij' : i ≠ j := Subtype.val_injective.ne hij
  have hj' : j ∈ A.erase i := mem_erase.2 ⟨hij'.symm, hj⟩
  rw [canonicalPotential_eq_sum_log_sub_log π a hi, ← insert_erase hj']
  rw [sum_powerset_insert_neg_one_pow_mul (notMem_erase j (A.erase i))
    (fun B ↦ Real.log (π (Function.update (B.piecewise x a) i (x i))) -
      Real.log (π (Function.update (B.piecewise x a) i (a i))))]
  refine sum_eq_zero fun T hT ↦ ?_
  have hTi : T ⊆ A.erase i := (mem_powerset.1 hT).trans (erase_subset _ _)
  have hjiT : insert j T ⊆ A.erase i := insert_subset hj' hTi
  have hp (B : Finset S) (hB : B ⊆ A.erase i) :
      π (Function.update (B.piecewise x a) i (x i)) ≠ 0 ∧
      π (Function.update (B.piecewise x a) i (a i)) ≠ 0 := by
    rw [← B.piecewise_insert x a i,
      B.update_piecewise_self_of_notMem x a fun h ↦ notMem_erase i A (hB h)]
    exact ⟨hπ _ (insert_subset hi (hB.trans (erase_subset _ _))),
      hπ _ (hB.trans (erase_subset _ _))⟩
  have hn : ∀ k, G.Adj i k → (insert j T).piecewise x a k = T.piecewise x a k :=
    fun k hk ↦ T.piecewise_insert_of_ne x a (fun h ↦ hnon (h ▸ hk))
  rw [hG.log_sub_log_eq hn (hZ i hi _ hjiT) (hZ i hi _ hTi)
    (hp _ hjiT).1 (hp _ hjiT).2, sub_self, mul_zero]

/-- A finite product of nonnegative clique factors is a Markov random field. Only factors
in the product must depend on their clique coordinates; the site type may be infinite. -/
theorem isMarkovRandomField_finset_prod (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S)
    (Q : Finset (Finset S)) (ψ : Finset S → (∀ i, E i) → ℝ≥0)
    (hQ : ∀ C ∈ Q, G.IsClique (C : Set S))
    (hψ : ∀ C ∈ Q, DependsOn (ψ C) (C : Set S)) :
    IsMarkovRandomField ρ G (fun x ↦ ∏ C ∈ Q, ψ C x) := by
  rw [isMarkovRandomField_iff]
  intro i x x' hx h0 _ h0' _
  let R (u : ∀ i, E i) := ∏ C ∈ Q.filter (i ∉ ·), ψ C u
  let P (u : ∀ i, E i) := ∏ C ∈ Q.filter (i ∈ ·), ψ C u
  have hsplit (u : ∀ i, E i) (y : E i) :
      ∏ C ∈ Q, ψ C (Function.update u i y) = (R u • P) (Function.update u i y) := by
    rw [← prod_filter_mul_prod_filter_not Q (i ∈ ·), Pi.smul_apply, smul_eq_mul, mul_comm]
    refine congrArg (· * P (Function.update u i y)) (prod_congr rfl fun C hC ↦ ?_)
    refine hψ C (mem_of_mem_filter C hC) fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ (mem_filter.1 hC).2 (h ▸ hj)
    simp [hji]
  have hcond (u : ∀ i, E i)
      (hu : siteNormalizer ρ (fun x ↦ ∏ C ∈ Q, ψ C x) i u ≠ 0) :
      fullConditional ρ (fun x ↦ ∏ C ∈ Q, ψ C x) i u = fullConditional ρ P i u := by
    have hR : R u ≠ 0 := by
      rw [siteNormalizer_congr (hsplit u), siteNormalizer_smul] at hu
      exact fun h ↦ hu (by simp [h])
    rw [fullConditional_congr (hsplit u), fullConditional_smul hR]
  have hP (y : E i) : P (Function.update x i y) = P (Function.update x' i y) := by
    refine prod_congr rfl fun C hC ↦ hψ C (mem_of_mem_filter C hC) fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨hCQ, hiC⟩ := mem_filter.1 hC
      simp [hji, hx j (hQ C hCQ (mem_coe.2 hiC) (mem_coe.2 hj) (Ne.symm hji))]
  rw [hcond x h0, hcond x' h0']
  exact fullConditional_congr hP

variable [Fintype S]

open Classical in
/-- **Clique factorizations are Markov random fields**, with no positivity: for any nonnegative
functions `ψ_C` depending only on the coordinates in `C`, the product of the `ψ_C` over the
cliques `C` of `G` is a Markov random field for `G`. -/
theorem isMarkovRandomField_of_factorization (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S)
    (ψ : Finset S → (∀ i, E i) → ℝ≥0) (hψ : ∀ C, DependsOn (ψ C) (C : Set S)) :
    IsMarkovRandomField ρ G
      (fun x ↦ ∏ C ∈ univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S)), ψ C x) :=
  isMarkovRandomField_finset_prod ρ G _ ψ (fun _ hC ↦ (mem_filter.1 hC).2) (fun C _ ↦ hψ C)

omit [∀ i, MeasurableSpace (E i)] in
open Classical in
/-- At a configuration of positive density, the density is the product of its canonical clique
factors `exp V_C`, provided the off-clique potential values vanish at that configuration. -/
theorem eq_prod_exp_canonicalPotential (a x : ∀ i, E i) (hπ : π x ≠ 0)
    (hzero : ∀ A : Finset S, ¬ G.IsClique (A : Set S) → canonicalPotential π a A x = 0) :
    π x = ∏ C ∈ univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S)),
      (Real.exp (canonicalPotential π a C x)).toNNReal := by
  refine NNReal.eq ?_
  rw [NNReal.coe_prod, prod_filter_of_ne fun C _ hC ↦ by_contra fun h ↦ hC (by simp [hzero C h])]
  simp only [Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [← Real.exp_sum, sum_canonicalPotential, Real.exp_log (by positivity [hπ])]

omit [∀ i, MeasurableSpace (E i)] in
open Classical in
/-- A positive density whose canonical potential vanishes off the cliques of `G` is the product
over the cliques of the positive factors `exp V_C`. -/
private theorem exists_factorization_of_canonicalPotential (hπ : ∀ x, π x ≠ 0) (a : ∀ i, E i)
    (hzero : ∀ A : Finset S, ¬ G.IsClique (A : Set S) → ∀ x, canonicalPotential π a A x = 0) :
    ∃ ψ : Finset S → (∀ i, E i) → ℝ≥0, (∀ C x, ψ C x ≠ 0) ∧
      (∀ C, DependsOn (ψ C) (C : Set S)) ∧
      ∀ x, π x = ∏ C ∈ univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S)), ψ C x := by
  exact ⟨fun C x ↦ (Real.exp (canonicalPotential π a C x)).toNNReal,
    fun C x ↦ by simp [Real.exp_pos],
    fun C x y hxy ↦ by simp only [dependsOn_canonicalPotential π a C hxy],
    fun x ↦ eq_prod_exp_canonicalPotential a x (hπ x) (fun A hA ↦ hzero A hA x)⟩

omit [Fintype S] in
/-- **The Hammersley–Clifford theorem, canonical form.** A positive density with nonzero finite
normalizers is a Markov random field for `G` if and only if its canonical potential, relative to
any reference configuration `a`, vanishes on every set that is not a clique. -/
theorem isMarkovRandomField_iff_canonicalPotential_eq_zero_on_noncliques [Finite S]
    (ρ : ∀ i, Measure (E i))
    (G : SimpleGraph S) {π : (∀ i, E i) → ℝ≥0} (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞) (a : ∀ i, E i) :
    IsMarkovRandomField ρ G π ↔
      ∀ A : Finset S, ¬ G.IsClique (A : Set S) → ∀ x, canonicalPotential π a A x = 0 := by
  refine ⟨fun hG _ hA x ↦ hG.canonicalPotential_eq_zero a hA x
    (fun _ _ ↦ hπ _) (fun i _ B _ ↦ hZ i _), fun h ↦ ?_⟩
  have := Fintype.ofFinite S
  obtain ⟨ψ, -, hψ, hprod⟩ := exists_factorization_of_canonicalPotential hπ a h
  rw [funext hprod]
  exact isMarkovRandomField_of_factorization ρ G ψ hψ

open Classical in
/-- **The Hammersley–Clifford theorem.** An everywhere positive density with nonzero finite
normalizers is a Markov random field for `G` if and only if it is a product of positive functions
`ψ_C` over the cliques `C` of `G`, each depending only on the coordinates in `C`. -/
theorem isMarkovRandomField_iff_factorization (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S)
    {π : (∀ i, E i) → ℝ≥0} (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞) :
    IsMarkovRandomField ρ G π ↔ ∃ ψ : Finset S → (∀ i, E i) → ℝ≥0, (∀ C x, ψ C x ≠ 0) ∧
      (∀ C, DependsOn (ψ C) (C : Set S)) ∧
      ∀ x, π x = ∏ C ∈ univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S)), ψ C x := by
  refine ⟨fun hG ↦ ?_, fun ⟨ψ, _, hψ, hprod⟩ ↦ ?_⟩
  · rcases isEmpty_or_nonempty (∀ i, E i) with hE | ⟨⟨a⟩⟩
    · exact ⟨fun _ _ ↦ 1, fun _ _ ↦ one_ne_zero,
        fun _ ↦ (dependsOn_const 1).mono (Set.empty_subset _), fun x ↦ isEmptyElim x⟩
    exact exists_factorization_of_canonicalPotential hπ a
      fun _ hA x ↦ hG.canonicalPotential_eq_zero a hA x
        (fun _ _ ↦ hπ _) (fun i _ B _ ↦ hZ i _)
  rw [funext hprod]
  exact isMarkovRandomField_of_factorization ρ G ψ hψ

end TauCeti
