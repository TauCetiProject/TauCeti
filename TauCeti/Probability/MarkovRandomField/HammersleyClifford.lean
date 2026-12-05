/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.MarkovRandomField.CanonicalPotential
public import TauCeti.Probability.MarkovRandomField.FullConditional
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Markov random fields and the Hammersley–Clifford theorem

The sites form a finite type `S`, the state space at `i` is a measurable space `E i` with a
reference measure `ρ i`, and a law is given by a density `π : (∀ i, E i) → ℝ≥0`, not necessarily
normalized, with the full conditionals `TauCeti.fullConditional ρ π i x` of
`TauCeti.Probability.MarkovRandomField.FullConditional`. The density `π` is a **Markov random
field** for a simple graph `G` on `S` (`TauCeti.IsMarkovRandomField ρ G π`) if the full
conditional at every site `i` depends on the other coordinates only through the neighbours of
`i`, wherever the normalizers are nonzero and finite (Besag, §3, p. 196; Gaetan and Guyon,
Definition 2.2, p. 65; van Lieshout, p. 60).

## Main results

* `TauCeti.isMarkovRandomField_iff_factorization`: the **Hammersley–Clifford theorem**: a
  positive density with nonzero finite normalizers is a Markov random field for `G` if and only
  if it is a product of positive functions of the cliques of `G`.
* `TauCeti.isMarkovRandomField_iff_canonicalPotential`: equivalently, its canonical potential
  relative to any reference configuration vanishes on every set that is not a clique.
* `TauCeti.isMarkovRandomField_of_factorization`: without positivity, every product of
  nonnegative functions of the cliques is a Markov random field.
* `TauCeti.canonicalPotential_eq_sum_log_fullConditional`: the canonical potential of a set
  `A ∋ i` through the full conditionals at `i`.

## Implementation notes

For `i ∈ A` the canonical potential `V_A` is a signed sum over `B ⊆ A ∖ {i}` of the log ratios
`log π(x^B with x_i) - log π(x^B with a_i)` (`TauCeti.canonicalPotential_eq_sum_log_sub_log`),
which for a positive density are log ratios of full conditionals. If `j ∈ A` is not adjacent to
`i`, the Markov property at `i` makes these log ratios independent of `x_j`, and the terms of `B`
and `B ∪ {j}` cancel. Conversely `π = ∏_A exp V_A`, and in the full conditional of a clique
product at `i` the factors of the cliques not containing `i` cancel.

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

/-- The canonical potential of a set `A ∋ i` as a signed sum of log ratios at site `i`:
`V_A(x) = ∑_{B ⊆ A ∖ {i}} (-1)^{|A ∖ {i}| - |B|} (log π(x^B with x_i) - log π(x^B with a_i))`,
where `x^B` agrees with `x` on `B` and with `a` off `B`. -/
theorem canonicalPotential_eq_sum_log_sub_log (π : (∀ i, E i) → ℝ≥0) (a : ∀ i, E i)
    {A : Finset S} {i : S} (hi : i ∈ A) (x : ∀ i, E i) :
    canonicalPotential π a A x = ∑ B ∈ (A.erase i).powerset, (-1) ^ ((A.erase i).card - B.card) *
      (Real.log (π (Function.update (fun j ↦ if j ∈ B then x j else a j) i (x i))) -
        Real.log (π (Function.update (fun j ↦ if j ∈ B then x j else a j) i (a i)))) := by
  conv_lhs => rw [canonicalPotential_def, ← insert_erase hi]
  rw [sum_powerset_insert_neg_one_pow_mul (notMem_erase i A)]
  refine sum_congr rfl fun B hB ↦ ?_
  have hiB : i ∉ B := fun h ↦ notMem_erase i A (mem_powerset.1 hB h)
  -- `x^B` with `x_i` is `x^{B ∪ {i}}`, and `x^B` with `a_i` is `x^B`, since `i ∉ B`.
  have h₁ : Function.update (fun j ↦ if j ∈ B then x j else a j) i (x i) =
      fun j ↦ if j ∈ insert i B then x j else a j := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h₂ : Function.update (fun j ↦ if j ∈ B then x j else a j) i (a i) =
      fun j ↦ if j ∈ B then x j else a j := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hiB]
    · simp [hj]
  rw [h₁, h₂]

variable [∀ i, MeasurableSpace (E i)]

/-- `π` is a **Markov random field** for the graph `G`: the full conditional at every site `i`
depends on the other coordinates only through the neighbours of `i`, wherever the normalizers are
nonzero and finite. -/
def IsMarkovRandomField (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S) (π : (∀ i, E i) → ℝ≥0) :
    Prop :=
  ∀ i x x', (∀ j, G.Adj i j → x j = x' j) →
    siteNormalizer ρ π i x ≠ 0 → siteNormalizer ρ π i x ≠ ∞ →
    siteNormalizer ρ π i x' ≠ 0 → siteNormalizer ρ π i x' ≠ ∞ →
    fullConditional ρ π i x = fullConditional ρ π i x'

variable {ρ : ∀ i, Measure (E i)} {G H : SimpleGraph S} {π : (∀ i, E i) → ℝ≥0}

theorem isMarkovRandomField_iff :
    IsMarkovRandomField ρ G π ↔ ∀ i x x', (∀ j, G.Adj i j → x j = x' j) →
      siteNormalizer ρ π i x ≠ 0 → siteNormalizer ρ π i x ≠ ∞ →
      siteNormalizer ρ π i x' ≠ 0 → siteNormalizer ρ π i x' ≠ ∞ →
      fullConditional ρ π i x = fullConditional ρ π i x' :=
  Iff.rfl

/-- A Markov random field for `G` is one for every larger graph. -/
theorem IsMarkovRandomField.mono (h : IsMarkovRandomField ρ G π) (hGH : G ≤ H) :
    IsMarkovRandomField ρ H π :=
  fun i x x' hx ↦ h i x x' fun j hj ↦ hx j (hGH hj)

/-- Every density is a Markov random field for the complete graph: configurations agreeing off
`i` have the same full conditional at `i`. -/
@[simp]
theorem isMarkovRandomField_top : IsMarkovRandomField ρ ⊤ π := by
  intro i x x' hx _ _ _ _
  have hx' : x' = Function.update x i (x' i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, hx j (Ne.symm hj)]
  rw [hx', fullConditional_update]

/-- For a positive Markov random field with nonzero finite normalizers, the log ratio of the
density at two values of site `i` depends on the other coordinates only through the neighbours
of `i`. -/
theorem IsMarkovRandomField.log_sub_log_eq (hG : IsMarkovRandomField ρ G π) (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞) {i : S}
    {x x' : ∀ i, E i} (hx : ∀ j, G.Adj i j → x j = x' j) (y z : E i) :
    Real.log (π (Function.update x i y)) - Real.log (π (Function.update x i z)) =
      Real.log (π (Function.update x' i y)) - Real.log (π (Function.update x' i z)) := by
  have h := hG i x x' hx (hZ i x).1 (hZ i x).2 (hZ i x').1 (hZ i x').2
  have r := fullConditional_div_fullConditional (hZ i x).1 (hZ i x).2 y z
  have r' := fullConditional_div_fullConditional (hZ i x').1 (hZ i x').2 y z
  rw [h, r', ← ENNReal.coe_div (hπ _), ← ENNReal.coe_div (hπ _), ENNReal.coe_inj] at r
  have hr := congrArg ((↑) : ℝ≥0 → ℝ) r
  push_cast at hr
  rw [← Real.log_div (NNReal.coe_ne_zero.2 (hπ _)) (NNReal.coe_ne_zero.2 (hπ _)),
    ← Real.log_div (NNReal.coe_ne_zero.2 (hπ _)) (NNReal.coe_ne_zero.2 (hπ _)), hr]

/-- **A Markov random field has no canonical potential off the cliques.** For a positive Markov
random field with nonzero finite normalizers, the canonical potential relative to any reference
configuration vanishes on every set that is not a clique: if `i, j ∈ A` are distinct and not
adjacent, the log ratio at site `i` does not depend on `x_j`, so the terms of `B` and `B ∪ {j}`
cancel. -/
theorem IsMarkovRandomField.canonicalPotential_eq_zero (hG : IsMarkovRandomField ρ G π)
    (hπ : ∀ x, π x ≠ 0) (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    (a : ∀ i, E i) {A : Finset S} (hA : ¬ G.IsClique (A : Set S)) (x : ∀ i, E i) :
    canonicalPotential π a A x = 0 := by
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, mem_coe] at hA
  push Not at hA
  obtain ⟨i, hi, j, hj, hij, hnon⟩ := hA
  have hj' : j ∈ A.erase i := mem_erase.2 ⟨Ne.symm hij, hj⟩
  rw [canonicalPotential_eq_sum_log_sub_log π a hi, ← insert_erase hj',
    sum_powerset_insert_neg_one_pow_mul (notMem_erase j _)]
  refine sum_eq_zero fun T _ ↦ ?_
  -- `x^{T ∪ {j}}` and `x^T` agree on the neighbours of `i`, none of which is `j`.
  have hn : ∀ k, G.Adj i k → (if k ∈ insert j T then x k else a k) =
      if k ∈ T then x k else a k := fun k hk ↦ by
    have hkj : k ≠ j := fun h ↦ hnon (h ▸ hk)
    simp [hkj]
  rw [hG.log_sub_log_eq hπ hZ hn, sub_self, mul_zero]

/-- The canonical potential through the full conditionals at one site `i ∈ A`: for a positive
density with nonzero finite normalizers,
`V_A(x) = ∑_{B ⊆ A ∖ {i}} (-1)^{|A ∖ {i}| - |B|} log (π_i(x_i ∣ x^B) / π_i(a_i ∣ x^B))`. -/
theorem canonicalPotential_eq_sum_log_fullConditional (ρ : ∀ i, Measure (E i))
    {π : (∀ i, E i) → ℝ≥0} (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞) (a : ∀ i, E i)
    {A : Finset S} {i : S} (hi : i ∈ A) (x : ∀ i, E i) :
    canonicalPotential π a A x = ∑ B ∈ (A.erase i).powerset,
      (-1) ^ ((A.erase i).card - B.card) *
        Real.log ((fullConditional ρ π i (fun j ↦ if j ∈ B then x j else a j) (x i) /
          fullConditional ρ π i (fun j ↦ if j ∈ B then x j else a j) (a i)).toReal) := by
  rw [canonicalPotential_eq_sum_log_sub_log π a hi]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [fullConditional_div_fullConditional (hZ _ _).1 (hZ _ _).2, ← ENNReal.coe_div (hπ _),
    ENNReal.coe_toReal, NNReal.coe_div,
    Real.log_div (NNReal.coe_ne_zero.2 (hπ _)) (NNReal.coe_ne_zero.2 (hπ _))]

variable [Fintype S]

open Classical in
/-- **Clique factorizations are Markov random fields**, with no positivity: for any nonnegative
functions `ψ_C` depending only on the coordinates in `C`, the product of the `ψ_C` over the
cliques `C` of `G` is a Markov random field for `G`. In the full conditional at `i` the factors of
the cliques not containing `i` cancel; where they vanish, so does the normalizer. -/
theorem isMarkovRandomField_of_factorization (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S)
    (ψ : Finset S → (∀ i, E i) → ℝ≥0) (hψ : ∀ C, DependsOn (ψ C) (C : Set S)) :
    IsMarkovRandomField ρ G
      (fun x ↦ ∏ C ∈ univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S)), ψ C x) := by
  intro i x x' hx h0 _ h0' _
  set Q := univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S))
  set R : (∀ i, E i) → ℝ≥0 := fun u ↦ ∏ C ∈ Q.filter (i ∉ ·), ψ C u
  set P : (∀ i, E i) → E i → ℝ≥0 := fun u y ↦ ∏ C ∈ Q.filter (i ∈ ·), ψ C (Function.update u i y)
  have hsplit (u : ∀ i, E i) (y : E i) :
      ∏ C ∈ Q, ψ C (Function.update u i y) = R u * P u y := by
    rw [← prod_filter_mul_prod_filter_not Q (i ∈ ·), mul_comm]
    refine congrArg (· * P u y) (prod_congr rfl fun C hC ↦ hψ C fun j hj ↦ ?_)
    have hji : j ≠ i := fun h ↦ (mem_filter.1 hC).2 (h ▸ hj)
    simp [hji]
  have hN (u : ∀ i, E i) : siteNormalizer ρ (fun x ↦ ∏ C ∈ Q, ψ C x) i u =
      R u * ∫⁻ y, (P u y : ℝ≥0∞) ∂ρ i := by
    simp only [siteNormalizer_def, hsplit, ENNReal.coe_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  have hR (u : ∀ i, E i) (hu : siteNormalizer ρ (fun x ↦ ∏ C ∈ Q, ψ C x) i u ≠ 0) :
      (R u : ℝ≥0∞) ≠ 0 := fun h ↦ hu (by rw [hN u, h, zero_mul])
  -- The factors of the cliques through `i` see only `x_i` and the neighbours of `i`.
  have hP : P x = P x' := by
    funext y
    refine prod_congr rfl fun C hC ↦ hψ C fun j hj ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨hCQ, hiC⟩ := mem_filter.1 hC
      simp [hji, hx j ((mem_filter.1 hCQ).2 (mem_coe.2 hiC) (mem_coe.2 hj) (Ne.symm hji))]
  funext y
  simp only [fullConditional_def, hsplit, hN, ENNReal.coe_mul,
    ENNReal.mul_div_mul_left _ _ (hR x h0) ENNReal.coe_ne_top,
    ENNReal.mul_div_mul_left _ _ (hR x' h0') ENNReal.coe_ne_top, hP]

omit [∀ i, MeasurableSpace (E i)] in
open Classical in
/-- A positive density whose canonical potential vanishes off the cliques of `G` is the product
over the cliques of the positive factors `exp V_C`. -/
private theorem exists_factorization_of_canonicalPotential (hπ : ∀ x, π x ≠ 0) (a : ∀ i, E i)
    (hzero : ∀ A : Finset S, ¬ G.IsClique (A : Set S) → ∀ x, canonicalPotential π a A x = 0) :
    ∃ ψ : Finset S → (∀ i, E i) → ℝ≥0, (∀ C x, ψ C x ≠ 0) ∧
      (∀ C, DependsOn (ψ C) (C : Set S)) ∧
      ∀ x, π x = ∏ C ∈ univ.filter (fun C : Finset S ↦ G.IsClique (C : Set S)), ψ C x := by
  refine ⟨fun C x ↦ (Real.exp (canonicalPotential π a C x)).toNNReal,
    fun C x ↦ by simp [Real.exp_pos], fun C ↦ ?_, fun x ↦ ?_⟩
  · intro x y hxy
    simp only [dependsOn_canonicalPotential π a C hxy]
  refine NNReal.eq ?_
  rw [NNReal.coe_prod, prod_filter_of_ne fun C _ hC ↦ by_contra fun h ↦ hC (by simp [hzero C h x])]
  simp only [Real.coe_toNNReal _ (Real.exp_pos _).le]
  rw [← Real.exp_sum, sum_canonicalPotential, Real.exp_log (by positivity [hπ x])]

omit [Fintype S] in
/-- **The Hammersley–Clifford theorem, canonical form.** A positive density with nonzero finite
normalizers is a Markov random field for `G` if and only if its canonical potential, relative to
any reference configuration `a`, vanishes on every set that is not a clique. -/
theorem isMarkovRandomField_iff_canonicalPotential [Finite S] (ρ : ∀ i, Measure (E i))
    (G : SimpleGraph S) {π : (∀ i, E i) → ℝ≥0} (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞) (a : ∀ i, E i) :
    IsMarkovRandomField ρ G π ↔
      ∀ A : Finset S, ¬ G.IsClique (A : Set S) → ∀ x, canonicalPotential π a A x = 0 := by
  refine ⟨fun hG _ hA x ↦ hG.canonicalPotential_eq_zero hπ hZ a hA x, fun h ↦ ?_⟩
  have := Fintype.ofFinite S
  obtain ⟨ψ, -, hψ, hprod⟩ := exists_factorization_of_canonicalPotential hπ a h
  rw [show π = _ from funext hprod]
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
      fun _ hA x ↦ hG.canonicalPotential_eq_zero hπ hZ a hA x
  rw [show π = _ from funext hprod]
  exact isMarkovRandomField_of_factorization ρ G ψ hψ

end TauCeti
