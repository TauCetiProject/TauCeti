/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovRandomField.AutoModel
public import TauCeti.Probability.MarkovRandomField.CanonicalPotential
public import TauCeti.Probability.MarkovRandomField.HammersleyClifford

/-!
# Besag's auto-model theorem

Let `π` be an everywhere positive Markov random field for a graph `G` on finitely many sites,
with nonzero finite site normalizers, whose canonical potential relative to the configuration
`0` vanishes on every set of more than two sites. Suppose that every full conditional is a
one-parameter exponential family,
`log π_i(x_i ∣ x_{-i}) = A_i(x) B_i(x_i) + C_i(x_i) + D_i(x)`, where `A_i` and `D_i` do not depend
on `x_i`, `B_i(0) = C_i(0) = 0` and `B_i` is not identically zero. Then there are site parameters
`α_i` and symmetric pair parameters `β_{ij}`, zero unless `i` and `j` are neighbours, such that
`A_i(x) = α_i + ∑_{j ≠ i} β_{ij} B_j(x_j)` and `π(x) = π(0) exp(autoModel α β B C x)`
(`TauCeti.exists_autoModel`).

The proof follows Besag: the exponential family gives the change of `log π` along one site; the
pair potentials `V_{ij}` are then `(A_i(x^{\{j\}}) - A_i(0)) B_i(x_i)`, and their symmetry in
`i, j` forces the form `β_{ij} B_i(x_i) B_j(x_j)` with `β` symmetric. With higher-order
potentials zero, the change of `log π` along a site is the change of its singleton and pair
potentials, which identifies the natural parameter `A_i`. The Hammersley–Clifford theorem makes
`β_{ij}` vanish off the edges, and summing one-site changes gives the density.

## Main statements

* `TauCeti.exists_autoModel`: Besag's auto-model theorem.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §4.1, (4.1)–(4.3), pp. 199–200.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Theorem 2.2(1),
  p. 67.

The proof is adapted from B. Braams, `lean-MSSS`, `MSSS/Lattice/MarkovField.lean`
(<https://github.com/bjbraams/lean-MSSS>; `exists_autoModel` and its auxiliary lemmas), recast
for densities against a product of reference measures with full conditionals in `ℝ≥0∞`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*}

/-- A sum over the subsets of `S` that vanishes on the sets not containing `i` and on the sets
of more than two sites is the term of `{i}` plus the terms of the pairs `{i, j}`, `j ≠ i`. -/
private theorem sum_eq_singleton_add_sum_pair {M : Type*} [AddCommMonoid M]
    (f : Finset S → M) (i : S) (hz : ∀ T, i ∉ T ∨ 2 < T.card → f T = 0) :
    ∑ T, f T = f {i} + ∑ j ∈ univ.erase i, f {i, j} := by
  have hinj : Set.InjOn (fun j ↦ ({i, j} : Finset S)) ((univ.erase i : Finset S) : Set S) := by
    intro a ha b _ hab
    have hm : a ∈ ({i, b} : Finset S) := by
      rw [← show ({i, a} : Finset S) = {i, b} from hab]
      simp
    simpa [ne_of_mem_erase ha] using hm
  have hi : ({i} : Finset S) ∉ (univ.erase i).image fun j ↦ ({i, j} : Finset S) := by
    simp only [mem_image, not_exists, not_and]
    intro j hj heq
    have := card_pair (ne_of_mem_erase hj).symm
    rw [heq, card_singleton] at this
    exact absurd this (by norm_num)
  rw [← sum_image hinj, ← sum_insert hi]
  refine (sum_subset (subset_univ _) fun T _ ht ↦ hz T ?_).symm
  by_contra! h
  obtain ⟨hiT, hT2⟩ := h
  rcases Nat.lt_or_ge T.card 2 with h1 | h2
  · have h1 : T.card = 1 := le_antisymm (by omega) (card_pos.2 ⟨i, hiT⟩)
    obtain ⟨k, rfl⟩ := card_eq_one.1 h1
    exact ht (by simp [mem_singleton.1 hiT])
  · obtain ⟨j, hj⟩ := card_eq_one.1 (show (T.erase i).card = 1 by
      rw [card_erase_of_mem hiT]; omega)
    have hji : j ≠ i := ne_of_mem_erase (hj ▸ mem_singleton_self j)
    refine ht (mem_insert_of_mem (mem_image.2 ⟨j, mem_erase.2 ⟨hji, mem_univ _⟩, ?_⟩))
    rw [← hj, insert_erase hiT]

variable [∀ i, Zero (E i)]

omit [Fintype S] in
/-- The pair potentials of a density with given one-site log-changes
`log π(x with x_i := y) - log π(x with x_i := 0) = A_i(x) B_i(y) + C_i(y)`. -/
private theorem canonicalPotential_pair_eq_of_log_update_sub {π : (∀ i, E i) → ℝ≥0}
    (A : S → (∀ i, E i) → ℝ) (B C : ∀ i, E i → ℝ)
    (hlog : ∀ i x y, Real.log (π (Function.update x i y)) -
      Real.log (π (Function.update x i 0)) = A i x * B i y + C i y)
    (x : ∀ i, E i) {i j : S} (hij : i ≠ j) :
    canonicalPotential π 0 {i, j} x = (A i (Function.update 0 j (x j)) - A i 0) * B i (x i) := by
  have hz (w : ∀ i, E i) (hw : w i = 0) : Function.update w i 0 = w :=
    Function.update_eq_self_iff.2 hw.symm
  have h := hlog i (Function.update 0 j (x j)) (x i)
  rw [hz _ (by rw [Function.update_of_ne hij, Pi.zero_apply])] at h
  have h₀ := hlog i 0 (x i)
  rw [hz _ rfl] at h₀
  rw [canonicalPotential_pair _ _ _ hij, canonicalPotential_singleton, h, h₀]
  ring

omit [Fintype S] in
/-- Pair potentials of the form `(A_i(x^{\{j\}}) - A_i(0)) B_i(x_i)`, with each `B_i` not
identically zero, are `β_{ij} B_i(x_i) B_j(x_j)` for a symmetric `β`. -/
private theorem exists_pair_coefficients {π : (∀ i, E i) → ℝ≥0}
    (A : S → (∀ i, E i) → ℝ) (B : ∀ i, E i → ℝ) (hBne : ∀ i, ∃ e, B i e ≠ 0)
    (hpair : ∀ x : ∀ i, E i, ∀ i j, i ≠ j →
      canonicalPotential π 0 {i, j} x = (A i (Function.update 0 j (x j)) - A i 0) * B i (x i)) :
    ∃ β : S → S → ℝ, (∀ i j, β i j = β j i) ∧
      ∀ x : ∀ i, E i, ∀ i j, i ≠ j →
        canonicalPotential π 0 {i, j} x = β i j * B i (x i) * B j (x j) := by
  choose w hw using hBne
  let a (i j : S) (y : E j) := A i (Function.update 0 j y) - A i 0
  let β (i j : S) := a i j (w j) / B j (w j)
  have heq (i j : S) (hij : i ≠ j) (u : E i) (v : E j) :
      a i j v * B i u = a j i u * B j v := by
    let x := Function.update (Function.update (0 : ∀ k, E k) i u) j v
    have h := hpair x i j hij
    rw [pair_comm, hpair x j i hij.symm] at h
    simpa only [a, x, Function.update_self, Function.update_of_ne hij] using h.symm
  have hβ (i j : S) : β i j = β j i := by
    by_cases hij : i = j
    · subst hij; rfl
    · exact (div_eq_div_iff (hw j) (hw i)).2 (heq i j hij (w i) (w j))
  refine ⟨β, hβ, fun x i j hij ↦ ?_⟩
  have hcoef : a i j (x j) = β i j * B j (x j) := by
    rw [hβ i j, div_mul_eq_mul_div]
    exact (eq_div_iff (hw i)).2 (heq i j hij (w i) (x j))
  rw [hpair x i j hij]
  change a i j (x j) * B i (x i) = _
  rw [hcoef]
  ring

/-- With the canonical potential zero on sets of more than two sites, the change of `log π`
along the site `i` is the change of the singleton potential of `i` and of the pair potentials
of `i`. -/
private theorem log_update_sub_eq_canonicalPotential {π : (∀ i, E i) → ℝ≥0}
    (hpair : ∀ T : Finset S, 2 < T.card → ∀ x, canonicalPotential π 0 T x = 0)
    (i : S) (x : ∀ i, E i) (y z : E i) :
    Real.log (π (Function.update x i y)) - Real.log (π (Function.update x i z)) =
      (canonicalPotential π 0 {i} (Function.update x i y) -
          canonicalPotential π 0 {i} (Function.update x i z)) +
        ∑ j ∈ univ.erase i, (canonicalPotential π 0 {i, j} (Function.update x i y) -
          canonicalPotential π 0 {i, j} (Function.update x i z)) := by
  rw [← sum_canonicalPotential π 0 (Function.update x i y),
    ← sum_canonicalPotential π 0 (Function.update x i z), ← sum_sub_distrib]
  refine sum_eq_singleton_add_sum_pair _ i fun T hT ↦ ?_
  rcases hT with h | h
  · refine sub_eq_zero.2 (dependsOn_canonicalPotential π 0 T fun j hj ↦ ?_)
    have hji : j ≠ i := by
      rintro rfl
      exact h hj
    simp [Function.update_of_ne hji]
  · rw [hpair T h, hpair T h, sub_self]

/-- The singleton and pair potentials determine the natural parameter:
`A_i(x) = A_i(0) + ∑_{j ≠ i} β_{ij} B_j(x_j)`. -/
private theorem eq_site_parameter_of_pair_potential {π : (∀ i, E i) → ℝ≥0}
    (A : S → (∀ i, E i) → ℝ) (B C : ∀ i, E i → ℝ)
    (hB0 : ∀ i, B i 0 = 0) (hC0 : ∀ i, C i 0 = 0) (hBne : ∀ i, ∃ e, B i e ≠ 0)
    (hlog : ∀ i x y, Real.log (π (Function.update x i y)) -
      Real.log (π (Function.update x i 0)) = A i x * B i y + C i y)
    (hpair : ∀ T : Finset S, 2 < T.card → ∀ x, canonicalPotential π 0 T x = 0)
    {β : S → S → ℝ}
    (hβ : ∀ x : ∀ i, E i, ∀ i j, i ≠ j →
      canonicalPotential π 0 {i, j} x = β i j * B i (x i) * B j (x j)) (i : S) (x : ∀ i, E i) :
    A i x = A i 0 + ∑ j ∈ univ.erase i, β i j * B j (x j) := by
  obtain ⟨u, hu⟩ := hBne i
  have hs (w : ∀ i, E i) : canonicalPotential π 0 {i} w = A i 0 * B i (w i) + C i (w i) := by
    rw [canonicalPotential_singleton]
    simpa [Function.update_eq_self_iff] using hlog i 0 (w i)
  have h := log_update_sub_eq_canonicalPotential hpair i x u 0
  rw [hlog i x u, hs, hs] at h
  simp only [Function.update_self, hB0, hC0, mul_zero, zero_add, sub_zero] at h
  have heq : ∑ j ∈ univ.erase i, (canonicalPotential π 0 {i, j} (Function.update x i u) -
        canonicalPotential π 0 {i, j} (Function.update x i 0)) =
        (∑ j ∈ univ.erase i, β i j * B j (x j)) * B i u := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hji := ne_of_mem_erase hj
    simp only [hβ _ i j hji.symm, Function.update_self, Function.update_of_ne hji, hB0,
      mul_zero, zero_mul, sub_zero]
    ring
  rw [heq] at h
  apply mul_right_cancel₀ hu
  linear_combination h

omit [Fintype S] in
/-- A function with the same one-site changes from `0` as `log π` differs from `log π` by a
constant. -/
private theorem log_sub_eq_of_update_sub [Finite S] {π : (∀ i, E i) → ℝ≥0} (w : (∀ i, E i) → ℝ)
    (h : ∀ i x y, Real.log (π (Function.update x i y)) - Real.log (π (Function.update x i 0)) =
      w (Function.update x i y) - w (Function.update x i 0)) (x : ∀ i, E i) :
    Real.log (π x) - w x = Real.log (π 0) - w 0 := by
  have := Fintype.ofFinite S
  let f (T : Finset S) (j : S) : E j := if j ∈ T then x j else 0
  have hf (T : Finset S) : Real.log (π (f T)) - w (f T) = Real.log (π 0) - w 0 := by
    induction T using Finset.induction_on with
    | empty =>
      have he : f ∅ = 0 := funext fun j ↦ by simp [f]
      rw [he]
    | insert i T hi ih =>
      have hup : Function.update (f T) i (x i) = f (insert i T) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [f]
        · simp [f, hji]
      have hz : Function.update (f T) i 0 = f T :=
        Function.update_eq_self_iff.2 (by simp [f, hi])
      have hu := h i (f T) (x i)
      rw [hup, hz] at hu
      linear_combination hu + ih
  simpa [f] using hf univ

variable [∀ i, MeasurableSpace (E i)]

/-- **Besag's auto-model theorem.** Let `π` be an everywhere positive Markov random field with
nonzero finite site normalizers whose canonical potential relative to `0` vanishes on sets of
more than two sites, and whose full conditionals are one-parameter exponential families
`log π_i(x_i ∣ x_{-i}) = A_i(x) B_i(x_i) + C_i(x_i) + D_i(x)`, with `A_i` and `D_i` independent
of `x_i`, `B_i(0) = C_i(0) = 0` and `B_i` not identically zero. Then there are `α_i` and
symmetric `β_{ij}`, zero for distinct non-adjacent `i` and `j`, with
`A_i(x) = α_i + ∑_{j ≠ i} β_{ij} B_j(x_j)` and `π(x) = π(0) exp(autoModel α β B C x)`. -/
theorem exists_autoModel (ρ : ∀ i, Measure (E i)) (G : SimpleGraph S)
    {π : (∀ i, E i) → ℝ≥0} (hπ : ∀ x, π x ≠ 0)
    (hZ : ∀ i x, siteNormalizer ρ π i x ≠ 0 ∧ siteNormalizer ρ π i x ≠ ∞)
    (hG : IsMarkovRandomField ρ G π)
    (hpair : ∀ T : Finset S, 2 < T.card → ∀ x, canonicalPotential π 0 T x = 0)
    (A D : S → (∀ i, E i) → ℝ) (B C : ∀ i, E i → ℝ) (hB0 : ∀ i, B i 0 = 0)
    (hC0 : ∀ i, C i 0 = 0) (hBne : ∀ i, ∃ e, B i e ≠ 0)
    (hA : ∀ i x y, A i (Function.update x i y) = A i x)
    (hD : ∀ i x y, D i (Function.update x i y) = D i x)
    (hexp : ∀ i x, Real.log (fullConditional ρ π i x (x i)).toReal =
      A i x * B i (x i) + C i (x i) + D i x) :
    ∃ (α : S → ℝ) (β : S → S → ℝ), (∀ i j, β i j = β j i) ∧
      (∀ i j, i ≠ j → ¬ G.Adj i j → β i j = 0) ∧
      (∀ i x, A i x = α i + ∑ j ∈ univ.erase i, β i j * B j (x j)) ∧
      ∀ x, (π x : ℝ) = π 0 * Real.exp (autoModel α β B C x) := by
  -- The exponential family gives the change of `log π` along one site.
  have hlog (i : S) (x : ∀ i, E i) (y : E i) : Real.log (π (Function.update x i y)) -
      Real.log (π (Function.update x i 0)) = A i x * B i y + C i y := by
    have hZr : (siteNormalizer ρ π i x).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 (hZ i x)
    have hf (v : E i) : Real.log (π (Function.update x i v)) -
        Real.log (siteNormalizer ρ π i x).toReal = A i x * B i v + C i v + D i x := by
      have h := hexp i (Function.update x i v)
      rw [fullConditional_update, hA, hD, Function.update_self, fullConditional_def,
        ENNReal.toReal_div, ENNReal.coe_toReal,
        Real.log_div (NNReal.coe_ne_zero.2 (hπ _)) hZr] at h
      exact h
    have h0 := hf 0
    rw [hB0, hC0, mul_zero, zero_add, zero_add] at h0
    linear_combination hf y - h0
  obtain ⟨β, hβ, hV⟩ := exists_pair_coefficients A B hBne
    fun x _ _ hij ↦ canonicalPotential_pair_eq_of_log_update_sub A B C hlog x hij
  have hαβ := eq_site_parameter_of_pair_potential A B C hB0 hC0 hBne hlog hpair hV
  refine ⟨fun i ↦ A i 0, β, hβ, fun i j hij hnj ↦ ?_, hαβ, fun x ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hBne i
    obtain ⟨v, hv⟩ := hBne j
    let x := Function.update (Function.update (0 : ∀ k, E k) i u) j v
    have hnot : ¬ G.IsClique (({i, j} : Finset S) : Set S) := fun hc ↦
      hnj (hc (by simp) (by simp) hij)
    have hzero := hG.canonicalPotential_eq_zero 0 hnot x (fun _ _ ↦ hπ _)
      fun k _ _ _ ↦ hZ k _
    rw [hV x i j hij] at hzero
    simp only [x, Function.update_of_ne hij, Function.update_self] at hzero
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right hv)).resolve_right hu
  · let w := autoModel (fun i ↦ A i 0) β B C
    have hd (i : S) (x : ∀ i, E i) (y : E i) :
        Real.log (π (Function.update x i y)) - Real.log (π (Function.update x i 0)) =
          w (Function.update x i y) - w (Function.update x i 0) := by
      rw [hlog i x y, autoModel_update_sub, hαβ i x, hB0, hC0, sub_zero, sub_zero]
      rw [mul_sum]
      congr 3
      exact sum_congr rfl fun j _ ↦ by rw [hβ j i]; ring
    have h := log_sub_eq_of_update_sub w hd x
    have hw : w 0 = 0 := by simp [w, autoModel_def, hB0, hC0]
    rw [hw, sub_zero, sub_eq_iff_eq_add] at h
    rw [← Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hπ x))), h, Real.exp_add,
      Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hπ 0)))]

end TauCeti
