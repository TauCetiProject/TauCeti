/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedGraph.SpectralGap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Conductance and the Cheeger inequality for weighted graphs

For a weighted graph `W` (a symmetric matrix with nonnegative entries) and a set `S` of vertices,
the conductance `TauCeti.WeightedGraph.conductance W S` is `cut(S) / min (vol S) (vol Sᶜ)`, and
the Cheeger constant `TauCeti.WeightedGraph.cheegerConstant W` is the least conductance of a
nonempty proper set of vertices. Since `cut(S) ≤ vol S` and `cut(S) ≤ vol Sᶜ`, the conductance and
the Cheeger constant of a weighted graph lie in `[0, 1]`.

The Cheeger inequality compares the Cheeger constant `h` with the spectral gap
`λ₁ = TauCeti.WeightedGraph.fiedlerValue W`: `λ₁ ≤ 2 h`, `h² / 2 ≤ λ₁` and
`1 - √(1 - h²) ≤ λ₁`. The upper bound follows from the spectral relaxation of the normalized
cut, since the normalized cut is at most twice the conductance. For the lower bounds, an
admissible function `g` of the Rayleigh principle is shifted by a weighted median `c`, so that
both `{g > c}` and `{g < c}` have at most half of the total volume; one of the two parts
`u = (g - c)⁺`, `u = (g - c)⁻` has a Rayleigh quotient `ρ` at most that of `g`. The discrete
co-area inequality `2 h ∑ᵢ dᵢ aᵢ ≤ ∑ᵢⱼ Wᵢⱼ |aᵢ - aⱼ|` (for `a` positive on at most half of the
total volume), applied to `a = u²`, and the
Cauchy–Schwarz inequality with `∑ᵢⱼ Wᵢⱼ (uᵢ + uⱼ)² = 4 ∑ᵢ dᵢ uᵢ² - ∑ᵢⱼ Wᵢⱼ (uᵢ - uⱼ)²` give
`h² ≤ ρ (2 - ρ)`, which contains both lower bounds.

No assumption on the degrees or on the number of vertices is needed: with at most one vertex
both `h` and `λ₁` are `0`, and a vertex of degree `0` gives `h = 0`.

The first two bounds have a counterpart for finite Markov chains with an invariant probability
measure, `ProbabilityTheory.Kernel.Invariant.spectralGap_le_two_mul_bottleneckRatio` and
`ProbabilityTheory.Kernel.Invariant.bottleneckRatio_sq_div_two_le_spectralGap`, in terms of the
bottleneck ratio. The statements here are for weight matrices, without a random walk, and so
also cover vertices of degree `0`.

## Main definitions

* `TauCeti.WeightedGraph.conductance W S`: the conductance of a set of vertices.
* `TauCeti.WeightedGraph.cheegerConstant W`: the Cheeger constant; it is `0` when there is no
  nonempty proper set of vertices.

## Main results

* `TauCeti.WeightedGraph.cutWeight_le_min_graphVolume`: `cut(S) ≤ min (vol S) (vol Sᶜ)`.
* `TauCeti.WeightedGraph.conductance_nonneg`, `TauCeti.WeightedGraph.conductance_le_one`,
  `TauCeti.WeightedGraph.cheegerConstant_nonneg`, `TauCeti.WeightedGraph.cheegerConstant_le_one`:
  the conductance and the Cheeger constant lie in `[0, 1]`.
* `TauCeti.WeightedGraph.cheegerConstant_le_conductance`,
  `TauCeti.WeightedGraph.le_cheegerConstant` and
  `TauCeti.WeightedGraph.exists_conductance_eq_cheegerConstant`: the Cheeger constant is the
  least conductance of a nonempty proper set, and it is attained when there are at least two
  vertices.
* `TauCeti.WeightedGraph.cheegerConstant_mul_min_graphVolume_le_cutWeight`: the isoperimetric
  form `h min (vol S) (vol Sᶜ) ≤ cut(S)`.
* `TauCeti.WeightedGraph.normalizedCut_le_two_mul_conductance`: the normalized cut is at most
  twice the conductance.
* `TauCeti.WeightedGraph.fiedlerValue_le_two_mul_cheegerConstant`,
  `TauCeti.WeightedGraph.cheegerConstant_sq_div_two_le_fiedlerValue` and
  `TauCeti.WeightedGraph.one_sub_sqrt_one_sub_cheegerConstant_sq_le_fiedlerValue`: the three
  bounds of the Cheeger inequality, collected in `TauCeti.WeightedGraph.cheeger_inequality`.

The proof of the lower bounds is adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/StandIns/KernelsAndSpectralMethods/Cheeger.lean`, with AI assistance (Claude).

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, (2.1)–(2.2), Lemma 2.1 and Theorems 2.2–2.3
  (pp. 24–27).
* A. Grigor'yan, *Introduction to Analysis on Graphs*, University Lecture Series 71, American
  Mathematical Society, 2018, Definition 3.1, Lemma 3.2, Theorem 3.3 and Lemma 3.4 (pp. 53–54).
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Conductance -/

/-- The conductance `cut(S) / min (vol S) (vol Sᶜ)` of a set of vertices. It is `0` when `S` or
its complement has volume `0`. -/
noncomputable def conductance (W : Matrix V V ℝ) (S : Finset V) : ℝ :=
  cutWeight W S / min (graphVolume W S) (graphVolume W Sᶜ)

/-- The defining formula of the conductance. -/
theorem conductance_def (W : Matrix V V ℝ) (S : Finset V) :
    conductance W S = cutWeight W S / min (graphVolume W S) (graphVolume W Sᶜ) := (rfl)

/-- The conductance of the empty set is `0`. -/
@[simp] theorem conductance_empty (W : Matrix V V ℝ) : conductance W ∅ = 0 := by
  simp [conductance_def]

/-- The conductance of the set of all vertices is `0`. -/
@[simp] theorem conductance_univ (W : Matrix V V ℝ) : conductance W univ = 0 := by
  simp [conductance_def]

/-- For symmetric weights, a set and its complement have the same conductance. -/
theorem conductance_compl {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    conductance W Sᶜ = conductance W S := by
  rw [conductance_def, conductance_def, cutWeight_compl hW, compl_compl, min_comm]

/-- For nonnegative weights the conductance is nonnegative. -/
theorem conductance_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ conductance W S :=
  div_nonneg (cutWeight_nonneg hW S)
    (le_min (graphVolume_nonneg hW S) (graphVolume_nonneg hW Sᶜ))

/-- For nonnegative weights, a set of volume `0` has conductance `0`. -/
theorem conductance_eq_zero_of_graphVolume_eq_zero {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {S : Finset V} (hS : graphVolume W S = 0) : conductance W S = 0 := by
  have hcut : cutWeight W S = 0 :=
    le_antisymm (hS ▸ cutWeight_le_graphVolume hW S) (cutWeight_nonneg hW S)
  rw [conductance_def, hcut, zero_div]

/-- In a weighted graph, the cut weight of a set is at most its volume and at most the volume of
its complement. -/
theorem cutWeight_le_min_graphVolume {W : Matrix V V ℝ} (hW : IsWeightedGraph W) (S : Finset V) :
    cutWeight W S ≤ min (graphVolume W S) (graphVolume W Sᶜ) :=
  le_min (cutWeight_le_graphVolume hW.nonneg S)
    ((cutWeight_compl hW.symm S).symm.trans_le (cutWeight_le_graphVolume hW.nonneg Sᶜ))

/-- In a weighted graph the conductance of every set of vertices is at most `1`. -/
theorem conductance_le_one {W : Matrix V V ℝ} (hW : IsWeightedGraph W) (S : Finset V) :
    conductance W S ≤ 1 :=
  div_le_one_of_le₀ (cutWeight_le_min_graphVolume hW S)
    (le_min (graphVolume_nonneg hW.nonneg S) (graphVolume_nonneg hW.nonneg Sᶜ))

/-- In a weighted graph the normalized cut of every set of vertices is at most twice its
conductance. -/
theorem normalizedCut_le_two_mul_conductance {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (S : Finset V) : normalizedCut W S ≤ 2 * conductance W S := by
  have hc := cutWeight_nonneg hW.nonneg S
  rcases (le_min (graphVolume_nonneg hW.nonneg S) (graphVolume_nonneg hW.nonneg Sᶜ)).eq_or_lt
    with h0 | hm
  · have hcut : cutWeight W S = 0 := le_antisymm (h0 ▸ cutWeight_le_min_graphVolume hW S) hc
    rw [normalizedCut_def, conductance_def, hcut, zero_mul, zero_div, mul_zero]
  · rw [normalizedCut_def, conductance_def, mul_add, two_mul, div_eq_mul_inv]
    exact add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hm (min_le_left _ _)) hc)
      (mul_le_mul_of_nonneg_left (inv_anti₀ hm (min_le_right _ _)) hc)

/-! ### The Cheeger constant -/

/-- The Cheeger constant of a weight matrix: the least conductance of a nonempty proper set of
vertices. With at most one vertex there is no such set and the value is `0`. -/
noncomputable def cheegerConstant (W : Matrix V V ℝ) : ℝ :=
  ⨅ S : {S : Finset V // S.Nonempty ∧ S ≠ univ}, conductance W S.val

/-- The defining formula of the Cheeger constant. -/
theorem cheegerConstant_def (W : Matrix V V ℝ) :
    cheegerConstant W = ⨅ S : {S : Finset V // S.Nonempty ∧ S ≠ univ}, conductance W S.val :=
  (rfl)

/-- With at most one vertex the Cheeger constant is `0`. -/
@[simp] theorem cheegerConstant_of_subsingleton [Subsingleton V] (W : Matrix V V ℝ) :
    cheegerConstant W = 0 := by
  have : IsEmpty {S : Finset V // S.Nonempty ∧ S ≠ univ} :=
    ⟨fun S ↦ S.property.2 S.property.1.eq_univ⟩
  rw [cheegerConstant_def, Real.iInf_of_isEmpty]

/-- For nonnegative weights the Cheeger constant is nonnegative. -/
theorem cheegerConstant_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    0 ≤ cheegerConstant W :=
  Real.iInf_nonneg fun S ↦ conductance_nonneg hW S.val

/-- The Cheeger constant is at most the conductance of every nonempty proper set of vertices. -/
theorem cheegerConstant_le_conductance (W : Matrix V V ℝ) {S : Finset V} (hS : S.Nonempty)
    (hSu : S ≠ univ) : cheegerConstant W ≤ conductance W S := by
  rw [cheegerConstant_def]
  exact ciInf_le (Set.finite_range _).bddBelow
    (⟨S, hS, hSu⟩ : {S : Finset V // S.Nonempty ∧ S ≠ univ})

/-- With at least two vertices, the Cheeger constant is the conductance of some nonempty proper
set of vertices. -/
theorem exists_conductance_eq_cheegerConstant [Nontrivial V] (W : Matrix V V ℝ) :
    ∃ S : Finset V, S.Nonempty ∧ S ≠ univ ∧ conductance W S = cheegerConstant W := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  have : Nonempty {S : Finset V // S.Nonempty ∧ S ≠ univ} :=
    ⟨⟨{i}, singleton_nonempty i, fun h ↦ hij (mem_singleton.1 (h ▸ mem_univ j)).symm⟩⟩
  obtain ⟨S, hS⟩ := exists_eq_ciInf_of_finite
    (f := fun S : {S : Finset V // S.Nonempty ∧ S ≠ univ} ↦ conductance W S.val)
  exact ⟨S.val, S.property.1, S.property.2, hS⟩

/-- With at least two vertices, a common lower bound for the conductances of the nonempty proper
sets of vertices bounds the Cheeger constant below. -/
theorem le_cheegerConstant [Nontrivial V] {W : Matrix V V ℝ} {c : ℝ}
    (h : ∀ S : Finset V, S.Nonempty → S ≠ univ → c ≤ conductance W S) :
    c ≤ cheegerConstant W := by
  obtain ⟨S, hS, hSu, hc⟩ := exists_conductance_eq_cheegerConstant W
  exact hc ▸ h S hS hSu

/-- For nonnegative weights the Cheeger constant is at most `1`: of a nonempty proper set and
its complement, the one of smaller volume has conductance at most `1`. -/
theorem cheegerConstant_le_one {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    cheegerConstant W ≤ 1 := by
  cases subsingleton_or_nontrivial V
  · rw [cheegerConstant_of_subsingleton]
    exact zero_le_one
  have key (T : Finset V) (h : graphVolume W T ≤ graphVolume W Tᶜ) : conductance W T ≤ 1 := by
    rw [conductance_def, min_eq_left h]
    exact div_le_one_of_le₀ (cutWeight_le_graphVolume hW T) (graphVolume_nonneg hW T)
  obtain ⟨S, hS, hSu, -⟩ := exists_conductance_eq_cheegerConstant W
  rcases le_total (graphVolume W S) (graphVolume W Sᶜ) with h | h
  · exact (cheegerConstant_le_conductance W hS hSu).trans (key S h)
  · have hSc : Sᶜ.Nonempty := (compl_ne_univ_iff_nonempty Sᶜ).1 (by rwa [compl_compl])
    exact (cheegerConstant_le_conductance W hSc ((compl_ne_univ_iff_nonempty S).2 hS)).trans
      (key Sᶜ (by rwa [compl_compl]))

/-- For nonnegative weights, a vertex of degree `0` makes the Cheeger constant `0`: with at
least two vertices, the vertex alone is a nonempty proper set of conductance `0`. -/
theorem cheegerConstant_eq_zero_of_degree_eq_zero {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {i : V} (hi : degree W i = 0) : cheegerConstant W = 0 := by
  cases subsingleton_or_nontrivial V
  · exact cheegerConstant_of_subsingleton W
  · obtain ⟨j, hj⟩ := exists_ne i
    have hSu : ({i} : Finset V) ≠ univ := fun h ↦ hj (mem_singleton.1 (h ▸ mem_univ j))
    have h0 : graphVolume W {i} = 0 := by rw [graphVolume_def, sum_singleton, hi]
    exact le_antisymm ((cheegerConstant_le_conductance W (singleton_nonempty i) hSu).trans_eq
      (conductance_eq_zero_of_graphVolume_eq_zero hW h0)) (cheegerConstant_nonneg hW)

/-- **The isoperimetric form of the Cheeger constant.** For nonnegative weights, every set `S` of
vertices has `h min (vol S) (vol Sᶜ) ≤ cut(S)`, where `h` is the Cheeger constant. -/
theorem cheegerConstant_mul_min_graphVolume_le_cutWeight {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    cheegerConstant W * min (graphVolume W S) (graphVolume W Sᶜ) ≤ cutWeight W S := by
  rcases (le_min (graphVolume_nonneg hW S) (graphVolume_nonneg hW Sᶜ)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact cutWeight_nonneg hW S
  have hS : S.Nonempty := ne_empty_iff_nonempty.1 fun hS ↦ by
    rw [hS, graphVolume_empty] at hpos
    exact lt_irrefl 0 (lt_min_iff.1 hpos).1
  have hSu : S ≠ univ := fun hSu ↦ by
    rw [hSu, compl_univ, graphVolume_empty] at hpos
    exact lt_irrefl 0 (lt_min_iff.1 hpos).2
  exact (le_div_iff₀ hpos).1
    ((cheegerConstant_le_conductance W hS hSu).trans_eq (conductance_def W S))

/-! ### The upper bound -/

/-- **The Cheeger inequality, upper bound.** The spectral gap of a weighted graph is at most
twice its Cheeger constant. -/
theorem fiedlerValue_le_two_mul_cheegerConstant {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    fiedlerValue W ≤ 2 * cheegerConstant W := by
  cases subsingleton_or_nontrivial V
  · have hV : Fintype.card V < 2 :=
      Nat.lt_succ_of_le (Fintype.card_le_one_iff_subsingleton.2 inferInstance)
    rw [fiedlerValue_eq_zero_of_card_lt_two hV, cheegerConstant_of_subsingleton, mul_zero]
  · obtain ⟨S, hS, hSu, hc⟩ := exists_conductance_eq_cheegerConstant W
    rw [← hc]
    exact (fiedlerValue_le_normalizedCut hW hS hSu).trans
      (normalizedCut_le_two_mul_conductance hW S)

/-! ### The co-area inequality -/

/-- The weighted sum of `|χᵢ - χⱼ|` over all ordered pairs, for the indicator `χ` of `S`, is the
sum of the cut weights of `S` and of its complement. -/
private theorem sum_sum_mul_abs_indicator_sub (W : Matrix V V ℝ) (S : Finset V) :
    ∑ i, ∑ j, W i j * |(if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0| =
      cutWeight W S + cutWeight W Sᶜ := by
  rw [cutWeight_def, cutWeight_def, compl_compl, ← sum_add_sum_compl S]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun i hi ↦ ?_)
  · calc ∑ j, W i j * |(if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0|
        = ∑ j, if j ∈ Sᶜ then W i j else 0 :=
          sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hi, hj]
      _ = ∑ j ∈ Sᶜ, W i j := by rw [sum_ite_mem, univ_inter]
  · calc ∑ j, W i j * |(if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0|
        = ∑ j, if j ∈ S then W i j else 0 :=
          sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [mem_compl.1 hi, hj]
      _ = ∑ j ∈ S, W i j := by rw [sum_ite_mem, univ_inter]

/-- Peeling a level `m` off the positive values of a function `a`, all at least `m`: the
weighted total variation of `a` is that of the peeled function plus `m` times the cut weights
of the positivity set of `a` and of its complement. -/
private theorem sum_sum_mul_abs_sub_eq_add (W : Matrix V V ℝ) (a : V → ℝ) {m : ℝ}
    (hma : ∀ i, 0 < a i → m ≤ a i) :
    ∑ i, ∑ j, W i j * |a i - a j| =
      ∑ i, ∑ j, W i j *
          |(if 0 < a i then a i - m else a i) - if 0 < a j then a j - m else a j| +
        m * (cutWeight W {i | 0 < a i} + cutWeight W ({i | 0 < a i} : Finset V)ᶜ) := by
  have hmem (k : V) : k ∈ ({i | 0 < a i} : Finset V) ↔ 0 < a k := by
    rw [mem_filter, and_iff_right (mem_univ k)]
  rw [← sum_sum_mul_abs_indicator_sub, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, ← mul_add]
  congr 1
  by_cases hi : 0 < a i <;> by_cases hj : 0 < a j
  · rw [ite_eq_left ((hmem i).2 hi), ite_eq_left ((hmem j).2 hj), ite_eq_left hi, ite_eq_left hj,
      sub_sub_sub_cancel_right, sub_self, abs_zero, mul_zero, add_zero]
  · rw [ite_eq_left ((hmem i).2 hi), ite_eq_right (mt (hmem j).1 hj), ite_eq_left hi,
      ite_eq_right hj, sub_zero, abs_one, mul_one,
      abs_of_nonneg (by linarith [hma i hi] : 0 ≤ a i - a j),
      abs_of_nonneg (by linarith [hma i hi] : 0 ≤ a i - m - a j)]
    ring
  · rw [ite_eq_right (mt (hmem i).1 hi), ite_eq_left ((hmem j).2 hj), ite_eq_right hi,
      ite_eq_left hj, zero_sub, abs_neg, abs_one, mul_one,
      abs_of_nonpos (by linarith [hma j hj] : a i - a j ≤ 0),
      abs_of_nonpos (by linarith [hma j hj] : a i - (a j - m) ≤ 0)]
    ring
  · rw [ite_eq_right (mt (hmem i).1 hi), ite_eq_right (mt (hmem j).1 hj), ite_eq_right hi,
      ite_eq_right hj, sub_zero, abs_zero, mul_zero, add_zero]

omit [DecidableEq V] in
/-- Peeling a level `m` off the positive values of a function `a`: the degree-weighted sum of
`a` is that of the peeled function plus `m` times the volume of the positivity set of `a`. -/
private theorem sum_degree_mul_eq_add (W : Matrix V V ℝ) (a : V → ℝ) (m : ℝ) :
    ∑ i, degree W i * a i =
      ∑ i, degree W i * (if 0 < a i then a i - m else a i) +
        m * graphVolume W {i | 0 < a i} := by
  rw [graphVolume_def, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < a i
  · rw [ite_eq_left hi, ite_eq_left hi]
    ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    ring

/-- **The discrete co-area inequality.** For nonnegative weights with Cheeger constant `h`, a
function `a` whose positivity set has at most half of the total volume satisfies
`2 h ∑ᵢ dᵢ aᵢ ≤ ∑ᵢⱼ Wᵢⱼ |aᵢ - aⱼ|`. The proof peels off the smallest positive value of `a`,
by induction on the size of the positivity set. -/
private theorem two_mul_cheegerConstant_mul_sum_le {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (a : V → ℝ) (ha : 2 * graphVolume W {i | 0 < a i} ≤ ∑ i, degree W i) :
    2 * (cheegerConstant W * ∑ i, degree W i * a i) ≤ ∑ i, ∑ j, W i j * |a i - a j| := by
  induction hk : #({i | 0 < a i} : Finset V) using Nat.strong_induction_on generalizing a with
  | _ k ih =>
  set S : Finset V := {i | 0 < a i}
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have ha0 (i : V) : a i ≤ 0 := not_lt.1 fun hi ↦
      notMem_empty i (hSe ▸ mem_filter.2 ⟨mem_univ i, hi⟩)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos (cheegerConstant_nonneg hW) (sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (degree_nonneg (hW i)) (ha0 i))))
      (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (abs_nonneg _))
  -- Peel off the smallest positive value `m` of `a`.
  obtain ⟨i₀, hi₀S, hi₀⟩ := S.exists_mem_eq_inf' hSne a
  set m := S.inf' hSne a
  have hma (i : V) (hi : 0 < a i) : m ≤ a i := S.inf'_le a (mem_filter.2 ⟨mem_univ i, hi⟩)
  have hmpos : 0 < m := hi₀ ▸ (mem_filter.1 hi₀S).2
  have hsub : ({i | 0 < (if 0 < a i then a i - m else a i)} : Finset V) ⊆ S.erase i₀ :=
    fun i hi ↦ by
      have hi' := (mem_filter.1 hi).2
      by_cases hai : 0 < a i
      · refine mem_erase.2 ⟨fun h ↦ ?_, mem_filter.2 ⟨mem_univ i, hai⟩⟩
        rw [ite_eq_left hai, h, ← hi₀, sub_self] at hi'
        exact lt_irrefl 0 hi'
      · rw [ite_eq_right hai] at hi'
        exact absurd hi' hai
  have hIH := ih _ (hk ▸ (card_le_card hsub).trans_lt (card_erase_lt_of_mem hi₀S))
    (fun i ↦ if 0 < a i then a i - m else a i)
    (le_trans (mul_le_mul_of_nonneg_left (graphVolume_mono hW
      (hsub.trans (erase_subset _ _))) zero_le_two) ha) rfl
  have hmin : min (graphVolume W S) (graphVolume W Sᶜ) = graphVolume W S :=
    min_eq_left (by linarith [graphVolume_add_graphVolume_compl W S])
  have hcut := cheegerConstant_mul_min_graphVolume_le_cutWeight hW S
  have hcut' := cheegerConstant_mul_min_graphVolume_le_cutWeight hW Sᶜ
  rw [hmin] at hcut
  rw [compl_compl, min_comm, hmin] at hcut'
  rw [sum_sum_mul_abs_sub_eq_add W a hma, sum_degree_mul_eq_add W a m]
  linarith [mul_le_mul_of_nonneg_left hcut hmpos.le, mul_le_mul_of_nonneg_left hcut' hmpos.le]

/-! ### The lower bounds -/

/-- For symmetric weights, `∑ᵢⱼ Wᵢⱼ (gᵢ + gⱼ)² = 4 ∑ᵢ dᵢ gᵢ² - 2 gᵀ L g`. -/
private theorem sum_sum_mul_add_sq {W : Matrix V V ℝ} (hW : W.IsSymm) (g : V → ℝ) :
    ∑ i, ∑ j, W i j * (g i + g j) ^ 2 =
      4 * ∑ i, degree W i * g i ^ 2 - 2 * (g ⬝ᵥ (laplacian W *ᵥ g)) := by
  have h1 : ∑ i, ∑ j, W i j * g i ^ 2 = ∑ i, degree W i * g i ^ 2 :=
    sum_congr rfl fun i _ ↦ by rw [← sum_mul, degree_def]
  have h2 : ∑ i, ∑ j, W i j * g j ^ 2 = ∑ i, degree W i * g i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_mul, degree_def]
    exact congrArg (· * g j ^ 2) (sum_congr rfl fun i _ ↦ hW.apply j i)
  have h3 (i j : V) : W i j * (g i + g j) ^ 2 =
      2 * (W i j * g i ^ 2) + 2 * (W i j * g j ^ 2) - W i j * (g i - g j) ^ 2 := by ring
  simp only [h3, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2,
    dotProduct_laplacian_mulVec_self hW]
  ring

/-- The sharp estimate behind the Cheeger inequality. In a weighted graph with Cheeger constant
`h`, a function `u` whose support has at most half of the total volume, with `D = ∑ᵢ dᵢ uᵢ²`
and `E = uᵀ L u`, satisfies `h² D² ≤ E (2 D - E)`. -/
private theorem cheegerConstant_sq_mul_sq_le {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (u : V → ℝ) (hu : 2 * graphVolume W {i | 0 < u i ^ 2} ≤ ∑ i, degree W i) :
    cheegerConstant W ^ 2 * (∑ i, degree W i * u i ^ 2) ^ 2 ≤
      u ⬝ᵥ (laplacian W *ᵥ u) * (2 * ∑ i, degree W i * u i ^ 2 - u ⬝ᵥ (laplacian W *ᵥ u)) := by
  have hco := two_mul_cheegerConstant_mul_sum_le hW.nonneg (fun i ↦ u i ^ 2) hu
  have hE := dotProduct_laplacian_mulVec_self hW.symm u
  -- The Cauchy–Schwarz inequality over the ordered pairs of vertices.
  have hCS : (∑ i, ∑ j, W i j * |u i ^ 2 - u j ^ 2|) ^ 2 ≤
      (∑ i, ∑ j, W i j * (u i - u j) ^ 2) * ∑ i, ∑ j, W i j * (u i + u j) ^ 2 := by
    simp only [← Fintype.sum_prod_type']
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun p _ ↦ mul_nonneg (hW.nonneg _ _) (sq_nonneg _))
      (fun p _ ↦ mul_nonneg (hW.nonneg _ _) (sq_nonneg _)) fun p _ ↦ le_of_eq ?_
    rw [mul_pow, sq_abs]
    ring
  rw [sum_sum_mul_add_sq hW.symm, show ∑ i, ∑ j, W i j * (u i - u j) ^ 2 =
    2 * (u ⬝ᵥ (laplacian W *ᵥ u)) by rw [hE, mul_div_cancel₀ _ two_ne_zero]] at hCS
  have hD : 0 ≤ ∑ i, degree W i * u i ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (degree_nonneg (hW.nonneg i)) (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (mul_nonneg zero_le_two
    (mul_nonneg (cheegerConstant_nonneg hW.nonneg) hD)) hco 2
  linarith [hsq.trans hCS]

omit [DecidableEq V] in
/-- **A weighted median.** For nonnegative weights, every function `f` on the vertices has a
level `c` such that each of `{f > c}` and `{f < c}` has at most half of the total volume. -/
private theorem exists_two_mul_graphVolume_le {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (f : V → ℝ) :
    ∃ c : ℝ, 2 * graphVolume W {i | c < f i} ≤ ∑ i, degree W i ∧
      2 * graphVolume W {i | f i < c} ≤ ∑ i, degree W i := by
  cases isEmpty_or_nonempty V
  · exact ⟨0, by simp, by simp⟩
  have hdeg (i : V) : 0 ≤ degree W i := degree_nonneg (hW i)
  have hsplit (c : ℝ) : graphVolume W {i | c < f i} =
      ∑ i, degree W i - graphVolume W {i | f i ≤ c} := by
    have h := sum_filter_add_sum_filter_not univ (fun i ↦ f i ≤ c) (degree W)
    simp only [not_le] at h
    rw [graphVolume_def, graphVolume_def]
    linarith
  -- The vertices whose sublevel set has at least half of the total volume.
  set T : Finset V := {k | ∑ i, degree W i ≤ 2 * graphVolume W {i | f i ≤ f k}}
  have hT : T.Nonempty := by
    obtain ⟨k, -, hk⟩ := univ.exists_max_image f univ_nonempty
    refine ⟨k, mem_filter.2 ⟨mem_univ k, ?_⟩⟩
    rw [filter_true_of_mem fun i hi ↦ hk i hi, graphVolume_univ]
    linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hdeg i]
  obtain ⟨k, hkT, hk⟩ := T.exists_min_image f hT
  refine ⟨f k, by rw [hsplit]; linarith [(mem_filter.1 hkT).2], ?_⟩
  rcases (univ.filter fun i ↦ f i < f k).eq_empty_or_nonempty with he | hne
  · rw [he, graphVolume_empty, mul_zero]
    exact sum_nonneg fun i _ ↦ hdeg i
  -- The largest value of `f` below `f k` has a sublevel set of less than half the volume.
  obtain ⟨j, hj, hjmax⟩ := (univ.filter fun i ↦ f i < f k).exists_max_image f hne
  have hjT : ¬ ∑ i, degree W i ≤ 2 * graphVolume W {i | f i ≤ f j} := fun h ↦
    absurd (hk j (mem_filter.2 ⟨mem_univ j, h⟩)) (not_le.2 (mem_filter.1 hj).2)
  have hmono : graphVolume W {i | f i < f k} ≤ graphVolume W {i | f i ≤ f j} :=
    graphVolume_mono hW fun i hi ↦ mem_filter.2 ⟨mem_univ i, hjmax i hi⟩
  linarith

/-- In a weighted graph, the Laplacian quadratic forms of the two parts `(f - c)⁺` and
`(f - c)⁻` of a function `f` about a level `c` sum to at most that of `f`. -/
private theorem dotProduct_laplacian_mulVec_max_add_le {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W) (f : V → ℝ) (c : ℝ) :
    (fun i ↦ max (f i - c) 0) ⬝ᵥ (laplacian W *ᵥ fun i ↦ max (f i - c) 0) +
      (fun i ↦ max (c - f i) 0) ⬝ᵥ (laplacian W *ᵥ fun i ↦ max (c - f i) 0) ≤
      f ⬝ᵥ (laplacian W *ᵥ f) := by
  simp only [dotProduct_laplacian_mulVec_self hW.symm]
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) zero_le_two
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hW.nonneg i j)
  rcases le_total c (f i) with hi | hi <;> rcases le_total c (f j) with hj | hj
  · rw [max_eq_left (sub_nonneg.2 hi), max_eq_left (sub_nonneg.2 hj),
      max_eq_right (sub_nonpos.2 hi), max_eq_right (sub_nonpos.2 hj)]
    nlinarith
  · rw [max_eq_left (sub_nonneg.2 hi), max_eq_right (sub_nonpos.2 hj),
      max_eq_right (sub_nonpos.2 hi), max_eq_left (sub_nonneg.2 hj)]
    nlinarith
  · rw [max_eq_right (sub_nonpos.2 hi), max_eq_left (sub_nonneg.2 hj),
      max_eq_left (sub_nonneg.2 hi), max_eq_right (sub_nonpos.2 hj)]
    nlinarith
  · rw [max_eq_right (sub_nonpos.2 hi), max_eq_right (sub_nonpos.2 hj),
      max_eq_left (sub_nonneg.2 hi), max_eq_left (sub_nonneg.2 hj)]
    nlinarith

omit [DecidableEq V] in
/-- The degree-weighted square sums of the two parts `(f - c)⁺` and `(f - c)⁻` of a function `f`
about a level `c` add up to `∑ᵢ dᵢ (fᵢ - c)²`. -/
private theorem sum_degree_mul_max_sq_add (W : Matrix V V ℝ) (f : V → ℝ) (c : ℝ) :
    ∑ i, degree W i * max (f i - c) 0 ^ 2 + ∑ i, degree W i * max (c - f i) 0 ^ 2 =
      ∑ i, degree W i * f i ^ 2 - 2 * c * ∑ i, degree W i * f i + c ^ 2 * ∑ i, degree W i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases le_total c (f i) with hi | hi
  · rw [max_eq_left (sub_nonneg.2 hi), max_eq_right (sub_nonpos.2 hi)]
    ring
  · rw [max_eq_right (sub_nonpos.2 hi), max_eq_left (sub_nonneg.2 hi)]
    ring

/-- The estimate `h² ≤ ρ (2 - ρ)` for the Rayleigh quotient `ρ` of a function `u` whose support
has at most half of the total volume of a weighted graph with Cheeger constant `h`. -/
private theorem cheegerConstant_sq_le_rayleigh {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (u : V → ℝ) (hu : 2 * graphVolume W {i | 0 < u i ^ 2} ≤ ∑ i, degree W i)
    (hD : 0 < ∑ i, degree W i * u i ^ 2) :
    cheegerConstant W ^ 2 ≤ u ⬝ᵥ (laplacian W *ᵥ u) / (∑ i, degree W i * u i ^ 2) *
      (2 - u ⬝ᵥ (laplacian W *ᵥ u) / ∑ i, degree W i * u i ^ 2) := by
  have h := cheegerConstant_sq_mul_sq_le hW u hu
  rw [← le_div_iff₀ (pow_pos hD 2)] at h
  refine h.trans_eq ?_
  field_simp

/-- In a weighted graph with Cheeger constant `h`, an admissible function `g` of the Rayleigh
principle has `ρ ∑ᵢ dᵢ gᵢ² ≤ gᵀ L g` for some `ρ` with `h² ≤ ρ (2 - ρ)`: when `∑ᵢ dᵢ gᵢ² > 0`,
the Rayleigh quotient of one of the two parts of `g` about a weighted median, and `ρ = 1`
otherwise. -/
private theorem exists_mul_le_and_cheegerConstant_sq_le {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W) {g : V → ℝ} (hgd : ∑ i, degree W i * g i = 0) :
    ∃ ρ : ℝ, ρ * ∑ i, degree W i * g i ^ 2 ≤ g ⬝ᵥ (laplacian W *ᵥ g) ∧
      cheegerConstant W ^ 2 ≤ ρ * (2 - ρ) := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_two_mul_graphVolume_le hW.nonneg g
  have hnn (u : V → ℝ) : 0 ≤ u ⬝ᵥ (laplacian W *ᵥ u) := by
    simpa using (posSemidef_laplacian hW).dotProduct_mulVec_nonneg u
  have hDnn (u : V → ℝ) : 0 ≤ ∑ i, degree W i * u i ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (degree_nonneg (hW.nonneg i)) (sq_nonneg _)
  rcases (hDnn g).eq_or_lt with hD | hD
  · have h1 : cheegerConstant W ^ 2 ≤ 1 :=
      pow_le_one₀ (cheegerConstant_nonneg hW.nonneg) (cheegerConstant_le_one hW.nonneg)
    exact ⟨1, by rw [← hD, mul_zero]; exact hnn g, by linarith⟩
  have hsupp (x : ℝ) : 0 < max x 0 ^ 2 ↔ 0 < x := by
    rw [sq_pos_iff, ← (le_max_right x 0).lt_iff_ne', lt_max_iff, or_iff_left (lt_irrefl 0)]
  have hE := dotProduct_laplacian_mulVec_max_add_le hW g c
  have hDD := sum_degree_mul_max_sq_add W g c
  rw [hgd, mul_zero, sub_zero] at hDD
  have hvol : 0 ≤ c ^ 2 * ∑ i, degree W i :=
    mul_nonneg (sq_nonneg c) (sum_nonneg fun i _ ↦ degree_nonneg (hW.nonneg i))
  set up : V → ℝ := fun i ↦ max (g i - c) 0
  set um : V → ℝ := fun i ↦ max (c - g i) 0
  have hup : 2 * graphVolume W {i | 0 < up i ^ 2} ≤ ∑ i, degree W i := by
    simpa only [up, hsupp, sub_pos] using hc₁
  have hum : 2 * graphVolume W {i | 0 < um i ^ 2} ≤ ∑ i, degree W i := by
    simpa only [um, hsupp, sub_pos] using hc₂
  -- One of the two parts has positive weighted norm and a Rayleigh quotient at most that of `g`.
  have hsel : (0 < ∑ i, degree W i * up i ^ 2 ∧ up ⬝ᵥ (laplacian W *ᵥ up) *
        ∑ i, degree W i * g i ^ 2 ≤ g ⬝ᵥ (laplacian W *ᵥ g) * ∑ i, degree W i * up i ^ 2) ∨
      (0 < ∑ i, degree W i * um i ^ 2 ∧ um ⬝ᵥ (laplacian W *ᵥ um) *
        ∑ i, degree W i * g i ^ 2 ≤ g ⬝ᵥ (laplacian W *ᵥ g) * ∑ i, degree W i * um i ^ 2) := by
    by_contra hno
    rw [not_or, not_and, not_and, not_le, not_le] at hno
    rcases (hDnn up).eq_or_lt with h0 | h0 <;> rcases (hDnn um).eq_or_lt with h1 | h1
    · linarith
    · nlinarith [hno.2 h1, hnn up, hnn g]
    · nlinarith [hno.1 h0, hnn um, hnn g]
    · nlinarith [hno.1 h0, hno.2 h1, hnn g]
  rcases hsel with ⟨h0, hle⟩ | ⟨h0, hle⟩
  · exact ⟨_, by rwa [div_mul_eq_mul_div, div_le_iff₀ h0],
      cheegerConstant_sq_le_rayleigh hW up hup h0⟩
  · exact ⟨_, by rwa [div_mul_eq_mul_div, div_le_iff₀ h0],
      cheegerConstant_sq_le_rayleigh hW um hum h0⟩

/-- The two lower bounds of the Cheeger inequality. -/
private theorem cheegerConstant_lower_bounds {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    cheegerConstant W ^ 2 / 2 ≤ fiedlerValue W ∧
      1 - √(1 - cheegerConstant W ^ 2) ≤ fiedlerValue W := by
  have h0 (h : cheegerConstant W = 0) : cheegerConstant W ^ 2 / 2 ≤ fiedlerValue W ∧
      1 - √(1 - cheegerConstant W ^ 2) ≤ fiedlerValue W := by
    simpa [h] using fiedlerValue_nonneg hW
  cases subsingleton_or_nontrivial V
  · exact h0 (cheegerConstant_of_subsingleton W)
  by_cases hdeg : ∀ i, 0 < degree W i
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hdeg
    exact h0 (cheegerConstant_eq_zero_of_degree_eq_zero hW.nonneg
      (le_antisymm (not_lt.1 hi) (degree_nonneg (hW.nonneg i))))
  -- An admissible function: `dⱼ` at `i` and `-dᵢ` at `j`, for two vertices `i ≠ j`.
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  have hg₀ : (Pi.single i (degree W j) - Pi.single j (degree W i) : V → ℝ) ≠ 0 := fun h ↦ by
    have := congrFun h i
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero,
      Pi.zero_apply] at this
    exact (hdeg j).ne' this
  have hgd₀ : ∑ k, degree W k *
      (Pi.single i (degree W j) - Pi.single j (degree W i) : V → ℝ) k = 0 := by
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    ring
  have key (g : V → ℝ) (hg : g ≠ 0) (hgd : ∑ i, degree W i * g i = 0) :
      cheegerConstant W ^ 2 / 2 ≤ g ⬝ᵥ (laplacian W *ᵥ g) / ∑ i, degree W i * g i ^ 2 ∧
      1 - √(1 - cheegerConstant W ^ 2) ≤
        g ⬝ᵥ (laplacian W *ᵥ g) / ∑ i, degree W i * g i ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hg
    have hD : 0 < ∑ i, degree W i * g i ^ 2 :=
      sum_pos' (fun i _ ↦ mul_nonneg (hdeg i).le (sq_nonneg _))
        ⟨k, mem_univ k, mul_pos (hdeg k) (sq_pos_of_ne_zero hk)⟩
    obtain ⟨ρ, hρ, hh⟩ := exists_mul_le_and_cheegerConstant_sq_le hW hgd
    have hρr := (le_div_iff₀ hD).2 hρ
    have hsqrt := (le_abs_self (1 - ρ)).trans (Real.abs_le_sqrt (by linarith [sq_nonneg ρ] :
      (1 - ρ) ^ 2 ≤ 1 - cheegerConstant W ^ 2))
    exact ⟨by linarith [sq_nonneg ρ], by linarith⟩
  exact ⟨le_fiedlerValue hg₀ hgd₀ fun g hg hgd ↦ (key g hg hgd).1,
    le_fiedlerValue hg₀ hgd₀ fun g hg hgd ↦ (key g hg hgd).2⟩

/-- **The Cheeger inequality, lower bound.** The Cheeger constant `h` and the spectral gap `λ₁`
of a weighted graph satisfy `h² / 2 ≤ λ₁`. -/
theorem cheegerConstant_sq_div_two_le_fiedlerValue {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    cheegerConstant W ^ 2 / 2 ≤ fiedlerValue W :=
  (cheegerConstant_lower_bounds hW).1

/-- **The Cheeger inequality, sharper lower bound.** The Cheeger constant `h` and the spectral
gap `λ₁` of a weighted graph satisfy `1 - √(1 - h²) ≤ λ₁`. -/
theorem one_sub_sqrt_one_sub_cheegerConstant_sq_le_fiedlerValue {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W) : 1 - √(1 - cheegerConstant W ^ 2) ≤ fiedlerValue W :=
  (cheegerConstant_lower_bounds hW).2

/-- **The Cheeger inequality.** The spectral gap `λ₁` and the Cheeger constant `h` of a weighted
graph satisfy `λ₁ ≤ 2 h`, `h² / 2 ≤ λ₁` and `1 - √(1 - h²) ≤ λ₁`. -/
theorem cheeger_inequality {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    fiedlerValue W ≤ 2 * cheegerConstant W ∧
    cheegerConstant W ^ 2 / 2 ≤ fiedlerValue W ∧
    1 - Real.sqrt (1 - cheegerConstant W ^ 2) ≤ fiedlerValue W :=
  ⟨fiedlerValue_le_two_mul_cheegerConstant hW, cheegerConstant_sq_div_two_le_fiedlerValue hW,
    one_sub_sqrt_one_sub_cheegerConstant_sq_le_fiedlerValue hW⟩

end TauCeti.WeightedGraph
