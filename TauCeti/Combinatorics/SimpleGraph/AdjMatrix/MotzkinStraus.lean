/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Motzkin–Straus inequality and the clique bounds of Wilf and Nikiforov

Let `G` be a finite simple graph on a nonempty vertex type with `n` vertices, `m` edges, adjacency
matrix `A`, clique number `ω` and largest adjacency eigenvalue `θ₁ = G.largestEigenvalue`.
The Motzkin–Straus inequality states that each entrywise nonnegative vector `v` has
`vᵀ A v ≤ (1 - 1/ω) (∑ v)²`, with equality for the uniform distribution on a largest clique.
It gives Wilf's bound `θ₁ ≤ (1 - 1/ω) n` and Nikiforov's bound `θ₁² ≤ 2 (1 - 1/ω) m`.

## Main statements

* `SimpleGraph.dotProduct_mulVec_adjMatrix_of_isClique_support`: if the support of `v` is a clique,
  then `vᵀ A v = (∑ v)² - ∑ v²`.
* `SimpleGraph.dotProduct_mulVec_adjMatrix_le_of_nonneg`: the Motzkin–Straus inequality
  `vᵀ A v ≤ (1 - 1/ω) (∑ v)²` for `0 ≤ v`.
* `SimpleGraph.exists_dotProduct_mulVec_adjMatrix_eq_cliqueNum`: a nonnegative `v` with `∑ v = 1`
  and `vᵀ A v = 1 - 1/ω`.
* `SimpleGraph.dotProduct_mulVec_adjMatrix_le_cliqueNum`: the two statements above together.
* `SimpleGraph.largestEigenvalue_le_one_sub_mul_card`: Wilf's bound `θ₁ ≤ (1 - 1/ω) n`.
* `SimpleGraph.largestEigenvalue_sq_le_one_sub_mul_card_edgeFinset`: Nikiforov's bound
  `θ₁² ≤ 2 (1 - 1/ω) m`.
* `SimpleGraph.largestEigenvalue_le_cliqueNum`: the bounds of Wilf and Nikiforov together.

## Implementation notes

The inequality is proved by strong induction on the size of the support of `v`, so no compactness
argument is needed. If the support is a clique `s`, then `vᵀ A v = (∑ v)² - ∑ v²` and
Cauchy-Schwarz gives `(∑ v)² ≤ |s| ∑ v² ≤ ω ∑ v²`. Otherwise the support has two different
vertices `i` and `j` that are not adjacent. The form `vᵀ A v` is then affine along the direction
`e_i - e_j`: moving the weight `v j` from `j` to `i` changes it by
`2 v_j ((A v)_i - (A v)_j)`. After exchanging `i` and `j` if needed this is nonnegative, the sum
`∑ v` is unchanged, and the support loses `j`.

For Wilf's bound take a unit eigenvector `x` for `θ₁` and apply the inequality to `|x|`:
`θ₁ = xᵀ A x ≤ |x|ᵀ A |x| ≤ (1 - 1/ω) (∑ |x|)² ≤ (1 - 1/ω) n`. For Nikiforov's bound,
Cauchy-Schwarz over the ordered pairs of adjacent vertices gives
`θ₁² = (∑_{i ∼ j} x_i x_j)² ≤ 2m ∑_{i ∼ j} x_i² x_j²`, and the last sum is the form at the
vector `x²`, which has entry sum `1`.

## References

* [CRS] D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Lemma 3.10.4, p. 89 and Theorem 3.10.5, p. 90.
* [St] Z. Stanić, *Inequalities for Graph Eigenvalues*, Corollary 2.6, p. 32.
* T. S. Motzkin, E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
  Canad. J. Math. 17 (1965), 533–540.
* H. S. Wilf, *Spectral bounds for the clique and independence numbers of graphs*,
  J. Combin. Theory Ser. B 40 (1986), 113–117.
* V. Nikiforov, *Some inequalities for the largest eigenvalue of a graph*,
  Combin. Probab. Comput. 11 (2002), 179–189.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- The adjacency form is symmetric. -/
private theorem dotProduct_mulVec_adjMatrix_comm (u w : V → ℝ) :
    u ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = w ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix, dotProduct_comm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The clique number of a graph on a nonempty vertex type is positive. -/
private theorem one_le_cliqueNum [Finite V] [Nonempty V] : 1 ≤ G.cliqueNum := by
  obtain ⟨a⟩ := ‹Nonempty V›
  have h : G.IsClique (({a} : Finset V) : Set V) := by simp
  simpa using h.card_le_cliqueNum

omit [DecidableEq V] in
/-- If the support of `v` is a clique, then `vᵀ A v = (∑ v)² - ∑ v²`. -/
theorem dotProduct_mulVec_adjMatrix_of_isClique_support {v : V → ℝ}
    (hv : G.IsClique (Function.support v)) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = (∑ x, v x) ^ 2 - ∑ x, v x ^ 2 := by
  classical
  have key (x y : V) :
      v x * (G.adjMatrix ℝ x y * v y) = v x * v y - if x = y then v x * v y else 0 := by
    by_cases hxy : x = y
    · subst hxy
      simp
    by_cases hx : v x = 0
    · simp [hx]
    by_cases hy : v y = 0
    · simp [hy]
    simp [adjMatrix_apply, hv (Function.mem_support.2 hx) (Function.mem_support.2 hy) hxy, hxy]
  have h : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = ∑ x, ∑ y, v x * v y - ∑ x, v x * v x := by
    simp only [dotProduct, mulVec, mul_sum, key, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [h]
  simp only [sq, sum_mul_sum]

/-- If `i` and `j` are not adjacent, the adjacency form is affine along `e_i - e_j`. -/
private theorem dotProduct_mulVec_adjMatrix_add_smul_single_sub_single {i j : V}
    (hij : ¬G.Adj i j) (v : V → ℝ) (c : ℝ) :
    (v + c • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ (v + c • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)))) =
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) +
        2 * c * ((G.adjMatrix ℝ *ᵥ v) i - (G.adjMatrix ℝ *ᵥ v) j) := by
  obtain ⟨d, hd⟩ : ∃ d : V → ℝ, d = Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) := ⟨_, rfl⟩
  rw [← hd]
  have hdot (u : V → ℝ) : d ⬝ᵥ u = u i - u j := by simp [hd, sub_dotProduct]
  have hji : ¬G.Adj j i := fun h => hij h.symm
  have hdd : d ⬝ᵥ (G.adjMatrix ℝ *ᵥ d) = 0 := by
    rw [hdot]
    simp only [mulVec, dotProduct_comm _ d, hdot]
    simp [adjMatrix_apply, hij, hji]
  have e : (v + c • d) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (v + c • d)) =
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) + c * (v ⬝ᵥ (G.adjMatrix ℝ *ᵥ d)) +
        c * (d ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) + c * c * (d ⬝ᵥ (G.adjMatrix ℝ *ᵥ d)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [e, G.dotProduct_mulVec_adjMatrix_comm v d, hdd, hdot]
  ring

omit [DecidableEq V] in
/-- The Motzkin–Straus inequality for a vector whose support is a clique. -/
private theorem dotProduct_mulVec_adjMatrix_le_of_isClique_support [Nonempty V] {v : V → ℝ}
    (hc : G.IsClique (Function.support v)) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, v x) ^ 2 := by
  have hω : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.2 G.one_le_cliqueNum
  obtain ⟨s, hs⟩ : ∃ s : Finset V, s = ({x | v x ≠ 0} : Finset V) := ⟨_, rfl⟩
  have hmem (x : V) : x ∈ s ↔ v x ≠ 0 := by simp [hs]
  have hcs : G.IsClique (s : Set V) := fun a ha b hb hab =>
    hc ((hmem a).1 ha) ((hmem b).1 hb) hab
  have hzero (x : V) (hx : x ∉ s) : v x = 0 := by_contra fun h => hx ((hmem x).2 h)
  have hsum : ∑ x ∈ s, v x = ∑ x, v x := sum_subset (subset_univ _) fun x _ hx => hzero x hx
  have hsq : ∑ x ∈ s, v x ^ 2 = ∑ x, v x ^ 2 :=
    sum_subset (subset_univ _) fun x _ hx => by rw [hzero x hx]; norm_num
  have hcard : (#s : ℝ) ≤ G.cliqueNum := by exact_mod_cast hcs.card_le_cliqueNum
  have hCS : (∑ x ∈ s, v x) ^ 2 ≤ #s * ∑ x ∈ s, v x ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsum, hsq] at hCS
  have hQ : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun x _ => sq_nonneg _
  have h1 : (∑ x, v x) ^ 2 ≤ G.cliqueNum * ∑ x, v x ^ 2 :=
    hCS.trans (mul_le_mul_of_nonneg_right hcard hQ)
  have h2 : (∑ x, v x) ^ 2 / G.cliqueNum ≤ ∑ x, v x ^ 2 := by
    rw [div_le_iff₀ hω]
    linarith
  have h3 : (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, v x) ^ 2 =
      (∑ x, v x) ^ 2 - (∑ x, v x) ^ 2 / G.cliqueNum := by ring
  rw [G.dotProduct_mulVec_adjMatrix_of_isClique_support hc]
  linarith

omit [DecidableEq V] in
/-- If the support of a nonnegative `v` is not a clique, then some nonnegative `w` with the same
entry sum and a strictly smaller support has `vᵀ A v ≤ wᵀ A w`. -/
private theorem exists_card_support_lt_of_not_isClique_support {v : V → ℝ} (hv : 0 ≤ v)
    (hc : ¬G.IsClique (Function.support v)) :
    ∃ w : V → ℝ, 0 ≤ w ∧ ∑ x, w x = ∑ x, v x ∧ #{x | w x ≠ 0} < #{x | v x ≠ 0} ∧
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
  classical
  have hv' : ∀ x, 0 ≤ v x := fun x => hv x
  have hex : ∃ i ∈ Function.support v, ∃ j ∈ Function.support v, i ≠ j ∧ ¬G.Adj i j := by
    by_contra h
    push Not at h
    exact hc fun i hi j hj hij => h i hi j hj hij
  obtain ⟨i, hi, j, hj, hne, hadj⟩ := hex
  wlog hle : (G.adjMatrix ℝ *ᵥ v) j ≤ (G.adjMatrix ℝ *ᵥ v) i generalizing i j
  · exact this j hj i hi hne.symm (fun h => hadj h.symm) (not_le.1 hle).le
  have hi' : v i ≠ 0 := hi
  have hj' : v j ≠ 0 := hj
  obtain ⟨w, hw⟩ :
      ∃ w : V → ℝ, w = v + v j • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) := ⟨_, rfl⟩
  have hwx (x : V) :
      w x = v x + v j * ((if x = i then 1 else 0) - if x = j then 1 else 0) := by
    simp [hw, Pi.single_apply]
  have hwj : w j = 0 := by simp [hwx, hne.symm]
  have hwi : w i = v i + v j := by simp [hwx, hne]
  have hwo (x : V) (h1 : x ≠ i) (h2 : x ≠ j) : w x = v x := by simp [hwx, h1, h2]
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    by_cases h1 : x = i
    · rw [h1, hwi]
      exact add_nonneg (hv' i) (hv' j)
    by_cases h2 : x = j
    · simp [h2, hwj]
    · rw [hwo x h1 h2]
      exact hv' x
  have hsumw : ∑ x, w x = ∑ x, v x := by
    simp only [hwx, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, sub_self, mul_zero, add_zero]
  have hsub : ({x | w x ≠ 0} : Finset V) ⊆ ({x | v x ≠ 0} : Finset V) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro hvx
    by_cases h1 : x = i
    · rw [h1] at hvx
      exact hi' hvx
    by_cases h2 : x = j
    · rw [h2] at hx
      exact hx hwj
    · rw [hwo x h1 h2] at hx
      exact hx hvx
  have hq := G.dotProduct_mulVec_adjMatrix_add_smul_single_sub_single hadj v (v j)
  rw [← hw] at hq
  have hpos := mul_nonneg (hv' j) (sub_nonneg.2 hle)
  refine ⟨w, fun x => hw0 x, hsumw,
    card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨j, by simp [hj'], by simp [hwj]⟩), ?_⟩
  rw [hq]
  linarith

omit [DecidableEq V] in
/-- **The Motzkin–Straus inequality.** With `ω` the clique number, each entrywise nonnegative
`v` has `vᵀ A v ≤ (1 - 1/ω) (∑ v)²`. -/
theorem dotProduct_mulVec_adjMatrix_le_of_nonneg [Nonempty V] (v : V → ℝ) (hv : 0 ≤ v) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, v x) ^ 2 := by
  induction hn : #{x | v x ≠ 0} using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hc : G.IsClique (Function.support v)
  · exact G.dotProduct_mulVec_adjMatrix_le_of_isClique_support hc
  · obtain ⟨w, hw0, hsum, hlt, hle⟩ := G.exists_card_support_lt_of_not_isClique_support hv hc
    calc v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := hle
      _ ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, w x) ^ 2 := ih _ (lt_of_lt_of_eq hlt hn) w hw0 rfl
      _ = (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, v x) ^ 2 := by rw [hsum]

omit [DecidableEq V] in
/-- Equality in the Motzkin–Straus inequality holds for the uniform distribution on a largest
clique: some entrywise nonnegative `v` with `∑ v = 1` has `vᵀ A v = 1 - 1/ω`. -/
theorem exists_dotProduct_mulVec_adjMatrix_eq_cliqueNum [Nonempty V] :
    ∃ v : V → ℝ, 0 ≤ v ∧ ∑ x, v x = 1 ∧
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 1 - 1 / (G.cliqueNum : ℝ) := by
  classical
  have hω : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.2 G.one_le_cliqueNum
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨u, hu⟩ : ∃ u : V → ℝ, ∀ x, u x = if x ∈ s then 1 / (G.cliqueNum : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∑ x, u x = 1 := by
    simp only [hu]
    rw [sum_ite_mem, univ_inter, sum_const, hs.card_eq, nsmul_eq_mul, mul_one_div_cancel hω.ne']
  have h2 : ∑ x, u x ^ 2 = 1 / (G.cliqueNum : ℝ) := by
    have hpow (x : V) : u x ^ 2 = if x ∈ s then (1 / (G.cliqueNum : ℝ)) ^ 2 else 0 := by
      rw [hu]
      split_ifs <;> simp
    simp only [hpow]
    rw [sum_ite_mem, univ_inter, sum_const, hs.card_eq, nsmul_eq_mul, one_div, sq,
      mul_inv_cancel_left₀ hω.ne']
  have hsupp : Function.support u ⊆ (s : Set V) := by
    intro x hx
    by_contra h
    exact Function.mem_support.1 hx (by simp [hu, show x ∉ s from h])
  refine ⟨u, fun x => ?_, h1, ?_⟩
  · rw [hu]
    have := one_div_pos.2 hω
    split_ifs
    · exact this.le
    · exact le_rfl
  · rw [G.dotProduct_mulVec_adjMatrix_of_isClique_support (hs.isClique.subset hsupp), h1, h2,
      one_pow]

omit [DecidableEq V] in
/-- **The Motzkin–Straus inequality.** With `ω` the clique number, every nonnegative `v` has
`vᵀ A v ≤ (1 - 1/ω) (∑ v)²`, and equality holds for some nonnegative `v` with `∑ v = 1`. -/
theorem dotProduct_mulVec_adjMatrix_le_cliqueNum [Nonempty V] :
    (∀ v : V → ℝ, 0 ≤ v →
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, v x) ^ 2) ∧
    ∃ v : V → ℝ, 0 ≤ v ∧ ∑ x, v x = 1 ∧
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = 1 - 1 / (G.cliqueNum : ℝ) :=
  ⟨G.dotProduct_mulVec_adjMatrix_le_of_nonneg, G.exists_dotProduct_mulVec_adjMatrix_eq_cliqueNum⟩

/-- A unit vector at which the adjacency form takes the value `θ₁`. -/
private theorem exists_dotProduct_self_eq_one_and_eq_largestEigenvalue [Nonempty V] :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.largestEigenvalue := by
  obtain ⟨x, hx1, hx⟩ :=
    G.exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul ⟨0, Fintype.card_pos⟩
  exact ⟨x, hx1, by rw [hx, dotProduct_smul, hx1, smul_eq_mul, mul_one, largestEigenvalue_def]⟩

/-- **Wilf's bound.** With `ω` the clique number and `n` the number of vertices,
`θ₁ ≤ (1 - 1/ω) n`. -/
theorem largestEigenvalue_le_one_sub_mul_card [Nonempty V] :
    G.largestEigenvalue ≤ (1 - 1 / (G.cliqueNum : ℝ)) * Fintype.card V := by
  have hω : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.2 G.one_le_cliqueNum
  have hc : 0 ≤ 1 - 1 / (G.cliqueNum : ℝ) :=
    sub_nonneg.2 ((div_le_one hω).2 (by exact_mod_cast G.one_le_cliqueNum))
  obtain ⟨x, hx1, hθ⟩ := G.exists_dotProduct_self_eq_one_and_eq_largestEigenvalue
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ i, y i = |x i| := ⟨_, fun _ => rfl⟩
  have hy0 : 0 ≤ y := fun i => by
    rw [hy]
    exact abs_nonneg _
  have hxy : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, mulVec, mul_sum, hy]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have ha : 0 ≤ G.adjMatrix ℝ i j := by
      rw [adjMatrix_apply]
      split_ifs <;> norm_num
    calc x i * (G.adjMatrix ℝ i j * x j) = G.adjMatrix ℝ i j * (x i * x j) := by ring
      _ ≤ G.adjMatrix ℝ i j * |x i * x j| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
      _ = |x i| * (G.adjMatrix ℝ i j * |x j|) := by
          rw [abs_mul]
          ring
  have hsq : ∑ i, y i ^ 2 = 1 := by
    rw [← hx1]
    simp only [dotProduct, hy, sq, abs_mul_abs_self]
  have hCS : (∑ i, y i) ^ 2 ≤ #(univ : Finset V) * ∑ i, y i ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsq, mul_one, card_univ] at hCS
  calc G.largestEigenvalue = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := hθ.symm
    _ ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := hxy
    _ ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (∑ i, y i) ^ 2 :=
        G.dotProduct_mulVec_adjMatrix_le_of_nonneg y hy0
    _ ≤ (1 - 1 / (G.cliqueNum : ℝ)) * Fintype.card V := mul_le_mul_of_nonneg_left hCS hc

/-- **Nikiforov's bound.** With `ω` the clique number and `m` the number of edges,
`θ₁² ≤ 2 (1 - 1/ω) m`. -/
theorem largestEigenvalue_sq_le_one_sub_mul_card_edgeFinset [Nonempty V] :
    G.largestEigenvalue ^ 2 ≤ 2 * (1 - 1 / (G.cliqueNum : ℝ)) * #G.edgeFinset := by
  obtain ⟨x, hx1, hθ⟩ := G.exists_dotProduct_self_eq_one_and_eq_largestEigenvalue
  obtain ⟨z, hz⟩ : ∃ z : V → ℝ, ∀ i, z i = x i ^ 2 := ⟨_, fun _ => rfl⟩
  have hz0 : 0 ≤ z := fun i => by
    rw [hz]
    exact sq_nonneg _
  have hzsum : ∑ i, z i = 1 := by
    rw [← hx1]
    simp only [hz, dotProduct, sq]
  have hzMS := G.dotProduct_mulVec_adjMatrix_le_of_nonneg z hz0
  rw [hzsum, one_pow, mul_one] at hzMS
  have hA (i j : V) : G.adjMatrix ℝ i j * G.adjMatrix ℝ i j = G.adjMatrix ℝ i j := by
    rw [adjMatrix_apply]
    split_ifs <;> norm_num
  have hdeg (i : V) : ∑ j, G.adjMatrix ℝ i j = G.degree i := by
    simp only [adjMatrix_apply, sum_boole, ← card_neighborFinset_eq_degree,
      neighborFinset_eq_filter]
  have e1 : ∑ p : V × V, G.adjMatrix ℝ p.1 p.2 * (G.adjMatrix ℝ p.1 p.2 * (x p.1 * x p.2)) =
      G.largestEigenvalue := by
    rw [← hθ]
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    linear_combination (x i * x j) * hA i j
  have e2 : ∑ p : V × V, G.adjMatrix ℝ p.1 p.2 ^ 2 = 2 * (#G.edgeFinset : ℝ) := by
    simp only [Fintype.sum_prod_type, sq, hA, hdeg]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have e3 : ∑ p : V × V, (G.adjMatrix ℝ p.1 p.2 * (x p.1 * x p.2)) ^ 2 =
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, mul_sum, hz]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    linear_combination (x i ^ 2 * x j ^ 2) * hA i j
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun p => G.adjMatrix ℝ p.1 p.2) (fun p => G.adjMatrix ℝ p.1 p.2 * (x p.1 * x p.2))
  simp only [e1, e2, e3] at hCS
  calc G.largestEigenvalue ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) * (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z)) := hCS
    _ ≤ 2 * (#G.edgeFinset : ℝ) * (1 - 1 / (G.cliqueNum : ℝ)) :=
        mul_le_mul_of_nonneg_left hzMS (by positivity)
    _ = 2 * (1 - 1 / (G.cliqueNum : ℝ)) * #G.edgeFinset := by ring

/-- **Wilf's and Nikiforov's bounds.** With `ω` the clique number,
`θ₁ ≤ (1 - 1/ω) n` and `θ₁² ≤ 2 (1 - 1/ω) m`. -/
theorem largestEigenvalue_le_cliqueNum [Nonempty V] :
    largestEigenvalue G ≤ (1 - 1 / (G.cliqueNum : ℝ)) * Fintype.card V ∧
      largestEigenvalue G ^ 2 ≤
        2 * (1 - 1 / (G.cliqueNum : ℝ)) * G.edgeFinset.card :=
  ⟨G.largestEigenvalue_le_one_sub_mul_card,
    G.largestEigenvalue_sq_le_one_sub_mul_card_edgeFinset⟩

end SimpleGraph
