/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import TauCeti.Algebra.Order.Chebyshev
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Weighted
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.QuadraticForm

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
Cauchy-Schwarz over the edges gives
`θ₁² = 4 (∑_{ij ∈ E} x_i x_j)² ≤ 4m ∑_{ij ∈ E} x_i² x_j²`, and twice the last sum is the form at
the vector `x²`, which has entry sum `1`.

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
/-- If the support of `v` is a clique, then `vᵀ A v = (∑ v)² - ∑ v²`. -/
theorem dotProduct_mulVec_adjMatrix_of_isClique_support {v : V → ℝ}
    (hv : G.IsClique (Function.support v)) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = (∑ x, v x) ^ 2 - ∑ x, v x ^ 2 := by
  classical
  have h := (isWeightedAdjMatrix_adjMatrix Gᶜ).dotProduct_mulVec_eq_zero_of_isIndepSet
    ((isIndepSet_compl G).2 hv) fun x hx ↦ Function.notMem_support.mp hx
  rw [adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix, sub_mulVec, sub_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_sub] at h
  have h1 : v ⬝ᵥ (of (1 : V → V → ℝ) *ᵥ v) = (∑ x, v x) ^ 2 := by
    simp [dotProduct, mulVec, sq, sum_mul]
  have h2 : v ⬝ᵥ v = ∑ x, v x ^ 2 := by simp [dotProduct, sq]
  linarith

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
  rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_add_smul v d c, hdd, hdot]
  ring

omit [DecidableEq V] in
/-- The Motzkin–Straus inequality for a vector whose support is a clique. -/
private theorem dotProduct_mulVec_adjMatrix_le_of_isClique_support [Nonempty V] {v : V → ℝ}
    (hc : G.IsClique (Function.support v)) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ (1 - 1 / (G.cliqueNum : ℝ)) * (∑ x, v x) ^ 2 := by
  have hω : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.2 G.cliqueNum_ne_zero_of_finite.pos
  have hcs : G.IsClique (({x | v x ≠ 0} : Finset V) : Set V) := fun a ha b hb hab ↦
    hc (by simpa using ha) (by simpa using hb) hab
  have h1 : (∑ x, v x) ^ 2 ≤ G.cliqueNum * ∑ x, v x ^ 2 :=
    (TauCeti.sq_sum_le_card_filter_ne_zero_mul_sum_sq univ v).trans <|
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcs.card_le_cliqueNum)
        (sum_nonneg fun x _ ↦ sq_nonneg (v x))
  rw [G.dotProduct_mulVec_adjMatrix_of_isClique_support hc, sub_mul, one_mul, one_div,
    inv_mul_eq_div]
  exact sub_le_sub_left ((div_le_iff₀' hω).2 h1) _

omit [DecidableEq V] in
/-- If the support of a nonnegative `v` is not a clique, then some nonnegative `w` with the same
entry sum and a strictly smaller support has `vᵀ A v ≤ wᵀ A w`. -/
private theorem exists_card_support_lt_of_not_isClique_support {v : V → ℝ} (hv : 0 ≤ v)
    (hc : ¬G.IsClique (Function.support v)) :
    ∃ w : V → ℝ, 0 ≤ w ∧ ∑ x, w x = ∑ x, v x ∧ #{x | w x ≠ 0} < #{x | v x ≠ 0} ∧
      v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
  classical
  have hv' : ∀ x, 0 ≤ v x := fun x => hv x
  obtain ⟨i, hi, j, hj, hne, hadj⟩ : ∃ i ∈ Function.support v, ∃ j ∈ Function.support v,
      i ≠ j ∧ ¬G.Adj i j := by
    obtain ⟨a, b, hab, hadj⟩ := (not_isClique_iff G).mp hc
    exact ⟨a, a.property, b, b.property, Subtype.val_injective.ne hab, hadj⟩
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
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hu (x : V) :
      s.centroidWeightsIndicator ℝ x = if x ∈ s then (G.cliqueNum : ℝ)⁻¹ else 0 := by
    simp [centroidWeightsIndicator_def, Set.indicator_apply, centroidWeights_apply, hs.card_eq]
  have h1 : ∑ x, s.centroidWeightsIndicator ℝ x = 1 :=
    s.sum_centroidWeightsIndicator_eq_one_of_card_ne_zero ℝ
      (hs.card_eq.trans_ne G.cliqueNum_ne_zero_of_finite)
  have h2 (x : V) : s.centroidWeightsIndicator ℝ x ^ 2 =
      s.centroidWeightsIndicator ℝ x * (G.cliqueNum : ℝ)⁻¹ := by
    rw [hu]
    split_ifs <;> simp [sq]
  have hsupp : Function.support (s.centroidWeightsIndicator ℝ) ⊆ (s : Set V) := by
    rw [centroidWeightsIndicator_def]
    exact Set.support_indicator_subset
  refine ⟨s.centroidWeightsIndicator ℝ, fun x ↦ ?_, h1, ?_⟩
  · rw [hu]
    split_ifs
    exacts [inv_nonneg.2 (Nat.cast_nonneg _), le_rfl]
  · rw [G.dotProduct_mulVec_adjMatrix_of_isClique_support (hs.isClique.subset hsupp), h1]
    simp only [h2, ← sum_mul, h1, one_pow, one_mul, one_div]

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
  have hω : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.2 G.cliqueNum_ne_zero_of_finite.pos
  have hc : 0 ≤ 1 - 1 / (G.cliqueNum : ℝ) := sub_nonneg.2 <| (div_le_one hω).2 <|
    Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 G.cliqueNum_ne_zero_of_finite)
  obtain ⟨x, hx1, hθ⟩ := G.exists_dotProduct_self_eq_one_and_eq_largestEigenvalue
  let y : V → ℝ := fun i ↦ |x i|
  have hy0 : 0 ≤ y := fun i ↦ abs_nonneg (x i)
  have hxy : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) :=
    (le_abs_self _).trans <| (G.adjMatrix ℝ).abs_dotProduct_mulVec_le_of_abs_le
      (B := G.adjMatrix ℝ) (fun i j ↦ (abs_of_nonneg (G.adjMatrix_apply_nonneg i j)).le) x x
  have hsq : ∑ i, y i ^ 2 = 1 := by
    rw [← hx1]
    simp only [dotProduct, y, sq, abs_mul_abs_self]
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
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩
  -- `θ₁ = 2 ∑_{ab ∈ E} x_a x_b`, and the form at `x²` is `2 ∑_{ab ∈ E} (x_a x_b)²`.
  have hθf : G.largestEigenvalue = 2 * ∑ e ∈ G.edgeFinset, f e :=
    hθ.symm.trans (G.dotProduct_mulVec_adjMatrix_self x)
  have hzf : (fun i ↦ x i ^ 2) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun i ↦ x i ^ 2) =
      2 * ∑ e ∈ G.edgeFinset, f e ^ 2 := by
    rw [G.dotProduct_mulVec_adjMatrix_self]
    refine congrArg (2 * ·) (sum_congr rfl fun e _ ↦ ?_)
    induction e using Sym2.ind with | _ a b => simp [f, mul_pow]
  have hzsum : ∑ i, x i ^ 2 = 1 := by
    rw [← hx1]
    simp only [dotProduct, sq]
  have hzMS : 2 * ∑ e ∈ G.edgeFinset, f e ^ 2 ≤ 1 - 1 / (G.cliqueNum : ℝ) := by
    simpa only [hzsum, one_pow, mul_one, hzf] using
      G.dotProduct_mulVec_adjMatrix_le_of_nonneg (fun i ↦ x i ^ 2) fun i ↦ sq_nonneg (x i)
  have hCS : (∑ e ∈ G.edgeFinset, f e) ^ 2 ≤ #G.edgeFinset * ∑ e ∈ G.edgeFinset, f e ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc G.largestEigenvalue ^ 2 = 4 * (∑ e ∈ G.edgeFinset, f e) ^ 2 := by
        rw [hθf]
        ring
    _ ≤ 4 * (#G.edgeFinset * ∑ e ∈ G.edgeFinset, f e ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by norm_num)
    _ = 2 * (#G.edgeFinset : ℝ) * (2 * ∑ e ∈ G.edgeFinset, f e ^ 2) := by ring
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
