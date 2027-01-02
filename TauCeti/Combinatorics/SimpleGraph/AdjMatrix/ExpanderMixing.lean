/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Density
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Data.Matrix.DotProduct

/-!
# The expander mixing lemma

Let `G` be a `d`-regular graph on `n` vertices with sorted adjacency eigenvalues
`θ₁ ≥ θ₂ ≥ ⋯ ≥ θₙ` (`SimpleGraph.adjEigenvalues`), and let `β` bound `|θᵢ|` for every `i ≥ 2`.
For sets `S`, `T` of `s` and `t` vertices, the number `e(S, T)` of ordered adjacent pairs in
`S × T` (the cardinality of `SimpleGraph.interedges`) satisfies the **expander mixing lemma**

  `|e(S, T) - d s t / n| ≤ β √(s t (1 - s/n) (1 - t/n))`.

So a regular graph whose nontrivial eigenvalues are small distributes its edges between any two
sets of vertices almost as a random graph of the same density does. The hypothesis bounds the
eigenvalues by their index in the sorted list, not by their value: in a disconnected regular graph
the degree occurs again at index `1`, and `β` must then be at least `d`.

The proof writes `e(S, T)` as the adjacency bilinear form at the indicator vectors of `S` and `T`.
Subtracting their means leaves vectors `x`, `y` with zero sum and contributes `d s t / n`. Since
the constant vectors are eigenvectors for the largest eigenvalue `d`, the adjacency quadratic form
on vectors with zero sum lies between `θₙ ‖z‖²` and `θ₂ ‖z‖²`, and polarisation turns this into
`|xᵀ A y| ≤ β ‖x‖ ‖y‖`.

The bound is attained for `S = T` by every independent set `S` with `s (d + β) = n β`. For
`β = -θₙ` this is the case of equality in Hoffman's ratio bound.

## Main results

* `SimpleGraph.indicator_one_dotProduct_mulVec_adjMatrix_indicator_one`: `𝟙_Sᵀ A 𝟙_T = e(S, T)`.
* `SimpleGraph.dotProduct_mulVec_adjMatrix_le_secondAdjEigenvalue_mul`: in a regular graph,
  `xᵀ A x ≤ θ₂ ‖x‖²` for every `x` with zero sum.
* `SimpleGraph.abs_dotProduct_mulVec_adjMatrix_le`: in a regular graph,
  `|xᵀ A y| ≤ β ‖x‖ ‖y‖` for `x`, `y` with zero sum.
* `SimpleGraph.abs_card_interedges_sub_le`: the expander mixing lemma.
* `SimpleGraph.abs_card_interedges_sub_le_sqrt`: its simplified form
  `|e(S, T) - d s t / n| ≤ β √(s t)` for `β ≥ 0`.
* `SimpleGraph.IsIndepSet.abs_card_interedges_self_sub_eq`: an independent set `S` with
  `s (d + β) = n β` attains the expander mixing lemma for `S = T`.

## References

* N. Alon and F. R. K. Chung, *Explicit construction of linear sized tolerant networks*,
  Discrete Mathematics 72 (1988), 15–19.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 4.3.2, pp. 68–69.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
variable (G) in
/-- The adjacency bilinear form at the indicator vectors of `S` and `T` counts the ordered
adjacent pairs `e(S, T)` in `S × T`. -/
theorem indicator_one_dotProduct_mulVec_adjMatrix_indicator_one {R : Type*} [NonAssocSemiring R]
    (S T : Finset V) :
    (S : Set V).indicator 1 ⬝ᵥ (G.adjMatrix R *ᵥ (T : Set V).indicator 1) =
      (#(G.interedges S T) : R) := by
  classical
  rw [indicator_one_dotProduct, card_interedges_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [adjMatrix_mulVec_apply, Set.indicator_apply, Pi.one_apply, sum_boole]
  congr 2
  ext y
  simp [and_comm]

/-- **The Rayleigh bound by `θ₂` on vectors with zero sum.** In a `d`-regular graph the constant
vectors are eigenvectors for the largest adjacency eigenvalue `d`, so every vector `x` with zero
sum satisfies `xᵀ A x ≤ θ₂ ‖x‖²`, where `θ₂` is `SimpleGraph.secondAdjEigenvalue`. -/
theorem dotProduct_mulVec_adjMatrix_le_secondAdjEigenvalue_mul {d : ℕ}
    (hd : G.IsRegularOfDegree d) {x : V → ℝ} (hx : ∑ v, x v = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ G.secondAdjEigenvalue * (x ⬝ᵥ x) := by
  by_cases h2 : 2 ≤ Fintype.card V
  · -- `L = d I - A`, and `a(G) = ν_{n-1} = d - θ₂` bounds `xᵀ L x` below on vectors with zero sum.
    have h := G.algebraicConnectivity_mul_dotProduct_self_le hx
    have hrev : (⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V)).rev = ⟨1, h2⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hL : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = d * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [hd.lapMatrix_eq ℝ, sub_mulVec, natCast_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [G.algebraicConnectivity_of_two_le h2, (hd.lapEigenvalues_eq G _).1, hrev, hL] at h
    rw [G.secondAdjEigenvalue_eq h2]
    linarith
  · simp [show x = 0 from funext fun v ↦
      eq_of_card_le_one_of_sum_eq (card_univ.trans_le (by omega)) hx v (mem_univ v)]

/-- **The adjacency bilinear form on vectors with zero sum.** In a `d`-regular graph whose
adjacency eigenvalues `θᵢ` with `i ≥ 2` all satisfy `|θᵢ| ≤ β`, any two vectors `x`, `y` with
zero sum satisfy `|xᵀ A y| ≤ β ‖x‖ ‖y‖`. -/
theorem abs_dotProduct_mulVec_adjMatrix_le {d : ℕ} (hd : G.IsRegularOfDegree d) {β : ℝ}
    (hβ : ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → |G.adjEigenvalues i| ≤ β) {x y : V → ℝ}
    (hx : ∑ v, x v = 0) (hy : ∑ v, y v = 0) :
    |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)| ≤ β * √((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  by_cases h2 : 2 ≤ Fintype.card V
  swap
  · simp [show x = 0 from funext fun v ↦
      eq_of_card_le_one_of_sum_eq (card_univ.trans_le (by omega)) hx v (mem_univ v)]
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ ⟨1, h2⟩ one_ne_zero)
  have hnorm (z : V → ℝ) : 0 ≤ z ⬝ᵥ z := by
    simpa only [star_trivial] using dotProduct_star_self_nonneg z
  -- On vectors with zero sum the quadratic form lies between `-β ‖z‖²` and `β ‖z‖²`.
  have hupper {z : V → ℝ} (hz : ∑ v, z v = 0) :
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ β * (z ⬝ᵥ z) := by
    refine (dotProduct_mulVec_adjMatrix_le_secondAdjEigenvalue_mul hd hz).trans
      (mul_le_mul_of_nonneg_right ?_ (hnorm z))
    rw [G.secondAdjEigenvalue_eq h2]
    exact (le_abs_self _).trans (hβ _ one_ne_zero)
  have hlower (z : V → ℝ) : -β * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hnorm z)) (G.le_dotProduct_mulVec_adjMatrix z)
    rw [smallestEigenvalue_def]
    exact neg_le_of_abs_le (hβ _ (by simp only; omega))
  -- Polarisation at `r x + y` and `r x - y` gives a quadratic in `r` that is nonnegative.
  have hsymm : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) :=
    (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm
  have key (r : ℝ) : 0 ≤ β * (x ⬝ᵥ x) * (r * r) + -2 * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) * r +
      β * (y ⬝ᵥ y) := by
    have h₁ := hupper (z := r • x + y) (by simp [sum_add_distrib, ← mul_sum, hx, hy])
    have h₂ := hlower (r • x - y)
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm,
      dotProduct_comm y x] at h₁ h₂
    linear_combination (h₁ + h₂) / 2
  have hdisc := discrim_le_zero key
  rw [discrim] at hdisc
  rw [← Real.sqrt_sq hβ0, ← Real.sqrt_mul (sq_nonneg β)]
  exact Real.abs_le_sqrt (by linear_combination hdisc / 4)

/-- **The expander mixing lemma** (Alon–Chung). Let `G` be a `d`-regular graph on `n` vertices
whose adjacency eigenvalues `θᵢ` with `i ≥ 2` all satisfy `|θᵢ| ≤ β`. For sets `S`, `T` of `s`
and `t` vertices, the number `e(S, T)` of ordered adjacent pairs in `S × T` satisfies
`|e(S, T) - d s t / n| ≤ β √(s t (1 - s/n) (1 - t/n))` (Brouwer–Haemers, Proposition 4.3.2). -/
theorem abs_card_interedges_sub_le {d : ℕ} (hd : G.IsRegularOfDegree d) {β : ℝ}
    (hβ : ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → |G.adjEigenvalues i| ≤ β)
    (S T : Finset V) :
    |(#(G.interedges S T) : ℝ) - d * #S * #T / Fintype.card V| ≤
      β * √(#S * #T * (1 - #S / Fintype.card V) * (1 - #T / Fintype.card V)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [eq_empty_of_isEmpty S, eq_empty_of_isEmpty T]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Subtract from the indicator vector of `U` its mean `|U| / n`.
  set c : Finset V → V → ℝ := fun U ↦
    (U : Set V).indicator 1 - ((#U : ℝ) / Fintype.card V) • (1 : V → ℝ) with hc
  have hsum (U : Finset V) : ∑ v, c U v = 0 := by
    rw [← dotProduct_one, hc]
    simp only [sub_dotProduct, smul_dotProduct, indicator_one_dotProduct_one, one_dotProduct_one,
      smul_eq_mul]
    field_simp
    ring
  have h1U (U : Finset V) : (1 : V → ℝ) ⬝ᵥ (U : Set V).indicator 1 = #U := by
    rw [dotProduct_comm, indicator_one_dotProduct_one]
  have hnorm (U : Finset V) : c U ⬝ᵥ c U = #U * (1 - #U / Fintype.card V) := by
    rw [hc]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      indicator_one_dotProduct_self, indicator_one_dotProduct_one, h1U, one_dotProduct_one,
      smul_eq_mul]
    field_simp
    ring
  -- `A 𝟙 = d 𝟙`, so the means contribute `d s t / n` and the rest is `c Sᵀ A c T`.
  have hA1 : G.adjMatrix ℝ *ᵥ 1 = (d : ℝ) • 1 := hd.adjMatrix_mulVec_one
  have h1A (U : Finset V) :
      (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (U : Set V).indicator 1) = d * #U := by
    rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hA1, dotProduct_smul,
      indicator_one_dotProduct_one, smul_eq_mul]
  have he : (#(G.interedges S T) : ℝ) - d * #S * #T / Fintype.card V =
      c S ⬝ᵥ (G.adjMatrix ℝ *ᵥ c T) := by
    rw [hc]
    simp only [mulVec_sub, mulVec_smul, hA1, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, indicator_one_dotProduct_mulVec_adjMatrix_indicator_one,
      indicator_one_dotProduct_one, one_dotProduct_one, h1A, smul_eq_mul]
    field_simp
    ring
  rw [he]
  refine (abs_dotProduct_mulVec_adjMatrix_le hd hβ (hsum S) (hsum T)).trans_eq ?_
  rw [hnorm S, hnorm T]
  congr 2
  ring

/-- **The expander mixing lemma, simplified form.** Let `G` be a `d`-regular graph on `n`
vertices whose adjacency eigenvalues `θᵢ` with `i ≥ 2` all satisfy `|θᵢ| ≤ β`, where `β ≥ 0`.
For sets `S`, `T` of `s` and `t` vertices, the number `e(S, T)` of ordered adjacent pairs in
`S × T` satisfies `|e(S, T) - d s t / n| ≤ β √(s t)`. -/
theorem abs_card_interedges_sub_le_sqrt {d : ℕ} (hd : G.IsRegularOfDegree d) {β : ℝ}
    (hβ : ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → |G.adjEigenvalues i| ≤ β) (hβ0 : 0 ≤ β)
    (S T : Finset V) :
    |(#(G.interedges S T) : ℝ) - d * #S * #T / Fintype.card V| ≤ β * √(#S * #T) := by
  refine (abs_card_interedges_sub_le hd hβ S T).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hβ0)
  -- Both factors `1 - |U|/n` lie in `[0, 1]`.
  have h0 (U : Finset V) : 0 ≤ 1 - (#U : ℝ) / Fintype.card V :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast card_le_univ U) (Nat.cast_nonneg _))
  have h1 (U : Finset V) : 1 - (#U : ℝ) / Fintype.card V ≤ 1 := sub_le_self _ (by positivity)
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (h0 S)) (h1 T)).trans
    (mul_le_of_le_one_right (by positivity) (h1 S))

omit [DecidableEq V] in
/-- **Independent sets that attain the expander mixing lemma.** Let `S` be an independent set of `s`
vertices in a graph on `n` vertices, and let `d ≥ 0` and `β` satisfy `s (d + β) = n β`. Then the
bound of `SimpleGraph.abs_card_interedges_sub_le` is an equality for `S = T`. In a `d`-regular graph
with `β = -θₙ`, the condition is equality in Hoffman's ratio bound `s (d - θₙ) ≤ n (-θₙ)`; the
statement itself does not need regularity. -/
theorem IsIndepSet.abs_card_interedges_self_sub_eq {S : Finset V} (hS : G.IsIndepSet S) {d β : ℝ}
    (hd : 0 ≤ d) (h : #S * (d + β) = Fintype.card V * β) :
    |(#(G.interedges S S) : ℝ) - d * #S * #S / Fintype.card V| =
      β * √(#S * #S * (1 - #S / Fintype.card V) * (1 - #S / Fintype.card V)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [eq_empty_of_isEmpty S]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : 0 ≤ 1 - (#S : ℝ) / Fintype.card V :=
    sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast card_le_univ S) (Nat.cast_nonneg _))
  have hsqrt : √(#S * #S * (1 - #S / Fintype.card V) * (1 - #S / Fintype.card V)) =
      #S * (1 - #S / Fintype.card V) := by
    rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) h0)]
    congr 1
    ring
  -- There are no edges inside `S`, so the left side is `d s² / n`.
  rw [interedges_self_eq_empty_iff.2 hS, card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity), hsqrt]
  field_simp
  linear_combination (#S : ℝ) * h

end SimpleGraph
