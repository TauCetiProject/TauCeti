/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The sandwich theorem for the Lovász theta function

For a finite simple graph `G`, the Lovász theta function `ϑ(G)` lies between the independence
number of `G` and the least number of cliques covering the vertices of `G`:
`α(G) ≤ ϑ(G) ≤ χ(Gᶜ)`. Applied to the strong powers of `G`, the lower bound is what lets `ϑ`
bound the Shannon capacity of `G`. This file also proves the complement inequality
`n ≤ ϑ(G) * ϑ(Gᶜ)` for a graph on `n` vertices.

A cover of the vertices of `G` by `k` cliques is the same thing as a colouring of the complement
`Gᶜ` with `k` colours, and we state the upper bound in that form. This avoids the `ℕ∞`-valued
chromatic number: the bound holds for every `k` for which `Gᶜ` is `k`-colourable.

## Main results

* `SimpleGraph.IsIndepSet.card_le_thetaPrime`, `SimpleGraph.indepNum_le_thetaPrime`: an
  independent set has at most `ϑ′(G)` vertices, so `α(G) ≤ ϑ′(G)`.
* `SimpleGraph.IsIndepSet.card_le_lovaszTheta`: an independent set has at most `ϑ(G)` vertices.
* `SimpleGraph.indepNum_le_lovaszTheta`: `α(G) ≤ ϑ(G)`.
* `SimpleGraph.sum_sum_le_card_mul_trace_of_coloring_compl`: a colouring of `Gᶜ` with colours
  in `α` bounds the entry sum of a positive semidefinite matrix vanishing on the edges of `G` by
  `card α` times its trace.
* `SimpleGraph.lovaszTheta_le_card_of_coloring_compl`,
  `SimpleGraph.lovaszTheta_le_of_colorable_compl`: if `Gᶜ` is `k`-colourable, then `ϑ(G) ≤ k`.
* `SimpleGraph.lovaszTheta_eq_indepNum_of_colorable_compl`: if `α(G)` cliques cover the vertices
  of `G`, then `ϑ(G) = α(G)`.
* `SimpleGraph.sum_inner_sq_le_lovaszTheta`: an orthonormal representation `u` of `Gᶜ` with a
  handle `c` gives the lower bound `∑ i, ⟪c, u i⟫ ^ 2 ≤ ϑ(G)`.
* `SimpleGraph.card_le_lovaszTheta_mul_compl`: `n ≤ ϑ(G) * ϑ(Gᶜ)`.

## Implementation notes

All bounds are proved from the semidefinite forms of `ϑ(G)` and `ϑ′(G)`, by exhibiting or
bounding positive semidefinite matrices `B` that vanish on the edges of `G`; the other bounds use
the homogeneous version `SimpleGraph.sum_sum_le_lovaszTheta_mul_trace`.

* For a nonempty independent set `s`, the outer product `𝟙ₛ 𝟙ₛᵀ / #s` of its indicator vector is
  such a matrix, entrywise nonnegative, with entry sum `#s` and trace `1`. This gives
  `#s ≤ ϑ′(G)`, and `#s ≤ ϑ(G)` follows from `ϑ′(G) ≤ ϑ(G)`.
* For a colouring of `Gᶜ` with colour classes `Q₁, …, Qₖ` (cliques of `G`), write `xₐ` for the
  indicator vector of `Qₐ`. Then `∑ i, ∑ j, B i j = B(∑ₐ xₐ, ∑ₐ xₐ) ≤ k ∑ₐ B(xₐ, xₐ)`, and
  `B(xₐ, xₐ)` is the sum of the diagonal entries of `B` over `Qₐ`, since distinct vertices of a
  clique are adjacent; so `∑ i, ∑ j, B i j ≤ k * trace B`. Knuth reaches the same bound through
  his convex body `TH(G)`.
* For an orthonormal representation `u` of `Gᶜ` with handle `c`, the Gram matrix of the vectors
  `⟪c, u i⟫ • u i` is such a matrix, with trace at most `T = ∑ i, ⟪c, u i⟫ ^ 2` and, by
  Cauchy–Schwarz against `c`, entry sum at least `T ^ 2`; so `T ≤ ϑ(G)`. Applied to an
  orthonormal representation of `Gᶜ` attaining `ϑ(Gᶜ)`, for which `T = n / ϑ(Gᶜ)`, this gives the
  complement inequality.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1: (4.9), p. 7, with
  Lemma 2, (2.1), p. 5, for the sandwich theorem; Lemma 23, (23.2)–(23.4), p. 27, for the
  complement inequality.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **An independent set has at most `ϑ′(G)` vertices.** If `s` is an independent set of `G`, then
`#s ≤ ϑ′(G)`: the outer product of the indicator vector of `s`, divided by `#s`, is admissible for
Schrijver's theta function. -/
theorem IsIndepSet.card_le_thetaPrime {s : Finset V} (hs : G.IsIndepSet s) :
    (#s : ℝ) ≤ G.thetaPrime := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using G.thetaPrime_nonneg
  set x : V → ℝ := fun i ↦ if i ∈ s then 1 else 0
  have hxs : ∑ i, x i = #s := by simp [x]
  have hx0 (i : V) : 0 ≤ x i := by by_cases hi : i ∈ s <;> simp [x, hi]
  have hc : 0 < (#s : ℝ) := Nat.cast_pos.2 hne.card_pos
  -- The outer product `x xᵀ / #s` vanishes on the edges of `G`, which do not lie inside `s`.
  have hxG : ∀ i j, G.Adj i j → ((#s : ℝ)⁻¹ • vecMulVec x x) i j = 0 := by
    intro i j hij
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · exact absurd hij (hs hi hj hij.ne)
      · simp [vecMulVec_apply, x, hj]
    · simp [vecMulVec_apply, x, hi]
  have htr : (vecMulVec x x).trace = #s := by
    simp only [trace, diag_apply, vecMulVec_apply, ← hxs]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [x, hi]
  have h := sum_le_thetaPrime ((posSemidef_vecMulVec_self x).smul (inv_nonneg.2 hc.le))
    (fun i j ↦ by
      simpa [vecMulVec_apply] using mul_nonneg (inv_nonneg.2 hc.le) (mul_nonneg (hx0 i) (hx0 j)))
    (by rw [trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ hc.ne']) hxG
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    hxs] at h
  rwa [inv_mul_cancel_left₀ hc.ne'] at h

/-- **An independent set has at most `ϑ(G)` vertices.** If `s` is an independent set of `G`, then
`#s ≤ ϑ(G)`. -/
theorem IsIndepSet.card_le_lovaszTheta {s : Finset V} (hs : G.IsIndepSet s) :
    (#s : ℝ) ≤ G.lovaszTheta :=
  hs.card_le_thetaPrime.trans G.thetaPrime_le_lovaszTheta

/-- The independence number of a finite simple graph `G` is at most Schrijver's theta function:
`α(G) ≤ ϑ′(G)`. -/
theorem indepNum_le_thetaPrime (G : SimpleGraph V) : (G.indepNum : ℝ) ≤ G.thetaPrime := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact hs.isIndepSet.card_le_thetaPrime

/-- **The lower half of the sandwich theorem.** The independence number of a finite simple graph
`G` is at most its Lovász theta function: `α(G) ≤ ϑ(G)`. -/
theorem indepNum_le_lovaszTheta (G : SimpleGraph V) : (G.indepNum : ℝ) ≤ G.lovaszTheta := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact hs.isIndepSet.card_le_lovaszTheta

/-- **A clique cover bounds the semidefinite form.** If `C` colours the complement `Gᶜ` with
colours in a finite type `α`, so that its colour classes are cliques of `G` covering the
vertices, then every positive semidefinite real matrix `B` vanishing on the edges of `G` satisfies
`∑ i, ∑ j, B i j ≤ card α * trace B`. -/
theorem sum_sum_le_card_mul_trace_of_coloring_compl {α : Type*} [Fintype α]
    (C : Gᶜ.Coloring α) {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (hBG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ Fintype.card α * B.trace := by
  classical
  have hN : (toBilin' B).IsNonneg := ⟨fun x ↦ by
    simpa [toBilin'_apply'] using hB.dotProduct_mulVec_nonneg x⟩
  -- The indicator vectors of the colour classes.
  set x : α → V → ℝ := fun a i ↦ if C i = a then 1 else 0
  have h := hN.apply_sum_sum_le_card_mul_sum univ x
  -- They add up to the all-ones vector.
  have hsum : ∑ a, x a = fun _ ↦ 1 := by
    ext i
    simp [x, Finset.sum_apply]
  -- On a colour class, `B` sees only its diagonal: distinct vertices of the same colour are
  -- adjacent in `G`.
  have hclass : ∀ a, toBilin' B (x a) (x a) = ∑ i, x a i * B i i := by
    intro a
    simp only [toBilin'_apply', dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Fintype.sum_eq_single i fun j hji ↦ ?_]
    · by_cases hi : C i = a <;> simp [x, hi]
    · by_cases hij : C i = a ∧ C j = a
      · have hadj : G.Adj i j := by
          by_contra hG
          exact C.valid ((compl_adj G i j).2 ⟨hji.symm, hG⟩) (hij.1.trans hij.2.symm)
        simp [hBG i j hadj]
      · rcases not_and_or.1 hij with h | h <;> simp [x, h]
  have htr : ∑ a, toBilin' B (x a) (x a) = B.trace := by
    simp only [hclass, trace, diag_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [x]
  rw [hsum, htr, card_univ] at h
  simpa [toBilin'_apply', dotProduct, mulVec, Finset.mul_sum] using h

/-- **A clique cover bounds `ϑ`.** If the complement `Gᶜ` has a colouring with colours in a finite
type `α`, that is, if the vertices of `G` are covered by `card α` cliques, then
`ϑ(G) ≤ card α`. -/
theorem lovaszTheta_le_card_of_coloring_compl {α : Type*} [Fintype α] (C : Gᶜ.Coloring α) :
    G.lovaszTheta ≤ Fintype.card α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨B, hB, htr, hBG, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [hsum, htr] using sum_sum_le_card_mul_trace_of_coloring_compl C hB hBG

/-- **The upper half of the sandwich theorem.** If the complement `Gᶜ` is `k`-colourable, that
is, if the vertices of `G` are covered by `k` cliques, then `ϑ(G) ≤ k`. Together with
`SimpleGraph.indepNum_le_lovaszTheta` this is `α(G) ≤ ϑ(G) ≤ χ(Gᶜ)`. -/
theorem lovaszTheta_le_of_colorable_compl {k : ℕ} (h : Gᶜ.Colorable k) : G.lovaszTheta ≤ k := by
  obtain ⟨C⟩ := h
  simpa using lovaszTheta_le_card_of_coloring_compl C

/-- **The collapsed sandwich.** If the vertices of `G` are covered by `α(G)` cliques, then
`ϑ(G) = α(G)`. -/
theorem lovaszTheta_eq_indepNum_of_colorable_compl (h : Gᶜ.Colorable G.indepNum) :
    G.lovaszTheta = G.indepNum :=
  (lovaszTheta_le_of_colorable_compl h).antisymm G.indepNum_le_lovaszTheta

/-- **An orthonormal representation of the complement bounds `ϑ` from below.** Let `u i` be
vectors of norm at most `1` with `⟪u i, u j⟫ = 0` whenever `i` and `j` are adjacent in `G` (for
unit vectors, an orthonormal representation of `Gᶜ`), and let `c` be a vector of norm at most `1`.
Then `∑ i, ⟪c, u i⟫ ^ 2 ≤ ϑ(G)`. -/
theorem sum_inner_sq_le_lovaszTheta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SimpleGraph V) {u : V → E} {c : E} (hu : ∀ i, ‖u i‖ ≤ 1)
    (huG : ∀ i j, G.Adj i j → ⟪u i, u j⟫_ℝ = 0) (hc : ‖c‖ ≤ 1) :
    ∑ i, ⟪c, u i⟫_ℝ ^ 2 ≤ G.lovaszTheta := by
  -- The Gram matrix of the vectors `b i = ⟪c, u i⟫ • u i` is admissible for `G`.
  set b : V → E := fun i ↦ ⟪c, u i⟫_ℝ • u i
  have hBG : ∀ i j, G.Adj i j → gram ℝ b i j = 0 := fun i j hij ↦ by
    simp [b, gram_apply, inner_smul_left, inner_smul_right, huG i j hij]
  have h := sum_sum_le_lovaszTheta_mul_trace (posSemidef_gram ℝ b) hBG
  have hsum : ∑ i, ∑ j, gram ℝ b i j = ⟪∑ i, b i, ∑ i, b i⟫_ℝ := by
    simp only [gram_apply, sum_inner, inner_sum]
    exact Finset.sum_comm
  -- Its trace is at most `T = ∑ i, ⟪c, u i⟫ ^ 2`, since each `u i` has norm at most `1`.
  have htr : (gram ℝ b).trace ≤ ∑ i, ⟪c, u i⟫_ℝ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui : ‖u i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hu i)
    simp only [diag_apply, b, gram_apply, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    nlinarith [sq_nonneg ⟪c, u i⟫_ℝ]
  -- By Cauchy–Schwarz against `c`, the entry sum `‖∑ i, b i‖ ^ 2` is at least `T ^ 2`.
  have hcb : ⟪c, ∑ i, b i⟫_ℝ = ∑ i, ⟪c, u i⟫_ℝ ^ 2 := by
    simp [b, inner_sum, inner_smul_right, sq]
  have hcs := real_inner_mul_inner_self_le c (∑ i, b i)
  have hcc : ⟪c, c⟫_ℝ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hc
  -- Together, `T ^ 2 ≤ ‖∑ i, b i‖ ^ 2 ≤ ϑ(G) * trace ≤ ϑ(G) * T`.
  have hθ := G.lovaszTheta_nonneg
  have key : (∑ i, ⟪c, u i⟫_ℝ ^ 2) * ∑ i, ⟪c, u i⟫_ℝ ^ 2 ≤
      G.lovaszTheta * ∑ i, ⟪c, u i⟫_ℝ ^ 2 :=
    calc (∑ i, ⟪c, u i⟫_ℝ ^ 2) * ∑ i, ⟪c, u i⟫_ℝ ^ 2
        ≤ ⟪c, c⟫_ℝ * ⟪∑ i, b i, ∑ i, b i⟫_ℝ := hcb ▸ hcs
      _ ≤ ⟪∑ i, b i, ∑ i, b i⟫_ℝ := mul_le_of_le_one_left real_inner_self_nonneg hcc
      _ ≤ G.lovaszTheta * (gram ℝ b).trace := hsum ▸ h
      _ ≤ G.lovaszTheta * ∑ i, ⟪c, u i⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_left htr hθ
  rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg ⟪c, u i⟫_ℝ).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hθ
  · exact le_of_mul_le_mul_right key h0

/-- **The complement inequality.** For every finite simple graph `G` on `n` vertices,
`n ≤ ϑ(G) * ϑ(Gᶜ)`. -/
theorem card_le_lovaszTheta_mul_compl (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ≤ G.lovaszTheta * Gᶜ.lovaszTheta := by
  -- An orthonormal representation of `Gᶜ` attaining `ϑ(Gᶜ)` has `⟪c, u i⟫ ^ 2 = 1 / ϑ(Gᶜ)` for
  -- every vertex `i`, so the lower bound for `ϑ(G)` it gives is `n / ϑ(Gᶜ)`.
  obtain ⟨N, u, c, hc, hu, huG, hθ⟩ := Gᶜ.exists_orthonormalRepresentation_lovaszTheta
  have h := G.sum_inner_sq_le_lovaszTheta (u := u) (fun i ↦ (hu i).le)
    (fun i j hij ↦ huG i j hij.ne fun h ↦ ((compl_adj G i j).1 h).2 hij) hc.le
  have hn : Gᶜ.lovaszTheta * ∑ i, ⟪c, u i⟫_ℝ ^ 2 = Fintype.card V := by
    simp [Finset.mul_sum, hθ]
  rw [← hn, mul_comm G.lovaszTheta]
  exact mul_le_mul_of_nonneg_left h Gᶜ.lovaszTheta_nonneg

end SimpleGraph
