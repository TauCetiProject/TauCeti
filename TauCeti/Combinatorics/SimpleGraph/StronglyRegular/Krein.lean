/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Krein
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Eigenmatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The Krein conditions for strongly regular graphs

Let `G` be a strongly regular graph with parameters `(n, k, ℓ, μ)` that is neither complete nor
edgeless, with restricted eigenvalues `r = srgEigenvalueR k ℓ μ` and `s = srgEigenvalueS k ℓ μ`.
The Krein parameters of its scheme with respect to the primitive idempotents `J / n`, `E_r` and
`E_s` are nonnegative (`TauCeti.kreinParam_nonneg`). Two of them carry information beyond the
parameter relation: with the multiplicities `f = tr E_r`, `g = tr E_s` and the first eigenmatrix
of `SimpleGraph.IsSRGWith.eigenmatrix_srgClass`,

  `q^1_11 = (f² / n) (1 + r³ / k² - (r + 1)³ / (n - k - 1)²)`,
  `q^2_22 = (g² / n) (1 + s³ / k² - (s + 1)³ / (n - k - 1)²)`.

Using `r + s = ℓ - μ`, `r s = μ - k` and the parameter relation
`k (k - ℓ - 1) = (n - k - 1) μ`, their nonnegativity becomes the *Krein conditions*

  `(r + 1)(k + r + 2 r s) ≤ (k + r)(s + 1)²`, `(s + 1)(k + s + 2 r s) ≤ (k + s)(r + 1)²`.

They are necessary conditions for the existence of a strongly regular graph: the parameters
`(28, 9, 0, 4)` satisfy the parameter relation and have integral multiplicities, but violate the
second inequality. When `μ = 0` the graph is a disjoint union of cliques, `r = k` and `s = -1`, and
both conditions hold directly.

## Main results

* `SimpleGraph.hadamard_self_smul_one_add_smul_adjMatrix_add_smul_of_one`: the Hadamard square
  of `p I + q A + t J`.
* `SimpleGraph.krein_nonneg_of_mul_eq_smul`: for a nonzero idempotent `E = p I + q A + t J` with
  `A E = θ E` and `J E = 0`, `0 ≤ p² + 2pt + (q² + 2qt) θ`.
* `SimpleGraph.IsSRGWith.kreinParam_srgClass_one_one_one`,
  `SimpleGraph.IsSRGWith.kreinParam_srgClass_two_two_two`: the Krein parameters `q^1_11` and
  `q^2_22` in terms of the multiplicities `f = tr E_r` and `g = tr E_s`, the restricted
  eigenvalues `r` and `s`, the degree `k` and the number of vertices `n`.
* `SimpleGraph.IsSRGWith.krein_conditions`: the Krein conditions.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §9.1.8,
  p. 120, and §11.4, Theorem 11.4.2 and the display after it, p. 171.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n k ℓ μ : ℕ}

omit [Fintype V] in
/-- **The Hadamard square of a combination of `I`, `A` and `J`.** For the identity `I`, the
adjacency matrix `A` and the all-ones matrix `J`,
`(p I + q A + t J) ∘ (p I + q A + t J) = (p² + 2pt) I + (q² + 2qt) A + t² J`: the entries of
`p I + q A + t J` are `p + t` on the diagonal, `q + t` at adjacent and `t` at other pairs. -/
theorem hadamard_self_smul_one_add_smul_adjMatrix_add_smul_of_one {R : Type*} [CommSemiring R]
    (p q t : R) :
    (p • 1 + q • G.adjMatrix R + t • of fun _ _ ↦ 1) ⊙
        (p • 1 + q • G.adjMatrix R + t • of fun _ _ ↦ (1 : R)) =
      (p ^ 2 + 2 * p * t) • 1 + (q ^ 2 + 2 * q * t) • G.adjMatrix R +
        t ^ 2 • of fun _ _ ↦ (1 : R) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp
    ring
  · by_cases ha : G.Adj x y
    · simp [one_apply_ne hxy, ha]
      ring
    · simp [one_apply_ne hxy, ha, sq]

/-- If `A E = θ E` and `J E = 0`, then `(p I + q A + t J) E = (p + qθ) E`. -/
private theorem smul_one_add_smul_adjMatrix_add_smul_of_one_mul {E : Matrix V V ℝ} {θ : ℝ}
    (hA : G.adjMatrix ℝ * E = θ • E) (hJ : (of fun _ _ ↦ (1 : ℝ)) * E = 0) (p q t : ℝ) :
    (p • 1 + q • G.adjMatrix ℝ + t • of fun _ _ ↦ 1) * E = (p + q * θ) • E := by
  simp only [add_mul, smul_mul_assoc, one_mul, hA, hJ, smul_zero, add_zero, smul_smul, add_smul]

/-- **The Krein inequality for one idempotent.** If `E = p I + q A + t J` is a nonzero idempotent
with `A E = θ E` and `J E = 0`, then `0 ≤ p² + 2pt + (q² + 2qt) θ`, the eigenvalue of the Hadamard
square `E ∘ E` on the columns of `E`. -/
theorem krein_nonneg_of_mul_eq_smul {E : Matrix V V ℝ} {p q t θ : ℝ}
    (hE : E = p • 1 + q • G.adjMatrix ℝ + t • of fun _ _ ↦ 1) (hEE : IsIdempotentElem E)
    (hne : E ≠ 0) (hA : G.adjMatrix ℝ * E = θ • E) (hJ : (of fun _ _ ↦ (1 : ℝ)) * E = 0) :
    0 ≤ p ^ 2 + 2 * p * t + (q ^ 2 + 2 * q * t) * θ := by
  have hT : Eᵀ = E := by
    simp only [hE, transpose_add, transpose_smul, transpose_one, transpose_adjMatrix, transpose_of,
      Function.swap_def]
  have hpsd : E.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hT, hEE.eq] using
      posSemidef_conjTranspose_mul_self E
  refine (hpsd.hadamard hpsd).nonneg_of_mul_eq_smul hne ?_
  have hH : E ⊙ E = (p ^ 2 + 2 * p * t) • 1 + (q ^ 2 + 2 * q * t) • G.adjMatrix ℝ +
      t ^ 2 • of fun _ _ ↦ (1 : ℝ) := by
    rw [hE, hadamard_self_smul_one_add_smul_adjMatrix_add_smul_of_one]
  rw [hH, smul_one_add_smul_adjMatrix_add_smul_of_one_mul hA hJ]

/-- The Krein parameter `q^1_11` of the scheme of a strongly regular graph that is neither complete
nor edgeless, with respect to the primitive idempotents `J / n`, `E_r` and `E_s`: it is
`(f² / n) (1 + r³ / k² - (r + 1)³ / (n - k - 1)²)`, where `f = tr E_r`. -/
theorem IsSRGWith.kreinParam_srgClass_one_one_one (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    kreinParam G.srgClass
        ![(Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)), G.idempotentR k ℓ μ,
          G.idempotentS k ℓ μ] 1 1 1 =
      (G.idempotentR k ℓ μ).trace ^ 2 / n *
        (1 + srgEigenvalueR k ℓ μ ^ 3 / (k : ℝ) ^ 2 -
          (srgEigenvalueR k ℓ μ + 1) ^ 3 / ((n : ℝ) - k - 1) ^ 2) := by
  have : Nonempty V := (h.isAssocScheme_srgClass htop hbot).nonempty
  rw [kreinParam_eq_sum_eigenmatrix (h.isAssocScheme_srgClass htop hbot)
    (h.isPrimitiveIdempotents htop hbot), h.eigenmatrix_srgClass htop hbot,
    h.regular.valency_srgClass, Fin.sum_univ_three, h.card]
  simp
  ring

/-- The Krein parameter `q^2_22` of the scheme of a strongly regular graph that is neither complete
nor edgeless, with respect to the primitive idempotents `J / n`, `E_r` and `E_s`: it is
`(g² / n) (1 + s³ / k² - (s + 1)³ / (n - k - 1)²)`, where `g = tr E_s`. -/
theorem IsSRGWith.kreinParam_srgClass_two_two_two (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    kreinParam G.srgClass
        ![(Fintype.card V : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)), G.idempotentR k ℓ μ,
          G.idempotentS k ℓ μ] 2 2 2 =
      (G.idempotentS k ℓ μ).trace ^ 2 / n *
        (1 + srgEigenvalueS k ℓ μ ^ 3 / (k : ℝ) ^ 2 -
          (srgEigenvalueS k ℓ μ + 1) ^ 3 / ((n : ℝ) - k - 1) ^ 2) := by
  have : Nonempty V := (h.isAssocScheme_srgClass htop hbot).nonempty
  rw [kreinParam_eq_sum_eigenmatrix (h.isAssocScheme_srgClass htop hbot)
    (h.isPrimitiveIdempotents htop hbot), h.eigenmatrix_srgClass htop hbot,
    h.regular.valency_srgClass, Fin.sum_univ_three, h.card]
  simp
  ring

omit [DecidableEq V] in
/-- For a strongly regular graph that is neither complete nor edgeless, `n - k - 1 > 0`, and the
nonnegativity of the Krein parameters `q^1_11` and `q^2_22` gives
`0 ≤ 1 + r³ / k² - (r + 1)³ / (n - k - 1)²` and `0 ≤ 1 + s³ / k² - (s + 1)³ / (n - k - 1)²`. -/
private theorem IsSRGWith.krein_brackets_nonneg (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    (0 : ℝ) < n - k - 1 ∧
      0 ≤ 1 + srgEigenvalueR k ℓ μ ^ 3 / (k : ℝ) ^ 2 -
        (srgEigenvalueR k ℓ μ + 1) ^ 3 / ((n : ℝ) - k - 1) ^ 2 ∧
      0 ≤ 1 + srgEigenvalueS k ℓ μ ^ 3 / (k : ℝ) ^ 2 -
        (srgEigenvalueS k ℓ μ + 1) ^ 3 / ((n : ℝ) - k - 1) ^ 2 := by
  classical
  have hS := h.isAssocScheme_srgClass htop hbot
  have hE := h.isPrimitiveIdempotents htop hbot
  obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 hbot
  have : Nonempty V := ⟨v⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast h.card ▸ Fintype.card_pos_iff.2 ⟨v⟩
  have hf : (G.idempotentR k ℓ μ).trace ≠ 0 := hE.trace_ne_zero 1
  have hg : (G.idempotentS k ℓ μ).trace ≠ 0 := hE.trace_ne_zero 2
  have hq₁ := kreinParam_nonneg hS hE 1 1 1
  have hq₂ := kreinParam_nonneg hS hE 2 2 2
  rw [h.kreinParam_srgClass_one_one_one htop hbot] at hq₁
  rw [h.kreinParam_srgClass_two_two_two htop hbot] at hq₂
  refine ⟨?_, (mul_nonneg_iff_of_pos_left (by positivity)).1 hq₁,
    (mul_nonneg_iff_of_pos_left (by positivity)).1 hq₂⟩
  -- `n - k - 1` is the valency of the nonedges, which is nonzero.
  have h2 := hS.valency_ne_zero 2
  rw [h.regular.valency_srgClass, h.card] at h2
  have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h.succ_le_card v
  simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  exact lt_of_le_of_ne (by linarith) (Ne.symm h2)

/-- The algebra behind the Krein conditions. Let `x`, `y` be the restricted eigenvalues of a
strongly regular graph with parameters `(n, k, ℓ, μ)`, in either order, and `N = n - k - 1`, so that
`μ = k + x y` and `N μ = -k (x + 1)(y + 1)`. Then `0 ≤ 1 + x³ / k² - (x + 1)³ / N²` gives
`(x + 1)(k + x + 2 x y) ≤ (k + x)(y + 1)²`. -/
private theorem krein_condition_of_nonneg {x y k N μ : ℝ} (hk : 0 < k) (hN : 0 < N)
    (hμ : μ = k + x * y) (hNμ : N * μ = -k * (x + 1) * (y + 1)) (hxk : x < k)
    (hx : x + 1 ≠ 0) (he : 0 ≤ 1 + x ^ 3 / k ^ 2 - (x + 1) ^ 3 / N ^ 2) :
    (x + 1) * (k + x + 2 * x * y) ≤ (k + x) * (y + 1) ^ 2 := by
  -- Clearing denominators, `0 ≤ (k² + x³) N² - (x + 1)³ k²`.
  have hX : 0 ≤ (k ^ 2 + x ^ 3) * N ^ 2 - (x + 1) ^ 3 * k ^ 2 := by
    have : (k ^ 2 + x ^ 3) * N ^ 2 - (x + 1) ^ 3 * k ^ 2 =
        k ^ 2 * N ^ 2 * (1 + x ^ 3 / k ^ 2 - (x + 1) ^ 3 / N ^ 2) := by
      field_simp
    rw [this]
    positivity
  -- Eliminating `N` and `μ`, this times `μ²` is `k² (x + 1)² (k - x)` times the difference of
  -- the two sides of the claim.
  have key : μ ^ 2 * ((k ^ 2 + x ^ 3) * N ^ 2 - (x + 1) ^ 3 * k ^ 2) =
      k ^ 2 * (x + 1) ^ 2 * (k - x) *
        ((k + x) * (y + 1) ^ 2 - (x + 1) * (k + x + 2 * x * y)) := by
    linear_combination (k ^ 2 + x ^ 3) * (N * μ - k * (x + 1) * (y + 1)) * hNμ -
      k ^ 2 * (x + 1) ^ 3 * (μ + k + x * y) * hμ
  have hc : 0 < k ^ 2 * (x + 1) ^ 2 * (k - x) :=
    mul_pos (mul_pos (pow_pos hk 2) (sq_pos_iff.2 hx)) (sub_pos.2 hxk)
  refine sub_nonneg.1 ((mul_nonneg_iff_of_pos_left hc).1 ?_)
  rw [← key]
  exact mul_nonneg (sq_nonneg μ) hX

omit [DecidableEq V] in
/-- **The Krein conditions for strongly regular graphs.** A strongly regular graph that is neither
complete nor edgeless satisfies `(r + 1)(k + r + 2 r s) ≤ (k + r)(s + 1)²` and
`(s + 1)(k + s + 2 r s) ≤ (k + s)(r + 1)²`, where `r` and `s` are its restricted eigenvalues. -/
theorem IsSRGWith.krein_conditions (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    (srgEigenvalueR k ℓ μ + 1) *
        (k + srgEigenvalueR k ℓ μ + 2 * srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ) ≤
      (k + srgEigenvalueR k ℓ μ) * (srgEigenvalueS k ℓ μ + 1) ^ 2 ∧
    (srgEigenvalueS k ℓ μ + 1) *
        (k + srgEigenvalueS k ℓ μ + 2 * srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ) ≤
      (k + srgEigenvalueS k ℓ μ) * (srgEigenvalueR k ℓ μ + 1) ^ 2 := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 hbot
  have : Nontrivial V := ⟨v, w, hvw.ne⟩
  obtain ⟨hN, e₁, e₂⟩ := h.krein_brackets_nonneg htop hbot
  set r := srgEigenvalueR k ℓ μ
  set s := srgEigenvalueS k ℓ μ
  set N : ℝ := n - k - 1
  have h₂ : r * s = (μ : ℝ) - k :=
    srgEigenvalueR_mul_srgEigenvalueS (srgDiscriminant_nonneg (h.le_of_ne_top htop))
  have hsr : s < r := h.srgEigenvalueS_lt_srgEigenvalueR htop hbot
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_of_lt (h.lt_of_ne_bot hbot)
  have hμk : (μ : ℝ) ≤ k := by exact_mod_cast h.le_of_ne_top htop
  have hr : 0 ≤ r := by nlinarith
  have hμ' : (μ : ℝ) = k + r * s := by linear_combination -h₂
  have hNμ : N * μ = -k * (r + 1) * (s + 1) := by
    dsimp [N]
    linear_combination h.mul_mu_eq_sub_srgEigenvalueR_mul_sub_srgEigenvalueS + (k + 1 : ℝ) * h₂
  constructor
  · rcases Nat.eq_zero_or_pos μ with hμ | hμ
    · -- If `μ = 0`, then `s = -1` and `r = k`, and both sides vanish.
      have hμ0 : (μ : ℝ) = 0 := by exact_mod_cast hμ
      have hs' : s = -1 := by
        have : k * (r + 1) * (s + 1) = 0 := by linear_combination hNμ - N * hμ0
        linear_combination (mul_eq_zero.1 this).resolve_left (by positivity)
      have hr' : r = k := by linear_combination hμ' - hμ0 + r * hs'
      rw [hr', hs']
      exact le_of_eq (by ring)
    · exact krein_condition_of_nonneg (by positivity) hN hμ' hNμ (h.srgEigenvalueR_lt hμ hbot)
        (by positivity) e₁
  · rcases eq_or_ne (s + 1) 0 with hs1 | hs1
    · -- If `s = -1`, the condition reads `0 ≤ (k - 1)(r + 1)²`.
      rw [hs1, zero_mul, show s = -1 by linear_combination hs1]
      nlinarith [mul_nonneg (sub_nonneg.2 hk) (sq_nonneg (r + 1))]
    · have := krein_condition_of_nonneg (y := r) (μ := μ) (by positivity) hN
        (by linear_combination hμ') (by linear_combination hNμ) (h.srgEigenvalueS_lt hbot) hs1 e₂
      linear_combination this

end SimpleGraph
