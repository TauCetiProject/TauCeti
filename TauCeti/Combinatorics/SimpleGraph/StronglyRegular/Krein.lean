/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Idempotents
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The Krein conditions for strongly regular graphs

Let `G` be a strongly regular graph with parameters `(n, k, ℓ, μ)` that is neither complete nor
edgeless, with restricted eigenvalues `r = srgEigenvalueR k ℓ μ > s = srgEigenvalueS k ℓ μ`. The
*Krein conditions* are

  `(r + 1)(k + r + 2rs) ≤ (k + r)(s + 1)²` and `(s + 1)(k + s + 2rs) ≤ (k + s)(r + 1)²`.

Each of the spectral idempotents `E_r`, `E_s` is a nonzero combination `E = p I + q A + t J` of
the identity, the adjacency matrix and the all-ones matrix, with `A E = θ E` and `J E = 0` for
`θ = r`, `θ = s`. As a symmetric idempotent, `E` is positive semidefinite, and so is its Hadamard
square by the Schur product theorem. This square is `(p² + 2pt) I + (q² + 2qt) A + t² J`, and
multiplying it by `E` gives `(p² + 2pt + (q² + 2qt) θ) E`, so this coefficient is nonnegative.
For `E_r`, after clearing denominators with `r s = μ - k` and `n μ = (k - r)(k - s)`, this is the
first condition; for `E_s` it is the second. The route is direct: the Krein parameters of
association schemes are not used.

## Main results

* `SimpleGraph.hadamard_self_smul_one_add_smul_adjMatrix_add_smul_of_one`: the Hadamard square
  of `p I + q A + t J`.
* `SimpleGraph.krein_nonneg_of_mul_eq_smul`: for a nonzero idempotent `E = p I + q A + t J` with
  `A E = θ E` and `J E = 0`, `0 ≤ p² + 2pt + (q² + 2qt) θ`.
* `SimpleGraph.IsSRGWith.krein_conditions`: the two Krein conditions.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §9.1.8,
  p. 120, and §11.4, p. 171.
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

/-- `E_r = -(s / (r - s)) I + (r - s)⁻¹ A - (r - s)⁻¹ (k - s) n⁻¹ J`. -/
private theorem idempotentR_eq_smul_one_add (k ℓ μ : ℕ) :
    G.idempotentR k ℓ μ =
      (-(srgEigenvalueS k ℓ μ / (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ))) • 1 +
        (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ • G.adjMatrix ℝ +
          (-((srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ *
            (((k : ℝ) - srgEigenvalueS k ℓ μ) * (Fintype.card V : ℝ)⁻¹))) •
            of fun _ _ ↦ 1 := by
  rw [idempotentR_def]
  module

/-- `E_s = -(r / (s - r)) I + (s - r)⁻¹ A - (s - r)⁻¹ (k - r) n⁻¹ J`, the formula for `E_r` with
`r` and `s` exchanged. -/
private theorem idempotentS_eq_smul_one_add (k ℓ μ : ℕ) :
    G.idempotentS k ℓ μ =
      (-(srgEigenvalueR k ℓ μ / (srgEigenvalueS k ℓ μ - srgEigenvalueR k ℓ μ))) • 1 +
        (srgEigenvalueS k ℓ μ - srgEigenvalueR k ℓ μ)⁻¹ • G.adjMatrix ℝ +
          (-((srgEigenvalueS k ℓ μ - srgEigenvalueR k ℓ μ)⁻¹ *
            (((k : ℝ) - srgEigenvalueR k ℓ μ) * (Fintype.card V : ℝ)⁻¹))) •
            of fun _ _ ↦ 1 := by
  rw [idempotentS_def, div_eq_mul_inv,
    ← neg_sub (srgEigenvalueR k ℓ μ) (srgEigenvalueS k ℓ μ), inv_neg]
  module

omit [DecidableEq V] in
/-- `J E = 0` follows from `(J / n) E = 0`. -/
private theorem of_one_mul_eq_zero {E : Matrix V V ℝ}
    (h : ((Fintype.card V : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ)) * E = 0) :
    (of fun _ _ ↦ (1 : ℝ)) * E = 0 := by
  cases isEmpty_or_nonempty V
  · exact Subsingleton.elim _ _
  · rwa [smul_mul_assoc, smul_eq_zero_iff_right (by simp)] at h

omit [DecidableEq V] in
/-- The parameter relations used in the Krein conditions: `r - s > 0`, `n > 0`, `r s = μ - k`,
`n μ = (k - r)(k - s)` and `s < k`. -/
private theorem IsSRGWith.krein_params (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    0 < srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ ∧ (0 : ℝ) < Fintype.card V ∧
      srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ = (μ : ℝ) - k ∧
      (Fintype.card V : ℝ) * μ = (k - srgEigenvalueR k ℓ μ) * (k - srgEigenvalueS k ℓ μ) ∧
      srgEigenvalueS k ℓ μ < k := by
  obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 hbot
  have hn : 0 < n := h.card ▸ Fintype.card_pos_iff.2 ⟨v⟩
  have hsr := h.srgEigenvalueS_lt_srgEigenvalueR htop hbot
  have hsum := srgEigenvalueR_add_srgEigenvalueS (k := k) (ℓ := ℓ) (μ := μ)
  have hprod :=
    srgEigenvalueR_mul_srgEigenvalueS (ℓ := ℓ) (srgDiscriminant_nonneg (h.le_of_ne_top htop))
  have hp := h.param_eq_cast (R := ℝ) hn
  have hℓk : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast h.lt_of_ne_bot hbot
  refine ⟨sub_pos.2 hsr, by rw [h.card]; exact_mod_cast hn, hprod, ?_, ?_⟩
  · rw [h.card]
    linear_combination -hp + (k : ℝ) * hsum - hprod
  · by_contra! hks
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]

/-- **From the Krein coefficient to the Krein condition.** Let `θ ≠ θ'` satisfy `θ θ' = μ - k`,
`N μ = (k - θ)(k - θ')` and `θ' < k`, with `N > 0` and `μ ≥ 0`. If the coefficient
`p² + 2pt + (q² + 2qt) θ` is nonnegative for `p = -θ' / (θ - θ')`, `q = (θ - θ')⁻¹` and
`t = -(θ - θ')⁻¹ (k - θ') N⁻¹`, then `(θ + 1)(k + θ + 2θθ') ≤ (k + θ)(θ' + 1)²`. -/
private theorem krein_le_of_coeff_nonneg {θ θ' k μ N : ℝ} (hθ : θ - θ' ≠ 0) (hN : 0 < N)
    (hμ : 0 ≤ μ) (hprod : θ * θ' = μ - k) (hNμ : N * μ = (k - θ) * (k - θ')) (hk : θ' < k)
    (key : 0 ≤ (-(θ' / (θ - θ'))) ^ 2 +
      2 * (-(θ' / (θ - θ'))) * (-((θ - θ')⁻¹ * ((k - θ') * N⁻¹))) +
        (((θ - θ')⁻¹) ^ 2 + 2 * (θ - θ')⁻¹ * (-((θ - θ')⁻¹ * ((k - θ') * N⁻¹)))) * θ) :
    (θ + 1) * (k + θ + 2 * θ * θ') ≤ (k + θ) * (θ' + 1) ^ 2 := by
  -- Clear the denominators `(θ - θ')² N` of the coefficient.
  have hY : 0 ≤ N * θ' ^ 2 + N * θ + 2 * (k - θ') * (θ' - θ) := by
    convert mul_nonneg (mul_nonneg (sq_nonneg (θ - θ')) hN.le) key using 1
    field_simp
    ring
  have hT : (k - θ') * ((k + θ) * (θ' + 1) ^ 2 - (θ + 1) * (k + θ + 2 * θ * θ')) =
      μ * (N * θ' ^ 2 + N * θ + 2 * (k - θ') * (θ' - θ)) := by
    linear_combination (-θ - θ' ^ 2) * hNμ -
      (2 * k * θ - 2 * k * θ' - 2 * θ * θ' + 2 * θ' ^ 2) * hprod
  exact sub_nonneg.1 <| (mul_nonneg_iff_of_pos_left (sub_pos.2 hk)).1 (hT ▸ mul_nonneg hμ hY)

omit [DecidableEq V] in
/-- **The Krein conditions.** A strongly regular graph with parameters `(n, k, ℓ, μ)` that is
neither complete nor edgeless, with restricted eigenvalues `r > s`, satisfies
`(r + 1)(k + r + 2rs) ≤ (k + r)(s + 1)²` and `(s + 1)(k + s + 2rs) ≤ (k + s)(r + 1)²`
(Brouwer–Haemers, §9.1.8). -/
theorem IsSRGWith.krein_conditions (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    (srgEigenvalueR k ℓ μ + 1) *
        (k + srgEigenvalueR k ℓ μ + 2 * srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ) ≤
      (k + srgEigenvalueR k ℓ μ) * (srgEigenvalueS k ℓ μ + 1) ^ 2 ∧
    (srgEigenvalueS k ℓ μ + 1) *
        (k + srgEigenvalueS k ℓ μ + 2 * srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ) ≤
      (k + srgEigenvalueS k ℓ μ) * (srgEigenvalueR k ℓ μ + 1) ^ 2 := by
  classical
  obtain ⟨hrs, hN, hprod, hNμ, hsk⟩ := h.krein_params htop hbot
  have hE := h.completeOrthogonalIdempotents htop hbot
  constructor
  · -- The first condition comes from `E_r ∘ E_r`.
    exact krein_le_of_coeff_nonneg hrs.ne' hN μ.cast_nonneg hprod hNμ hsk <|
      krein_nonneg_of_mul_eq_smul (idempotentR_eq_smul_one_add k ℓ μ) (hE.idem 1)
        (h.idempotentR_ne_zero htop hbot) h.adjMatrix_mul_idempotentR
        (of_one_mul_eq_zero (hE.ortho (i := 0) (j := 1) (by decide)))
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · -- For `μ = 0`, `r = k` and `s = -1`.
    have hk : (1 : ℝ) ≤ k := by
      exact_mod_cast (Nat.le_add_left 1 ℓ).trans (h.lt_of_ne_bot hbot)
    rw [Nat.cast_zero, mul_zero, zero_eq_mul, or_iff_left (sub_pos.2 hsk).ne', sub_eq_zero] at hNμ
    rw [← hNμ, Nat.cast_zero, zero_sub] at hprod
    have hs : srgEigenvalueS k ℓ 0 = -1 :=
      mul_left_cancel₀ (zero_lt_one.trans_le hk).ne' (by rw [hprod, mul_neg_one])
    rw [← hNμ, hs]
    nlinarith
  · -- For `μ > 0` it comes from `E_s ∘ E_s`, with `r` and `s` exchanged.
    rw [mul_right_comm 2]
    exact krein_le_of_coeff_nonneg (sub_ne_zero.2 (sub_pos.1 hrs).ne) hN μ.cast_nonneg
      (by rw [mul_comm, hprod]) (by rw [hNμ, mul_comm]) (h.srgEigenvalueR_lt hμ hbot) <|
      krein_nonneg_of_mul_eq_smul (idempotentS_eq_smul_one_add k ℓ μ) (hE.idem 2)
        (h.idempotentS_ne_zero htop hbot) h.adjMatrix_mul_idempotentS
        (of_one_mul_eq_zero (hE.ortho (i := 0) (j := 2) (by decide)))

end SimpleGraph
