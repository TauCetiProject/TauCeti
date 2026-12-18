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
`θ = r`, `θ = s`. For such a matrix `E * E = (p + qθ) E` with `p + qθ ≠ 0`, so a multiple of `E`
is a symmetric idempotent, hence positive semidefinite, and so is its Hadamard square by the Schur
product theorem. The Hadamard square of `E` is `(p² + 2pt) I + (q² + 2qt) A + t² J`, and
multiplying it by `E` gives `(p² + 2pt + (q² + 2qt) θ) E`, so this coefficient is nonnegative.
For `E_r`, after clearing denominators with `r s = μ - k` and `n μ = (k - r)(k - s)`, this is the
first condition; for `E_s` it is the second. The route is direct: the Krein parameters of
association schemes are not used.

## Main results

* `SimpleGraph.hadamard_self_smul_one_add_smul_adjMatrix_add_smul_of_one`: the Hadamard square
  of `p I + q A + t J`.
* `SimpleGraph.krein_nonneg_of_mul_eq_smul`: for a nonzero `E = p I + q A + t J` with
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

/-- **The Krein inequality for one idempotent.** If `E = p I + q A + t J` is nonzero, with
`A E = θ E` and `J E = 0`, then `0 ≤ p² + 2pt + (q² + 2qt) θ`. Here `E * E = λ E` with
`λ = p + qθ ≠ 0`, so `λ⁻¹ E` is a symmetric idempotent, hence positive semidefinite; by the Schur
product theorem so is its Hadamard square `λ⁻² (E ∘ E)`, and `(E ∘ E) E` is the number above
times `E`. -/
theorem krein_nonneg_of_mul_eq_smul {E : Matrix V V ℝ} {p q t θ : ℝ}
    (hE : E = p • 1 + q • G.adjMatrix ℝ + t • of fun _ _ ↦ 1) (hne : E ≠ 0)
    (hA : G.adjMatrix ℝ * E = θ • E) (hJ : (of fun _ _ ↦ (1 : ℝ)) * E = 0) :
    0 ≤ p ^ 2 + 2 * p * t + (q ^ 2 + 2 * q * t) * θ := by
  have hEE : E * E = (p + q * θ) • E := by
    conv_lhs => arg 1; rw [hE]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, hA, hJ,
      smul_zero, add_zero, smul_smul, ← add_smul]
  have hT : Eᵀ = E := by
    rw [hE, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_smul,
      transpose_one, transpose_adjMatrix]
    rfl
  have hc0 : p + q * θ ≠ 0 := fun h0 ↦ hne <| conjTranspose_mul_self_eq_zero.1 <| by
    rw [conjTranspose_eq_transpose_of_trivial, hT, hEE, h0, zero_smul]
  -- `F = λ⁻¹ E` is a symmetric idempotent, hence positive semidefinite.
  set F := (p + q * θ)⁻¹ • E
  have hF : F.PosSemidef := by
    have hFF : Fᴴ * F = F := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, hT, smul_mul_smul_comm, hEE,
        smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    simpa only [hFF] using posSemidef_conjTranspose_mul_self F
  refine nonneg_of_mul_nonneg_right ?_ (inv_pos.2 (sq_pos_of_ne_zero hc0))
  rw [mul_comm]
  refine (hF.hadamard hF).nonneg_of_mul_eq_smul hne ?_
  simp only [F, smul_hadamard, hadamard_smul, smul_smul, smul_mul_assoc]
  conv_lhs => rw [hE, hadamard_self_smul_one_add_smul_adjMatrix_add_smul_of_one, ← hE]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, hA, hJ,
    smul_zero, add_zero, smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp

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

/-- `E_s = (r / (r - s)) I - (r - s)⁻¹ A + (r - s)⁻¹ (k - r) n⁻¹ J`. -/
private theorem idempotentS_eq_smul_one_add (k ℓ μ : ℕ) :
    G.idempotentS k ℓ μ =
      (srgEigenvalueR k ℓ μ / (srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)) • 1 +
        (-(srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹) • G.adjMatrix ℝ +
          ((srgEigenvalueR k ℓ μ - srgEigenvalueS k ℓ μ)⁻¹ *
            (((k : ℝ) - srgEigenvalueR k ℓ μ) * (Fintype.card V : ℝ)⁻¹)) •
            of fun _ _ ↦ 1 := by
  rw [idempotentS_def]
  module

omit [DecidableEq V] in
/-- `J E = 0` follows from `(J / n) E = 0`. -/
private theorem of_one_mul_eq_zero {E : Matrix V V ℝ} (hn : (Fintype.card V : ℝ) ≠ 0)
    (h : ((Fintype.card V : ℝ)⁻¹ • of fun _ _ ↦ (1 : ℝ)) * E = 0) :
    (of fun _ _ ↦ (1 : ℝ)) * E = 0 := by
  rwa [smul_mul_assoc, smul_eq_zero_iff_right (inv_ne_zero hn)] at h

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

omit [DecidableEq V] in
/-- **The first Krein condition**, from the positive semidefiniteness of `E_r ∘ E_r`. -/
private theorem IsSRGWith.krein_conditionR (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    (srgEigenvalueR k ℓ μ + 1) *
        (k + srgEigenvalueR k ℓ μ + 2 * srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ) ≤
      (k + srgEigenvalueR k ℓ μ) * (srgEigenvalueS k ℓ μ + 1) ^ 2 := by
  classical
  obtain ⟨hc, hN, hprod, hNμ, hsk⟩ := h.krein_params htop hbot
  have key := krein_nonneg_of_mul_eq_smul (idempotentR_eq_smul_one_add k ℓ μ)
    (h.idempotentR_ne_zero htop hbot)
    h.adjMatrix_mul_idempotentR (of_one_mul_eq_zero hN.ne'
      ((h.completeOrthogonalIdempotents htop hbot).ortho (i := 0) (j := 1) (by decide)))
  set r := srgEigenvalueR k ℓ μ
  set s := srgEigenvalueS k ℓ μ
  set N := (Fintype.card V : ℝ)
  -- Clear the denominators `(r - s)² n` of the Krein coefficient.
  have hY : 0 ≤ N * s ^ 2 + N * r + 2 * (k - s) * (s - r) := by
    have hYeq : N * s ^ 2 + N * r + 2 * (k - s) * (s - r) =
        ((r - s) ^ 2 * N) * ((-(s / (r - s))) ^ 2 + 2 * (-(s / (r - s))) *
          (-((r - s)⁻¹ * (((k : ℝ) - s) * N⁻¹))) + (((r - s)⁻¹) ^ 2 + 2 * (r - s)⁻¹ *
            (-((r - s)⁻¹ * (((k : ℝ) - s) * N⁻¹)))) * r) := by
      field_simp
      ring
    rw [hYeq]
    exact mul_nonneg (by positivity) key
  have hT : ((k : ℝ) - s) * ((k + r) * (s + 1) ^ 2 - (r + 1) * (k + r + 2 * r * s)) =
      μ * (N * s ^ 2 + N * r + 2 * (k - s) * (s - r)) := by
    linear_combination (-r - s ^ 2) * hNμ - (2 * k * r - 2 * k * s - 2 * r * s + 2 * s ^ 2) * hprod
  have := (mul_nonneg_iff_of_pos_left (sub_pos.2 hsk)).mp
    (hT ▸ mul_nonneg (Nat.cast_nonneg μ) hY)
  linarith

omit [DecidableEq V] in
/-- **The second Krein condition**, from the positive semidefiniteness of `E_s ∘ E_s`. -/
private theorem IsSRGWith.krein_conditionS (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) :
    (srgEigenvalueS k ℓ μ + 1) *
        (k + srgEigenvalueS k ℓ μ + 2 * srgEigenvalueR k ℓ μ * srgEigenvalueS k ℓ μ) ≤
      (k + srgEigenvalueS k ℓ μ) * (srgEigenvalueR k ℓ μ + 1) ^ 2 := by
  classical
  obtain ⟨hc, hN, hprod, hNμ, hsk⟩ := h.krein_params htop hbot
  have key := krein_nonneg_of_mul_eq_smul (idempotentS_eq_smul_one_add k ℓ μ)
    (h.idempotentS_ne_zero htop hbot)
    h.adjMatrix_mul_idempotentS (of_one_mul_eq_zero hN.ne'
      ((h.completeOrthogonalIdempotents htop hbot).ortho (i := 0) (j := 2) (by decide)))
  have hℓk : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast h.lt_of_ne_bot hbot
  rcases Nat.eq_zero_or_pos μ with hμ | hμ
  · -- For `μ = 0`, `r = k` and `s = -1`.
    subst hμ
    set r := srgEigenvalueR k ℓ 0
    set s := srgEigenvalueS k ℓ 0
    have hr : r = k := by
      have : ((k : ℝ) - r) * (k - s) = 0 := by rw [← hNμ]; simp
      rcases mul_eq_zero.1 this with h0 | h0 <;> linarith
    have hs : s = -1 := by
      rw [hr] at hprod
      have hk : (0 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
      refine mul_left_cancel₀ hk.ne' ?_
      push_cast at hprod
      linarith
    rw [hr, hs]
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hrk := h.srgEigenvalueR_lt hμ hbot
  set r := srgEigenvalueR k ℓ μ
  set s := srgEigenvalueS k ℓ μ
  set N := (Fintype.card V : ℝ)
  -- Clear the denominators `(r - s)² n` of the Krein coefficient.
  have hY : 0 ≤ N * r ^ 2 + N * s + 2 * (k - r) * (r - s) := by
    have hYeq : N * r ^ 2 + N * s + 2 * (k - r) * (r - s) =
        ((r - s) ^ 2 * N) * ((r / (r - s)) ^ 2 + 2 * (r / (r - s)) *
          ((r - s)⁻¹ * (((k : ℝ) - r) * N⁻¹)) + ((-(r - s)⁻¹) ^ 2 + 2 * (-(r - s)⁻¹) *
            ((r - s)⁻¹ * (((k : ℝ) - r) * N⁻¹))) * s) := by
      field_simp
      ring
    rw [hYeq]
    exact mul_nonneg (by positivity) key
  have hT : ((k : ℝ) - r) * ((k + s) * (r + 1) ^ 2 - (s + 1) * (k + s + 2 * r * s)) =
      μ * (N * r ^ 2 + N * s + 2 * (k - r) * (r - s)) := by
    linear_combination (-r ^ 2 - s) * hNμ - (-2 * k * r + 2 * k * s + 2 * r ^ 2 - 2 * r * s) * hprod
  have := (mul_nonneg_iff_of_pos_left (sub_pos.2 hrk)).mp
    (hT ▸ mul_nonneg (Nat.cast_nonneg μ) hY)
  linarith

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
      (k + srgEigenvalueS k ℓ μ) * (srgEigenvalueR k ℓ μ + 1) ^ 2 :=
  ⟨h.krein_conditionR htop hbot, h.krein_conditionS htop hbot⟩

end SimpleGraph
