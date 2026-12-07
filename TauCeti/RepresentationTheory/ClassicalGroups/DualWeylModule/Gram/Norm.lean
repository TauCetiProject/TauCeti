/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Singular-value operator norm bounds for Schur matrices in the Weyl Gram norm

For a rectangular matrix `z : Matrix (Fin N') (Fin N) ℂ` and Young diagrams `μ`, `ν` with `ν`
obtained by prepending `d` full columns of height `N` to `μ`, the Hermitian adjoint formula
(`TauCeti.DualWeylModule.conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul`) expresses the
Gram norm squared of `S_ν(z) *ᵥ ξ` as `det(zᴴ * z)^d` times
`star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ (schurMatrix μ (zᴴ * z) *ᵥ ξ))`.

Diagonalizing the positive semidefinite matrix `zᴴ * z` into its decreasing eigenvalue list
`ρ = hH.eigenvalues₀` (`0 ≤ ρ`, `Antitone ρ`, `∑ i, ρ i = ∑ a, ∑ b, ‖z a b‖ ^ 2`) and conjugating
the unitary factor onto `ξ` (which preserves the Gram norm by unitary invariance) reduces the bound
to a non-negative antitone diagonal matrix `diagonal ρ`. On the tensor embedding, `diagonal ρ` acts
diagonally (`TauCeti.DualWeylModule.tensorCompound_diagonal`), and each column of height `h`
contributes a product of `h` distinct entries of `ρ`, bounded above by `∏ i < h, ρ i`. Multiplying
over all columns gives `∏ i : Fin N, ρ i ^ μ.rowLen i`, and multiplying by
`det(zᴴ * z)^d = ∏ i : Fin N, ρ i ^ d` yields the singular-value bound with exponents `ν.rowLen i`,
both at a single place and for any finite family of places `Φ`.

## Main results

* `TauCeti.DualWeylModule.prod_columnStrictFilling_le_prod_pow_rowLen`: for a non-negative antitone
  tuple `ρ : Fin N → ℝ`, the product of `ρ` over the entries of any column-strict filling `S` of
  `μ` is at most `∏ i : Fin N, ρ i ^ μ.rowLen i`.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_schurMatrix_diagonal_le`,
  `re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le`, and
  `re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_conj_diagonal_le` (in
  `TauCeti.DualWeylModule`): single-place, multi-place, and unitary-conjugate Gram norm bounds for
  non-negative antitone diagonal matrices.
* `TauCeti.DualWeylModule.exists_re_star_dotProduct_gramMatrix_mulVec_submatrix_schurMatrix_le` and
  `exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le` (in
  `TauCeti.DualWeylModule`): single-place and multi-place singular-value operator norm bounds with
  `d` full columns split off.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.
* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.

## Provenance

Adapted and generalized from `New.weylNormSq_schur_le` in `src/Lib/GLn/SchurModule/SchurNorm.lean`
of `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, formulated here in the semistandard-tableau basis using `gramMatrix`,
`tensorCompound`, and Mathlib's decreasing eigenvalues `Matrix.IsHermitian.eigenvalues₀`.
-/

public section

namespace TauCeti.DualWeylModule

open Matrix Finset
open scoped ComplexOrder

section Diagonal

variable {N : ℕ} {μ : YoungDiagram}

/-- For a non-negative antitone tuple `ρ : Fin N → ℝ` and any column-strict filling `S` of `μ`,
the product of `ρ` over all entries of `S` is at most `∏ i : Fin N, ρ i ^ μ.rowLen i`. -/
theorem prod_columnStrictFilling_le_prod_pow_rowLen {ρ : Fin N → ℝ}
    (hρ_nn : ∀ i, 0 ≤ ρ i) (hρ_anti : Antitone ρ) (S : ColumnStrictFilling N μ) :
    ∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin N)), ρ i ≤
      ∏ i : Fin N, ρ i ^ μ.rowLen i := by
  have hcol (j : Fin (μ.rowLen 0)) :
      ∏ i ∈ (S j : Finset (Fin N)), ρ i ≤
        ∏ i : Fin N, if (i : ℕ) < μ.colLen j then ρ i else 1 := by
    have hcard : (S j : Finset (Fin N)).card = μ.colLen j := (S j).property
    have hle : μ.colLen j ≤ N :=
      hcard ▸ (S j : Finset (Fin N)).card_le_univ.trans_eq (Fintype.card_fin N)
    let e := (S j : Finset (Fin N)).orderEmbOfFin hcard
    have hmap : Finset.univ.map e.toEmbedding = (S j : Finset (Fin N)) := by ext x; simp [e]
    have h1 : ∏ i ∈ (S j : Finset (Fin N)), ρ i = ∏ k : Fin (μ.colLen j), ρ (e k) := by
      rw [← hmap, Finset.prod_map]; rfl
    have h2 : ∏ k : Fin (μ.colLen j), ρ (e k) ≤ ∏ k : Fin (μ.colLen j), ρ (Fin.castLE hle k) :=
      Finset.prod_le_prod₀ (fun k _ ↦ hρ_nn _) fun ⟨k, hk⟩ _ ↦ hρ_anti <| Fin.le_def.mpr <| by
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk) (Finset.mem_univ _))
            (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
    rw [h1]
    refine h2.trans_eq ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun k _ ↦ Fin.castLE hle k) (fun k _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hle h)
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).right⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  calc ∏ j : Fin (μ.rowLen 0), ∏ i ∈ (S j : Finset (Fin N)), ρ i
      ≤ ∏ j : Fin (μ.rowLen 0), ∏ i : Fin N, if (i : ℕ) < μ.colLen j then ρ i else 1 :=
        Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hρ_nn i) fun j _ ↦ hcol j
    _ = ∏ i : Fin N, ∏ j : Fin (μ.rowLen 0), if (i : ℕ) < μ.colLen j then ρ i else 1 :=
        Finset.prod_comm
    _ = ∏ i : Fin N, ρ i ^ μ.rowLen i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        have hrow : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le _)
        refine (Finset.card_bij (t := Finset.range (μ.rowLen i))
          (fun (j : Fin (μ.rowLen 0)) _ ↦ (j : ℕ))
          (fun j hj ↦ Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_filter.mp hj).right)))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrow⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              YoungDiagram.mem_iff_lt_colLen.mp
                (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hk))⟩, rfl⟩)).trans
          (Finset.card_range _)

/-- **Multi-place Gram norm bound for non-negative antitone diagonal matrices.** For any finite
family of places `Φ` and non-negative antitone tuples `ρ τ : Fin (N τ) → ℝ`, the multi-place Gram
pairing of `kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal (ρ τ)))` is bounded by
`∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i` times the Gram norm squared. -/
theorem re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    {ρ : ∀ τ, Fin (N τ) → ℝ} (hρ_nn : ∀ τ i, 0 ≤ ρ τ i) (hρ_anti : ∀ τ, Antitone (ρ τ))
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ))) *ᵥ ξ))).re ≤
      (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i) *
        (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re := by
  classical
  let E := kroneckerPi fun τ ↦ tensorEmbedding ℂ (N τ) (μ τ)
  let D : (∀ τ, ColumnStrictFilling (N τ) (μ τ)) → ℝ :=
    fun S ↦ ∏ τ, ∏ j : Fin ((μ τ).rowLen 0), ∏ i ∈ (S τ j : Finset (Fin (N τ))), ρ τ i
  have hEG : Eᴴ * E = kroneckerPi fun τ ↦ gramMatrix ℂ (N τ) (μ τ) := by
    rw [Matrix.conjTranspose_kroneckerPi, ← Matrix.kroneckerPi_mul]
    congr 1; funext τ
    rw [conjTranspose_tensorEmbedding, gramMatrix_def]
  have hED : E * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ))) =
      diagonal (fun S ↦ (D S : ℂ)) * E := by
    rw [← Matrix.kroneckerPi_mul]
    have h1 : (fun τ ↦ tensorEmbedding ℂ (N τ) (μ τ) *
        schurMatrix (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ))) =
        fun τ ↦ tensorCompound (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ)) *
          tensorEmbedding ℂ (N τ) (μ τ) := funext fun τ ↦ tensorEmbedding_mul_schurMatrix _
    rw [h1, Matrix.kroneckerPi_mul]
    congr 1
    ext S T
    simp only [kroneckerPi_apply, tensorCompound_diagonal, diagonal_apply]
    by_cases hST : S = T
    · subst hST; simp [D]
    · obtain ⟨τ, hτ⟩ : ∃ τ, S τ ≠ T τ := by
        by_contra h; push Not at h; exact hST (funext h)
      simp only [hST, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ])
  let w := E *ᵥ ξ
  have hnorm : (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re =
      ∑ S, ‖w S‖ ^ 2 := by
    rw [← hEG, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simp only [dotProduct, w, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiag : (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
      (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ))) *ᵥ ξ))).re =
      ∑ S, D S * ‖w S‖ ^ 2 := by
    rw [← hEG, Matrix.mulVec_mulVec, Matrix.mul_assoc, hED, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simp only [dotProduct, w, mulVec_diagonal, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (w S)) (D S : ℂ), mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hdiag, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Finset.prod_le_prod₀ (fun τ _ ↦ Finset.prod_nonneg fun j _ ↦
    Finset.prod_nonneg fun i _ ↦ hρ_nn τ i) fun τ _ ↦
    prod_columnStrictFilling_le_prod_pow_rowLen (hρ_nn τ) (hρ_anti τ) (S τ)

/-- **Single-place Gram norm bound for a non-negative antitone diagonal matrix.** -/
theorem re_star_dotProduct_gramMatrix_mulVec_schurMatrix_diagonal_le
    {ρ : Fin N → ℝ} (hρ_nn : ∀ i, 0 ≤ ρ i) (hρ_anti : Antitone ρ) (ξ : BoundedSSYT N μ → ℂ) :
    (star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ (schurMatrix μ (diagonal fun i ↦ (ρ i : ℂ)) *ᵥ ξ))).re ≤
      (∏ i : Fin N, ρ i ^ μ.rowLen i) * (star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ ξ)).re := by
  let e : (Unit → BoundedSSYT N μ) ≃ BoundedSSYT N μ := Equiv.funUnique Unit _
  have h := re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le
    (Φ := Unit) (N := fun _ ↦ N) (μ := fun _ ↦ μ) (ρ := fun _ ↦ ρ)
    (fun _ ↦ hρ_nn) (fun _ ↦ hρ_anti) (ξ ∘ e)
  have hE1 (v : BoundedSSYT N μ → ℂ) :
      kroneckerPi (fun _ : Unit ↦ gramMatrix ℂ N μ) *ᵥ (v ∘ e) = (gramMatrix ℂ N μ *ᵥ v) ∘ e := by
    ext x
    exact Fintype.sum_equiv e _ _ fun y ↦ by simp [kroneckerPi_apply, e]
  have hE2 : kroneckerPi (fun _ : Unit ↦ schurMatrix μ (diagonal fun i ↦ (ρ i : ℂ))) *ᵥ (ξ ∘ e) =
      (schurMatrix μ (diagonal fun i ↦ (ρ i : ℂ)) *ᵥ ξ) ∘ e := by
    ext x
    exact Fintype.sum_equiv e _ _ fun y ↦ by simp [kroneckerPi_apply, e]
  have hdot (v w : BoundedSSYT N μ → ℂ) : star (v ∘ e) ⬝ᵥ (w ∘ e) = star v ⬝ᵥ w :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hE2, hE1, hE1, hdot, hdot] at h
  simpa using h

end Diagonal

section SingularValue

/-- **Multi-place Gram norm bound for unitary conjugates of non-negative antitone diagonal
matrices.** Conjugating a non-negative antitone diagonal matrix by a unitary matrix at each place
preserves the singular-value Gram norm bound. -/
theorem re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_conj_diagonal_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    {ρ : ∀ τ, Fin (N τ) → ℝ} (hρ_nn : ∀ τ i, 0 ≤ ρ τ i) (hρ_anti : ∀ τ, Antitone (ρ τ))
    (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ)
          ((u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) *
            (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᴴ)) *ᵥ ξ))).re ≤
      (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (μ τ).rowLen i) *
        (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re := by
  classical
  let G := kroneckerPi fun τ ↦ gramMatrix ℂ (N τ) (μ τ)
  let η := kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᴴ)) *ᵥ ξ
  have hsplit : kroneckerPi (fun τ ↦ schurMatrix (μ τ)
      ((u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) *
        (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᴴ)) =
      kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) *
      kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ))) *
      kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u τ : Matrix _ _ ℂ)ᴴ)) := by
    rw [← Matrix.kroneckerPi_mul, ← Matrix.kroneckerPi_mul]
    congr 1; funext τ; rw [schurMatrix_mul, schurMatrix_mul]
  have hGu : G * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) =
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) ((u τ : Matrix _ _ ℂ)ᴴ))ᴴ * G := by
    rw [← Matrix.kroneckerPi_mul, Matrix.conjTranspose_kroneckerPi, ← Matrix.kroneckerPi_mul]
    congr 1; funext τ
    have h1 := conjTranspose_schurMatrix_mul_gramMatrix_mul (R := ℂ) (μ := μ τ)
      ((u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᴴ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)
    simpa [Matrix.conjTranspose_conjTranspose, schurMatrix_one] using h1.symm
  have hconj : star ξ ⬝ᵥ (G *ᵥ (kroneckerPi (fun τ ↦ schurMatrix (μ τ)
      ((u τ : Matrix _ _ ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) * (u τ : Matrix _ _ ℂ)ᴴ)) *ᵥ ξ)) =
      star η ⬝ᵥ (G *ᵥ (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (diagonal fun i ↦ (ρ τ i : ℂ))) *ᵥ
        η)) := by
    rw [hsplit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGu,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hnorm_η : star η ⬝ᵥ (G *ᵥ η) = star ξ ⬝ᵥ (G *ᵥ ξ) :=
    star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix (fun τ ↦ (u τ)⁻¹) ξ ξ
  rw [hconj, ← hnorm_η]
  exact re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_diagonal_le hρ_nn hρ_anti η

/-- **Multi-place singular-value operator norm bound in the Weyl Gram norm.** For any finite family
of places `Φ`, rectangular complex matrices `z τ : Matrix (Fin (N' τ)) (Fin (N τ)) ℂ`, and diagrams
`ν τ` obtained by prepending `d τ` full columns of height `N τ` to `μ τ`, there exist non-negative
decreasing squared singular values `ρ τ : Fin (N τ) → ℝ` with
`∑ i, ρ τ i = ∑ a, ∑ b, ‖z τ a b‖ ^ 2` such that for every `ξ`,
`‖S_ν(z) *ᵥ ξ‖²_{G'} ≤ (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (ν τ).rowLen i) * ‖ξ‖²_G`. -/
theorem exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) ℂ) :
    ∃ ρ : ∀ τ, Fin (N τ) → ℝ,
      (∀ τ i, 0 ≤ ρ τ i) ∧ (∀ τ, Antitone (ρ τ)) ∧
      (∀ τ, ∑ i, ρ τ i = ∑ a, ∑ b, ‖z τ a b‖ ^ 2) ∧
      ∀ ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
        (star (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
            (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ ξ) ⬝ᵥ
          (kroneckerPi (fun τ ↦ gramMatrix ℂ (N' τ) (ν τ)) *ᵥ
            (kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
              (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) *ᵥ ξ))).re ≤
        (∏ τ, ∏ i : Fin (N τ), ρ τ i ^ (ν τ).rowLen i) *
          (star ξ ⬝ᵥ (kroneckerPi (fun τ ↦ gramMatrix ℂ (N τ) (μ τ)) *ᵥ ξ)).re := by
  classical
  have hPSD (τ : Φ) : ((z τ)ᴴ * z τ).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (z τ)
  have hH (τ : Φ) : ((z τ)ᴴ * z τ).IsHermitian := (hPSD τ).isHermitian
  let ρ : ∀ τ, Fin (N τ) → ℝ := fun τ i ↦ (hH τ).eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm i)
  have hρ_nn (τ : Φ) (i : Fin (N τ)) : 0 ≤ ρ τ i := (hPSD τ).eigenvalues₀_nonneg _
  have hρ_anti (τ : Φ) : Antitone (ρ τ) := fun i j hij ↦ (hH τ).eigenvalues₀_antitone hij
  have hρ_sum (τ : Φ) : ∑ i, ρ τ i = ∑ a, ∑ b, ‖z τ a b‖ ^ 2 := by
    have hre : ((z τ)ᴴ * z τ).trace.re = ∑ a, ∑ b, ‖z τ a b‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre, ← RCLike.re_eq_complex_re, ← (hH τ).sum_eigenvalues₀_eq_re_trace]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin (N τ)).symm) _ _ fun _ ↦ rfl
  have hdiag (τ : Φ) : ∃ u : unitaryGroup (Fin (N τ)) ℂ,
      (z τ)ᴴ * z τ = (u : Matrix _ _ ℂ) * diagonal (fun i ↦ (ρ τ i : ℂ)) * (u : Matrix _ _ ℂ)ᴴ := by
    have hD : (diagonal (fun i : Fin (N τ) ↦ (ρ τ i : ℂ))).IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
    have heq : hD.eigenvalues₀ = (hH τ).eigenvalues₀ := by
      refine hD.eigenvalues₀_eq_of_charpoly_eq (hH τ).eigenvalues₀_antitone ?_
      rw [Matrix.charpoly_diagonal]
      exact Fintype.prod_equiv (finCongr (Fintype.card_fin (N τ)).symm) _ _ fun _ ↦ rfl
    obtain ⟨U, hU, hconj⟩ := Matrix.IsHermitian.exists_unitary_conj_of_eigenvalues₀_eq hD (hH τ) heq
    exact ⟨⟨U, hU⟩, by simpa [Matrix.star_eq_conjTranspose] using hconj⟩
  choose u hu using hdiag
  refine ⟨ρ, hρ_nn, hρ_anti, hρ_sum, fun ξ ↦ ?_⟩
  have hdet (τ : Φ) : ((z τ)ᴴ * z τ).det = ((∏ i : Fin (N τ), ρ τ i : ℝ) : ℂ) := by
    rw [(hH τ).det_eq_prod_eigenvalues₀, Complex.ofReal_prod]
    exact (Fintype.prod_equiv (finCongr (Fintype.card_fin (N τ)).symm) _ _ fun _ ↦ rfl).symm
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_gramMatrix_mul hμ hν h,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  simp_rw [hdet, hu, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  rw [Complex.re_ofReal_mul]
  have hpref_nn : 0 ≤ ∏ τ, (∏ i : Fin (N τ), ρ τ i) ^ d τ :=
    Finset.prod_nonneg fun τ _ ↦ pow_nonneg (Finset.prod_nonneg fun i _ ↦ hρ_nn τ i) _
  refine (mul_le_mul_of_nonneg_left
    (re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_schurMatrix_conj_diagonal_le
      hρ_nn hρ_anti u ξ) hpref_nn).trans_eq ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h τ i i.isLt, pow_add, mul_comm]

/-- **Single-place singular-value operator norm bound in the Weyl Gram norm.** -/
theorem exists_re_star_dotProduct_gramMatrix_mulVec_submatrix_schurMatrix_le
    {N N' d : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d)
    (z : Matrix (Fin N') (Fin N) ℂ) :
    ∃ ρ : Fin N → ℝ,
      (∀ i, 0 ≤ ρ i) ∧ Antitone ρ ∧
      (∑ i, ρ i = ∑ a, ∑ b, ‖z a b‖ ^ 2) ∧
      ∀ ξ : BoundedSSYT N μ → ℂ,
        (star ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ) ⬝ᵥ
          (gramMatrix ℂ N' ν *ᵥ
            ((schurMatrix ν z).submatrix id
              (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ))).re ≤
        (∏ i : Fin N, ρ i ^ ν.rowLen i) * (star ξ ⬝ᵥ (gramMatrix ℂ N μ *ᵥ ξ)).re := by
  obtain ⟨ρ, hnn, hanti, hsum, hle⟩ :=
    exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le
      (Φ := Unit) (N := fun _ ↦ N) (N' := fun _ ↦ N') (μ := fun _ ↦ μ) (ν := fun _ ↦ ν)
      (d := fun _ ↦ d) (fun _ ↦ hμ) (fun _ ↦ hν) (fun _ ↦ h) (fun _ ↦ z)
  refine ⟨ρ (), hnn (), hanti (), hsum (), fun ξ ↦ ?_⟩
  let e₁ : (Unit → BoundedSSYT N μ) ≃ BoundedSSYT N μ := Equiv.funUnique Unit _
  let e₂ : (Unit → BoundedSSYT N' ν) ≃ BoundedSSYT N' ν := Equiv.funUnique Unit _
  have hξ := hle (ξ ∘ e₁)
  have hS : kroneckerPi (fun _ : Unit ↦ (schurMatrix ν z).submatrix id
      (BoundedSSYT.fullColumnsEquiv hμ hν h).symm) *ᵥ (ξ ∘ e₁) =
      ((schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm *ᵥ ξ) ∘ e₂ := by
    ext x
    exact Fintype.sum_equiv e₁ _ _ fun y ↦ by simp [kroneckerPi_apply, e₁, e₂]
  have hG' (v : BoundedSSYT N' ν → ℂ) :
      kroneckerPi (fun _ : Unit ↦ gramMatrix ℂ N' ν) *ᵥ (v ∘ e₂) =
        (gramMatrix ℂ N' ν *ᵥ v) ∘ e₂ := by
    ext x
    exact Fintype.sum_equiv e₂ _ _ fun y ↦ by simp [kroneckerPi_apply, e₂]
  have hG : kroneckerPi (fun _ : Unit ↦ gramMatrix ℂ N μ) *ᵥ (ξ ∘ e₁) =
      (gramMatrix ℂ N μ *ᵥ ξ) ∘ e₁ := by
    ext x
    exact Fintype.sum_equiv e₁ _ _ fun y ↦ by simp [kroneckerPi_apply, e₁]
  have hdot₁ (v w : BoundedSSYT N μ → ℂ) : star (v ∘ e₁) ⬝ᵥ (w ∘ e₁) = star v ⬝ᵥ w :=
    Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl
  have hdot₂ (v w : BoundedSSYT N' ν → ℂ) : star (v ∘ e₂) ⬝ᵥ (w ∘ e₂) = star v ⬝ᵥ w :=
    Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl
  rw [hS, hG', hG, hdot₁, hdot₂] at hξ
  simpa using hξ

end SingularValue

end TauCeti.DualWeylModule
