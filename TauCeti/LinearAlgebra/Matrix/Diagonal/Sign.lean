/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Skew-adjoint entries, signature bounds, and reindexing for diagonal sign matrices

For a sign vector `s : n → ℤˣ`, the diagonal matrix `Matrix.diagonal (fun i ↦ (s i : 𝕜))`
represents an indefinite hermitian form of signature `(card (s ⁻¹' {1}), card (s ⁻¹' {-1}))`.
Over any star-ordered field `𝕜`, the rank of an isotropic matrix `X` (`Xᴴ * diag(s) * X = 0`) is
bounded above by the multiplicity of each sign `ε : ℤˣ`. Conversely, whenever each sign occurs at
least `Fintype.card p` times in `s`, `diag(s)` reindexes to the block-diagonal form
`diag(1_p, -1_p) ⊕ diag(s₀)`. A skew-adjoint matrix for this form is skew-conjugate within
sign blocks and conjugate across opposite signs.

## Main results

* `TauCeti.diagonal_intCast_units_mem_unitary`: over a star ring, `diag(s)` is unitary.
* `Matrix.apply_eq_ite_of_conjTranspose_mul_diagonal_add_eq_zero`: the entrywise rule for a matrix
  skew-adjoint for `diag(s)`.
* `TauCeti.rank_le_card_preimage_of_isotropic`: over a star-ordered field, the rank of a matrix
  isotropic for `diag(s)` is at most `Fintype.card (s ⁻¹' {ε})` for either sign `ε : ℤˣ`.
* `TauCeti.card_le_card_preimage_of_leftInv_of_isotropic`: a left-invertible `n × p` isotropic
  matrix forces `Fintype.card p ≤ Fintype.card (s ⁻¹' {ε})` for both signs `ε : ℤˣ`.
* `TauCeti.exists_equiv_comp_eq_sumElim_one_neg_one`: if each sign occurs at least
  `Fintype.card p` times in `s : n → ℤˣ`, then `n` reindexes along `(p ⊕ p) ⊕ Fin m ≃ n` so that
  `s ∘ e` is `1` on the first copy of `p`, `-1` on the second copy, and some `s₀` on `Fin m`.
* `TauCeti.two_smul_conjTranspose_submatrix_mul_submatrix_eq`: over any ring with a star, restrict
  the rows of `A` and `B` to the coordinates of sign `c`; twice the product `A_cᴴ B_c` of the
  restrictions is `Aᴴ B + c Aᴴ diag(s) B`.
* `TauCeti.exists_submatrix_diagonal_eq_fromBlocks`: under the same multiplicity bound over any
  ring `R`, `diag(s)` reindexes to `fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (diagonal s₀)`.

## Provenance

Adapted from `New.rank_le_card_preimage_of_isotropic` and `New.exists_equiv_hyperbolicSigns` in
`src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace Matrix

/-- A matrix skew-adjoint for a diagonal sign form is skew-conjugate within each sign block
and conjugate across opposite signs. -/
theorem apply_eq_ite_of_conjTranspose_mul_diagonal_add_eq_zero
    {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocRing R] [Star R]
    {ε : n → ℤˣ} (Z : Matrix n n R)
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : R)) + diagonal (fun i ↦ (ε i : R)) * Z = 0)
    (i j : n) : Z i j = if ε i = ε j then -star (Z j i) else star (Z j i) := by
  have h : star (Z j i) * (ε j : R) + (ε i : R) * Z i j = 0 := by
    simpa only [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply,
      Matrix.zero_apply] using congrArg (fun M : Matrix n n R ↦ M i j) hZ
  rcases Int.units_eq_one_or (ε i) with hi | hi <;> rcases Int.units_eq_one_or (ε j) with hj | hj
  · simpa [hi, hj, eq_neg_iff_add_eq_zero, add_comm] using h
  · simpa [hi, hj, neg_add_eq_sub, sub_eq_zero] using h
  · have h' : star (Z j i) = Z i j := by
      simpa [hi, hj, ← sub_eq_add_neg, sub_eq_zero] using h
    simpa [hi, hj] using h'.symm
  · have h' : -star (Z j i) + -Z i j = 0 := by simpa [hi, hj] using h
    rw [← neg_add, neg_eq_zero] at h'
    simpa [hi, hj, eq_neg_iff_add_eq_zero, add_comm] using h'

end Matrix

open Matrix Fintype

namespace TauCeti

/-- Over a star ring `R`, the diagonal matrix `diag(s)` of a sign vector `s : n → ℤˣ`
is unitary: each entry is `±1`, its own star and inverse. -/
theorem diagonal_intCast_units_mem_unitary {R : Type*} [Ring R] [StarRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (s : n → ℤˣ) :
    diagonal (fun i ↦ ((s i : ℤ) : R)) ∈ unitary (Matrix n n R) := by
  rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro i
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, Unitary.mem_iff]

open scoped Classical in
/-- Over a star-ordered field `𝕜`, if a matrix `X` is isotropic for the diagonal sign matrix
`diag(s)`, then its rank is at most the number of coordinates with sign `ε`, for either sign
`ε : ℤˣ`. -/
theorem rank_le_card_preimage_of_isotropic {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] {n p : Type*} [Fintype n] [DecidableEq n] [Finite p] {s : n → ℤˣ}
    {X : Matrix n p 𝕜} (hiso : Xᴴ * diagonal (fun i ↦ (s i : 𝕜)) * X = 0) (ε : ℤˣ) :
    X.rank ≤ card (s ⁻¹' {ε}) := by
  have := Fintype.ofFinite p
  let d : n → 𝕜 := fun i ↦ (s i : 𝕜) + (ε : 𝕜)
  have hd : diagonal d = diagonal (fun i ↦ (s i : 𝕜)) + (ε : 𝕜) • (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases h : i = j <;> simp [d, h]
  have hgram : Xᴴ * X = ((ε : 𝕜) • Xᴴ) * diagonal d * X := by
    rw [hd]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [Matrix.mul_add, Matrix.add_mul, hiso]
  have hsupp (i : n) (hi : d i ≠ 0) : i ∈ s ⁻¹' {ε} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    by_contra hne
    exact hi (by simp [d, Int.units_ne_iff_eq_neg.mp hne])
  calc X.rank
      = (Xᴴ * X).rank := (Matrix.rank_conjTranspose_mul_self X).symm
    _ = (((ε : 𝕜) • Xᴴ) * diagonal d * X).rank := by rw [hgram]
    _ ≤ (diagonal d).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = card {i : n // d i ≠ 0} := Matrix.rank_diagonal d
    _ ≤ card (s ⁻¹' {ε}) := card_subtype_mono _ _ hsupp

open scoped Classical in
/-- Over a star-ordered field `𝕜`, if a left-invertible `n × p` matrix `X` is isotropic for
`diag(s)`, then each sign `ε : ℤˣ` occurs at least `Fintype.card p` times in `s`. -/
theorem card_le_card_preimage_of_leftInv_of_isotropic {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] {s : n → ℤˣ} {X : Matrix n p 𝕜} (hX : ∃ L : Matrix p n 𝕜, L * X = 1)
    (hiso : Xᴴ * diagonal (fun i ↦ (s i : 𝕜)) * X = 0) (ε : ℤˣ) :
    card p ≤ card (s ⁻¹' {ε}) := by
  obtain ⟨L, hL⟩ := hX
  have hrank : card p ≤ X.rank := by
    simpa [hL, Matrix.rank_one] using L.rank_mul_le_right X
  exact hrank.trans (rank_le_card_preimage_of_isotropic hiso ε)

open scoped Classical in
/-- If each sign `ε : ℤˣ` occurs at least `Fintype.card p` times in `s : n → ℤˣ`, then `n` can be
reindexed by `(p ⊕ p) ⊕ Fin m` so that `s` takes the value `1` on the first copy of `p`, `-1` on
the second copy, and some sign function `s₀` on `Fin m`. -/
theorem exists_equiv_comp_eq_sumElim_one_neg_one {n p : Type*} [Fintype n] [Fintype p]
    {s : n → ℤˣ} (hcard : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n),
      s ∘ e = Sum.elim (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) s₀ := by
  obtain ⟨f⟩ : Nonempty (p ↪ s ⁻¹' {1}) := Function.Embedding.nonempty_of_card_le (hcard 1)
  obtain ⟨f'⟩ : Nonempty (p ↪ s ⁻¹' {-1}) := Function.Embedding.nonempty_of_card_le (hcard (-1))
  have hf (i : p) : s (f i) = 1 ∧ s (f' i) = -1 := ⟨(f i).prop, (f' i).prop⟩
  let φ : p ⊕ p → n := Sum.elim (fun i ↦ f i) (fun i ↦ f' i)
  have hφ : φ.Injective :=
    (Subtype.val_injective.comp f.injective).sumElim (Subtype.val_injective.comp f'.injective)
      fun i j heq ↦ by simpa [hf] using congrArg s heq
  let e : (p ⊕ p) ⊕ Fin (card {a : n // a ∉ Set.range φ}) ≃ n :=
    ((Equiv.ofInjective φ hφ).sumCongr (equivFin {a : n // a ∉ Set.range φ}).symm).trans
      (Equiv.sumCompl (· ∈ Set.range φ))
  refine ⟨_, fun i ↦ s (e (.inr i)), e, funext fun x ↦ ?_⟩
  rcases x with (i | i) | i <;> simp [e, φ, hf]

open scoped Classical in
/-- If each sign `ε : ℤˣ` occurs at least `Fintype.card p` times in `s : n → ℤˣ`, then the
diagonal sign matrix `diag(s)` reindexes to the block-diagonal form `diag(1_p, -1_p) ⊕ diag(s₀)`. -/
theorem exists_submatrix_diagonal_eq_fromBlocks {R : Type*} [Ring R] {n p : Type*} [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p] {s : n → ℤˣ}
    (hcard : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n),
      (diagonal (fun i ↦ (s i : R))).submatrix e e =
        fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (diagonal (fun i ↦ (s₀ i : R))) := by
  obtain ⟨m, s₀, e, hs⟩ := exists_equiv_comp_eq_sumElim_one_neg_one hcard
  refine ⟨m, s₀, e, ?_⟩
  rw [← Matrix.diagonal_one (n := p), Matrix.diagonal_neg, Matrix.fromBlocks_diagonal,
    Matrix.fromBlocks_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hx := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) (congrFun hs x)
    rcases x with (i | i) | i <;> simpa using hx
  · simp [hxy, e.injective.eq_iff]


/-- For a sign vector `s`, restrict the rows of `A` and `B` to the coordinates of sign `c`. Twice
the product `A_cᴴ B_c` of the restrictions is `Aᴴ B + c Aᴴ diag(s) B`. -/
theorem two_smul_conjTranspose_submatrix_mul_submatrix_eq {R : Type*} [Ring R] [Star R]
    {n p q : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ) (c : ℤˣ) (A : Matrix n p R)
    (B : Matrix n q R) :
    (2 : R) • ((A.submatrix (Subtype.val : {i // s i = c} → n) id)ᴴ *
        B.submatrix (Subtype.val : {i // s i = c} → n) id) =
      Aᴴ * B + ((c : ℤ) : R) • (Aᴴ * diagonal (fun i ↦ ((s i : ℤ) : R)) * B) := by
  ext a b
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, conjTranspose_mul_diagonal_mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_subtype (Finset.univ.filter (s · = c)) (by simp)
    fun i ↦ 2 * (star (A i a) * B i b), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi, two_mul]

end TauCeti
