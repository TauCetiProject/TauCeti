/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Finite-outcome POVMs and finite Naimark dilation

A finite-outcome positive operator-valued measure (POVM) on `ℂⁿ` with `outcomes` outcomes is a
family `effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ` of positive semidefinite matrices
summing to the identity (`TauCeti.FinitePOVM`).

This file proves the finite-dimensional Naimark dilation theorem: every `M : FinitePOVM n outcomes`
is the compression `M.effect i = Vᴴ * Q i * V` of a finite projection-valued measure `Q` on `ℂᵐ`
by an isometry `V : Matrix (Fin m) (Fin n) ℂ` (`Vᴴ * V = 1`). The minimal dilation has dimension
`m = ∑ i, (M.effect i).rank` (`FinitePOVM.exists_minimal_dilation`), which satisfies
`m ≤ n * outcomes` (`naimark_dilation_finite`).

The minimal construction spectrally decomposes each positive semidefinite effect `M.effect i`,
retains only its nonzero eigenvalues to form the factor `B i : Matrix (S i) (Fin n) ℂ` with
`(B i)ᴴ * B i = M.effect i`, stacks the factors vertically into `V`, and takes `Q i` to be the
diagonal coordinate projection onto the `i`-th block.

## Main declarations

* `TauCeti.FinitePOVM n outcomes`: finite-outcome POVMs on `ℂⁿ`.
* `FinitePOVM.ext`, `isHermitian_effect`, `effect_nonneg`, `effect_le_one`, `sum_rank_le`,
  `outcomes_pos_of_pos`: characteristic API, contractivity, and rank bound.
* `FinitePOVM.exists_minimal_dilation`: minimal-rank Naimark dilation of dimension
  `∑ i, (M.effect i).rank` with pairwise orthogonal projections and spanning minimality.
* `TauCeti.naimark_dilation_finite`: every `FinitePOVM n outcomes` dilates to a finite PVM on
  `ℂᵐ` with `m ≤ n * outcomes`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Theorem 4.6.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Doklady) Acad.
  Sci. URSS 41 (1943), 359–361.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix

namespace TauCeti

/-! ## Finite-outcome POVMs -/

/-- A finite-outcome positive operator-valued measure (POVM) on `ℂⁿ`: positive semidefinite
`n × n` complex matrices summing to the identity. -/
structure FinitePOVM (n outcomes : ℕ) where
  /-- The effect matrices indexed by outcomes. -/
  effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ
  /-- Each effect matrix is positive semidefinite. -/
  positive : ∀ i, (effect i).PosSemidef
  /-- The effects sum to the identity matrix. -/
  complete : ∑ i, effect i = 1

namespace FinitePOVM

variable {n outcomes : ℕ}

/-- Two finite-outcome POVMs are equal if they agree on every outcome. -/
@[ext]
theorem ext {M N : FinitePOVM n outcomes} (h : ∀ i, M.effect i = N.effect i) : M = N := by
  cases M; cases N; congr; exact funext h

/-- Each effect of a finite POVM is Hermitian. -/
theorem isHermitian_effect (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    (M.effect i).IsHermitian :=
  (M.positive i).isHermitian

/-- Each effect of a finite POVM is nonnegative in the Loewner matrix order. -/
theorem effect_nonneg (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    0 ≤ M.effect i :=
  Matrix.nonneg_iff_posSemidef.mpr (M.positive i)

/-- Contractivity: every effect of a finite POVM satisfies `M.effect i ≤ 1`. -/
theorem effect_le_one (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    M.effect i ≤ 1 := by
  rw [← sub_nonneg, ← M.complete, ← Finset.sum_erase_add Finset.univ M.effect (Finset.mem_univ i),
    add_sub_cancel_right]
  exact Finset.sum_nonneg fun j _ => M.effect_nonneg j

/-- The sum of the ranks of the effects of a finite POVM on `ℂⁿ` is at most `n * outcomes`. -/
theorem sum_rank_le (M : FinitePOVM n outcomes) :
    ∑ i, (M.effect i).rank ≤ n * outcomes := by
  calc ∑ i, (M.effect i).rank
      ≤ ∑ _i : Fin outcomes, n := Finset.sum_le_sum fun i _ => (M.effect i).rank_le_height
    _ = n * outcomes := by simp [mul_comm]

/-- A finite POVM on a positive-dimensional space has at least one outcome. -/
theorem outcomes_pos_of_pos (M : FinitePOVM n outcomes) (hn : 0 < n) : 0 < outcomes := by
  by_contra h
  have h0 : outcomes = 0 := Nat.eq_zero_of_not_pos h
  subst h0
  have hc := M.complete
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
  have := congrFun (congrFun hc ⟨0, hn⟩) ⟨0, hn⟩
  simp at this

/-! ## Minimal-rank finite Naimark dilation helpers -/

/-- The subtype of nonzero-eigenvalue indices of a Hermitian matrix. -/
private abbrev NonzeroEigIdx {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : Type :=
  {j : Fin n // hA.eigenvalues j ≠ 0}

/-- Spectral square-root factor restricted to the nonzero eigenvalues of a positive semidefinite
matrix `A`, satisfying `Bᴴ * B = A`. -/
private noncomputable def psdFactor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : Matrix (NonzeroEigIdx hA.isHermitian) (Fin n) ℂ :=
  fun j k => (Real.sqrt (hA.isHermitian.eigenvalues j.val) : ℂ) *
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ j.val k

private lemma psdFactor_conjTranspose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : (psdFactor hA)ᴴ * psdFactor hA = A := by
  let hH := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  ext a b
  rw [Matrix.mul_apply]
  have hterm (j : Fin n) :
      (Real.sqrt (hH.eigenvalues j) : ℂ) * (Real.sqrt (hH.eigenvalues j) : ℂ) =
        (hH.eigenvalues j : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg j)
  have hsub :
      ∑ j : NonzeroEigIdx hH, (psdFactor hA)ᴴ a j * psdFactor hA j b =
      ∑ j ∈ Finset.univ.filter fun j : Fin n => hH.eigenvalues j ≠ 0,
        U a j * (hH.eigenvalues j : ℂ) * Uᴴ j b := by
    refine Finset.sum_bij (fun j _ => j.val) (fun j _ => by simp [j.property])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, psdFactor, star_mul, Complex.star_def,
      Complex.conj_ofReal, starRingEnd_self_apply]
    calc U a j.val * (Real.sqrt (hH.eigenvalues j.val) : ℂ) *
            ((Real.sqrt (hH.eigenvalues j.val) : ℂ) * Uᴴ j.val b)
        = U a j.val *
            ((Real.sqrt (hH.eigenvalues j.val) : ℂ) * (Real.sqrt (hH.eigenvalues j.val) : ℂ)) *
            Uᴴ j.val b := by ring
      _ = U a j.val * (hH.eigenvalues j.val : ℂ) * Uᴴ j.val b := by rw [hterm j.val]
  rw [hsub, Finset.sum_filter]
  have hfilt :
      ∑ j : Fin n, (if hH.eigenvalues j ≠ 0 then U a j * (hH.eigenvalues j : ℂ) * Uᴴ j b else 0) =
      ∑ j : Fin n, U a j * (hH.eigenvalues j : ℂ) * Uᴴ j b :=
    Finset.sum_congr rfl fun j _ => by by_cases hj : hH.eigenvalues j = 0 <;> simp [hj]
  rw [hfilt]
  have hspec := congrFun (congrFun hH.spectral_theorem a) b
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, U] using hspec.symm

/-- Coordinate projection onto the rows whose `e.symm`-tag equals `i`. -/
private def blockDiag {m outcomes : ℕ} {S : Fin outcomes → Type}
    (e : (Σ i, S i) ≃ Fin m) (i : Fin outcomes) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun r => if (e.symm r).fst = i then (1 : ℂ) else 0

private lemma isStarProjection_blockDiag {m outcomes : ℕ} {S : Fin outcomes → Type}
    (e : (Σ i, S i) ≃ Fin m) (i : Fin outcomes) :
    IsStarProjection (blockDiag e i) := by
  refine (isStarProjection_iff' (p := blockDiag e i)).mpr ⟨?_, ?_⟩
  · ext r s
    simp only [blockDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; by_cases h : (e.symm r).fst = i <;> simp [h]
    · simp [hrs]
  · ext r s
    simp only [blockDiag, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; by_cases h : (e.symm r).fst = i <;> simp [h]
    · simp [hrs, Ne.symm hrs]

private lemma blockDiag_mul_eq_zero {m outcomes : ℕ} {S : Fin outcomes → Type}
    (e : (Σ i, S i) ≃ Fin m) {i j : Fin outcomes} (hij : i ≠ j) :
    blockDiag e i * blockDiag e j = 0 := by
  ext r s
  simp only [blockDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
  by_cases hrs : r = s
  · subst hrs
    by_cases hri : (e.symm r).fst = i
    · simp [hri, hij]
    · simp [hri]
  · simp [hrs]

private lemma sum_blockDiag {m outcomes : ℕ} {S : Fin outcomes → Type}
    (e : (Σ i, S i) ≃ Fin m) : ∑ i : Fin outcomes, blockDiag e i = 1 := by
  ext r s
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp [blockDiag]
  · simp [blockDiag, hrs]

private lemma minimalDilation_compression (M : FinitePOVM n outcomes) {m : ℕ}
    (e : (Σ i : Fin outcomes, NonzeroEigIdx (M.positive i).isHermitian) ≃ Fin m)
    (i : Fin outcomes) :
    let V : Matrix (Fin m) (Fin n) ℂ :=
      fun r k => psdFactor (M.positive (e.symm r).fst) (e.symm r).snd k
    Vᴴ * blockDiag e i * V = M.effect i := by
  intro V
  ext a b
  rw [Matrix.mul_apply]
  have hVQ (r : Fin m) : (Vᴴ * blockDiag e i) a r =
      if (e.symm r).fst = i then star (V r a) else 0 := by
    simp [blockDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp_rw [hVQ, ite_mul, zero_mul]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  have hinner (i' : Fin outcomes) :
      ∑ j : NonzeroEigIdx (M.positive i').isHermitian,
        (if i' = i then star (V (e ⟨i', j⟩) a) * V (e ⟨i', j⟩) b else 0) =
      if i' = i then ((psdFactor (M.positive i))ᴴ * psdFactor (M.positive i)) a b else 0 := by
    by_cases hi : i' = i
    · subst hi
      simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [V]
      rw [e.symm_apply_apply]
    · simp [hi]
  simp_rw [hinner]
  simp [psdFactor_conjTranspose_mul_self (M.positive i)]

private lemma psdFactor_mul_eigenvector_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (j j' : NonzeroEigIdx hA.isHermitian) :
    let hH := hA.isHermitian
    let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
    let ξ : Fin n → ℂ := fun k => ((Real.sqrt (hH.eigenvalues j.val))⁻¹ : ℂ) * U k j.val
    ∑ k : Fin n, psdFactor hA j' k * ξ k = if j' = j then 1 else 0 := by
  intro hH U ξ
  have hpos : 0 < hH.eigenvalues j.val :=
    lt_of_le_of_ne (hA.eigenvalues_nonneg j.val) (Ne.symm j.property)
  have hsqrt_ne : (Real.sqrt (hH.eigenvalues j.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hunit := congrFun
    (congrFun (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property) j'.val) j.val
  have hrew : ∑ k : Fin n, psdFactor hA j' k * ξ k =
      (Real.sqrt (hH.eigenvalues j'.val) : ℂ) * ((Real.sqrt (hH.eigenvalues j.val))⁻¹ : ℂ) *
        (Uᴴ * U) j'.val j.val := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [psdFactor, ξ, U]; ring
  rw [hrew, show (Uᴴ * U) j'.val j.val = (1 : Matrix (Fin n) (Fin n) ℂ) j'.val j.val from hunit]
  by_cases hjj : j' = j
  · subst hjj; simp; field_simp [hsqrt_ne]
  · have hval : j'.val ≠ j.val := fun h => hjj (Subtype.ext h)
    simp [hjj, hval]

private lemma minimalDilation_mulVec_single (M : FinitePOVM n outcomes) {m : ℕ}
    (e : (Σ i : Fin outcomes, NonzeroEigIdx (M.positive i).isHermitian) ≃ Fin m) (r : Fin m) :
    let V : Matrix (Fin m) (Fin n) ℂ :=
      fun t k => psdFactor (M.positive (e.symm t).fst) (e.symm t).snd k
    ∃ (i : Fin outcomes) (ξ : Fin n → ℂ), (blockDiag e i * V).mulVec ξ = Pi.single r 1 := by
  intro V
  rcases hsym : e.symm r with ⟨i, j⟩
  let hH := (M.positive i).isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let ξ : Fin n → ℂ := fun k => ((Real.sqrt (hH.eigenvalues j.val))⁻¹ : ℂ) * U k j.val
  refine ⟨i, ξ, ?_⟩
  ext s
  have hQV : ((blockDiag e i * V).mulVec ξ) s =
      if (e.symm s).fst = i then (V.mulVec ξ) s else 0 := by
    simp [blockDiag, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
  rw [hQV, Pi.single_apply]
  rcases hsyms : e.symm s with ⟨i', j'⟩
  by_cases hi : i' = i
  · subst hi
    simp only [↓reduceIte, Matrix.mulVec, dotProduct, V]
    have hsnd : ∑ k, psdFactor (M.positive (e.symm s).fst) (e.symm s).snd k * ξ k =
        ∑ k, psdFactor (M.positive i') j' k * ξ k := by
      generalize e.symm s = p at hsyms ⊢
      subst hsyms; rfl
    rw [hsnd, psdFactor_mul_eigenvector_inv (M.positive i') j j']
    have hs_iff : s = r ↔ j' = j :=
      ⟨fun h => by
          subst h; rw [hsym] at hsyms; exact (eq_of_heq (Sigma.mk.inj_iff.mp hsyms).2).symm,
       fun h => by subst h; exact e.symm.injective (hsyms.trans hsym.symm)⟩
    simp [hs_iff]
  · have hsr : s ≠ r := fun h =>
      hi (by subst h; rw [hsym] at hsyms; exact (Sigma.mk.inj_iff.mp hsyms).1.symm)
    simp [hi, hsr]

/-- **Minimal-rank finite Naimark dilation**: every `M : FinitePOVM n outcomes` is the compression
`M.effect i = Vᴴ * Q i * V` of a pairwise orthogonal finite PVM `Q` on `ℂᵐ` with
`m = ∑ i, (M.effect i).rank` by an isometry `V : Matrix (Fin m) (Fin n) ℂ`, and the ranges of
`Q i * V` span `ℂᵐ`. -/
theorem exists_minimal_dilation (M : FinitePOVM n outcomes) :
    let m := ∑ i, (M.effect i).rank
    ∃ (V : Matrix (Fin m) (Fin n) ℂ) (Q : Fin outcomes → Matrix (Fin m) (Fin m) ℂ),
      Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1 ∧
      (∀ i, M.effect i = Vᴴ * Q i * V) ∧
      Submodule.span ℂ {v : Fin m → ℂ | ∃ (i : Fin outcomes) (ξ : Fin n → ℂ),
        v = (Q i * V).mulVec ξ} = ⊤ := by
  classical
  intro m
  have hcard : Fintype.card (Σ i : Fin outcomes, NonzeroEigIdx (M.positive i).isHermitian) = m := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ =>
      ((M.positive i).isHermitian.rank_eq_card_non_zero_eigs).symm
  let e := Fintype.equivFinOfCardEq hcard
  let V : Matrix (Fin m) (Fin n) ℂ :=
    fun r k => psdFactor (M.positive (e.symm r).fst) (e.symm r).snd k
  have hcomp := minimalDilation_compression M e
  have hQsum := sum_blockDiag e
  have hViso : Vᴴ * V = 1 := by
    calc Vᴴ * V = Vᴴ * (∑ i, blockDiag e i) * V := by rw [hQsum, Matrix.mul_one]
      _ = ∑ i, Vᴴ * blockDiag e i * V := by simp [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i, M.effect i := Finset.sum_congr rfl fun i _ => hcomp i
      _ = 1 := M.complete
  have hspan : Submodule.span ℂ {v : Fin m → ℂ | ∃ (i : Fin outcomes) (ξ : Fin n → ℂ),
      v = (blockDiag e i * V).mulVec ξ} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [show v = ∑ r : Fin m, v r • Pi.single r (1 : ℂ) by
      ext s; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    obtain ⟨i, ξ, hξ⟩ := minimalDilation_mulVec_single M e r
    exact Submodule.subset_span ⟨i, ξ, hξ.symm⟩
  exact ⟨V, blockDiag e, hViso, isStarProjection_blockDiag e,
    fun _ _ hij => blockDiag_mul_eq_zero e hij, hQsum, fun i => (hcomp i).symm, hspan⟩

end FinitePOVM

/-- **Finite Naimark dilation**: every finite-outcome POVM on `ℂⁿ` is the compression of a finite
PVM on `ℂᵐ` by an isometry, with `m ≤ n * outcomes`. -/
theorem naimark_dilation_finite {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    ∃ (m : ℕ) (V : Matrix (Fin m) (Fin n) ℂ) (Q : Fin outcomes → Matrix (Fin m) (Fin m) ℂ),
      m ≤ n * outcomes ∧ Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧ ∑ i, Q i = 1 ∧
        ∀ i, M.effect i = Vᴴ * Q i * V := by
  obtain ⟨V, Q, hViso, hQstar, _, hQsum, hcomp, _⟩ := M.exists_minimal_dilation
  exact ⟨∑ i, (M.effect i).rank, V, Q, M.sum_rank_le, hViso, hQstar, hQsum, hcomp⟩

end TauCeti
