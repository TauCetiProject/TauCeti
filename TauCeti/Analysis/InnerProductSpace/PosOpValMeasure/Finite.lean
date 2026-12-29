/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Finite-outcome POVMs and finite Naimark dilation

A finite-outcome positive operator-valued measure (POVM) on `ℂⁿ` with `outcomes` outcomes is a
family `effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ` of positive semidefinite matrices
summing to the identity (`TauCeti.FinitePOVM`). Every `FinitePOVM n outcomes` embeds injectively
into `PosOpValMeasure (Fin outcomes) (EuclideanSpace ℂ (Fin n))` via
`FinitePOVM.toPosOpValMeasure`.

This file proves the finite-dimensional Naimark dilation theorem: every `M : FinitePOVM n outcomes`
is the compression `M.effect i = Vᴴ * Q i * V` of a finite projection-valued measure `Q` on `ℂᵐ`
by an isometry `V : Matrix (Fin m) (Fin n) ℂ` (`Vᴴ * V = 1`). The minimal dilation has dimension
`m = ∑ i, (M.effect i).rank` (`FinitePOVM.exists_minimal_dilation`), which satisfies
`m ≤ n * outcomes` (`naimark_dilation_finite`).

The minimal construction applies the rank-sized Gram factorization
`Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le` to obtain
`B i : Matrix (Fin (M.effect i).rank) (Fin n) ℂ` with `(B i)ᴴ * B i = M.effect i` and full row
rank (hence surjective `mulVec`), stacks the factors vertically into `V`, and takes `Q i` to be the
diagonal coordinate projection onto the `i`-th block.

## Main declarations

* `TauCeti.FinitePOVM n outcomes`: finite-outcome POVMs on `ℂⁿ`.
* `FinitePOVM.ext`, `isHermitian_effect`, `effect_nonneg`, `effect_le_one`, `sum_rank_le`,
  `outcomes_pos_of_pos`: characteristic API, contractivity, and rank bound.
* `FinitePOVM.toPosOpValMeasure`, `toPosOpValMeasure_effect`, `toPosOpValMeasure_effect_singleton`,
  `toPosOpValMeasure_injective`: embedding into `PosOpValMeasure`.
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

open MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Matrix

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

/-! ## Embedding into `PosOpValMeasure` -/

/-- View a finite-outcome POVM on `ℂⁿ` as a `PosOpValMeasure` on `Fin outcomes` acting on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def toPosOpValMeasure (M : FinitePOVM n outcomes) :
    PosOpValMeasure (Fin outcomes) (EuclideanSpace ℂ (Fin n)) where
  effect B _ :=
    letI : DecidablePred (· ∈ B) := Classical.decPred _
    (∑ i ∈ Finset.univ.filter (· ∈ B), M.effect i).toEuclideanLin.toContinuousLinearMap
  diag ξ := Measure.sum fun i : Fin outcomes =>
    ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re • Measure.dirac i
  diag_finite ξ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp⟩
  inner_effect B hB ξ := by
    classical
    have hnn (i : Fin outcomes) :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr (M.positive i)).inner_nonneg_right ξ
    rw [Measure.sum_apply _ hB, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB,
      Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [ENNReal.toReal_sum fun i _ => by split_ifs <;> simp]
    push_cast
    change ⟪ξ, (∑ i ∈ Finset.univ.filter (· ∈ B), M.effect i).toEuclideanLin ξ⟫_ℂ = _
    rw [map_sum, LinearMap.sum_apply, inner_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte]
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hnn i)
      rw [ENNReal.toReal_ofReal hre]
      exact Complex.ext rfl him.symm
    · simp [hi]
  effect_univ := by
    classical
    ext ξ i
    simp [M.complete]

/-- The effect of `M.toPosOpValMeasure` on a finite set of outcomes `s` is the operator of
`∑ i ∈ s, M.effect i`. -/
theorem toPosOpValMeasure_effect (M : FinitePOVM n outcomes) (s : Finset (Fin outcomes))
    (h : MeasurableSet (s : Set (Fin outcomes))) :
    M.toPosOpValMeasure.effect s h =
      (∑ i ∈ s, M.effect i).toEuclideanLin.toContinuousLinearMap := by
  let _ : DecidablePred (· ∈ (s : Set (Fin outcomes))) := Classical.decPred _
  change (∑ i ∈ Finset.univ.filter (· ∈ (s : Set (Fin outcomes))),
    M.effect i).toEuclideanLin.toContinuousLinearMap = _
  congr 2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp

/-- The effect of `M.toPosOpValMeasure` on a singleton `{i}` is the operator of `M.effect i`. -/
@[simp]
theorem toPosOpValMeasure_effect_singleton (M : FinitePOVM n outcomes) (i : Fin outcomes)
    (h : MeasurableSet ({i} : Set (Fin outcomes))) :
    M.toPosOpValMeasure.effect {i} h = (M.effect i).toEuclideanLin.toContinuousLinearMap := by
  simpa using M.toPosOpValMeasure_effect {i} (by simp)

/-- Embedding finite-outcome POVMs into `PosOpValMeasure` is injective. -/
theorem toPosOpValMeasure_injective :
    Function.Injective (toPosOpValMeasure (n := n) (outcomes := outcomes)) := by
  intro M N h
  refine FinitePOVM.ext fun i => ?_
  have h1 := congrArg (fun E : PosOpValMeasure (Fin outcomes) (EuclideanSpace ℂ (Fin n)) =>
    E.effect {i} (MeasurableSet.singleton i)) h
  simp only [toPosOpValMeasure_effect_singleton] at h1
  exact Matrix.toEuclideanLin.injective (congrArg ContinuousLinearMap.toLinearMap h1)

/-! ## Minimal-rank finite Naimark dilation helpers -/

/-- Coordinate projection onto the rows whose `e.symm`-tag equals `i`. -/
private def blockDiag {m outcomes : ℕ} {S : Fin outcomes → Type}
    (e : (Σ i, S i) ≃ Fin m) (i : Fin outcomes) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun r => if (e.symm r).fst = i then (1 : ℂ) else 0

private lemma isStarProjection_blockDiag {m outcomes : ℕ} {S : Fin outcomes → Type}
    (e : (Σ i, S i) ≃ Fin m) (i : Fin outcomes) :
    IsStarProjection (blockDiag e i) :=
  Matrix.isStarProjection_diagonal_iff.2 fun _ => by
    split_ifs <;> simp [IsStarProjection.one, IsStarProjection.zero]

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

private lemma minimalDilation_compression {n m outcomes : ℕ} {S : Fin outcomes → Type}
    [∀ i, Fintype (S i)] (B : ∀ i : Fin outcomes, Matrix (S i) (Fin n) ℂ)
    (e : (Σ i, S i) ≃ Fin m) (i : Fin outcomes) :
    let V : Matrix (Fin m) (Fin n) ℂ := fun r k => B (e.symm r).fst (e.symm r).snd k
    Vᴴ * blockDiag e i * V = (B i)ᴴ * B i := by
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
      ∑ j : S i', (if i' = i then star (V (e ⟨i', j⟩) a) * V (e ⟨i', j⟩) b else 0) =
      if i' = i then ((B i)ᴴ * B i) a b else 0 := by
    by_cases hi : i' = i
    · subst hi
      simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [V]
      rw [e.symm_apply_apply]
    · simp [hi]
  simp_rw [hinner]
  simp

private lemma minimalDilation_mulVec_single {n m outcomes : ℕ} {S : Fin outcomes → Type}
    (B : ∀ i : Fin outcomes, Matrix (S i) (Fin n) ℂ)
    (hsurj : ∀ i, Function.Surjective (B i).mulVec)
    (e : (Σ i, S i) ≃ Fin m) (r : Fin m) :
    let V : Matrix (Fin m) (Fin n) ℂ := fun t k => B (e.symm t).fst (e.symm t).snd k
    ∃ (i : Fin outcomes) (ξ : Fin n → ℂ), (blockDiag e i * V).mulVec ξ = Pi.single r 1 := by
  classical
  intro V
  rcases hsym : e.symm r with ⟨i, j⟩
  obtain ⟨ξ, hξ⟩ := hsurj i (Pi.single j 1)
  refine ⟨i, ξ, ?_⟩
  ext s
  have hQV : ((blockDiag e i * V).mulVec ξ) s =
      if (e.symm s).fst = i then (V.mulVec ξ) s else 0 := by
    simp [blockDiag, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
  rw [hQV, Pi.single_apply]
  rcases hsyms : e.symm s with ⟨i', j'⟩
  by_cases hi : i' = i
  · subst hi
    simp only [↓reduceIte]
    have hVξ : (V.mulVec ξ) s = (B i').mulVec ξ j' := by
      simp only [Matrix.mulVec, dotProduct, V]
      generalize e.symm s = p at hsyms ⊢
      subst hsyms; rfl
    rw [hVξ, congrFun hξ j', Pi.single_apply]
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
  intro m
  choose B hB using fun i =>
    (M.positive i).exists_eq_conjTranspose_mul_self_of_rank_le
      (m := Fin (M.effect i).rank) (by simp)
  have hcard : Fintype.card (Σ i : Fin outcomes, Fin (M.effect i).rank) = m := by
    simp [Fintype.card_sigma, m]
  let e := Fintype.equivFinOfCardEq hcard
  let V : Matrix (Fin m) (Fin n) ℂ := fun r k => B (e.symm r).fst (e.symm r).snd k
  have hcomp (i : Fin outcomes) : Vᴴ * blockDiag e i * V = M.effect i :=
    (minimalDilation_compression B e i).trans (hB i).symm
  have hQsum := sum_blockDiag e
  have hViso : Vᴴ * V = 1 := by
    calc Vᴴ * V = Vᴴ * (∑ i, blockDiag e i) * V := by rw [hQsum, Matrix.mul_one]
      _ = ∑ i, Vᴴ * blockDiag e i * V := by simp [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i, M.effect i := Finset.sum_congr rfl fun i _ => hcomp i
      _ = 1 := M.complete
  have hsurj (i : Fin outcomes) : Function.Surjective (B i).mulVec := by
    change Function.Surjective (B i).mulVecLin
    refine LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_conjTranspose_mul_self (B i), ← hB i,
      Module.finrank_fin_fun]
  have hspan : Submodule.span ℂ {v : Fin m → ℂ | ∃ (i : Fin outcomes) (ξ : Fin n → ℂ),
      v = (blockDiag e i * V).mulVec ξ} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [show v = ∑ r : Fin m, v r • Pi.single r (1 : ℂ) by
      ext s; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    obtain ⟨i, ξ, hξ⟩ := minimalDilation_mulVec_single B hsurj e r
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
