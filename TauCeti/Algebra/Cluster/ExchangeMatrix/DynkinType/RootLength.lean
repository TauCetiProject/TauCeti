/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Data.Fintype.Fiber.Basic
public import TauCeti.LinearAlgebra.RootSystem.RootLength
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible

/-!
# Root lengths of exchange matrices of Dynkin type

Let `B` be a skew-symmetrizable integer matrix whose Cartan companion is the transposed Cartan
matrix `t.cartanMatrixᵀ` of a Dynkin type `t`, after a simultaneous relabelling `e`. Then the root
lengths of `t`, pulled back along `e`, skew-symmetrize `B`. When the graph of the nonzero entries
of `B` is connected, as it is when `t` is valid, all skew-symmetrizers of `B` are proportional, so
the root lengths are determined by any skew-symmetrizer up to a positive scalar.

Since mutation preserves skew-symmetrizers, this compares two matrices of the same mutation class
whose Cartan companions are transposed Cartan matrices of valid Dynkin types `t₁` and `t₂`: the
root lengths of `t₁` and `t₂` agree along the relabellings, so `t₁` and `t₂` have the same number
of simple roots of each length. This is what separates `Bₙ` from `Cₙ` in the Dynkin-type
classification of finite-type mutation classes.

## Main results

* `Matrix.preconnected_fromRel_of_cartanCompanion_eq_cartanMatrix`: a valid Dynkin type for the
  Cartan companion gives a preconnected support graph.
* `Matrix.IsSkewSymmetrizer.rootLength_of_cartanCompanion_eq`: the pulled-back root lengths
  skew-symmetrize `B`.
* `Matrix.IsSkewSymmetrizer.exists_pos_rootLength_eq_mul`: on a connected matrix they are a
  positive multiple of any skew-symmetrizer.
* `Matrix.IsSkewSymmetrizer.rootLength_eq_rootLength_of_cartanCompanion_eq` and
  `Matrix.IsSkewSymmetrizer.occCount_rootLength_eq_of_cartanCompanion_eq`: two matrices with a
  common skew-symmetrizer and Cartan companions of valid Dynkin types `t₁` and `t₂` give the same
  root lengths, hence the same number of simple roots of each length.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1.
-/

public section

open scoped Matrix

open TauCeti

namespace Matrix

variable {K : Type*} [DecidableEq K] {t : DynkinType}

/-- The graph of the nonzero entries of `B` is preconnected when the Cartan companion of `B` is the
transposed Cartan matrix of a valid Dynkin type after the simultaneous relabelling `e`. -/
theorem preconnected_fromRel_of_cartanCompanion_eq_cartanMatrix (B : Matrix K K ℤ) (ht : t.Valid)
    (e : K ≃ Fin t.rank) (hB : B.cartanCompanion = t.cartanMatrixᵀ.submatrix e e) :
    (SimpleGraph.fromRel fun i j ↦ B i j ≠ 0).Preconnected := by
  let f : diagramGraph t.cartanMatrix →g SimpleGraph.fromRel fun i j ↦ B i j ≠ 0 :=
    { toFun := e.symm
      map_rel' := fun {a b} hab ↦ by
        rw [diagramGraph_adj] at hab
        have hne : e.symm a ≠ e.symm b := e.symm.injective.ne hab.1
        have hc := congrFun₂ hB (e.symm b) (e.symm a)
        simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.apply_symm_apply,
          cartanCompanion_apply_of_ne _ hne.symm] at hc
        rw [SimpleGraph.fromRel_adj]
        refine ⟨hne, Or.inr fun h0 ↦ hab.2.1 ?_⟩
        rw [← hc, h0, abs_zero, neg_zero] }
  exact (DynkinType.connected_diagramGraph_cartanMatrix ht).preconnected.map f e.symm.surjective

end Matrix

namespace Matrix.IsSkewSymmetrizer

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ} {t : DynkinType}

/-- If the Cartan companion of a skew-symmetrizable matrix `B` is `t.cartanMatrixᵀ` after the
simultaneous relabelling `e`, then the root lengths of `t` pulled back along `e` skew-symmetrize
`B`. -/
theorem rootLength_of_cartanCompanion_eq (h : B.IsSkewSymmetrizer s) (e : K ≃ Fin t.rank)
    (hB : B.cartanCompanion = t.cartanMatrixᵀ.submatrix e e) :
    B.IsSkewSymmetrizer fun i ↦ t.rootLength (e i) where
  pos i := t.rootLength_pos (e i)
  mul_apply := h.mul_apply_eq_neg_of_mul_cartanCompanion_eq (R := ℤ) fun i j ↦ by
    simp only [Int.cast_id, hB, Matrix.submatrix_apply, Matrix.transpose_apply]
    linarith [t.cartanMatrix_mul_rootLength (e j) (e i)]

/-- If moreover the graph of the nonzero entries of `B` is connected, the pulled-back root lengths
are a positive rational multiple of the skew-symmetrizer `s`. -/
theorem exists_pos_rootLength_eq_mul (h : B.IsSkewSymmetrizer s)
    (hconn : (SimpleGraph.fromRel fun i j ↦ B i j ≠ 0).Preconnected) (e : K ≃ Fin t.rank)
    (hB : B.cartanCompanion = t.cartanMatrixᵀ.submatrix e e) :
    ∃ q : ℚ, 0 < q ∧ ∀ i, (t.rootLength (e i) : ℚ) = q * s i := by
  obtain ⟨c, hc_pos, hc⟩ :=
    h.exists_pos_and_intCast_eq_connectedComponentMk_mul (h.rootLength_of_cartanCompanion_eq e hB)
  rcases isEmpty_or_nonempty K with _ | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  refine ⟨c ((SimpleGraph.fromRel fun i j ↦ B i j ≠ 0).connectedComponentMk i₀), hc_pos _,
    fun i ↦ ?_⟩
  rw [hc i, SimpleGraph.ConnectedComponent.eq.mpr (hconn i i₀)]

omit [DecidableEq K] in
/-- Comparing two proportionality constants at a simple root of length `1`. -/
private theorem le_of_rootLength_eq_mul (hs : ∀ i, 0 < s i) {t₁ t₂ : DynkinType}
    (e₁ : K ≃ Fin t₁.rank) (e₂ : K ≃ Fin t₂.rank) {q₁ q₂ : ℚ}
    (hq₁ : ∀ i, (t₁.rootLength (e₁ i) : ℚ) = q₁ * s i)
    (hq₂ : ∀ i, (t₂.rootLength (e₂ i) : ℚ) = q₂ * s i)
    {a : Fin t₁.rank} (ha : t₁.rootLength a = 1) : q₁ ≤ q₂ := by
  have h1 : (1 : ℚ) ≤ t₂.rootLength (e₂ (e₁.symm a)) := by
    exact_mod_cast t₂.rootLength_pos (e₂ (e₁.symm a))
  have hmul : q₁ * (s (e₁.symm a) : ℚ) ≤ q₂ * (s (e₁.symm a) : ℚ) := by
    rw [← hq₁, ← hq₂, e₁.apply_symm_apply, ha]
    simpa using h1
  exact (mul_le_mul_iff_left₀ (Int.cast_pos.mpr (hs (e₁.symm a)) : (0 : ℚ) < _)).mp hmul

variable {B₁ B₂ : Matrix K K ℤ} {t₁ t₂ : DynkinType}

/-- **Root lengths along a common skew-symmetrizer.** If `B₁` and `B₂` share the skew-symmetrizer
`s`, and their Cartan companions are the transposed Cartan matrices of valid Dynkin types `t₁` and
`t₂` after relabellings `e₁` and `e₂`, then the root lengths of `t₁` and `t₂` agree along these
relabellings. -/
theorem rootLength_eq_rootLength_of_cartanCompanion_eq (h₁ : B₁.IsSkewSymmetrizer s)
    (h₂ : B₂.IsSkewSymmetrizer s)
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (e₁ : K ≃ Fin t₁.rank) (e₂ : K ≃ Fin t₂.rank)
    (hB₁ : B₁.cartanCompanion = t₁.cartanMatrixᵀ.submatrix e₁ e₁)
    (hB₂ : B₂.cartanCompanion = t₂.cartanMatrixᵀ.submatrix e₂ e₂) (i : K) :
    t₁.rootLength (e₁ i) = t₂.rootLength (e₂ i) := by
  obtain ⟨q₁, -, hq₁⟩ :=
    h₁.exists_pos_rootLength_eq_mul
      (B₁.preconnected_fromRel_of_cartanCompanion_eq_cartanMatrix ht₁ e₁ hB₁) e₁ hB₁
  obtain ⟨q₂, -, hq₂⟩ :=
    h₂.exists_pos_rootLength_eq_mul
      (B₂.preconnected_fromRel_of_cartanCompanion_eq_cartanMatrix ht₂ e₂ hB₂) e₂ hB₂
  obtain ⟨a₁, ha₁⟩ := DynkinType.exists_rootLength_eq_one ht₁
  obtain ⟨a₂, ha₂⟩ := DynkinType.exists_rootLength_eq_one ht₂
  have hq : q₁ = q₂ := le_antisymm (le_of_rootLength_eq_mul h₁.pos e₁ e₂ hq₁ hq₂ ha₁)
    (le_of_rootLength_eq_mul h₁.pos e₂ e₁ hq₂ hq₁ ha₂)
  exact Int.cast_injective (α := ℚ) (by rw [hq₁ i, hq₂ i, hq])

/-- Under the hypotheses of
`Matrix.IsSkewSymmetrizer.rootLength_eq_rootLength_of_cartanCompanion_eq`, the Dynkin types `t₁`
and `t₂` have the same number of simple roots of each length `a`. -/
theorem occCount_rootLength_eq_of_cartanCompanion_eq (h₁ : B₁.IsSkewSymmetrizer s)
    (h₂ : B₂.IsSkewSymmetrizer s)
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (e₁ : K ≃ Fin t₁.rank) (e₂ : K ≃ Fin t₂.rank)
    (hB₁ : B₁.cartanCompanion = t₁.cartanMatrixᵀ.submatrix e₁ e₁)
    (hB₂ : B₂.cartanCompanion = t₂.cartanMatrixᵀ.submatrix e₂ e₂) (a : ℤ) :
    Function.occCount t₁.rootLength a = Function.occCount t₂.rootLength a := by
  have hlen (j : Fin t₁.rank) : t₂.rootLength ((e₁.symm.trans e₂) j) = t₁.rootLength j := by
    simpa using (h₁.rootLength_eq_rootLength_of_cartanCompanion_eq h₂ ht₁ ht₂ e₁ e₂ hB₁ hB₂
      (e₁.symm j)).symm
  exact le_antisymm (Function.occCount_le_of_comp (e₁.symm.trans e₂).toEmbedding hlen a)
    (Function.occCount_le_of_comp (e₁.symm.trans e₂).symm.toEmbedding
      (fun j ↦ by simpa using (hlen ((e₁.symm.trans e₂).symm j)).symm) a)

end Matrix.IsSkewSymmetrizer
