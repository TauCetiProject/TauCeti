/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.RingTheory.Valuation.AddValuation
import Mathlib.Tactic.Linarith

/-!
# Coordinate growth under a semilinear map

A scalar map preserving valuation lower bounds and a matrix carrying each slope
to weakly smaller slopes give affine bounds on all iterates.
-/

public section

open Finset Module

variable {R K V ι : Type*} [Ring R] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module R V]

/-- The valuation of each coordinate grows at least at its row slope when nonzero
matrix entries carry larger slopes to smaller ones or preserve them. -/
theorem Module.Basis.le_addValuation_repr_iterate
    (B : Basis ι R V) (v : AddValuation R (WithTop K))
    (σ : R →+* R) (hv : ∀ z, v z ≤ v (σ z)) (D : V →ₛₗ[σ] V)
    (b s : ι → K)
    (hD : ∀ i j, B.repr (D (B j)) i ≠ 0 →
      ↑(b i - b j + s i) ≤ v (B.repr (D (B j)) i) ∧ s i ≤ s j)
    (x : V) (hx : ∀ i, ↑(b i) ≤ v (B.repr x i)) (m : ℕ) (i : ι) :
    ↑(b i + (m : K) * s i) ≤ v (B.repr (D^[m] x) i) := by
  induction m generalizing i with
  | zero => simpa using hx i
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← B.linearCombination_repr (D^[m] x),
      Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, map_smulₛₗ, RingHom.id_apply, sum_apply, smul_apply,
      smul_eq_mul]
    apply AddValuation.map_le_sum
    intro j _
    by_cases hz : B.repr (D (B j)) i = 0
    · simp [hz]
    obtain ⟨hl, hs⟩ := hD i j hz
    rw [AddValuation.map_mul]
    refine le_trans ?_ (add_le_add ((ih j).trans (hv _)) hl)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := K) m)]
