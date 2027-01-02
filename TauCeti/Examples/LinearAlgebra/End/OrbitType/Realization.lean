/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.End.OrbitType.Realization
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.XPow.SubC

/-!
# Which families of partitions are orbit types of matrices

Let `f` be a monic irreducible polynomial of degree `d` over a field. The family of partitions with
the single part `m` at `f`, and no part at any other polynomial, or with no part at all if `m = 0`,
is the orbit type of an `n × n` matrix exactly when `n = d * m`. For example, the family with the
part `1` at `X² + 1` over `ℝ` is the orbit type of the quarter turn of the plane, and of no `1 × 1`
matrix: the size of a partition is weighted by the degree of the polynomial.
-/

public section

namespace TauCeti.Examples.OrbitType

open Module.End _root_.Polynomial TauCeti.Polynomial

/-- For `m > 0`, the family of partitions with the single part `m` at `f`, and no other part. For
`m = 0`, the family with no parts. -/
noncomputable def singlePart {K : Type*} [Field K] [DecidableEq (MonicIrreducible K)]
    (f : MonicIrreducible K) (m : ℕ) (g : MonicIrreducible K) : Σ k : ℕ, k.Partition :=
  if g = f then ⟨m, .indiscrete m⟩ else ⟨0, .indiscrete 0⟩

/-- The family with the single part `m` at `f`, or with no parts if `m = 0`, is the orbit type of an
`n × n` matrix exactly when `n` is `m` times the degree of `f`. -/
theorem exists_orbitType_eq_singlePart_iff {K : Type*} [Field K]
    [DecidableEq (MonicIrreducible K)] (f : MonicIrreducible K) (m n : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) K, orbitType (Matrix.toLin' A) = singlePart f m) ↔
      f.val.natDegree * m = n := by
  have h0 (g : MonicIrreducible K) (hg : g ≠ f) : (singlePart f m g).1 = 0 := by
    simp [singlePart, hg]
  rw [Matrix.exists_orbitType_toLin'_eq_iff, Fintype.card_fin,
    finsum_eq_single _ f fun g hg ↦ by rw [h0 g hg, mul_zero]]
  have hfin : {g | (singlePart f m g).1 ≠ 0}.Finite :=
    (Set.finite_singleton f).subset fun g hg ↦ of_not_not fun hne ↦ hg (h0 g hne)
  rw [and_iff_right hfin, singlePart, ite_eq_left rfl]

/-- Over `ℝ`, the part `1` at `X² + 1` is the orbit type of a `2 × 2` matrix and of no `1 × 1`
matrix. -/
example [DecidableEq (MonicIrreducible ℝ)] (n : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, orbitType (Matrix.toLin' A) =
      singlePart ⟨X ^ 2 + 1, by monicity!, irreducible_X_sq_add_one ℝ⟩ 1) ↔ n = 2 := by
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  rw [exists_orbitType_eq_singlePart_iff, hdeg, mul_one, eq_comm]

end TauCeti.Examples.OrbitType
