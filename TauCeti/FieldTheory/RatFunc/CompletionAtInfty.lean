/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.FieldTheory.RatFunc.Valuation

/-!
# Polynomials in the completion at infinity

`RatFunc.CompletionAtInfty k` is Mathlib's completion `k((T⁻¹))` of `k(T)` for the valuation at
infinity. This file makes it an algebra over the polynomial ring `k[X]`, through `k(T)`, and
computes the valuation of the image of a polynomial: `p` has valuation less than `exp n` exactly
when `deg p < n`, so that `|p| = q ^ deg p` in the normalization `|T| = q`.

Over a finite field `k` it follows that only finitely many polynomials have valuation at most any
given bound (`RatFunc.CompletionAtInfty.finite_setOf_valued_algebraMap_le`): `k[X]` is discrete in
`k((T⁻¹))`. Consequently every polynomial lattice `M · k[X]ⁿ`, for `M ∈ GL n (k((T⁻¹)))`, meets
every ball of `k((T⁻¹))ⁿ` in a finite set
(`RatFunc.CompletionAtInfty.finite_setOf_mem_coefficientLattice_and_forall_le`), as used for the
polynomial lattices of Browning–Sawin, *A geometric version of the circle method*, §6.
-/

public section

open Polynomial

namespace RatFunc.CompletionAtInfty

variable (k : Type*) [Field k] [DecidableEq (RatFunc k)]

/-- The polynomial ring `k[X]` acts on `k((T⁻¹))` through `k(T)`. -/
noncomputable instance instAlgebraPolynomial : Algebra k[X] (CompletionAtInfty k) :=
  ((algebraMap (RatFunc k) (CompletionAtInfty k)).comp (algebraMap k[X] (RatFunc k))).toAlgebra

instance : IsScalarTower k[X] (RatFunc k) (CompletionAtInfty k) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : FaithfulSMul k[X] (CompletionAtInfty k) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 <| by
    rw [IsScalarTower.algebraMap_eq k[X] (RatFunc k)]
    exact (algebraMap (RatFunc k) _).injective.comp (IsFractionRing.injective _ _)

variable {k}

/-- The valuation of `k((T⁻¹))` extends the valuation at infinity of `k(T)`. -/
@[simp]
theorem valued_algebraMap (r : RatFunc k) :
    Valued.v (algebraMap (RatFunc k) (CompletionAtInfty k) r) = inftyValuation k r :=
  @Valued.extensionValuation_apply_coe _ _ _ _ (inftyValued k) r

/-- A polynomial has valuation less than `exp n` in `k((T⁻¹))` exactly when its degree is less
than `n`. -/
theorem valued_algebraMap_lt_exp_iff {p : k[X]} {n : ℕ} :
    Valued.v (algebraMap k[X] (CompletionAtInfty k) p) < WithZero.exp (n : ℤ) ↔
      p.degree < n := by
  rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k), valued_algebraMap,
    inftyValuation_algebraMap_lt_exp_iff]

/-- Over a finite field, only finitely many polynomials have valuation at most `γ` in
`k((T⁻¹))`. -/
theorem finite_setOf_valued_algebraMap_le [Finite k] (γ : WithZero (Multiplicative ℤ)) :
    {p : k[X] | Valued.v (algebraMap k[X] (CompletionAtInfty k) p) ≤ γ}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, γ < WithZero.exp (n : ℤ) := by
    rcases eq_or_ne γ 0 with rfl | hγ
    · exact ⟨0, WithZero.zero_lt_coe _⟩
    · refine ⟨(WithZero.log γ).toNat + 1, ?_⟩
      calc γ = WithZero.exp (WithZero.log γ) := (WithZero.exp_log hγ).symm
        _ < _ := WithZero.exp_lt_exp.2 (by omega)
  have : Finite (degreeLT k n) := .of_equiv _ (degreeLTEquiv k n).toEquiv.symm
  refine (Set.toFinite (degreeLT k n : Set k[X])).subset fun p hp ↦ ?_
  exact mem_degreeLT.2 (valued_algebraMap_lt_exp_iff.1 (lt_of_le_of_lt hp hn))

/-- **Polynomial lattices are discrete.** Over a finite field `k`, the polynomial lattice
`M · k[X]ⁿ` of `M ∈ GL n (k((T⁻¹)))` meets every closed ball, and hence every open ball, in a finite
set (Browning–Sawin, *A geometric version of the circle method*, §6). -/
theorem finite_setOf_mem_coefficientLattice_and_forall_le [Finite k] {n : Type*} [Fintype n]
    [DecidableEq n] (M : GL n (CompletionAtInfty k)) (γ : WithZero (Multiplicative ℤ)) :
    {u | u ∈ (M.coefficientLattice : Submodule k[X] (n → CompletionAtInfty k)) ∧
      ∀ i, Valued.v (u i) ≤ γ}.Finite :=
  Matrix.GeneralLinearGroup.finite_setOf_mem_coefficientLattice_and_forall_le Valued.v
    finite_setOf_valued_algebraMap_le M γ

end RatFunc.CompletionAtInfty
