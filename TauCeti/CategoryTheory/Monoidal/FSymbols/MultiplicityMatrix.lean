/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

/-!
# Multiplicity matrices and automorphisms of fusion rules

The multiplicities `N_{ab}^c` of fusion rules `N` give for every label `a` a square matrix `N_a`
with entries `N_a[b, c] = N_{ab}^c`. An isomorphism of fusion rules `σ` permutes the rows and the
columns of these matrices: `N'_{σa}[σb, σc] = N_a[b, c]`. Hence an automorphism can send `a` only to
a label whose matrix has the same trace, characteristic polynomial and sum of entries. It also
preserves duals: if `a'` is the only label with `N_{aa'}^u ≠ 0`, then `σa'` is the only one for
`σa`.

The fusion rules need not be associative. For the fusion rules of a monoid, the automorphisms are
the automorphisms of the monoid.

## Main definitions

* `TauCeti.FusionRules.multiplicityMatrix`: the matrix `N_a`.
* `TauCeti.FusionRules.Equiv.mulAutEquiv`: the automorphisms of the fusion rules of a monoid.

## Main results

* `TauCeti.FusionRules.Equiv.multiplicityMatrix_submatrix`: `N'_{σa}[σb, σc] = N_a[b, c]`.
* `TauCeti.FusionRules.Equiv.apply_multiplicityMatrix_eq`: a function of square matrices that is
  invariant under simultaneous permutations of rows and columns has the same value at `N_a` and
  `N_{σa}`.
* `TauCeti.FusionRules.Equiv.trace_multiplicityMatrix`,
  `TauCeti.FusionRules.Equiv.charpoly_multiplicityMatrix` and
  `TauCeti.FusionRules.Equiv.sum_multiplicityMatrix`: the trace, the characteristic polynomial and
  the sum of the entries.
* `TauCeti.FusionRules.Equiv.forall_N_unit_ne_zero_iff_eq`: duals are preserved.
-/

public section

namespace TauCeti.FusionRules

universe u u'

variable {ι : Type u} {ι' : Type u'}

/-- The **multiplicity matrix** `N_a` of a label `a`, with entries `N_a[b, c] = N_{ab}^c`. -/
def multiplicityMatrix (N : FusionRules ι) (a : ι) : Matrix ι ι ℕ := .of (N.N a)

@[simp]
theorem multiplicityMatrix_apply (N : FusionRules ι) (a b c : ι) :
    N.multiplicityMatrix a b c = N.N a b c := (rfl)

/-- The multiplicity matrix of the unit is the identity matrix. -/
@[simp]
theorem multiplicityMatrix_unit [DecidableEq ι] (N : FusionRules ι) :
    N.multiplicityMatrix N.unit = 1 := by
  ext b c
  rw [multiplicityMatrix_apply, N.N_unit_left, Matrix.one_apply]

namespace Equiv

variable {N : FusionRules ι} {N' : FusionRules ι'} (σ : N.Equiv N') (a : ι)

/-- An isomorphism of fusion rules permutes the rows and the columns of the multiplicity matrices:
`N'_{σa}[σb, σc] = N_a[b, c]`. -/
@[simp]
theorem multiplicityMatrix_submatrix :
    (N'.multiplicityMatrix (σ a)).submatrix σ σ = N.multiplicityMatrix a := by
  ext b c
  simp

/-- The multiplicity matrix of `σ a` is that of `a`, with rows and columns reindexed along `σ`. -/
theorem multiplicityMatrix_apply_eq_reindex :
    N'.multiplicityMatrix (σ a) =
      Matrix.reindex σ.toEquiv σ.toEquiv (N.multiplicityMatrix a) := by
  ext b c
  simpa using σ.map_N a (σ.symm b) (σ.symm c)

/-- **Invariants of labels.** A function of square matrices that does not change when the rows and
the columns are permuted by the same permutation has the same value at the multiplicity matrices of
`a` and `σ a`, for every automorphism `σ` of the fusion rules. -/
theorem apply_multiplicityMatrix_eq {X : Type*} (f : Matrix ι ι ℕ → X)
    (hf : ∀ (e : ι ≃ ι) (M : Matrix ι ι ℕ), f (M.submatrix e e) = f M) (σ : N.Equiv N) (a : ι) :
    f (N.multiplicityMatrix (σ a)) = f (N.multiplicityMatrix a) := by
  rw [← σ.multiplicityMatrix_submatrix a, ← coe_toEquiv, hf]

section Fintype

variable [Fintype ι] [Fintype ι']

/-- The multiplicity matrices of `a` and `σ a` have the same trace. -/
theorem trace_multiplicityMatrix :
    (N'.multiplicityMatrix (σ a)).trace = (N.multiplicityMatrix a).trace :=
  (Fintype.sum_equiv σ.toEquiv _ _ fun b ↦ by simp).symm

/-- The multiplicity matrices of `a` and `σ a` have the same sum of entries. -/
theorem sum_multiplicityMatrix :
    ∑ b, ∑ c, N'.multiplicityMatrix (σ a) b c = ∑ b, ∑ c, N.multiplicityMatrix a b c :=
  (Fintype.sum_equiv σ.toEquiv _ _ fun b ↦ Fintype.sum_equiv σ.toEquiv _ _ fun c ↦ by simp).symm

/-- The multiplicity matrices of `a` and `σ a` have the same characteristic polynomial, over every
commutative ring. -/
theorem charpoly_multiplicityMatrix [DecidableEq ι] [DecidableEq ι'] (R : Type*) [CommRing R] :
    ((N'.multiplicityMatrix (σ a)).map (Nat.cast : ℕ → R)).charpoly =
      ((N.multiplicityMatrix a).map (Nat.cast : ℕ → R)).charpoly := by
  rw [σ.multiplicityMatrix_apply_eq_reindex a, ← Matrix.charpoly_reindex σ.toEquiv]
  rfl

end Fintype

/-- **Automorphisms preserve duals.** If `a'` is the only label `b` with `N_{ab}^u ≠ 0`, then `σ a'`
is the only label `b` with `N'_{σa,b}^u ≠ 0`. -/
theorem forall_N_unit_ne_zero_iff_eq {a a' : ι} (h : ∀ b, N.N a b N.unit ≠ 0 ↔ b = a') (b : ι') :
    N'.N (σ a) b N'.unit ≠ 0 ↔ b = σ a' := by
  obtain ⟨b, rfl⟩ := σ.toEquiv.surjective b
  rw [coe_toEquiv, ← σ.map_unit, σ.map_N, h, σ.toEquiv.injective.eq_iff.symm, coe_toEquiv]

section Monoid

variable {M : Type u} [MulOneClass M] [DecidableEq M]

/-- **The automorphisms of the fusion rules of a monoid** are the automorphisms of the monoid. The
product need not be associative. -/
def mulAutEquiv : MulAut M ≃* (ofMul M).Equiv (ofMul M) where
  toFun := ofMulEquiv
  invFun σ := { σ.toEquiv with
    map_mul' a b := by
      have h := σ.map_N a b (a * b)
      rw [ofMul_N, ofMul_N, ite_eq_left rfl] at h
      exact (ite_ne_right_iff.mp (h.trans_ne one_ne_zero)).1.symm }
  left_inv e := MulEquiv.ext fun a ↦ ofMulEquiv_apply e a
  right_inv σ := ext fun a ↦ ofMulEquiv_apply _ a
  map_mul' e f := by ext; simp

@[simp]
theorem mulAutEquiv_apply (e : MulAut M) (a : M) : mulAutEquiv e a = e a :=
  ofMulEquiv_apply e a

end Monoid

end Equiv

end TauCeti.FusionRules
