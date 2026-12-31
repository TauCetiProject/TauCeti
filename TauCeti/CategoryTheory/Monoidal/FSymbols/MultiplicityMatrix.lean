/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Multiplicity matrices of fusion rules

The multiplicities `N_{ab}^c` of fusion rules `N` give for every label `a` a square matrix `N_a`
with entries `N_a[b, c] = N_{ab}^c`. An isomorphism of fusion rules `σ` permutes the rows and the
columns of these matrices: `N'_{σa}[σb, σc] = N_a[b, c]`. For a finite label set, the matrices of
`a` and `σa` therefore have the same trace, characteristic polynomial and sum of entries. So an
automorphism can send `a` only to a label for which these three agree.

The fusion rules need not be associative.

## Main definitions

* `TauCeti.FusionRules.multiplicityMatrix`: the matrix `N_a`.

## Main results

* `TauCeti.FusionRules.Equiv.multiplicityMatrix_submatrix`: `N'_{σa}[σb, σc] = N_a[b, c]`.
* `TauCeti.FusionRules.Equiv.apply_multiplicityMatrix_eq`: for fusion rules `N` and `N'` on the same
  label set, a function of square matrices that is invariant under simultaneous permutations of rows
  and columns has the same value at `N_a` and `N'_{σa}`.
* `TauCeti.FusionRules.Equiv.trace_multiplicityMatrix`,
  `TauCeti.FusionRules.Equiv.charpoly_multiplicityMatrix` and
  `TauCeti.FusionRules.Equiv.sum_multiplicityMatrix`: the trace, the characteristic polynomial and
  the sum of the entries, for finite label sets.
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
  rw [← _root_.Equiv.symm_apply_eq, Matrix.reindex_symm, Matrix.reindex_apply,
    _root_.Equiv.symm_symm, coe_toEquiv, multiplicityMatrix_submatrix]

/-- **Invariants of labels.** Let `σ` be an isomorphism of fusion rules `N` and `N'` on the same
label set. A function of square matrices that does not change when the rows and the columns are
permuted by the same permutation has the same value at the multiplicity matrices of `a` and `σ a`.
-/
theorem apply_multiplicityMatrix_eq {X : Type*} (f : Matrix ι ι ℕ → X)
    (hf : ∀ (e : ι ≃ ι) (M : Matrix ι ι ℕ), f (M.submatrix e e) = f M) {N' : FusionRules ι}
    (σ : N.Equiv N') (a : ι) : f (N'.multiplicityMatrix (σ a)) = f (N.multiplicityMatrix a) := by
  rw [← σ.multiplicityMatrix_submatrix a, ← coe_toEquiv, hf]

section Fintype

variable [Fintype ι] [Fintype ι']

/-- The multiplicity matrices of `a` and `σ a` have the same trace. -/
theorem trace_multiplicityMatrix :
    (N'.multiplicityMatrix (σ a)).trace = (N.multiplicityMatrix a).trace := by
  rw [σ.multiplicityMatrix_apply_eq_reindex a, Matrix.trace_reindex_self]

/-- The multiplicity matrices of `a` and `σ a` have the same sum of entries. -/
theorem sum_multiplicityMatrix :
    ∑ b, ∑ c, N'.multiplicityMatrix (σ a) b c = ∑ b, ∑ c, N.multiplicityMatrix a b c :=
  (Fintype.sum_equiv σ.toEquiv _ _ fun b ↦ Fintype.sum_equiv σ.toEquiv _ _ fun c ↦ by simp).symm

/-- The multiplicity matrices of `a` and `σ a` have the same characteristic polynomial, over every
commutative ring. -/
theorem charpoly_multiplicityMatrix [DecidableEq ι] [DecidableEq ι'] (R : Type*) [CommRing R] :
    ((N'.multiplicityMatrix (σ a)).map (Nat.cast : ℕ → R)).charpoly =
      ((N.multiplicityMatrix a).map (Nat.cast : ℕ → R)).charpoly := by
  rw [σ.multiplicityMatrix_apply_eq_reindex a, ← Matrix.reindex_map, Matrix.charpoly_reindex]

end Fintype

end Equiv

end TauCeti.FusionRules
