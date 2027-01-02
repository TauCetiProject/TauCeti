/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Group
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.RingTheory.Semisimple.EndAlgebra

/-!
# The Brauer class of the endomorphism algebra of a module

Let `M` be a nonzero finite-dimensional module over a finite-dimensional central simple `k`-algebra
`A`. Then `End_A M` is a central simple `k`-algebra, and its Brauer class is the inverse of the
class of `A`. That `End_A M` is central is `TauCeti.Algebra.isCentral_moduleEnd`, and that it is
simple is `IsSimpleRing.moduleEnd`. If `M` is simple, then the degree of `End_A M` is the index of
`A`, by `TauCeti.Algebra.deg_moduleEnd_of_isSimpleModule`.

## Main results

* `TauCeti.BrauerGroup.mk_moduleEnd`: the class of `End_A M` is the inverse of the class of `A`.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), arXiv:1401.5728.
-/

public section

namespace TauCeti.BrauerGroup

universe u

variable (k A M : Type u) [Field k] [Ring A] [_root_.Algebra k A]
  [IsSimpleRing A] [_root_.Algebra.IsCentral k A] [FiniteDimensional k A] [AddCommGroup M]
  [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]

/-- The class of the endomorphism algebra of a nonzero finite-dimensional module over `A` is the
inverse of the class of `A`. -/
@[simp]
theorem mk_moduleEnd [_root_.Algebra.IsCentral k (Module.End A M)]
    [IsSimpleRing (Module.End A M)] :
    mk (CSA.of k (Module.End A M)) = (mk (CSA.of k A))⁻¹ := by
  have : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact one_ne_zero (α := Module.End A M) (Subsingleton.elim _ _)
  obtain ⟨e⟩ := IsSimpleRing.nonempty_algEquiv_matrix_mulOpposite_end k (R := A) (M := M)
  have : NeZero (Module.finrank k M) := ⟨Module.finrank_pos.ne'⟩
  have : NeZero (Module.finrank k A) := ⟨Module.finrank_pos.ne'⟩
  rw [← inv_inj, inv_inv, ← mk_op, ← mk_matrix (CSA.of k A) (Module.finrank k M),
    ← mk_matrix (CSA.op (CSA.of k (Module.End A M))) (Module.finrank k A)]
  exact (mk_eq_mk_of_algEquiv e).symm

end TauCeti.BrauerGroup
