/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.Ring.Int
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet

/-!
# Integral bases with nonnegative coordinates in each other

Let `b` and `b'` be two bases of a free `ℤ`-module `M` such that every vector of each basis has
nonnegative coordinates in the other basis. Then the two bases consist of the same vectors: there
is an equivalence `e` of their index sets with `b' (e k) = b k`
(`Module.Basis.exists_equiv_apply_eq_of_repr_nonneg`).

Equivalently, the change-of-basis matrices are mutually inverse matrices with nonnegative integer
entries, and such matrices are permutation matrices. The two bases define the same closed
dual chamber, so `Module.Basis.exists_equiv_apply_eq_smul_of_dualFace_empty_eq` matches
their rays. The reverse coordinate shows that each positive integer scale factor divides one.

Over `ℝ` the conclusion fails, since `b'` may rescale `b` by positive factors. For the simplicial
cones of a smooth vertex of a Delzant polytope this is the statement that the cone determines its
primitive inward normals.
-/

public section

namespace Module.Basis

variable {ι κ M : Type*} [AddCommGroup M]

/-- **Integral bases with nonnegative coordinates in each other agree up to reindexing.** If
every vector of the basis `b` of a `ℤ`-module has nonnegative coordinates in the basis `b'`, and
every vector of `b'` has nonnegative coordinates in `b`, then there is an equivalence `e` of the
index sets with `b' (e k) = b k` for every `k`. -/
theorem exists_equiv_apply_eq_of_repr_nonneg (b : Basis ι ℤ M)
    (b' : Basis κ ℤ M) (h : ∀ l k, 0 ≤ b.repr (b' l) k) (h' : ∀ k l, 0 ≤ b'.repr (b k) l) :
    ∃ e : ι ≃ κ, ∀ k, b' (e k) = b k := by
  have hface : b.dualFace ∅ = b'.dualFace ∅ := by
    ext x
    simp only [mem_dualFace_iff, Set.forall_mem_empty, true_and]
    constructor
    · intro hx l
      exact (b.apply_of_mem_dualFace_of_repr_nonneg hx
        (y := x) (by simp [hx]) (h l)).1
    · intro hx k
      exact (b'.apply_of_mem_dualFace_of_repr_nonneg hx
        (y := x) (by simp [hx]) (h' k)).1
  obtain ⟨e, he⟩ := b.exists_equiv_apply_eq_smul_of_dualFace_empty_eq b' hface
  refine ⟨e, fun k ↦ ?_⟩
  obtain ⟨hp, hk⟩ := he k
  have hone := congrArg (b'.coord (e k)) hk
  rw [map_smul, coord_apply, coord_apply, repr_self, Finsupp.single_eq_same, smul_eq_mul] at hone
  rw [Int.eq_one_of_mul_eq_one_right hp.le hone.symm, one_smul] at hk
  exact hk

end Module.Basis
