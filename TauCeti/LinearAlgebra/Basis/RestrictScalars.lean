/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Bases and restriction of scalars

A set spanning over the smaller scalars contains a basis over a larger division ring.
The basis can be indexed like any given basis of the ambient space.

Let `b` be a finite basis of an `S`-module `M`, and `R` a subring of `S` (an `R`-algebra `S`
without `R`-torsion). Mathlib's `Module.Basis.restrictScalars` makes `b` a basis over `R` of the
`R`-span of its vectors. The vector of that span with coordinates `n : ι → R` is, in `M`, the
vector with coordinates `fun i ↦ algebraMap R S (n i)` in `b`. This is how a sum over integer
coordinates is reindexed as a sum over the lattice `span ℤ (range b)`.

## Main results

* `Module.Basis.repr_restrictScalars_equivFun_symm`: the `b`-coordinates of the vector with
  coordinates `n` in `b.restrictScalars R` are `algebraMap R S (n i)`.
* `Module.Basis.coe_restrictScalars_equivFun_symm`: that vector, in `M`, is
  `b.equivFun.symm fun i ↦ algebraMap R S (n i)`.
-/

public section

namespace Module.Basis

/-- A set spanning over `R` contains an `E`-basis with the same index type as `b`.
In particular, any bounds on the elements of the spanning set hold for this basis. -/
theorem exists_range_subset_of_span_eq_top {ι R E V : Type*} [Semiring R] [DivisionRing E]
    [SMul R E] [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
    (b : Basis ι E V) {s : Set V} (hs : Submodule.span R s = ⊤) :
    ∃ c : Basis ι E V, Set.range c ⊆ s := by
  have h := (Submodule.span_eq_top_of_span_eq_top R E s hs).ge
  let c := Basis.ofSpan h
  refine ⟨c.reindex (c.indexEquiv b), ?_⟩
  rw [Basis.range_reindex]
  exact Basis.ofSpan_subset h

variable {ι R S M : Type*} [Finite ι] [CommRing R] [IsDomain R] [Ring S] [Nontrivial S]
  [AddCommGroup M] [Algebra R S] [Module S M] [Module R M] [IsScalarTower R S M]
  [IsTorsionFree R S] (b : Basis ι S M)

/-- The `b`-coordinates of the vector with coordinates `n` in `b.restrictScalars R` are the
images `algebraMap R S (n i)` of its coordinates. -/
@[simp↓]
theorem repr_restrictScalars_equivFun_symm (n : ι → R) (i : ι) :
    b.repr ((b.restrictScalars R).equivFun.symm n : M) i = algebraMap R S (n i) := by
  rw [← b.restrictScalars_repr_apply R, ← equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The vector with coordinates `n` in `b.restrictScalars R` is, in `M`, the vector with
coordinates `fun i ↦ algebraMap R S (n i)` in `b`. -/
theorem coe_restrictScalars_equivFun_symm (n : ι → R) :
    ((b.restrictScalars R).equivFun.symm n : M) = b.equivFun.symm fun i ↦ algebraMap R S (n i) :=
  b.equivFun.eq_symm_apply.2 <| funext fun i ↦ by
    rw [equivFun_apply, repr_restrictScalars_equivFun_symm]

end Module.Basis
