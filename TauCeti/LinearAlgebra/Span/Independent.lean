/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.Order.SupIndep

/-!
# Spans and sums in an independent family of submodules

Let `M` be a module over a ring. If every vector of a family in `M` lies in a member of an
independent family of submodules, then the span of the vectors meets each of these submodules in the
span of the vectors assigned to it. The sum of an independent family of free submodules is free.
A nonzero vector of a member of an independent family lies in the sum of some of the members only if
its own member is one of them.

## Main results

* `iSupIndep.span_range_inf_eq`: the intersection of the span with a member of the family.
* `iSupIndep.free_iSup`: the sum of free independent submodules is free.
* `iSupIndep.mem_biSup_iff_of_mem`: a nonzero vector of `P i` lies in the sum of the `P j` with the
  property `p j` exactly when `p i` holds.
-/

public section

namespace iSupIndep

/-- Let the submodules `P i` be independent. A nonzero vector of `P i` lies in the sum of the `P j`
with the property `p j` exactly when `i` has this property. -/
theorem mem_biSup_iff_of_mem {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {P : ι → Submodule R M} (hP : iSupIndep P) {p : ι → Prop} {i : ι} {x : M} (hx : x ∈ P i)
    (hx₀ : x ≠ 0) : x ∈ ⨆ (j) (_ : p j), P j ↔ p i :=
  ⟨fun h ↦ by_contra fun hi ↦
    hx₀ (Submodule.disjoint_def.mp (hP.disjoint_biSup (y := {j | p j}) hi) x hx h),
    fun h ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem h hx)⟩

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] {P : ι → Submodule R M}

/-- Let the submodules `P i` of a module over a ring be independent, and let `x k ∈ P (d k)` for
every `k`. Then the span of all `x k` meets `P i` in the span of the `x k` with `d k = i`. -/
theorem span_range_inf_eq (hP : iSupIndep P) {κ : Type*} {x : κ → M} {d : κ → ι}
    (hx : ∀ k, x k ∈ P (d k)) (i : ι) :
    Submodule.span R (Set.range x) ⊓ P i = Submodule.span R (x '' {k | d k = i}) := by
  have hle (j : ι) : Submodule.span R (x '' {k | d k = j}) ≤ P j :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl, rfl⟩; exact hx k)
  have hun : ⋃ j, x '' {k | d k = j} = Set.range x := by ext; simp
  rw [← hP.iSup_inf_eq_of_le hle i, ← Submodule.span_iUnion, hun]

/-- The sum of an independent family of free submodules of a module over a ring is free. -/
theorem free_iSup (hP : iSupIndep P) [∀ i, Module.Free R (P i)] : Module.Free R ↥(⨆ i, P i) := by
  classical
  rw [Submodule.iSup_eq_range_dfinsupp_lsum]
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ hP.dfinsupp_lsum_injective)

end iSupIndep
