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
Membership in the members of a smaller family, over any semiring, can be read off from the sum of
that family.
A nonzero vector of a member of an independent family lies in the sum of some of the members only if
its own member is one of them.

## Main results

* `iSupIndep.span_range_inf_eq`: the intersection of the span with a member of the family.
* `iSupIndep.mem_of_sub_mem_iSup`: a vector of `P i` that agrees, modulo the sum of submodules
  `L j` contained in `P j`, with a sum of vectors of the other `P j` is in `L i`.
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

/-- Let the submodules `P j` of a module over a ring be independent, and let `L j` be submodules
over a semiring `A`, which need not be related to the ring, such that every `L j` is contained in
`P j`. Let `x ∈ P i`, and let `y` be in the sum of the `P j` with `j ≠ i`. If `x - y` is in the sum
of all `L j`, then `x ∈ L i`. -/
theorem mem_of_sub_mem_iSup (hP : iSupIndep P) {A : Type*} [Semiring A] [Module A M]
    {L : ι → Submodule A M} (hL : ∀ j, ∀ z ∈ L j, z ∈ P j) {i : ι} {x y : M} (hx : x ∈ P i)
    (hy : y ∈ ⨆ j ≠ i, P j) (h : x - y ∈ ⨆ j, L j) : x ∈ L i := by
  -- `x - y = z + w`, where `z ∈ L i` and `w` is in the sum of the other `L j`
  rw [iSup_split_single _ i] at h
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.1 h
  have hw' : w ∈ ⨆ j ≠ i, P j := by
    rw [iSup_subtype'] at hw
    exact Submodule.iSup_induction _ (motive := (· ∈ ⨆ j ≠ i, P j)) hw
      (fun j v hv => Submodule.mem_iSup_of_mem j.val (Submodule.mem_iSup_of_mem j.property
        (hL _ v hv))) (zero_mem _) fun _ _ => add_mem
  -- `x - z = w + y` is in `P i` and in the sum of the others, so it is zero
  have hxz : x - z = w + y :=
    sub_eq_of_eq_add' ((sub_eq_iff_eq_add.1 hzw.symm).trans (add_assoc z w y))
  have h0 := Submodule.disjoint_def.1 (hP i) (x - z) (sub_mem hx (hL i z hz))
    (by rw [hxz]; exact add_mem hw' hy)
  rwa [sub_eq_zero.1 h0]

/-- The sum of an independent family of free submodules of a module over a ring is free. -/
theorem free_iSup (hP : iSupIndep P) [∀ i, Module.Free R (P i)] : Module.Free R ↥(⨆ i, P i) := by
  classical
  rw [Submodule.iSup_eq_range_dfinsupp_lsum]
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ hP.dfinsupp_lsum_injective)

end iSupIndep
