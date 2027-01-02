/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Ideal
import TauCeti.Order.Directed

/-!
# Locally cyclic modules

A module `M` over a semiring `A` is *locally cyclic* when its cyclic submodules `A ∙ x` form a
directed family, that is, when every finitely generated submodule of `M` lies in a cyclic one.
For instance, a module that is the union of a chain of cyclic submodules is locally cyclic, and so
is the fraction field of a commutative domain.

## Main results

* `Directed.directed_span_singleton_of_iSup_eq_top`: a directed union of cyclic submodules is
  locally cyclic.
* `Directed.exists_monotone_iSup_span_singleton_eq_top`: a countably generated locally cyclic
  module is the union of an increasing sequence of cyclic submodules.
* `LinearMap.eq_zero_of_apply_eq_zero_of_directed`: over a semiring without zero divisors, a
  linear functional on a locally cyclic module that vanishes at a nonzero element is zero.

## References

* B. L. Osofsky, *Homological dimension and the continuum hypothesis*, Trans. Amer. Math. Soc.
  132 (1968), 217–230, proof of Lemma 7.3, p. 227, for the vanishing of functionals.
-/

public section

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]

namespace Directed

open Submodule

/-- If `M` is the union of a directed family of cyclic submodules `A ∙ a i`, for instance of a
chain of them, then `M` is locally cyclic: its cyclic submodules form a directed family. -/
theorem directed_span_singleton_of_iSup_eq_top {ι : Type*} {a : ι → M}
    (hdir : Directed (· ≤ ·) fun i ↦ A ∙ a i) (htop : ⨆ i, A ∙ a i = ⊤) :
    Directed (· ≤ ·) fun x : M ↦ A ∙ x := by
  cases isEmpty_or_nonempty ι
  · -- Over an empty family `M` is zero, so any element bounds any two.
    have h0 (x : M) : x = 0 := by
      simpa using (htop ▸ mem_top : x ∈ ⨆ i, A ∙ a i)
    exact fun x y ↦ ⟨x, le_rfl, by rw [h0 x, h0 y]⟩
  have hmem (x : M) : ∃ i, x ∈ A ∙ a i :=
    (mem_iSup_of_directed _ hdir).mp (htop ▸ mem_top)
  exact hdir.of_forall_exists
    (fun x ↦ (hmem x).imp fun _ hx ↦ (span_singleton_le_iff_mem _ _).mpr hx)
    (fun i ↦ ⟨a i, le_rfl⟩)

/-- A countably generated locally cyclic module is the union of an increasing sequence of cyclic
submodules. -/
theorem exists_monotone_iSup_span_singleton_eq_top
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) {s : Set M} (hs : s.Countable)
    (hspan : span A s = ⊤) :
    ∃ z : ℕ → M, Monotone (fun n ↦ A ∙ z n) ∧ ⨆ n, A ∙ z n = ⊤ := by
  have := hs.toEncodable
  -- Order `M` by inclusion of cyclic submodules. The upper bounds of each generator are cofinal,
  -- so some increasing sequence meets all these sets.
  let : Preorder M := .lift fun x ↦ A ∙ x
  let D (x : s) : Order.Cofinal M :=
    ⟨{y | A ∙ x.val ≤ A ∙ y}, fun y ↦ (h x y).imp fun _ hw ↦ hw⟩
  refine ⟨Order.sequenceOfCofinals 0 D, Order.sequenceOfCofinals.monotone 0 D,
    top_le_iff.mp (hspan ▸ span_le.mpr fun x hx ↦ ?_)⟩
  exact mem_iSup_of_mem _
    (Order.sequenceOfCofinals.encode_mem 0 D ⟨x, hx⟩ (mem_span_singleton_self x))

end Directed

/-- Over a semiring without zero divisors, a linear functional on a locally cyclic module that
vanishes at a nonzero element is zero: a nonzero linear functional on such a module vanishes only
at zero. -/
theorem LinearMap.eq_zero_of_apply_eq_zero_of_directed [NoZeroDivisors A] (f : M →ₗ[A] A)
    (h : Directed (· ≤ ·) fun x : M ↦ A ∙ x) {x : M} (hx : x ≠ 0) (hfx : f x = 0) : f = 0 := by
  ext y
  -- Write `x = a • z` and `y = b • z` for a common `z`; then `0 = f x = a * f z` with `a ≠ 0`.
  obtain ⟨z, hxz, hyz⟩ := h x y
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.span_singleton_le_iff_mem _ _).mp hxz)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.span_singleton_le_iff_mem _ _).mp hyz)
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  have hfz : f z = 0 := (mul_eq_zero.mp (by simpa using hfx)).resolve_left ha
  simp [hfz]
