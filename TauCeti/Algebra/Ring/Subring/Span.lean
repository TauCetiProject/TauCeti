/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spans over a subring

For subrings `A ≤ S` of a ring `R`, the span over `S` of the `A`-span of a subset of an `R`-module
is its span over `S`.

For a subring `S` of a division ring `K`, the `S`-submodule of `K` spanned by a nonzero element `g`
consists of the elements `f` with `f / g ∈ S`. So `g ∈ M` generates the `S`-submodule of `K` spanned
by a subset `M` exactly when `S` contains all quotients `f / g` with `f ∈ M`.

## Main results

* `Subring.span_span_of_le`: `span S (span A s) = span S s` for subrings `A ≤ S`.
* `Subring.mem_span_singleton_iff_div_mem`: `f ∈ span S {g} ↔ f / g ∈ S` for `g ≠ 0`.
* `Subring.span_eq_span_singleton_iff`: `g ∈ M` generates `span S M` exactly when `f / g ∈ S` for
  every `f ∈ M`.
-/

public section

open Submodule

namespace Subring

/-- The span over a larger subring `S` of the span over `A` of a set is its span over `S`. -/
@[simp]
theorem span_span_of_le {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {A S : Subring R}
    (h : A ≤ S) (s : Set V) : span S (span A s : Set V) = span S s := by
  let := Module.compHom S (inclusion h)
  have : IsScalarTower A S V := ⟨fun a b v ↦ mul_smul (a : R) (b : R) v⟩
  exact span_span_of_tower A S s

variable {K : Type*} [DivisionRing K] {S : Subring K} {M : Set K} {f g : K}

/-- For a nonzero element `g` of a division ring, the `S`-submodule spanned by `g` consists of the
elements `f` with `f / g ∈ S`. -/
theorem mem_span_singleton_iff_div_mem (hg : g ≠ 0) : f ∈ span S {g} ↔ f / g ∈ S := by
  simp [mem_span_singleton, smul_def, ← eq_div_iff hg]

/-- A nonzero element `g ∈ M` generates `S·M` exactly when `S` contains the quotients `f / g` with
`f ∈ M`. -/
theorem span_eq_span_singleton_iff (hgM : g ∈ M) (hg : g ≠ 0) :
    span S M = span S {g} ↔ ∀ f ∈ M, f / g ∈ S := by
  rw [← span_le.2 (Set.singleton_subset_iff.2 (subset_span hgM)) |>.ge_iff_eq', span_le]
  exact forall₂_congr fun _ _ ↦ mem_span_singleton_iff_div_mem hg

end Subring
