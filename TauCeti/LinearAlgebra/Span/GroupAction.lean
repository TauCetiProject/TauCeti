/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spans and commuting scalar actions

Scalar operators preserving zero and addition (`DistribSMul`) and commuting with a module's scalar
multiplication (`SMulCommClass`) are determined by their values on any spanning subset.
Consequently, restricting such a faithful action to an invariant subset spanning the module remains
faithful (`SubMulAction.faithfulSMul_of_span_eq_top`). The acting type needs no monoid structure.

If a scalar operator of this kind maps a set `s` into the span of a set `t`, then it maps the span
of `s` into the span of `t` (`TauCeti.smul_mem_span_of_forall_smul_mem`). For instance, the span
over `R` of a subset of a module over an `R`-algebra is stable under an element of the algebra that
maps the subset into it. `TauCeti.DistribMulAction.smul_mem_span_of_forall_smul_mem` is the version
for `s = t` and an action that is semilinear over `R`.
-/

public section

namespace SubMulAction

/-- A faithful action by scalar operators preserving zero and addition and commuting with the
module's scalar multiplication remains faithful on any invariant subset spanning the module. -/
theorem faithfulSMul_of_span_eq_top {G R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [DistribSMul G M] [SMulCommClass G R M] [FaithfulSMul G M] (p : SubMulAction G M)
    (hp : Submodule.span R (p : Set M) = ⊤) : FaithfulSMul G p where
  eq_of_smul_eq_smul {g h} hgh := eq_of_smul_eq_smul (α := M) fun x ↦
    LinearMap.congr_fun
      (LinearMap.ext_on (f := DistribSMul.toLinearMap R M g)
        (g := DistribSMul.toLinearMap R M h) hp fun y hy ↦ by
          simpa only [SubMulAction.val_smul, DistribSMul.toLinearMap_apply] using
            congrArg Subtype.val (hgh ⟨y, hy⟩)) x

end SubMulAction

namespace TauCeti

open Submodule

/-- If `b` maps `s` into the `R`-span of `t`, and the action of `b` commutes with `R`, then `b` maps
the `R`-span of `s` into the `R`-span of `t`. -/
theorem smul_mem_span_of_forall_smul_mem {R B M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribSMul B M] [SMulCommClass B R M] {s t : Set M} {b : B}
    (h : ∀ x ∈ s, b • x ∈ span R t) {x : M} (hx : x ∈ span R s) : b • x ∈ span R t :=
  (map_span_le (DistribSMul.toLinearMap R M b) s (span R t)).mpr h (mem_map_of_mem hx)

end TauCeti
