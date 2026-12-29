/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Defs
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Operators that shift a family of submodules

Let `w i` be a family of submodules of a module `M`, such as the weight spaces of a module. Let
`e r` be a family of operators on `M` that map `w i` into `w (f i r)`, where for each `i` only
finitely many of the `w (f i r)` are nonzero. Then every vector of the sum of the `w i` is killed by
all but finitely many of the operators `e r`. For operators indexed by the natural numbers this says
that they act locally nilpotently on the sum.

The condition holds if only finitely many of the `w i` are nonzero and for each `i` the indices
`f i r` are distinct. It can also hold if infinitely many of the `w i` are nonzero.

The operators may come from any type acting distributively on `M`. They need not commute with the
scalars, and the sum of the `w i` need not be direct.

## Main results

* `Submodule.hasFiniteSupport_smul_of_mem_iSup`: for `x ∈ ⨆ i, w i`, the family `r ↦ e r • x` has
  finite support.
-/

public section

namespace Submodule

/-- **Operators that shift a family of submodules.** If `e r` maps `w i` into `w (f i r)`, and for
each `i` only finitely many of the `w (f i r)` are nonzero, then every vector in the sum of the
`w i` is killed by all but finitely many of the `e r`. -/
theorem hasFiniteSupport_smul_of_mem_iSup {ι κ R A M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [DistribSMul A M] {w : ι → Submodule R M} {e : κ → A} {f : ι → κ → ι}
    (hfin : ∀ i, {r | w (f i r) ≠ ⊥}.Finite)
    (he : ∀ i, ∀ x ∈ w i, ∀ r, e r • x ∈ w (f i r)) {x : M} (hx : x ∈ ⨆ i, w i) :
    (fun r ↦ e r • x).HasFiniteSupport := by
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    exact (hfin i).subset fun r hr ↦
      (Submodule.ne_bot_iff _).mpr ⟨_, he i x hx r, hr⟩
  | zero =>
    simp only [smul_zero]
    exact Function.hasFiniteSupport_zero
  | add x y _ _ hx hy =>
    simp only [smul_add]
    exact hx.add hy

end Submodule
