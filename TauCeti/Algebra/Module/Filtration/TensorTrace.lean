/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Module.Filtration.Jump

/-!
# The trace of a filtration of a scalar extension

Let `K` be an algebra over `L` and let `N` be an `L`-module. A filtration `Fil` of the scalar
extension `K ⊗ N` induces the filtration `TauCeti.tensorTrace L Fil` of `N`, whose member at `i`
consists of the `x` with `1 ⊗ x` in `Fil i`. The jump of `x` for the trace is the jump of `1 ⊗ x`.

The Hodge filtration of a filtered isocrystal is defined only after a scalar extension; its trace
measures the vectors of the isocrystal itself, for instance along an orbit of the Frobenius.

## Main definitions

* `TauCeti.tensorTrace L Fil`: the filtration of `N` induced by a filtration of `K ⊗ N`.

## Main results

* `TauCeti.antitone_tensorTrace`: the trace of a decreasing filtration is decreasing.
* `TauCeti.filtrationJump_tensorTrace`: the jump of `x` for the trace is that of `1 ⊗ x`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (L : Type*) {K N : Type*} [CommSemiring L] [Semiring K] [Algebra L K] [AddCommMonoid N]
  [Module L N]

/-- The trace on `N` of a filtration of `K ⊗[L] N`: its member at `i` consists of the `x` with
`1 ⊗ x` in `Fil i`. -/
def tensorTrace (Fil : ℤ → Submodule K (K ⊗[L] N)) (i : ℤ) : Submodule L N :=
  ((Fil i).restrictScalars L).comap (TensorProduct.mk L K N 1)

variable {L} {Fil : ℤ → Submodule K (K ⊗[L] N)} {i : ℤ} {x : N}

/-- A vector `x` lies in the trace of a filtration of `K ⊗[L] N` when `1 ⊗ x` lies in the
filtration. -/
@[simp]
theorem mem_tensorTrace : x ∈ tensorTrace L Fil i ↔ (1 : K) ⊗ₜ[L] x ∈ Fil i := .rfl

/-- The trace of a decreasing filtration is decreasing. -/
theorem antitone_tensorTrace (hFil : Antitone Fil) : Antitone (tensorTrace L Fil) :=
  fun _ _ hij _ hx ↦ mem_tensorTrace.2 (hFil hij (mem_tensorTrace.1 hx))

/-- The jump of `x` for the trace of a filtration of `K ⊗[L] N` is the jump of `1 ⊗ x`. -/
@[simp]
theorem filtrationJump_tensorTrace :
    filtrationJump (tensorTrace L Fil) x = filtrationJump Fil ((1 : K) ⊗ₜ[L] x) :=
  (filtrationJump_comap (G := fun i ↦ (Fil i).restrictScalars L) _).trans
    (filtrationJump_restrictScalars L)

end TauCeti
