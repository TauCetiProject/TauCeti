/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sigma

/-!
# Finiteness of sigma types over an infinite index type

Mathlib's instance for `Σ i, β i` asks that the index type be finite. Here the index type is
arbitrary: if the fibres are finite and the nonempty ones all lie over a finite set, then the sigma
type is finite (`Set.Finite.finite_sigma_of_forall_mem`).
-/

public section

/-- A sigma type with finite fibres is finite if its nonempty fibres all lie over a finite set. -/
theorem Set.Finite.finite_sigma_of_forall_mem {ι : Type*} {β : ι → Type*} [∀ i, Finite (β i)]
    {s : Set ι} (hs : s.Finite) (h : ∀ i, β i → i ∈ s) : Finite (Σ i, β i) :=
  have := hs.to_subtype
  .of_equiv _ (Equiv.sigmaSubtypeEquivOfSubset β (· ∈ s) h)
