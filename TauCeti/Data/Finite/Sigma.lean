/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Finite.Sigma

/-!
# Finite sigma types over an arbitrary index type

Mathlib's instance for sigma types says that `Σ i, β i` is finite for a finite index type and finite
fibres. Over an arbitrary index type it is still finite when the nonempty fibres are finite and lie
over a finite set of indices (`Set.Finite.finite_sigma`).
-/

public section

namespace Set.Finite

/-- A sigma type over an arbitrary index type is finite when its fibres over a finite set `s` are
finite and all its other fibres are empty. -/
theorem finite_sigma {ι : Type*} {β : ι → Type*} {s : Set ι} (hs : s.Finite)
    (hβ : ∀ i ∈ s, Finite (β i)) (h : ∀ i, β i → i ∈ s) : Finite (Σ i, β i) :=
  have := hs.to_subtype
  have (i : s) : Finite (β i) := hβ i i.property
  .of_equiv _ (Equiv.sigmaSubtypeEquivOfSubset β (· ∈ s) h)

end Set.Finite
