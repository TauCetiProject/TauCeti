/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.ENat

/-!
# The Borel σ-algebra of `ℕ∞`

On `ℕ∞`, the order topology is `T₀` (in fact `T₂`) and the type is countable, so its Borel
σ-algebra is the discrete σ-algebra `⊤`, which matches Mathlib's `MeasurableSpace ℕ∞`.

## Main results

* `ENat.borelSpace`: `ℕ∞` is a Borel space.
-/

public section

open MeasureTheory

/-- The discrete σ-algebra on `ℕ∞` is the Borel σ-algebra of its order topology, since `ℕ∞` is
countable and `T₀`. -/
instance ENat.borelSpace : BorelSpace ℕ∞ :=
  ⟨borel_eq_top_of_countable.symm⟩
