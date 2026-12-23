/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.NumberTheory.Padics.PadicInt.CantorSpace
import TauCeti.Topology.Instances.CantorSpace.Copies
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.Perfect

/-!
# Regression examples: copies of Cantor space

These examples check that the recognition theorems for copies of Cantor space `ℕ → Bool` apply to
concrete spaces, with the typeclass hypotheses (compactness, Hausdorffness, second countability,
total disconnectedness, perfectness) found by instance search:

* sequences in a finite discrete space with at least two points, such as `ℕ → Fin 3`;
* the products `(ℕ → Bool) × (ℕ → Bool)` and `(ℕ → Bool) × Bool`;
* cylinders, which are clopen subsets of Cantor space;
* the `p`-adic integers;
* without a perfect factor the conclusion fails: `Bool × Bool` is not a copy of Cantor space.
-/

open Set

-- Sequences with values in `Fin 3` form a copy of Cantor space.
example : Nonempty ((ℕ → Fin 3) ≃ₜ (ℕ → Bool)) :=
  TauCeti.nonempty_homeomorph_cantor_pi_iff.2
    (Or.inl (infinite_univ.mono fun _ _ ↦ inferInstance))

-- The square of Cantor space is a copy of Cantor space.
example : Nonempty ((ℕ → Bool) × (ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
  TauCeti.nonempty_homeomorph_cantor_prod_iff.2 (Or.inl inferInstance)

-- A perfect factor suffices: `(ℕ → Bool) × Bool` is a copy of Cantor space.
example : Nonempty ((ℕ → Bool) × Bool ≃ₜ (ℕ → Bool)) :=
  TauCeti.nonempty_homeomorph_cantor_prod_iff.2 (Or.inl inferInstance)

-- Without a perfect factor it fails: `Bool × Bool` is finite and discrete.
example : IsEmpty (Bool × Bool ≃ₜ (ℕ → Bool)) := by
  rw [← not_nonempty_iff, TauCeti.nonempty_homeomorph_cantor_prod_iff]
  rintro (h | h) <;>
    exact (PerfectSpace.not_isolated true).ne
      ((isOpen_singleton_iff_punctured_nhds true).1 (isOpen_discrete _))

-- A cylinder in Cantor space is a copy of Cantor space.
example (w : List Bool) : Nonempty (PiNat.wordCylinder w ≃ₜ (ℕ → Bool)) :=
  (PiNat.isOpen_wordCylinder w).nonempty_homeomorph_cantor (PiNat.isClosed_wordCylinder w).isCompact
    (PiNat.wordCylinder_nonempty w)

-- The `p`-adic integers are a copy of Cantor space.
example : Nonempty (ℤ_[3] ≃ₜ (ℕ → Bool)) :=
  PadicInt.nonempty_homeomorph_cantor 3
