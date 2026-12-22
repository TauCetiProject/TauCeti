/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Topology.Instances.CantorSpace.Characterization
import TauCeti.Topology.Perfect

/-!
# The `p`-adic integers are a copy of Cantor space

The ring `ℤ_[p]` of `p`-adic integers has no isolated point (`PadicInt.perfectSpace`): it is an open
subset, the closed unit ball, of the nontrivially normed field `ℚ_[p]`, which has none. Being
moreover a nonempty compact ultrametric space, hence totally disconnected, it is homeomorphic to
Cantor space `ℕ → Bool` by Brouwer's theorem (`PadicInt.nonempty_homeomorph_cantor`). The
homeomorphism is not a ring isomorphism and is not canonical: it forgets the algebraic structure.

## Main results

* `PadicInt.perfectSpace`: `ℤ_[p]` has no isolated point.
* `PadicInt.nonempty_homeomorph_cantor`: `ℤ_[p]` is homeomorphic to `ℕ → Bool`.
-/

public section

open Topology

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-adic integers have no isolated point. -/
instance perfectSpace : PerfectSpace ℤ_[p] :=
  (isOpenEmbedding_coe (p := p)).isEmbedding.preperfect_range.1
    isOpenEmbedding_coe.isOpen_range.preperfect

/-- The `p`-adic integers `ℤ_[p]` are homeomorphic to Cantor space `ℕ → Bool`. -/
theorem nonempty_homeomorph_cantor : Nonempty (ℤ_[p] ≃ₜ (ℕ → Bool)) :=
  TauCeti.nonempty_homeomorph_cantor

end PadicInt
