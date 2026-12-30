/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Birkhoff sums modulo a period

Reduction modulo `p` is additive, so it commutes with Birkhoff sums.

## Main results

* `AddCircle.coe_birkhoffSum`: the class in `AddCircle p` of a Birkhoff sum of `g` is the Birkhoff
  sum of the classes of the values of `g`.
-/

public section

namespace AddCircle

variable {α 𝕜 : Type*} [AddCommGroup 𝕜]

/-- Reduction modulo `p` commutes with Birkhoff sums. -/
theorem coe_birkhoffSum (p : 𝕜) (T : α → α) (g : α → 𝕜) (n : ℕ) (x : α) :
    ((birkhoffSum T g n x : 𝕜) : AddCircle p) =
      birkhoffSum T (fun x ↦ (g x : AddCircle p)) n x :=
  map_birkhoffSum (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)) T g n x

end AddCircle
