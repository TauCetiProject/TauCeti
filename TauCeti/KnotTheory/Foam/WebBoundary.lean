/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Defs

/-!
# Signed boundaries for labelled webs

Boundary words record strand labels and orientations in their horizontal order.
They are shared by raw web expressions and their monoidal diagram presentation.
-/

public section

universe u

namespace TauCeti

/-- An ordered word of strand labels and directions; `true` means upward. -/
abbrev WebBoundary (Λ : Type u) := List (Λ × Bool)

end TauCeti
