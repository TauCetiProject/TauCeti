/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized.Iterate

/-!
# Checks for the normalized Nash iteration

* The normalized Nash iterates of `Spec k` in dimension `0` are all `Spec k`, and the iteration
  resolves it.
* The first normalized Nash iterate of `Spec k` in dimension `1` is empty. So the iterates carry
  meaning only for `d` the dimension of the scheme.

The checks for the cusp are in `TauCeti.Examples.AlgebraicGeometry.NashBlowup.Cusp`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NormalizedNashIterationExample

variable (k : Type u) [Field k]

/-- `Spec k` as a scheme over itself. -/
noncomputable local instance overSelf : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩

/-- `Spec k` is étale over itself. -/
local instance etale_overSelf : Etale (Spec (.of k) ↘ Spec (.of k)) :=
  inferInstanceAs (Etale (𝟙 (Spec (.of k))))

-- **Check.** The normalized Nash iterates of `Spec k` in dimension `0` are all `Spec k`.
example (i : ℕ) : IsIso (normalizedNashIterateHom k (Spec (.of k)) 0 i) :=
  inferInstance

-- **Check.** The normalized Nash iteration resolves `Spec k`.
example : NormalizedNashIterationResolves k (Spec (.of k)) 0 :=
  normalizedNashIterationResolves_of_smooth k _ 0

/-- **Check.** The first normalized Nash iterate of `Spec k` in dimension `1` is empty. -/
theorem isEmpty_normalizedNashIterate_one : IsEmpty (normalizedNashIterate k (Spec (.of k)) 1 1) :=
  isEmpty_normalizedNashIterate k _ 1 one_ne_zero one_ne_zero

end TauCeti.NormalizedNashIterationExample
