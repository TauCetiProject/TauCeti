/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra

/-!
# Checks for free `δ`-algebras

These examples exercise the free `δ`-algebra `FreeDeltaAlgebra p B S = B ⊗[ℤ] ℤ[x_{s,n}]` over a
`δ`-ring `B`. Its Frobenius sends `x_{s,0}` to `x_{s,0} ^ p + p * x_{s,1}`, and `δ` of a scalar
is computed in `B`. At `p = 2` over `B = ℤ`, the `δ`-map to `ℤ` with `x_0 ↦ 2` sends
`x_1 = δ x_0` to `δ 2 = -1`. Every function on the generators `x_{s,0}` with values in a `δ`-ring
under `B` extends to exactly one `B`-algebra `δ`-map.
-/

public section

namespace TauCeti.Examples

open DeltaRing FreeDeltaAlgebra

variable (p : ℕ) [Fact p.Prime]

-- The Frobenius of the free `δ`-algebra sends `x_{s,0}` to `x_{s,0} ^ p + p * x_{s,1}`.
example {B S : Type*} [CommRing B] [DeltaRing p B] (s : S) :
    frobenius p (FreeDeltaAlgebra p B S) (X s 0) =
      X s 0 ^ p + (p : FreeDeltaAlgebra p B S) * X s 1 :=
  frobenius_X s 0

-- `δ` of a scalar `b` in the free `δ`-algebra is the scalar `δ b`.
example {B S : Type*} [CommRing B] [DeltaRing p B] (b : B) :
    delta p (algebraMap B (FreeDeltaAlgebra p B S) b) =
      algebraMap B (FreeDeltaAlgebra p B S) (delta p b) :=
  (isDeltaMap_algebraMap.map_delta b).symm

-- At `p = 2` over `B = ℤ`, the `δ`-map `FreeDeltaAlgebra 2 ℤ Unit → ℤ` with `x_0 ↦ 2` sends `x_1`
-- to `-1`.
example :
    (lift 2 ℤ Unit (isDeltaMap_id (p := 2) (A := ℤ)) fun _ => 2).val (X () 1) = -1 := by
  simp

-- Every function on the generators `x_{s,0}` with values in a `δ`-ring under `B` extends to
-- exactly one `B`-algebra map that is a `δ`-map.
example {B S D : Type*} [CommRing B] [DeltaRing p B] [CommRing D] [DeltaRing p D] [Algebra B D]
    (hD : IsDeltaMap p (algebraMap B D)) (x : S → D) :
    ∃! f : FreeDeltaAlgebra p B S →ₐ[B] D,
      IsDeltaMap p (f : FreeDeltaAlgebra p B S →+* D) ∧ ∀ s, f (X s 0) = x s := by
  refine ⟨(lift p B S hD x).val, ⟨(lift p B S hD x).property, fun s => by simp⟩, ?_⟩
  rintro f ⟨hf, hfx⟩
  exact isDeltaMap_ext hf (lift p B S hD x).property fun s => by simp [hfx]

end TauCeti.Examples
