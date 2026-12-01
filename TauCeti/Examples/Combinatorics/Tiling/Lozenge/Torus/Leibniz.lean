/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Leibniz

/-!
# Checks: the sign of a torus tiling

* `n₁ = n₂ = 1`: the tiling `M₁` by lozenges of type 1 (height change `(1, 0)`) has sign `(−1)^b`
  in `det K_{ab}`, the tiling `M₂` by lozenges of type 2 (height change `(0, 1)`) has sign
  `(−1)^a`, and the all-type-3 tiling `M₃` has sign `+1`, matching the three summands
  `(−1)^b w₁`, `(−1)^a w₂`, `w₃` of the single entry of `K_{ab}`. On the `1 × 1` torus the
  permutation of a tiling is the identity, so its sign is the twist sign of its lozenge.
-/

public section

namespace TauCeti.Examples.LozengeTorusSignChecks

open TauCeti

/-- On the `1 × 1` torus the sign of the tiling `M_{k+1}` by lozenges of a single type is the
twist sign of its lozenge. -/
theorem torusTilingSign_one_one (a b : Fin 2) (k : Fin 3) :
    torusTilingSign 1 1 a b (edgesOfDir k) = torusTwist a b (0 : Fin 1 × Fin 1) k := by
  have h : Function.Bijective fun u : Fin 1 × Fin 1 =>
      torusColumn u (torusChoice 1 1 (edgesOfDir k) u) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  rw [torusTilingSign_of_bijective a b h, Subsingleton.elim (Equiv.ofBijective _ h) 1]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  rw [Fintype.prod_subsingleton _ 0, torusChoice_edgesOfDir]

/-- **The type-1 tiling of the `1 × 1` torus has sign `(−1)^b`.** -/
example (a b : Fin 2) : torusTilingSign 1 1 a b (edgesOfDir 0) = (-1) ^ (b : ℕ) := by
  rw [torusTilingSign_one_one, torusTwist_def]
  simp

/-- **The type-2 tiling of the `1 × 1` torus has sign `(−1)^a`.** -/
example (a b : Fin 2) : torusTilingSign 1 1 a b (edgesOfDir 1) = (-1) ^ (a : ℕ) := by
  rw [torusTilingSign_one_one, torusTwist_def]
  simp

/-- **The type-3 tiling of the `1 × 1` torus has sign `+1`.** -/
example (a b : Fin 2) : torusTilingSign 1 1 a b (edgesOfDir 2) = 1 :=
  torusTilingSign_edgesOfDir_two a b

end TauCeti.Examples.LozengeTorusSignChecks
