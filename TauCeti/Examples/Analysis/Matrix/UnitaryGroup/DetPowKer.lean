/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.DetPowKer

/-!
# Examples of unitary matrices with determinant a root of unity

Diagonal elements of `U(2)` that tell the groups `Matrix.UnitaryGroup.detPowKer (Fin 2) a` apart:

* `diag (-1, 1)` lies in the group for `a = 2`, but neither in `SU(2)` (the group for `a = 1`) nor
  in the group for `a = 3`;
* `diag (ζ, 1)` lies in the group for `a = 3` if `ζ ^ 3 = 1`;
* `diag (z, 1)` lies in the group for `a = 0`, which is `U(2)`, for every `z` of modulus one.
-/

public section

open Matrix Matrix.UnitaryGroup TauCeti

example : unitaryTorusHom (Fin 2) ![-1, 1] ∈ detPowKer (Fin 2) 2 := by
  simp [det_diagonal]

example : unitaryTorusHom (Fin 2) ![-1, 1] ∉ detPowKer (Fin 2) 1 := by
  norm_num [det_diagonal]

example : unitaryTorusHom (Fin 2) ![-1, 1] ∉ detPowKer (Fin 2) 3 := by
  norm_num [det_diagonal]

example {ζ : Circle} (hζ : ζ ^ 3 = 1) : unitaryTorusHom (Fin 2) ![ζ, 1] ∈ detPowKer (Fin 2) 3 := by
  simp [det_diagonal, ← Circle.coe_pow, hζ]

example (z : Circle) : unitaryTorusHom (Fin 2) ![z, 1] ∈ detPowKer (Fin 2) 0 := by
  simp
