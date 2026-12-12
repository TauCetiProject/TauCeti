/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Dual

/-!
# Examples of multipliers of twisted contragredients

The good-prime example uses the dual-spin normalization of Boxer, Calegari, Gee and Pilloni,
[*Modularity theorems for abelian surfaces*](https://arxiv.org/abs/2502.20645v1),
§§ 1.8.7–8 and Lemma 1.8.28. The other examples compute a twisted multiplier in rank one
and exhibit equal determinants with distinct multipliers over ℤ/4.
-/

open Matrix

namespace TauCeti.GSp

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

-- The good-prime normalization sends the multiplier q³ T₀ to q³ T₀⁻¹.
example [Nonempty l] (q T₀ : Rˣ) (M : GSp l R)
    (hM : multiplier l R M = q ^ 3 * T₀) :
    multiplier l R (dualTwist (M, q ^ 3)) = q ^ 3 * T₀⁻¹ := by
  rw [multiplier_dualTwist, hM]
  group
  exact mul_comm _ _

-- The matrix diag(2, 3) is the scalar 2 times diag(1, 3/2).
example :
    (multiplier (Fin 1) ℚ (dualTwist
      (scalar (Units.mk0 2 (by norm_num)) *
        siegelCocharacter (Fin 1) ℚ (Units.mk0 (3 / 2) (by norm_num)),
        Units.mk0 5 (by norm_num))) : ℚ) = 25 / 6 := by
  norm_num

-- Equal determinants do not recover the full multiplier, even over ℤ/4.
example :
    multiplier (Fin 2) (ZMod 4) (siegelCocharacter (Fin 2) (ZMod 4) 1) ≠
        multiplier (Fin 2) (ZMod 4) (siegelCocharacter (Fin 2) (ZMod 4) (-1)) ∧
      (((siegelCocharacter (Fin 2) (ZMod 4) 1 : GSp (Fin 2) (ZMod 4)) :
        GL (Fin 2 ⊕ Fin 2) (ZMod 4)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 4)).det =
      (((siegelCocharacter (Fin 2) (ZMod 4) (-1) : GSp (Fin 2) (ZMod 4)) :
        GL (Fin 2 ⊕ Fin 2) (ZMod 4)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 4)).det := by
  constructor
  · simp only [multiplier_siegelCocharacter]
    decide
  · rw [det_siegelCocharacter, det_siegelCocharacter]
    norm_num

end TauCeti.GSp
