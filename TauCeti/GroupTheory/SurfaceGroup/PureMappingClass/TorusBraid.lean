/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# The braid relation for the two torus Dehn twists

On the torus group `S⁺(1, 0)`, the two Dehn twists `A = twistA 0 1` and `B = twistB 0 1` about
the two standard curves satisfy the braid relation

`A * B⁻¹ * A = B⁻¹ * A * B⁻¹`

(equivalently `A⁻¹ * B * A⁻¹ = B * A⁻¹ * B`). Under `torusEquiv`, `A` and `B` act by the matrices
`!![1, 1; 0, 1]` and `!![1, 0; 1, 1]`, and both sides of the relation act by `!![0, 1; -1, 0]`,
the standard order-four quarter turn. The braid relation is one of the defining relations of
`SL₂(ℤ) ≅ Mod⁺(T²)`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.twistA_twistB_braid`:
  `twistA 0 1 * (twistB 0 1)⁻¹ * twistA 0 1 = (twistB 0 1)⁻¹ * twistA 0 1 * (twistB 0 1)⁻¹`.
* `TauCeti.SurfaceGroup.Orientable.twistB_twistA_braid`:
  `(twistA 0 1)⁻¹ * twistB 0 1 * (twistA 0 1)⁻¹ = twistB 0 1 * (twistA 0 1)⁻¹ * twistB 0 1`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- Two automorphisms of `S⁺(1, 0)` agreeing on the two handle generators are equal. -/
private theorem mulAut_ext_generators {f g : MulAut (Orientable 1 0)}
    (ha : f (a 1 0 0) = g (a 1 0 0)) (hb : f (b 1 0 0) = g (b 1 0 0)) : f = g := by
  have h : f.toMonoidHom = g.toMonoidHom := by
    apply Orientable.hom_ext
    · intro i
      fin_cases i
      exact ha
    · intro i
      fin_cases i
      exact hb
    · intro i
      exact i.elim0
  apply MulEquiv.ext
  intro x
  exact congrArg (fun φ : Orientable 1 0 →* Orientable 1 0 => φ x) h

/-- The two sides of the braid relation agree on the first handle generator `a`. -/
private theorem twistBraid_apply_a :
    (twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹ *
        twistA (m := 0) (0 : Fin 1) 1) (a 1 0 0) =
      ((twistB (m := 0) (0 : Fin 1) 1)⁻¹ * twistA (m := 0) (0 : Fin 1) 1 *
        (twistB (m := 0) (0 : Fin 1) 1)⁻¹) (a 1 0 0) := by
  simp [MulAut.mul_apply, twistA_a, twistA_b_self, twistB_a_self, twistB_b, twistB_inv]

/-- The two sides of the braid relation agree on the second handle generator `b`. -/
private theorem twistBraid_apply_b :
    (twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹ *
        twistA (m := 0) (0 : Fin 1) 1) (b 1 0 0) =
      ((twistB (m := 0) (0 : Fin 1) 1)⁻¹ * twistA (m := 0) (0 : Fin 1) 1 *
        (twistB (m := 0) (0 : Fin 1) 1)⁻¹) (b 1 0 0) := by
  simp only [Fin.isValue, twistB_inv, Int.reduceNeg, MulAut.mul_apply, twistA_b_self,
    zpow_ofNat, pow_one, map_mul, twistB_a_self, zpow_neg, twistB_b, map_inv, mul_inv_rev,
    twistA_a, inv_mul_cancel_right]
  rw [mul_assoc]

/-- **The braid relation** for the two standard torus Dehn twists:
`A B⁻¹ A = B⁻¹ A B⁻¹` where `A = twistA 0 1` and `B = twistB 0 1`. -/
theorem twistA_twistB_braid :
    twistA (m := 0) (0 : Fin 1) 1 * (twistB (m := 0) (0 : Fin 1) 1)⁻¹ *
        twistA (m := 0) (0 : Fin 1) 1 =
      (twistB (m := 0) (0 : Fin 1) 1)⁻¹ * twistA (m := 0) (0 : Fin 1) 1 *
        (twistB (m := 0) (0 : Fin 1) 1)⁻¹ :=
  mulAut_ext_generators twistBraid_apply_a twistBraid_apply_b

/-- The dual braid relation `A⁻¹ B A⁻¹ = B A⁻¹ B`, obtained by inverting the braid relation. -/
theorem twistB_twistA_braid :
    (twistA (m := 0) (0 : Fin 1) 1)⁻¹ * twistB (m := 0) (0 : Fin 1) 1 *
        (twistA (m := 0) (0 : Fin 1) 1)⁻¹ =
      twistB (m := 0) (0 : Fin 1) 1 * (twistA (m := 0) (0 : Fin 1) 1)⁻¹ *
        twistB (m := 0) (0 : Fin 1) 1 := by
  have h := congrArg Inv.inv twistA_twistB_braid
  simpa [mul_inv_rev, mul_assoc] using h

end Orientable

end SurfaceGroup

end TauCeti
