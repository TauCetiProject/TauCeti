/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Kernel
public import TauCeti.Examples.Algebra.AlgebraicGroup.QuadraticOrthogonal.Basic

/-!
# Examples of the Dickson invariant and the special orthogonal group of the split form

Checks on the Dickson invariant `D_q : O(q_{2n}) → ℤ/2ℤ`
(`TauCeti.QuadraticOrthogonal.splitDicksonMap`) and on `SO(q_{2n}) = ker D_q`
(`TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme`).

* The split form `q₂` is `q = xy` (`TauCeti.QuadraticForm.splitForm_two`).
* Over `𝔽₂`, the swap `s` of the two coordinates is a point of `O(xy)`, with `det s = -1 = 1`
  while `D_q(s) = 1`. So in characteristic two the determinant does not detect the second
  component of `O(q)`, and the Dickson invariant does.
* The identity and the swap are the only points of `O(xy)` over `𝔽₂`
  (`TauCeti.QuadraticOrthogonal.mem_pointsSubgroup_proj_zero_one_zmod_two_iff`), so `SO(xy)(𝔽₂)` is
  trivial, although `det` is `1` on both points.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm splitForm_apply splitForm_two)

namespace TauCeti.QuadraticOrthogonal

/-- The split form `q₂` is `q = xy` over every commutative ring, also in the form `2 * 1` of rank
used by `O(q_{2n})`. -/
example {A : Type*} [CommRing A] : splitForm A (2 * 1) = QuadraticMap.proj 0 1 :=
  splitForm_two A

/-- The swap of the two coordinates is a point of `O(xy)` over `𝔽₂`. -/
example : nonsingInvUnit !![0, 1; 1, 0] (by simp [det_fin_two_of]) ∈
    pointsSubgroup (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2) := by
  refine (mem_pointsSubgroup_iff _).2 fun x ↦ ?_
  have h0 : (Fin.rev 0 : Fin (2 * 1)) = 1 := by decide
  simp only [QuadraticForm.baseChangeForm_splitForm, splitForm_apply, nonsingInvUnit]
  simp [h0, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- **`det s = 1` and `D_q(s) = 1` for the swap over `𝔽₂`.** For the point `s` of `O(xy)` over
`𝔽₂` whose matrix is the swap of the two coordinates, the determinant is `-1 = 1`, while the
Dickson invariant is `1`. -/
example (s : HopfAlgebra.points (R := ZMod 2)
      (H := coordinateHopfAlgebra (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)))
      (CommAlgCat.of (ZMod 2) (ZMod 2)))
    (hs : ((pointsMulEquiv (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2) s :
      GL (Fin (2 * 1)) (ZMod 2)) : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)) = !![0, 1; 1, 0]) :
    (((pointsMulEquiv (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2) s :
        GL (Fin (2 * 1)) (ZMod 2)) : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))).det = 1 ∧
      s.ofConv ((splitDicksonMap (ZMod 2) 1).hom
        (ConstantGroup.delta (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) = 1 := by
  refine ⟨by rw [hs, det_fin_two_of]; decide, ?_⟩
  rw [splitDicksonMap_delta, splitPointsMulEquiv_eq_splitEvenSwap s hs,
    splitEvenDickson_splitEvenSwap]

/-- **`SO(xy)(𝔽₂)` is trivial.** A point of `O(xy)` over `𝔽₂` has matrix the identity or the swap,
and the swap has Dickson invariant `1`. So the identity is the only point of `SO(xy) = ker D_q`
over `𝔽₂`, although `det` is `1` on both points. -/
example (p : HopfAlgebra.points (R := ZMod 2)
      (H := splitDicksonKernelCoordinateHopfAlgebra (ZMod 2) 1)
      (CommAlgCat.of (ZMod 2) (ZMod 2))) : p = 1 := by
  set H := coordinateHopfAlgebra (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1))
  set s := CommHopfAlgCat.quotientPointsHom H (splitDicksonKernelHopfIdeal (ZMod 2) 1)
    (CommAlgCat.of (ZMod 2) (ZMod 2)) p
  have hs : splitEvenDickson (splitPointsMulEquiv (ZMod 2) 1 (ZMod 2) s) = 0 :=
    (mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff s).mp
      (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ _ p)
  -- The matrix of `s` preserves `q₂ = xy`, so it is the identity or the swap.
  set g := pointsMulEquiv (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2) s
  have hg : (g : GL (Fin (2 * 1)) (ZMod 2)) ∈
      pointsSubgroup (ZMod 2) (2 * 1) (QuadraticMap.proj 0 1) (ZMod 2) := by
    rw [← (splitForm_two (ZMod 2) : splitForm (ZMod 2) (2 * 1) = QuadraticMap.proj 0 1)]
    exact g.property
  rcases (mem_pointsSubgroup_proj_zero_one_zmod_two_iff _).mp hg with h | h
  · apply CommHopfAlgCat.quotientPointsHom_injective H (splitDicksonKernelHopfIdeal (ZMod 2) 1)
    rw [map_one]
    apply (pointsMulEquiv (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2)).injective
    rw [map_one]
    exact Subtype.ext (Units.ext h)
  · rw [splitPointsMulEquiv_eq_splitEvenSwap s h, splitEvenDickson_splitEvenSwap] at hs
    exact absurd hs one_ne_zero

end TauCeti.QuadraticOrthogonal
