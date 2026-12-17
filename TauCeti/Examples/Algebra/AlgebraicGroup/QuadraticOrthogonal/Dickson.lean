/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson

/-!
# Examples of the Dickson invariant of the split orthogonal group scheme

Checks on the Dickson invariant `D_q : O(q_{2n}) → ℤ/2ℤ`
(`TauCeti.QuadraticOrthogonal.splitDicksonMap`).

* The split form `q₂` is `q = xy`.
* Over `𝔽₂`, the swap `s` of the two coordinates is a point of `O(xy)`, with `det s = -1 = 1`
  while `D_q(s) = 1`. So in characteristic two the determinant does not detect the second
  component of `O(q)`, and the Dickson invariant does.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm splitForm_apply)

namespace TauCeti.QuadraticOrthogonal

/-- The split form `q₂` is `q = xy`, over every commutative ring. -/
example {A : Type*} [CommRing A] : splitForm A (2 * 1) = QuadraticMap.proj 0 1 := by
  ext x
  rw [splitForm_apply, Fin.sum_univ_two]
  simp only [QuadraticMap.proj_apply]
  have h0 : (Fin.rev 0 : Fin (2 * 1)) = 1 := by decide
  simp [h0]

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
  -- The coordinate isometry sends the two standard basis vectors to `f₁` and `e₁`.
  have hc0 : (Fin.castLE (by omega) (0 : Fin 1) : Fin (2 * 1)) = 0 := by decide
  have hc1 : (Fin.castLE (by omega) (0 : Fin 1) : Fin (2 * 1)).rev = 1 := by decide
  have e0 : splitFormIsometryEquiv (ZMod 2) 1 (Pi.single 0 1) = (LinearMap.proj 0, 0) := by
    refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun i ↦ ?_)
    · rw [splitFormIsometryEquiv_apply_fst, Fin.sum_univ_one, hc0]
      simp
    · rw [splitFormIsometryEquiv_apply_snd, Subsingleton.elim i 0, hc1]
      simp
  have e1 : splitFormIsometryEquiv (ZMod 2) 1 (Pi.single 1 1) = (0, Pi.single 0 1) := by
    refine Prod.ext (LinearMap.ext fun y ↦ ?_) (funext fun i ↦ ?_)
    · rw [splitFormIsometryEquiv_apply_fst, Fin.sum_univ_one, hc0]
      simp
    · rw [splitFormIsometryEquiv_apply_snd, Subsingleton.elim i 0, hc1]
      simp
  have m0 : !![(0 : ZMod 2), 1; 1, 0] *ᵥ Pi.single 0 1 = Pi.single 1 1 := by decide
  have m1 : !![(0 : ZMod 2), 1; 1, 0] *ᵥ Pi.single 1 1 = Pi.single 0 1 := by decide
  -- So `s` is the swap of `e₁` and `f₁`, which has Dickson invariant `1`.
  have hsw : splitPointsMulEquiv (ZMod 2) 1 (ZMod 2) s = splitEvenSwap (ZMod 2) 0 := by
    have hcoord : (Pi.basisFun (ZMod 2) (Fin 1)).coord 0 = LinearMap.proj 0 :=
      LinearMap.ext fun y ↦ by simp
    refine Subtype.ext (LinearEquiv.toLinearMap_injective
      ((splitEvenDualBasis (ZMod 2) 1).ext fun i ↦ ?_))
    rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
    · rw [splitEvenDualBasis_inl, hcoord, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        splitPointsMulEquiv_apply, ← e0, QuadraticMap.IsometryEquiv.symm_apply_apply, hs, m0, e1,
        e0, splitEvenSwap_apply_proj]
    · rw [splitEvenDualBasis_inr, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
        splitPointsMulEquiv_apply, ← e1, QuadraticMap.IsometryEquiv.symm_apply_apply, hs, m1, e0,
        e1, splitEvenSwap_apply_single]
  rw [splitDicksonMap_delta, hsw, splitEvenDickson_splitEvenSwap]

end TauCeti.QuadraticOrthogonal
