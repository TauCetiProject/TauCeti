/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Kernel

/-!
# Examples of the Dickson invariant and the special orthogonal group of the split form

Checks on the Dickson invariant `D_q : O(q_{2n}) → ℤ/2ℤ`
(`TauCeti.QuadraticOrthogonal.splitDicksonMap`) and on `SO(q_{2n}) = ker D_q`
(`TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme`).

* The split form `q₂` is `q = xy`.
* Over `𝔽₂`, the swap `s` of the two coordinates is a point of `O(xy)`, with `det s = -1 = 1`
  while `D_q(s) = 1`. So in characteristic two the determinant does not detect the second
  component of `O(q)`, and the Dickson invariant does.
* The identity and the swap are the only points of `O(xy)` over `𝔽₂`, so `SO(xy)(𝔽₂)` is trivial,
  although `det` is `1` on both points.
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

/-- A point of `O(xy)` whose matrix is the swap of the two coordinates is the swap
`TauCeti.splitEvenSwap` of `(δ₁*, 0)` and `(0, δ₁)`, over every commutative ring. -/
theorem splitPointsMulEquiv_eq_splitEvenSwap {A : Type*} [CommRing A]
    (s : HopfAlgebra.points (R := A) (H := coordinateHopfAlgebra A (2 * 1) (splitForm A (2 * 1)))
      (CommAlgCat.of A A))
    (hs : ((pointsMulEquiv A (2 * 1) (splitForm A (2 * 1)) A s : GL (Fin (2 * 1)) A) :
      Matrix (Fin (2 * 1)) (Fin (2 * 1)) A) = !![0, 1; 1, 0]) :
    splitPointsMulEquiv A 1 A s = splitEvenSwap A 0 := by
  -- The coordinate isometry sends the two standard basis vectors to `(δ₁*, 0)` and `(0, δ₁)`.
  have hc0 : (Fin.castLE (by omega) (0 : Fin 1) : Fin (2 * 1)) = 0 := by decide
  have hc1 : (Fin.castLE (by omega) (0 : Fin 1) : Fin (2 * 1)).rev = 1 := by decide
  have e0 : splitFormIsometryEquiv A 1 (Pi.single 0 1) = (LinearMap.proj 0, 0) := by
    rw [← hc0, splitFormIsometryEquiv_single_castLE]
  have e1 : splitFormIsometryEquiv A 1 (Pi.single 1 1) = (0, Pi.single 0 1) := by
    rw [← hc1, splitFormIsometryEquiv_single_rev_castLE]
  -- In these coordinates `s` acts by its matrix, which swaps the two standard basis vectors.
  have hs' (x : Fin (2 * 1) → A) :
      (splitPointsMulEquiv A 1 A s : SplitEvenSpace A 1 ≃ₗ[A] SplitEvenSpace A 1)
        (splitFormIsometryEquiv A 1 x) = splitFormIsometryEquiv A 1 (!![0, 1; 1, 0] *ᵥ x) := by
    rw [splitPointsMulEquiv_apply, QuadraticMap.IsometryEquiv.symm_apply_apply, hs]
  have m0 : !![(0 : A), 1; 1, 0] *ᵥ Pi.single 0 1 = Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have m1 : !![(0 : A), 1; 1, 0] *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (((Pi.basisFun A (Fin (2 * 1))).map
    (splitFormIsometryEquiv A 1).toLinearEquiv).ext fun k ↦ ?_))
  simp only [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.coe_toLinearMap,
    QuadraticMap.IsometryEquiv.coe_toLinearEquiv, hs']
  fin_cases k <;> simp [m0, m1, e0, e1]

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
  -- The matrix of `s` preserves `xy`, so it is the identity or the swap.
  set g := pointsMulEquiv (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2) s
  set M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2) := ((g : GL (Fin (2 * 1)) (ZMod 2)) :
    Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)) with hM
  have hg := (mem_pointsSubgroup_iff _).mp g.property
  have h0' : (Fin.rev 0 : Fin (2 * 1)) = 1 := by decide
  have key : ∀ N : Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2),
      N 0 0 * N 1 0 = 0 → N 0 1 * N 1 1 = 0 → (N 0 0 + N 0 1) * (N 1 0 + N 1 1) = 1 →
        N = 1 ∨ N = !![0, 1; 1, 0] := by
    decide
  have h0 : M 0 0 * M 1 0 = 0 := by
    simpa [hM, splitForm_apply, h0', mulVec, dotProduct, Fin.sum_univ_two] using hg (Pi.single 0 1)
  have h1 : M 0 1 * M 1 1 = 0 := by
    simpa [hM, splitForm_apply, h0', mulVec, dotProduct, Fin.sum_univ_two] using hg (Pi.single 1 1)
  have h2 : (M 0 0 + M 0 1) * (M 1 0 + M 1 1) = 1 := by
    simpa [hM, splitForm_apply, h0', mulVec, dotProduct, Fin.sum_univ_two] using hg ![1, 1]
  rcases key M h0 h1 h2 with h | h
  · apply CommHopfAlgCat.quotientPointsHom_injective H (splitDicksonKernelHopfIdeal (ZMod 2) 1)
    rw [map_one]
    apply (pointsMulEquiv (ZMod 2) (2 * 1) (splitForm (ZMod 2) (2 * 1)) (ZMod 2)).injective
    rw [map_one]
    exact Subtype.ext (Units.ext h)
  · rw [splitPointsMulEquiv_eq_splitEvenSwap s h, splitEvenDickson_splitEvenSwap] at hs
    exact absurd hs one_ne_zero

end TauCeti.QuadraticOrthogonal
