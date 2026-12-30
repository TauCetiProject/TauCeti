/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# The Cartan decomposition of the general linear group over valuation rings

Let `V` be a valuation ring of a field `K`. Row and column operations over `V` transform each
invertible matrix over `K` into a diagonal matrix. So `GLₙ(K) = GLₙ(V) T(K) GLₙ(V)` for the diagonal
torus `T`. This file states the result for the coordinate Hopf algebra of `GLₙ` and the coordinate
map of its diagonal torus. The valuation of `V` can have any rank.

## Main results

* `TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`: the diagonal torus of
  `GLₙ` has a Cartan decomposition.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972), §4.4.
-/

public section

open Matrix WithConv

universe u

namespace TauCeti.GeneralLinear

variable (k : Type u) [CommRing k] (N : ℕ)

/-- **The Cartan decomposition of `GLₙ`.** For each valuation subring `V` of a field `K` over `k`,
each point of `GLₙ` with values in `K` is a product `a * d * b` with `a` and `b` in `GLₙ(V)` and `d`
in the diagonal torus. -/
theorem hasCartanDecomposition_diagonalTorusCoordinateMap :
    (diagonalTorusCoordinateMap (R := k) (N := N)).hom.HasCartanDecomposition := by
  refine BialgHom.hasCartanDecomposition_iff.mpr fun K _ _ V _ _ g ↦ ?_
  obtain ⟨a, b, d, h⟩ := V.exists_eq_mul_diagonal_mul (pointsMulEquiv N g).val
  have hd (i : Fin N) : d i ≠ 0 := by
    have hdet := (pointsMulEquiv N g).det_ne_zero
    rw [h, det_mul, det_mul, det_diagonal] at hdet
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hdet)) i
      (Finset.mem_univ i)
  let t : ULift.{u} (Fin N) → Kˣ := fun i ↦ Units.mk0 (d i.down) (hd i.down)
  let c := (SplitTorus.pointsMulEquiv (R := k)).symm t
  have hc : BialgHom.mapDomain (diagonalTorusCoordinateMap (R := k) (N := N)).hom c =
      diagonalTorusPoints c :=
    mapPointsFunctor_diagonalTorusCoordinateMap_app (.of k K) c
  refine ⟨(pointsMulEquiv N).symm a, (pointsMulEquiv N).symm b, c, ?_⟩
  apply (pointsMulEquiv (R := k) (A := K) N).injective
  rw [hc, map_mul, map_mul, pointsMulEquiv_diagonalTorusPoints, MulEquiv.apply_symm_apply,
    mapValue_pointsMulEquiv_symm_apply, mapValue_pointsMulEquiv_symm_apply,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hi : (IsScalarTower.toAlgHom k V K : V →+* K) = V.subtype := RingHom.ext fun _ ↦ rfl
  have hdt : diagonal d = (GeneralLinearGroup.diagonal (diagonalTorusCoordinates t)).val := by
    simp [t]
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, hi, ← hdt, h])

end TauCeti.GeneralLinear
