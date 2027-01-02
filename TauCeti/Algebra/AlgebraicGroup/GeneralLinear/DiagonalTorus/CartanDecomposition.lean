/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Basic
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

* I. Kaplansky, *Elementary divisors and modules*, Trans. Amer. Math. Soc. 66 (1949), 464–491, for
  the diagonal form of matrices over valuation rings.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972), §4.4, for
  real-valued valuations.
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
  obtain ⟨a, b, u, h⟩ := V.exists_eq_map_mul_diagonal_mul_map (pointsMulEquiv N g)
  let c := (SplitTorus.pointsMulEquiv (R := k)).symm fun i : ULift.{u} (Fin N) ↦ u i.down
  have hc : pointsMulEquiv N
      (BialgHom.mapDomain (diagonalTorusCoordinateMap (R := k) (N := N)).hom c) =
        GeneralLinearGroup.diagonal u := by
    rw [mapDomain_diagonalTorusCoordinateMap, pointsMulEquiv_diagonalTorusPoints]
    ext
    simp [c]
  -- Both sides are the inclusion of `V` into `K`.
  have hi : (IsScalarTower.toAlgHom k V K : V →+* K) = V.subtype := RingHom.ext fun _ ↦ rfl
  refine ⟨(pointsMulEquiv N).symm a, (pointsMulEquiv N).symm b, c,
    (pointsMulEquiv (R := k) (A := K) N).injective ?_⟩
  rw [map_mul, map_mul, hc, h]
  simp only [mapValue_pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply, hi]

end TauCeti.GeneralLinear
