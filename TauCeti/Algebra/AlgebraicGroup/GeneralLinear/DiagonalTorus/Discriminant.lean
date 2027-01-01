/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant

/-!
# The discriminant of the generic matrix of `GLₙ`

On the diagonal torus, the generic matrix of `GLₙ` is the diagonal matrix of the coordinate
characters, which are distinct. So the discriminant of its characteristic polynomial does not
vanish there, and a fortiori the generic matrix of `GLₙ` has nonzero discriminant. This holds over
every nontrivial commutative ring. It is the input to the injectivity of Chevalley restriction for
`GLₙ` and its Levi subgroups: at the generic point, the characteristic polynomial is separable.

## Main declarations

* `TauCeti.GeneralLinear.discr_map_genericMatrix_diagonalTorusCoordinateMap_ne_zero`: the
  discriminant is nonzero on the diagonal torus.
* `TauCeti.GeneralLinear.discr_genericMatrix_ne_zero`: the discriminant is nonzero on `GLₙ`.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS **25** (1965),
  §6.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- **On the diagonal torus, the generic matrix of `GLₙ` has nonzero discriminant** over every
nontrivial ring: over a residue field it is a diagonal matrix with distinct entries. -/
theorem discr_map_genericMatrix_diagonalTorusCoordinateMap_ne_zero [Nontrivial R] :
    ((genericMatrix R n).map (diagonalTorusCoordinateMap (R := R) (N := n)).hom).discr ≠ 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  refine ne_zero_of_map (f := MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk m)) ?_
  rw [← Matrix.discr_map, map_genericMatrix_diagonalTorusCoordinateMap,
    Matrix.diagonal_map (map_zero _), Matrix.discr_diagonal_ne_zero_iff]
  intro i j hij
  simp only [MonoidAlgebra.mapRingHom_single, map_one] at hij
  simpa [Finsupp.single_left_inj] using MonoidAlgebra.single_left_injective one_ne_zero hij

/-- **The generic matrix of `GLₙ` has nonzero discriminant** over every nontrivial ring, since it
has nonzero discriminant on the diagonal torus. -/
theorem discr_genericMatrix_ne_zero [Nontrivial R] : (genericMatrix R n).discr ≠ 0 := by
  refine ne_zero_of_map (f := RingHomClass.toRingHom
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom) ?_
  rw [← Matrix.discr_map, RingHom.coe_coe]
  exact discr_map_genericMatrix_diagonalTorusCoordinateMap_ne_zero

end TauCeti.GeneralLinear
