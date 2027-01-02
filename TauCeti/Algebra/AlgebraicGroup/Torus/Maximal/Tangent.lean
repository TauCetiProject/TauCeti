/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal

/-!
# Tangent vectors of a maximal torus

The Lie algebra of a split maximal torus `T` of an affine group `G` is the image of the differential
of the inclusion of `T`, and it is abelian. This holds over every commutative ring.

Over a field of characteristic zero, semisimple tangent vectors that commute with `Lie T` lie in
`Lie T`; see `TauCeti.HopfIdeal.IsMaximalTorus.mem_lieSubalgebra_of_isSemisimple_differential`.

## Main declarations

* `TauCeti.SplitMaximalTorus.lieSubalgebra_definingIdeal`: `Lie T` is the image of the differential
  of the inclusion of `T`.
* `TauCeti.SplitMaximalTorus.lie_eq_zero_of_mem_lieSubalgebra_definingIdeal`: `Lie T` is abelian.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§8 and 11.
-/

public section

open CategoryTheory Module TauCeti

universe u

namespace TauCeti

namespace SplitMaximalTorus

/-- The Lie algebra of a split maximal torus is the image of the differential of its inclusion. -/
theorem lieSubalgebra_definingIdeal {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r) :
    T.definingIdeal.lieSubalgebra (B := R) =
      (derivationCompLieHom (B := R) T.coordinateMap.hom).range := by
  rw [← BialgHom.lieSubalgebra_kerOfSurjective _ T.surjective]
  congr 1
  ext x
  simp

/-- The Lie algebra of a split maximal torus is abelian: two of its tangent vectors commute. -/
theorem lie_eq_zero_of_mem_lieSubalgebra_definingIdeal {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r)
    {x y : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hx : x ∈ T.definingIdeal.lieSubalgebra (B := R))
    (hy : y ∈ T.definingIdeal.lieSubalgebra (B := R)) : ⁅x, y⁆ = 0 := by
  rw [lieSubalgebra_definingIdeal, LieHom.mem_range] at hx hy
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  rw [← LieHom.map_lie, trivial_lie_zero, map_zero]

end SplitMaximalTorus

end TauCeti
