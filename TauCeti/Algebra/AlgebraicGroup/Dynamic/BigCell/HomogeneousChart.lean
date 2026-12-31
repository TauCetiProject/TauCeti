/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.HomogeneousChart.Subgroup

/-!
# The big cell of a cocharacter is a chart of a homogeneous space

Let `G` be an affine group with finite projective cotangent space. A cocharacter `l` of `G` has a
dynamic unipotent subgroup `U(l)` and an opposite dynamic parabolic subgroup `P(-l)` with
complementary Lie algebras, so the inclusion of `U(l)` is a chart of `P(-l) \ G` in the sense of
`LieSubalgebra.IsHomogeneousChart`. Smoothness of `G` is not needed.

For a regular cocharacter of a split reductive group, `U(l)` is the unipotent radical `N₊` of a
Borel subgroup and `P(-l)` is the opposite Borel subgroup `B₋`. The vector fields and the correction
of this chart are then the action of the Lie algebra `𝔤` of `G` on the functions of `N₊`, the big
cell of `B₋ \ G`, and its correction in `𝔟₋`.

## Main results

* `BialgHom.isHomogeneousChart_unipotent_parabolic_oppositeCocharacter`: **the big cell of a
  cocharacter is a chart**.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §5.2.
-/

public section

namespace BialgHom

open scoped LaurentPolynomial
open TauCeti TauCeti.Cocharacter WithConv

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The big cell of a cocharacter is a chart**: for a cocharacter `l` of `G`, the inclusion of the
dynamic unipotent subgroup `U(l)` is a chart for the Lie algebra of the opposite dynamic parabolic
subgroup `P(-l)`. -/
theorem isHomogeneousChart_unipotent_parabolic_oppositeCocharacter (l : H →ₐc[R] R[T;T⁻¹]) :
    LieSubalgebra.IsHomogeneousChart
      (((parabolicDefiningHopfIdeal l.oppositeCocharacter).lieSubalgebra (B := R)).comap
        (Derivation.cotangentDualLieEquiv (R := R) (H := H)).toLieHom)
      (toConv (Bialgebra.Quotient.mkBialgHom (R := R) l.unipotentDefiningHopfIdeal.toIdeal :
        H →ₐ[R] H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :=
  HopfIdeal.isHomogeneousChart_mkBialgHom _
    l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter

end BialgHom
