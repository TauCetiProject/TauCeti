/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.PerfectField
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.AffineQuotient
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Exactness

/-!
# The quotient by the solvable radical is semisimple

For a smooth connected affine group `G` over a perfect field, the affine quotient `G ⧸ R(G)` by
its solvable radical is semisimple. The quotient is represented by the Hopf algebra of normal
coinvariants of the coordinate Hopf algebra of `G`, and the quotient morphism `G ⟶ G ⧸ R(G)` has
scheme-theoretic kernel `R(G)`.

The proof combines the trivial-radical theorem from
`TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.AffineQuotient` with the perfect-field
semisimplicity criterion, which rests on the separable base change of the solvable radical.
Smoothness and geometric connectedness descend along the injective coordinate morphism. No
characteristic assumption is needed. Over an arbitrary field the quotient still has trivial
solvable radical over the ground field
(`TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_coinvariants_eq_augmentation`);
perfectness is what turns this into triviality of the geometric radical.

## Main declarations

* `TauCeti.semisimpleCommHopfAlgProperty_of_kernel_eq_solvableRadical`: over a perfect field, a
  faithfully flat quotient of a smooth geometrically connected group with kernel the solvable
  radical is semisimple.
* `TauCeti.FiniteTypeCommHopfAlgCat.semisimple_coinvariants_solvableRadical`: over a perfect
  field, the affine quotient by the solvable radical is semisimple.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 19.1 and 19.2 and Chapter 21.
* A. Borel, *Linear Algebraic Groups*, §11.21.
-/

public section

namespace TauCeti

universe u

open CategoryTheory

variable {k : Type u} [Field k] [PerfectField k]

open FiniteTypeCommHopfAlgCat in
/-- Over a perfect field, a faithfully flat quotient of a smooth geometrically connected affine
group whose kernel is the solvable radical is semisimple. -/
theorem semisimpleCommHopfAlgProperty_of_kernel_eq_solvableRadical
    {Q G : FiniteTypeCommHopfAlgCat.{u, u} k}
    (p : Q.obj ⟶ G.obj) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hsmooth : Algebra.Smooth k G)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hker : CommHopfAlgCat.kernelHopfIdeal p =
      FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G) :
    semisimpleCommHopfAlgProperty k Q := by
  have hred := geometricallyReducedCommHopfAlgProperty.of_injective p.hom.toAlgHom hp.injective
    (geometricallyReducedCommHopfAlgProperty_of_smooth k G.obj
      ((smoothCommHopfAlgProperty_iff _).mpr hsmooth))
  let _ : Algebra.IsGeometricallyReduced k Q := hred.isGeometricallyReduced
  rw [semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_eq_augmentation]
  exact ⟨(smoothCommHopfAlgProperty_iff Q.obj).mp
      (smoothCommHopfAlgProperty_of_geometricallyReduced k Q.obj hred),
    geometricallyConnectedCommHopfAlgProperty.of_injective
      p.hom.toAlgHom hp.injective hconnected,
    solvableRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_solvableRadical
      p hp hker⟩

namespace FiniteTypeCommHopfAlgCat

/-- **The quotient by the solvable radical is semisimple.** Over a perfect field, the affine
quotient of a smooth geometrically connected group by its solvable radical is semisimple, in every
characteristic. -/
theorem semisimple_coinvariants_solvableRadical
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k G]
    (hconnected : geometricallyConnectedCommHopfAlgProperty k G.obj) :
    let hR := isNormal_solvableRadicalDefiningIdeal G
    letI := hR.isHopfSubalgebra_coinvariants.hopfAlgebra
    let Q : FiniteTypeCommHopfAlgCat.{u, u} k :=
      ⟨CommHopfAlgCat.coinvariants hR,
        (finiteTypeCommHopfAlgProperty_iff _).mpr hR.finiteType_coinvariants⟩
    semisimpleCommHopfAlgProperty k Q := by
  intro hR Q
  exact semisimpleCommHopfAlgProperty_of_kernel_eq_solvableRadical (Q := Q)
    (CommHopfAlgCat.coinvariantsι hR) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hR)
    inferInstance hconnected
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq_of_isGeometricallyReduced hR)

end FiniteTypeCommHopfAlgCat

end TauCeti
