/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient

/-!
# The image of a cocharacter is a torus

The multiplicative group, with coordinate ring the Laurent polynomials, is the split torus of rank
one. A cocharacter `μ : 𝔾ₘ → G` therefore has a torus as its image, the closed subgroup of `G` cut
out by the kernel of the coordinate map of `μ`.

## Main results

* `TauCeti.splitTorusCommHopfAlgProperty_laurentPolynomial`: the Laurent polynomials are the
  coordinate ring of a split torus.
* `TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_ker`: the image of a cocharacter is a torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The multiplicative group, whose coordinate ring is the ring of Laurent polynomials, is a split
torus. -/
theorem splitTorusCommHopfAlgProperty_laurentPolynomial (k : Type u) [CommRing k] :
    splitTorusCommHopfAlgProperty k
      ⟨CommHopfAlgCat.of k (LaurentPolynomial k),
        (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ :=
  (splitTorusCommHopfAlgProperty_iff k _).mpr ⟨1, ⟨ObjectProperty.isoMk _
    (CommHopfAlgCat.isoMk ((MonoidAlgebra.domCongrBialgEquiv k k (AddEquiv.toMultiplicative
      (Finsupp.uniqueAddEquiv (ULift.up (0 : Fin 1))))).trans
        (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).symm))⟩⟩

/-- **The image of a cocharacter is a torus.** -/
theorem HopfIdeal.torusCommHopfAlgProperty_quotient_ker {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (μ : H.obj ⟶ CommHopfAlgCat.of k (LaurentPolynomial k)) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.ker μ.hom)) :=
  (splitTorusCommHopfAlgProperty.torus k _
    (splitTorusCommHopfAlgProperty_laurentPolynomial k)).of_injective
      (ObjectProperty.homMk (CommHopfAlgCat.imageι μ)) (CommHopfAlgCat.imageι_injective μ)

end TauCeti
