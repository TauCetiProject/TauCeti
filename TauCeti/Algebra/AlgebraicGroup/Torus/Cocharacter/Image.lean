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
# The image of a torus is a torus

The image of a homomorphism from a torus to an affine group `G` is a torus. The multiplicative
group, with coordinate ring the Laurent polynomials, is the split torus of rank one. A cocharacter
`μ : 𝔾ₘ → G` therefore has a torus as its image, the closed subgroup of `G` cut out by the kernel of
the coordinate map of `μ`.

## Main results

* `TauCeti.torusCommHopfAlgProperty.quotient_ker`: the image of a torus is a torus.
* `TauCeti.HopfIdeal.torusCommHopfAlgProperty_quotient_ker`: the image of a cocharacter is a torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The image of a homomorphism `f` from a torus is a torus. -/
theorem torusCommHopfAlgProperty.quotient_ker {k : Type u} [Field k]
    {H T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T)
    (f : H.obj ⟶ T.obj) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.ker f.hom)) :=
  hT.of_injective (ObjectProperty.homMk (CommHopfAlgCat.imageι f))
    (CommHopfAlgCat.imageι_injective f)

/-- **The image of a cocharacter is a torus.** -/
theorem HopfIdeal.torusCommHopfAlgProperty_quotient_ker {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (μ : H.obj ⟶ CommHopfAlgCat.of k (LaurentPolynomial k)) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (HopfIdeal.ker μ.hom)) :=
  (splitTorusCommHopfAlgProperty.torus k (FiniteTypeCommHopfAlgCat.of k (LaurentPolynomial k))
    (splitTorusCommHopfAlgProperty_laurentPolynomial k)).quotient_ker μ

end TauCeti
