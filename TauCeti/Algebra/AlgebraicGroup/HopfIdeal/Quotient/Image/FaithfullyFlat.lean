/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic

/-!
# Faithful flatness of the morphism onto an affine group image

For a homomorphism of affine groups over a field, the morphism from the source to its
scheme-theoretic image is faithfully flat. In coordinates, the injective factor
`imageι f : H / ker f ⟶ K` is faithfully flat. Neither group need be reduced or of finite type,
the field may be imperfect, and the homomorphism need not be finite. For instance the inclusion
`μ_p → 𝔾_m` in characteristic `p`, with coordinate map `k[t, t⁻¹] → k[t] ⧸ (t ^ p - 1)`, has a
nonreduced source.

This supplies the flatness needed to identify the image with the fppf quotient by the kernel, and
to show that a homomorphism with trivial kernel is a closed immersion.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.a and Theorem 5.34.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§14--16.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}

/-- The homomorphism from an affine group over a field onto its scheme-theoretic image is
faithfully flat. No reducedness or finiteness hypothesis is needed. -/
theorem faithfullyFlat_imageι (f : H ⟶ K) :
    (imageι f).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (imageι f).faithfullyFlat_of_injective (imageι_injective f)

end TauCeti.CommHopfAlgCat
