/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Torsion
import TauCeti.RingTheory.Etale.Reduced

/-!
# Étale kernels of isogenies

Over a field of characteristic zero, the scheme-theoretic kernel of an affine isogeny is étale:
it is finite over the base field, and reduced by Cartier's theorem. Neither group needs to be of
finite type.

In any characteristic, and over any base ring, the kernel of a central isogeny is étale as soon as
it is finitely presented of constant rank invertible in the base: the kernel is then a finite
locally free commutative group scheme killed by an invertible integer. This covers the central
isogenies of degree prime to the characteristic of a field, such as `SL_n → PGL_n` for `n` nonzero
in the field.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero`: in
  characteristic zero the kernel of an isogeny is étale.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_isUnit_rankAtStalk`,
  `TauCeti.CommHopfAlgCat.IsCentralIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_natCast_finrank_ne_zero`:
  the kernel of a central isogeny is étale if it is finitely presented of constant rank invertible
  in the base ring, respectively if its rank is nonzero in the base field.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 3 (Cartier's theorem).
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §11.4.

The proof in characteristic zero combines `moduleFinite_quotient_kernelHopfIdeal`,
`HopfAlgebra.isReduced_of_charZero` and `algebraEtale_iff_finite_and_isReduced`. The proof for
invertible rank is `HopfAlgebra.algebraEtale_of_isUnit_rankAtStalk`, which rests on Deligne's
theorem that a finite flat commutative group scheme is killed by its rank.
-/

public section

namespace TauCeti.CommHopfAlgCat.IsIsogeny

universe u v

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{v} k} {f : H ⟶ K}

/-- In characteristic zero the scheme-theoretic kernel of an isogeny is étale. Neither group needs
to be of finite type. -/
theorem algebraEtale_quotient_kernelHopfIdeal_of_charZero (hf : IsIsogeny f) :
    Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal) :=
  let _ := moduleFinite_quotient_kernelHopfIdeal hf.finite
  algebraEtale_iff_finite_and_isReduced.2
    ⟨‹_›, HopfAlgebra.isReduced_of_charZero k (K ⧸ (kernelHopfIdeal f).toIdeal)⟩

end TauCeti.CommHopfAlgCat.IsIsogeny

namespace TauCeti.CommHopfAlgCat.IsCentralIsogeny

universe u v

/-- The kernel of a central isogeny is étale if it is finitely presented of constant rank invertible
in the base ring. Neither group needs to be smooth or of finite type. -/
theorem algebraEtale_quotient_kernelHopfIdeal_of_isUnit_rankAtStalk {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{v} R} {f : H ⟶ K} (hf : IsCentralIsogeny f)
    [Module.FinitePresentation R (K ⧸ (kernelHopfIdeal f).toIdeal)] {n : ℕ} (hu : IsUnit (n : R))
    (hn : ∀ p, Module.rankAtStalk (R := R) (K ⧸ (kernelHopfIdeal f).toIdeal) p = n) :
    Algebra.Etale R (K ⧸ (kernelHopfIdeal f).toIdeal) :=
  have := hf.isCocomm_quotient_kernelHopfIdeal
  have := moduleFaithfullyFlat_quotient_kernelHopfIdeal hf.faithfullyFlat
  HopfAlgebra.algebraEtale_of_isUnit_rankAtStalk hu hn

/-- Over a field, the kernel of a central isogeny is étale if its rank is nonzero in the field, that
is, prime to the characteristic. Neither group needs to be smooth or of finite type. -/
theorem algebraEtale_quotient_kernelHopfIdeal_of_natCast_finrank_ne_zero {k : Type u} [Field k]
    {H K : _root_.CommHopfAlgCat.{v} k} {f : H ⟶ K} (hf : IsCentralIsogeny f)
    (hn : (Module.finrank k (K ⧸ (kernelHopfIdeal f).toIdeal) : k) ≠ 0) :
    Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal) :=
  have := hf.isCocomm_quotient_kernelHopfIdeal
  HopfAlgebra.algebraEtale_of_isUnit_finrank hn.isUnit

end TauCeti.CommHopfAlgCat.IsCentralIsogeny
