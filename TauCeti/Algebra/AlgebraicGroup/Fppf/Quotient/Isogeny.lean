/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finiteness

/-!
# Fppf quotients by kernels of isogenies

An isogeny of affine groups over a Noetherian ring presents its target as the fppf quotient of its
source by its scheme-theoretic kernel. Neither group needs to be reduced or of finite type. In
particular, inseparable isogenies and nonreduced kernels are allowed.

The comparison is the existing `kernelFppfQuotientHom`; its invertibility is the fppf first
isomorphism theorem. The coordinate map is finitely presented because it is faithfully flat with
finite kernel. Over a field, `isIsogeny_iff_finite_and_dominant` shows that the result applies to
every finite dominant homomorphism to a reduced group.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §15.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {H K : _root_.CommHopfAlgCat.{u} R}

/-- An isogeny of affine groups over a Noetherian ring presents its target as the fppf quotient of
its source by its kernel. -/
theorem IsIsogeny.isIso_kernelFppfQuotientHom {f : H ⟶ K} (hf : IsIsogeny f) :
    IsIso (kernelFppfQuotientHom f) := by
  have := moduleFinite_quotient_kernelHopfIdeal hf.finite
  exact CommHopfAlgCat.isIso_kernelFppfQuotientHom f hf.faithfullyFlat
    ((finitePresentation_iff_finitePresentation_quotient_kernelHopfIdeal f hf.faithfullyFlat).mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

end TauCeti.CommHopfAlgCat
