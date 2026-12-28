/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Dominant
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finiteness

/-!
# Fppf quotients by kernels of finite dominant homomorphisms

A finite dominant homomorphism to a reduced affine group over any field presents the target as
the fppf quotient by its scheme-theoretic kernel. Neither flatness nor reducedness of the source
is assumed, and neither group needs to be of finite type. In particular, inseparable maps and
nonreduced kernels are allowed.

The comparison is the existing `kernelFppfQuotientHom`; its invertibility follows from the
finite dominant isogeny criterion and the fppf first isomorphism theorem. The coordinate map is
finitely presented because it is faithfully flat with finite kernel.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §15.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}
  [IsReduced H]

/-- A finite dominant homomorphism to a reduced affine group presents its target as the fppf
quotient by its kernel, over an arbitrary field. -/
theorem isIso_kernelFppfQuotientHom_of_finite_of_dominant (f : H ⟶ K)
    (hfin : f.hom.toAlgHom.Finite)
    (hdom : DenseRange (PrimeSpectrum.comap f.hom.toAlgHom.toRingHom)) :
    IsIso (kernelFppfQuotientHom f) := by
  have hflat := ((isIsogeny_iff_finite_and_dominant f).mpr ⟨hfin, hdom⟩).faithfullyFlat
  have := moduleFinite_quotient_kernelHopfIdeal hfin
  exact isIso_kernelFppfQuotientHom f hflat
    ((finitePresentation_iff_finitePresentation_quotient_kernelHopfIdeal f hflat).mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

end TauCeti.CommHopfAlgCat
