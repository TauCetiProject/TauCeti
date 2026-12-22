/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat

/-!
# Scheme-theoretic images as fppf quotients

The scheme-theoretic image of a homomorphism of finite-type affine groups over a field is the
fppf quotient of the source by the kernel. This holds over any field; the source, the target and
the kernel may all be nonreduced, as with inseparable homomorphisms and with homomorphisms of
infinitesimal groups.

The image factorization has the original scheme-theoretic kernel, so the quotient is by the
original subgroup, including its possibly nonreduced scheme structure.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.a--c and Theorem 5.34.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§14--16.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k K]

/-- The scheme-theoretic image of a homomorphism of finite-type affine groups over a field is
represented by the fppf quotient of the source by the kernel. The image factor's kernel is the
original kernel, by `kernelHopfIdeal_imageι`. -/
theorem isIso_kernelFppfQuotientHom_imageι (f : H ⟶ K) :
    IsIso (kernelFppfQuotientHom (imageι f)) := by
  have : IsNoetherianRing (image f) := Algebra.FiniteType.isNoetherianRing k (image f)
  exact isIso_kernelFppfQuotientHom (imageι f) (faithfullyFlat_imageι f)
    (RingHom.FinitePresentation.of_finiteType.mp (imageι_finiteType f))

end TauCeti.CommHopfAlgCat
