/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel

/-!
# Representing normal fppf quotients by coinvariants

Let `G` be an affine group of finite type over a field, and let `N` be a normal closed
subgroup. The fppf quotient `G/N` is represented by the affine group whose coordinate Hopf
algebra consists of the `N`-coinvariant functions on `G`. Neither `G` nor `N` needs to be
reduced, and the field need not be perfect.

The isomorphism `coinvariantsFppfQuotientIso` identifies the sheaf quotient projection
with the morphism induced by the inclusion of coinvariants.

Over an arbitrary commutative ring, `coinvariantsFppfQuotientIsoOfFinite` gives the same
representation for a flat affine group `G` and a normal closed subgroup `N` that is finite locally
free over the base.

Both combine the fppf first isomorphism theorem `isIso_kernelFppfQuotientHom`, in the form of
`CommHopfAlgCat.Hom.fppfQuotientIsoOfKernelEq`, with the properties of the affine
quotient projection. Over a field these are `faithfullyFlat_coinvariantsι`,
`finitePresentation_coinvariantsι` and `kernelHopfIdeal_coinvariantsι`. Over an arbitrary commutative ring they are
`faithfullyFlat_coinvariantsι_of_finite`, `finitePresentation_coinvariantsι_of_finite` and
`kernelHopfIdeal_coinvariantsι_of_finite`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.3.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 4.3.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {I : HopfIdeal k H}

/-- The fppf quotient by a normal closed subgroup of a finite-type affine group over a field
is represented by its coinvariant Hopf algebra. Neither the group nor the subgroup needs to be
reduced. -/
def coinvariantsFppfQuotientIso (hI : I.IsNormal) :
    fppfQuotientSheaf H I hI ≅ pointsFppfGroupObject (coinvariants hI) :=
  haveI := isIso_kernelFppfQuotientHom (coinvariantsι hI) (faithfullyFlat_coinvariantsι hI)
    (finitePresentation_coinvariantsι hI)
  (coinvariantsι hI).fppfQuotientIsoOfKernelEq hI (kernelHopfIdeal_coinvariantsι hI)

/-- The representing isomorphism carries the fppf quotient projection to the affine
group morphism defined by the inclusion of coinvariants. -/
@[reassoc (attr := simp), simp]
theorem fppfQuotientProjection_comp_coinvariantsFppfQuotientIso_hom
    (hI : I.IsNormal) :
    fppfQuotientProjection H I hI ≫ (coinvariantsFppfQuotientIso hI).hom =
      pointsFppfGroupObjectMap (coinvariantsι hI) := by
  rw [coinvariantsFppfQuotientIso,
    _root_.CommHopfAlgCat.Hom.fppfQuotientProjection_comp_fppfQuotientIsoOfKernelEq_hom]

section Finite

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} [Module.Flat R H]
  {I : HopfIdeal R H} [Module.Finite R (H ⧸ I.toIdeal)] [Module.Projective R (H ⧸ I.toIdeal)]

/-- **The fppf quotient of a flat affine group by a finite locally free normal subgroup** is
represented by its coinvariant Hopf algebra, over any commutative ring. -/
def coinvariantsFppfQuotientIsoOfFinite (hI : I.IsNormal) :
    fppfQuotientSheaf H I hI ≅ pointsFppfGroupObject (coinvariants hI) :=
  haveI := isIso_kernelFppfQuotientHom (coinvariantsι hI)
    (faithfullyFlat_coinvariantsι_of_finite hI) (finitePresentation_coinvariantsι_of_finite hI)
  (coinvariantsι hI).fppfQuotientIsoOfKernelEq hI (kernelHopfIdeal_coinvariantsι_of_finite hI)

/-- The representing isomorphism `coinvariantsFppfQuotientIsoOfFinite` carries the fppf quotient
projection to the affine group morphism defined by the inclusion of coinvariants. -/
@[reassoc (attr := simp)]
theorem fppfQuotientProjection_comp_coinvariantsFppfQuotientIsoOfFinite_hom (hI : I.IsNormal) :
    fppfQuotientProjection H I hI ≫ (coinvariantsFppfQuotientIsoOfFinite hI).hom =
      pointsFppfGroupObjectMap (coinvariantsι hI) := by
  rw [coinvariantsFppfQuotientIsoOfFinite,
    _root_.CommHopfAlgCat.Hom.fppfQuotientProjection_comp_fppfQuotientIsoOfKernelEq_hom]

end Finite

end

end TauCeti.CommHopfAlgCat
