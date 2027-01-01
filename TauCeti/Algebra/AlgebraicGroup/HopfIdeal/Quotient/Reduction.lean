/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.Bialgebra.Hom.FormallyEtale

/-!
# The quotient of a Noetherian Hopf algebra by its nilradical

Let `G = Spec H` be an affine group scheme over a reduced ring with Noetherian coordinate algebra,
such that the tensor square of `H ⧸ nilradical H` is reduced. Then the largest reduced closed
subscheme of `G` is a closed subgroup, cut out by `TauCeti.HopfIdeal.reduction`. As the nilradical
of `H` is nilpotent, a homomorphism from `G` to a formally unramified affine group is determined by
its restriction to this subgroup.

## Main results

* `CommHopfAlgCat.isNilpotent_ker_mkQuotient_reduction`: the kernel of `H ⟶ H ⧸ nilradical H` is
  nilpotent.
* `CommHopfAlgCat.hom_ext_of_comp_mkQuotient_reduction`: morphisms into `H` from a formally
  unramified Hopf algebra are equal if they agree modulo the nilradical.

## References

* The Stacks Project, tag 00UM.
-/

public section

open CategoryTheory TauCeti
open scoped TensorProduct

universe u v

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] [IsReduced R] {H : CommHopfAlgCat.{v} R} [IsNoetherianRing H]
  [IsReduced ((H ⧸ nilradical H) ⊗[R] (H ⧸ nilradical H))]

variable (H) in
/-- The quotient map of a Noetherian commutative Hopf algebra onto its reduction has nilpotent
kernel: the inclusion of the reduction of an affine group with Noetherian coordinate algebra is a
nilpotent thickening. -/
theorem isNilpotent_ker_mkQuotient_reduction :
    IsNilpotent (RingHom.ker ((mkQuotient H (HopfIdeal.reduction R H)).hom :
      H →+* quotient H (HopfIdeal.reduction R H))) := by
  rw [mkQuotient_toRingHom, Ideal.mk_ker, HopfIdeal.reduction_toIdeal]
  exact IsNoetherianRing.isNilpotent_nilradical H

/-- Two morphisms from a formally unramified Hopf algebra into a Noetherian one, `H`, are equal if
they agree modulo the nilradical of `H`: a homomorphism from an affine group with Noetherian
coordinate algebra to a formally unramified one is determined by its restriction to the
reduction. -/
theorem hom_ext_of_comp_mkQuotient_reduction {E : CommHopfAlgCat.{v} R}
    [Algebra.FormallyUnramified R E] {f g : E ⟶ H}
    (h : f ≫ mkQuotient H (HopfIdeal.reduction R H) = g ≫ mkQuotient H (HopfIdeal.reduction R H)) :
    f = g :=
  hom_ext <| BialgHom.ext_of_formallyUnramified
    (g := (mkQuotient H (HopfIdeal.reduction R H)).hom.toAlgHom)
    (isNilpotent_ker_mkQuotient_reduction H) <| by
    simpa only [hom_comp, BialgHom.comp_toAlgHom] using congrArg (fun φ ↦ φ.hom.toAlgHom) h

end CommHopfAlgCat
