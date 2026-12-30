/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Morphisms from a reduced affine group are determined on geometric points

Let `H` be a reduced bialgebra of finite type over a field `k`, and let `K` be an algebraically
closed extension of `k`. The `K`-valued points of `H` separate its elements
(`TauCeti.eq_of_forall_algHom_apply_eq`). So a homomorphism from the affine monoid `Spec H` is
determined by its effect on `K`-valued points.

## Main results

* `BialgHom.ext_of_forall_mapDomain_eq`: homomorphisms from `Spec H` that agree on the points over
  `K` are equal.
* `BialgHom.eq_unit_comp_counit_of_forall_mapDomain_eq_one`: a homomorphism from `Spec H` is trivial
  if it is trivial on the points over `K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 1.d.
-/

public section

open WithConv TauCeti

namespace BialgHom

variable {k H Q : Type*} [Field k] [CommRing H] [Bialgebra k H] [Algebra.FiniteType k H]
  [IsReduced H] [Semiring Q] [Bialgebra k Q] (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]

/-- **A morphism from a reduced affine monoid of finite type is determined by its effect on points**
over one algebraically closed extension of the ground field. -/
theorem ext_of_forall_mapDomain_eq {f g : Q →ₐc[k] H}
    (h : ∀ p : WithConv (H →ₐ[k] K), mapDomain f p = mapDomain g p) : f = g :=
  BialgHom.ext fun x ↦ eq_of_forall_algHom_apply_eq (k := k) (K := K) fun p ↦
    (mapDomain_apply_apply f (toConv p) x).symm.trans <|
      (DFunLike.congr_fun (congrArg ofConv (h (toConv p))) x).trans
        (mapDomain_apply_apply g (toConv p) x)

/-- A morphism from a reduced affine monoid of finite type is trivial if it is trivial on points
over one algebraically closed extension of the ground field. -/
theorem eq_unit_comp_counit_of_forall_mapDomain_eq_one {f : Q →ₐc[k] H}
    (h : ∀ p : WithConv (H →ₐ[k] K), mapDomain f p = 1) :
    f = (Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k Q) :=
  ext_of_forall_mapDomain_eq K fun p ↦
    (h p).trans (mapDomain_unitBialgHom_comp_counitBialgHom p).symm

end BialgHom
