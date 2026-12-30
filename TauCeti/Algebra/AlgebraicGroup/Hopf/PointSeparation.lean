/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RingTheory.FiniteType.PointSeparation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Morphisms from a reduced affine group are determined on geometric points

Let `H` be a reduced bialgebra of finite type over a field `k`, and let `K` be an algebraically
closed extension of `k`. The `K`-valued points of `H` separate its elements
(`TauCeti.eq_of_forall_algHom_apply_eq`). So a homomorphism from the affine monoid `Spec H` is
determined by its effect on `K`-valued points.

Over any base ring, and without a finiteness condition, a homomorphism from a reduced affine monoid
is determined by its effect on the points over all algebraically closed fields.

## Main results

* `BialgHom.ext_of_forall_mapDomain_eq`: homomorphisms from `Spec H` that agree on the points over
  `K` are equal.
* `BialgHom.eq_unit_comp_counit_of_forall_mapDomain_eq_one`: a homomorphism from `Spec H` is trivial
  if it is trivial on the points over `K`.
* `AlgHom.ext_of_forall_isAlgClosed`, `BialgHom.ext_of_forall_isAlgClosed`: over any base ring,
  homomorphisms into a reduced ring that agree on the points over all algebraically closed fields
  are equal.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 1.d.
-/

public section

open WithConv TauCeti

universe u v w

/-- **Algebra homomorphisms into a reduced ring are determined on geometric points**: they are equal
if they agree after every homomorphism to an algebraically closed field. -/
theorem AlgHom.ext_of_forall_isAlgClosed {R : Type v} {S : Type u} {H : Type w} [CommRing R]
    [CommRing S] [IsReduced S] [Algebra R S] [Semiring H] [Algebra R H] {f g : H →ₐ[R] S}
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (p : S →ₐ[R] k),
      p.comp f = p.comp g) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  rw [← sub_eq_zero, ← isNilpotent_iff_eq_zero, nilpotent_iff_mem_prime]
  intro P hP
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero]
  apply (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField)).injective
  exact DFunLike.congr_fun (h _ ((IsScalarTower.toAlgHom R P.ResidueField _).comp
    (IsScalarTower.toAlgHom R S P.ResidueField))) x

/-- **Homomorphisms from a reduced affine monoid are determined on geometric points**: two bialgebra
homomorphisms into a reduced ring are equal if they agree on the points over every algebraically
closed field. Over a field and for finite type, one algebraically closed field is enough
(`BialgHom.ext_of_forall_mapDomain_eq`). -/
theorem BialgHom.ext_of_forall_isAlgClosed {R : Type v} {S : Type u} {H : Type w} [CommRing R]
    [CommRing S] [IsReduced S] [Bialgebra R S] [Semiring H] [Bialgebra R H] {f g : H →ₐc[R] S}
    (h : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k] (p : WithConv (S →ₐ[R] k)),
      f.mapDomain p = g.mapDomain p) : f = g :=
  BialgHom.ext fun x ↦ DFunLike.congr_fun (AlgHom.ext_of_forall_isAlgClosed
    (f := (f : H →ₐ[R] S)) (g := (g : H →ₐ[R] S)) fun k _ _ _ p ↦ by
      simpa only [BialgHom.mapDomain_apply, ofConv_toConv] using congrArg ofConv (h k (toConv p))) x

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
