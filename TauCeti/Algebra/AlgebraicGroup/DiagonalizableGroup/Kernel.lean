/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# Kernels of homomorphisms of diagonalizable groups

For a homomorphism `p : M →* N` of commutative groups, the kernel of
`D(N) → D(M)` has coordinate Hopf algebra `R[N / range p]`. The comparison respects
the quotient coordinate maps, so it identifies the kernel as a closed subgroup, rather
than merely identifying its abstract coordinate algebra.

The construction works over any commutative ring and does not require finite generation
of either character group. Over a nonzero base the kernel is finite exactly when the
character cokernel is finite. This gives the kernel calculation for isogenies of
diagonalizable groups, including inseparable isogenies.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.9(b).

The ideal calculation uses `TauCeti.MonoidAlgebra.map_ker_augmentation_eq_ker_mapDomainRingHom`.
-/

public section

open CategoryTheory

namespace TauCeti.DiagonalizableGroup

universe u v

variable (R : Type u) [CommRing R]
variable {M N : Type v} [CommGroup M] [CommGroup N] (p : M →* N)

/-- A surjective monoid homomorphism induces a surjective bialgebra map of monoid algebras. -/
theorem mapDomainBialgHom_surjective_of_surjective {A B : Type*} [Monoid A] [Monoid B]
    {f : A →* B} (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapDomainBialgHom R f) := by
  rw [← BialgHom.coe_toAlgHom, ← RingHom.coe_coe, MonoidAlgebra.mapDomainBialgHom_toRingHom]
  exact fun y ↦ (MonoidAlgebra.mapDomain_surjective hf y).imp fun x hx ↦
    (MonoidAlgebra.mapDomainRingHom_apply R f x).trans hx

/-- If `range p = ker q` for `q : N →* Q`, the ideal defining the kernel of `D(N) → D(M)` is
the kernel of the coordinate map `R[N] → R[Q]` induced by `q`. -/
theorem kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker {Q : Type v} [CommGroup Q]
    (q : N →* Q) (hpq : p.range = q.ker) :
    (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))).toIdeal =
        RingHom.ker (MonoidAlgebra.mapDomainRingHom R q) := by
  rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal]
  -- The categorical carrier and the coercion of `counitAlgHom` hide the underlying ring maps.
  change Ideal.map (MonoidAlgebra.mapDomainRingHom R p)
    (RingHom.ker (Bialgebra.counitAlgHom R (MonoidAlgebra R M)).toRingHom) = _
  simp only [AlgHom.toRingHom_eq_coe, MonoidAlgebra.counitAlgHom_toRingHom]
  exact MonoidAlgebra.map_ker_augmentation_eq_ker_mapDomainRingHom R p q
    (congrArg Subgroup.toSubmonoid hpq)

/-- The ideal defining the kernel of `D(N) → D(M)` is the kernel of the coordinate
map from `R[N]` to the group algebra of the character cokernel. -/
theorem kernelHopfIdeal_mapDomainBialgHom_toIdeal :
    (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))).toIdeal =
        RingHom.ker (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' p.range)) :=
  kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker R p _
    (QuotientGroup.ker_mk' p.range).symm

/-- If `q : N →* Q` is surjective with `range p = ker q`, the Hopf ideal defining the kernel of
`D(N) → D(M)` is the Hopf kernel of the surjective coordinate map `R[N] → R[Q]` induced by `q`. -/
theorem kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker {Q : Type v} [CommGroup Q]
    (q : N →* Q) (hq : Function.Surjective q) (hpq : p.range = q.ker) :
    CommHopfAlgCat.kernelHopfIdeal
        (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p)) =
      HopfIdeal.kerOfSurjective (MonoidAlgebra.mapDomainBialgHom R q)
        (mapDomainBialgHom_surjective_of_surjective R hq) := by
  ext x
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal,
    kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker R p q hpq]
  exact (HopfIdeal.mem_kerOfSurjective (MonoidAlgebra.mapDomainBialgHom R q)
    (mapDomainBialgHom_surjective_of_surjective R hq)).symm

/-- The coordinate Hopf algebra of the kernel of `D(N) → D(M)` is the group algebra
of the cokernel of `M → N`. -/
noncomputable def kernelCoordinateIso :
    CommHopfAlgCat.quotient (CommHopfAlgCat.of R (MonoidAlgebra R N))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))) ≅
      CommHopfAlgCat.of R (MonoidAlgebra R (N ⧸ p.range)) :=
  CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq
    (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)))
    (mapDomainBialgHom_surjective_of_surjective R (QuotientGroup.mk'_surjective p.range))
    (kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p _ (QuotientGroup.mk'_surjective p.range)
      (QuotientGroup.ker_mk' p.range).symm).symm

/-- The kernel identification commutes with the maps from the ambient coordinate algebra. -/
@[simp]
theorem mkQuotient_comp_kernelCoordinateIso_hom :
    CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of R (MonoidAlgebra R N))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))) ≫
        (kernelCoordinateIso R p).hom =
      CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)) :=
  CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _ _

/-- Over a nonzero base, the kernel of a diagonalizable-group morphism is finite if and
only if the cokernel of its character homomorphism is finite. -/
theorem moduleFinite_kernelCoordinate_iff [Nontrivial R] :
    Module.Finite R
      (CommHopfAlgCat.quotient (CommHopfAlgCat.of R (MonoidAlgebra R N))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p)))) ↔
      Finite (N ⧸ p.range) := by
  let e := (CommHopfAlgCat.ofIso (kernelCoordinateIso R p)).toAlgEquiv.toLinearEquiv
  rw [e.toLinearMap.finite_iff_of_bijective e.bijective]
  let c := MonoidAlgebra.coeffLinearEquiv R (S := R) (M := N ⧸ p.range)
  rw [c.toLinearMap.finite_iff_of_bijective c.bijective]
  simp [Module.finite_finsupp_self_iff, not_subsingleton R]

/-- The finrank of the kernel coordinate algebra equals the natural cardinality of the
character cokernel. In particular, this computes the rank of every finite kernel even when
its order is divisible by the characteristic. -/
theorem finrank_kernelCoordinate [Nontrivial R] :
    Module.finrank R
      (CommHopfAlgCat.quotient (CommHopfAlgCat.of R (MonoidAlgebra R N))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p)))) =
      Nat.card (N ⧸ p.range) := by
  let e := (CommHopfAlgCat.ofIso (kernelCoordinateIso R p)).toAlgEquiv.toLinearEquiv
  rw [e.finrank_eq]
  exact Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis (N ⧸ p.range) R)

end TauCeti.DiagonalizableGroup
