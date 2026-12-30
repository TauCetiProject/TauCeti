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
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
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

If `D(N)` is itself a closed subgroup of an affine group `G`, with surjective coordinate map
`π : H → R[N]`, then `BialgHom.latticeKernel π` is the kernel `D(N / range p)` as a closed subgroup
of `G`. Its coordinate algebra is again `R[N / range p]` (`BialgHom.quotientLatticeKernelIso`),
compatibly with the quotient maps from `H`.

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

/-- If `range p = ker q` for `q : N →* Q`, the ideal defining the kernel of `D(N) → D(M)` is
the kernel of the coordinate map `R[N] → R[Q]` induced by `q`. -/
theorem kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker {Q : Type*} [Monoid Q]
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
theorem kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker {Q : Type*} [Group Q]
    (q : N →* Q) (hq : Function.Surjective q) (hpq : p.range = q.ker) :
    CommHopfAlgCat.kernelHopfIdeal
        (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p)) =
      HopfIdeal.kerOfSurjective (MonoidAlgebra.mapDomainBialgHom R q)
        (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R hq) := by
  ext x
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal,
    kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker R p q hpq]
  exact (HopfIdeal.mem_kerOfSurjective (MonoidAlgebra.mapDomainBialgHom R q)
    (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R hq)).symm

/-- The coordinate Hopf algebra of the kernel of `D(N) → D(M)` is the group algebra
of the cokernel of `M → N`. -/
noncomputable def kernelCoordinateIso :
    CommHopfAlgCat.quotient (CommHopfAlgCat.of R (MonoidAlgebra R N))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p))) ≅
      CommHopfAlgCat.of R (MonoidAlgebra R (N ⧸ p.range)) :=
  CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq
    (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)))
    (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R
      (QuotientGroup.mk'_surjective p.range))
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

/-! ### The kernel as a closed subgroup of an ambient group -/

namespace BialgHom

open TauCeti

variable {R H X Y : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- The coordinate map `H → R[X] → R[X ⧸ p(Y)]` of the homomorphism `D(X ⧸ p(Y)) → D(X) → G`. -/
noncomputable def latticeKernelMap : H →ₐc[R] MonoidAlgebra R (X ⧸ p.range) :=
  (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π

theorem latticeKernelMap_def :
    π.latticeKernelMap p =
      (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π :=
  (rfl)

include hπ in
/-- `D(X ⧸ p(Y)) → G` is a closed immersion when `D(X) → G` is. -/
theorem latticeKernelMap_surjective : Function.Surjective (π.latticeKernelMap p) :=
  (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R
    (QuotientGroup.mk'_surjective p.range)).comp hπ

/-- The closed subgroup `D(X ⧸ p(Y))` of `G`, the kernel of `D(X) → D(Y)`, as a Hopf ideal in the
functions on `G`. -/
noncomputable def latticeKernel : HopfIdeal R H :=
  HopfIdeal.kerOfSurjective (π.latticeKernelMap p) (π.latticeKernelMap_surjective hπ p)

theorem latticeKernel_def :
    π.latticeKernel hπ p =
      HopfIdeal.kerOfSurjective (π.latticeKernelMap p) (π.latticeKernelMap_surjective hπ p) :=
  (rfl)

@[simp]
theorem mem_latticeKernel {h : H} : h ∈ π.latticeKernel hπ p ↔ π.latticeKernelMap p h = 0 :=
  HopfIdeal.mem_kerOfSurjective _ _

/-- The subgroup `D(X ⧸ p(Y))` is contained in `D(X)`. -/
theorem kerOfSurjective_le_latticeKernel :
    HopfIdeal.kerOfSurjective π hπ ≤ π.latticeKernel hπ p := fun h hh ↦ by
  rw [HopfIdeal.mem_kerOfSurjective] at hh
  rw [mem_latticeKernel, latticeKernelMap_def, BialgHom.comp_apply, hh, map_zero]

/-- The functions on `D(X ⧸ p(Y))` are spanned by its characters. -/
theorem groupLikeSetSpan_quotient_latticeKernel_eq_top :
    Subcoalgebra.groupLikeSetSpan (R := R) (C := H ⧸ (π.latticeKernel hπ p).toIdeal)
      Set.univ = ⊤ := by
  rw [latticeKernel_def]
  exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv (HopfIdeal.kerLiftBialgEquiv
    (π.latticeKernelMap p) (π.latticeKernelMap_surjective hπ p)).toCoalgEquiv).mpr
      (MonoidAlgebra.groupLikeSetSpan_eq_top R _)

/-- `D(X ⧸ p(Y))` is finite over the base when `p` has finite cokernel. -/
instance moduleFinite_quotient_latticeKernel [Finite (X ⧸ p.range)] :
    Module.Finite R (H ⧸ (π.latticeKernel hπ p).toIdeal) := by
  rw [latticeKernel_def]
  exact .equiv (HopfIdeal.kerLiftBialgEquiv (π.latticeKernelMap p)
    (π.latticeKernelMap_surjective hπ p)).toAlgEquiv.toLinearEquiv.symm

/-- The coordinate algebra of `D(X ⧸ p(Y))` is a free module over the base. -/
instance moduleFree_quotient_latticeKernel :
    Module.Free R (H ⧸ (π.latticeKernel hπ p).toIdeal) := by
  rw [latticeKernel_def]
  exact .of_equiv (HopfIdeal.kerLiftBialgEquiv (π.latticeKernelMap p)
    (π.latticeKernelMap_surjective hπ p)).toAlgEquiv.toLinearEquiv.symm

section Category

universe u

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {X Y : Type u} [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- The coordinate algebra of the closed subgroup `π.latticeKernel hπ p` is `R[X ⧸ p(Y)]`. -/
noncomputable def quotientLatticeKernelIso :
    CommHopfAlgCat.quotient H (π.latticeKernel hπ p) ≅
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (X ⧸ p.range)) :=
  _root_.CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso
    (_root_.CommHopfAlgCat.ofHom (π.latticeKernelMap p)) (π.latticeKernelMap_surjective hπ p)

/-- The identification of the coordinate algebra of `π.latticeKernel hπ p` with `R[X ⧸ p(Y)]` is
compatible with the coordinate maps of the closed immersions into `G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientLatticeKernelIso_hom :
    CommHopfAlgCat.mkQuotient H (π.latticeKernel hπ p) ≫ (π.quotientLatticeKernelIso hπ p).hom =
      _root_.CommHopfAlgCat.ofHom (π.latticeKernelMap p) :=
  _root_.CommHopfAlgCat.Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom _ _

/-- The inverse of the identification of the coordinate algebra of `π.latticeKernel hπ p` with
`R[X ⧸ p(Y)]` is compatible with the coordinate maps of the closed immersions into `G`. -/
@[reassoc (attr := simp)]
theorem ofHom_latticeKernelMap_comp_quotientLatticeKernelIso_inv :
    _root_.CommHopfAlgCat.ofHom (π.latticeKernelMap p) ≫ (π.quotientLatticeKernelIso hπ p).inv =
      CommHopfAlgCat.mkQuotient H (π.latticeKernel hπ p) :=
  (Iso.comp_inv_eq _).mpr (π.mkQuotient_comp_quotientLatticeKernelIso_hom hπ p).symm

end Category

end BialgHom
