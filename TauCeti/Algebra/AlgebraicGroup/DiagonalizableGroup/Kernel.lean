/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# Kernels of homomorphisms of diagonalizable groups

For a homomorphism `p : M →* N` of commutative groups, the kernel of
`D(N) → D(M)` has coordinate Hopf algebra `R[N / range p]`. The comparison respects
the quotient coordinate maps, so it identifies the kernel as a closed subgroup, rather
than merely identifying its abstract coordinate algebra.

More generally,
`TauCeti.DiagonalizableGroup.kernelHopfIdeal_eq_kerOfSurjective_of_range_eq_ker` computes the kernel
of a homomorphism of affine groups that restricts to `D(N) → D(M)` on closed diagonalizable
subgroups, if `D(N)` contains this kernel.

The construction works over any commutative ring and does not require finite generation
of either character group. Over a nonzero base the kernel is finite exactly when the
character cokernel is finite. This gives the kernel calculation for isogenies of
diagonalizable groups, including inseparable isogenies.

If `D(N)` is itself a closed subgroup of an affine group `G`, with surjective coordinate map
`π : H → R[N]`, then `BialgHom.diagonalizableKernel π` is the kernel `D(N / range p)` as a closed
subgroup of `G`. It is cut out by the kernel of the surjection
`BialgHom.diagonalizableKernelMap π p` from `H` onto `R[N / range p]`; equivalently, it is the
inverse image in `H` of the ideal of the kernel of `D(N) → D(M)`
(`BialgHom.diagonalizableKernel_eq_comapOfSurjective_kernelHopfIdeal`). Its points are described by
`BialgHom.quotientPointsSubgroup_diagonalizableKernel`. It commutes with base change
(`BialgHom.baseChangeHopfIdeal_diagonalizableKernel`).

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

/-- **A kernel inside a diagonalizable subgroup.** Let `φ : H ⟶ K` be the coordinate map of a
homomorphism `Spec K → Spec H` that restricts to `D(p) : D(N) → D(M)` on closed diagonalizable
subgroups, and suppose that `D(N)` contains the kernel. If `q : N →* Q` is surjective with
`range p = ker q`, the kernel is the closed subgroup `D(Q)` of `D(N)`. -/
theorem kernelHopfIdeal_eq_kerOfSurjective_of_range_eq_ker {H K : CommHopfAlgCat.{max u v} R}
    {φ : H ⟶ K} {π : H →ₐc[R] MonoidAlgebra R M} {π' : K →ₐc[R] MonoidAlgebra R N}
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (h : π'.comp φ.hom = (MonoidAlgebra.mapDomainBialgHom R p).comp π)
    (hker : HopfIdeal.kerOfSurjective π' hπ' ≤ CommHopfAlgCat.kernelHopfIdeal φ) {Q : Type*}
    [Group Q] (q : N →* Q) (hq : Function.Surjective q) (hpq : p.range = q.ker) :
    CommHopfAlgCat.kernelHopfIdeal φ =
      HopfIdeal.kerOfSurjective ((MonoidAlgebra.mapDomainBialgHom R q).comp π') (by
        rw [BialgHom.coe_comp]
        exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R hq).comp hπ') := by
  have hφ : φ ≫ CommHopfAlgCat.ofHom π' =
      CommHopfAlgCat.ofHom π ≫ CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R p) :=
    CommHopfAlgCat.hom_ext h
  have hmap : (CommHopfAlgCat.kernelHopfIdeal φ).map π' =
      HopfIdeal.kerOfSurjective (MonoidAlgebra.mapDomainBialgHom R q)
        (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R hq) := by
    rw [← kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p q hq hpq,
      ← CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective (CommHopfAlgCat.ofHom π) hπ, ← hφ,
      CommHopfAlgCat.kernelHopfIdeal_comp, CommHopfAlgCat.hom_ofHom]
  rw [← sup_eq_left.mpr hker, ← HopfIdeal.comapOfSurjective_map, hmap]
  ext x
  simp only [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective, BialgHom.comp_apply]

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
      Finite (N ⧸ p.range) :=
  moduleFinite_quotient_iff_finite _ _
    (kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p _
      (QuotientGroup.mk'_surjective p.range) (QuotientGroup.ker_mk' p.range).symm).symm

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

universe u v

open TauCeti

section Bialgebra

variable {R H X Y : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- The coordinate map `H → R[X] → R[X ⧸ p(Y)]` of the homomorphism `D(X ⧸ p(Y)) → D(X) → G`. -/
noncomputable def diagonalizableKernelMap : H →ₐc[R] MonoidAlgebra R (X ⧸ p.range) :=
  (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π

theorem diagonalizableKernelMap_def :
    π.diagonalizableKernelMap p =
      (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range)).comp π :=
  (rfl)

@[simp]
theorem diagonalizableKernelMap_apply (h : H) :
    π.diagonalizableKernelMap p h =
      MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' p.range) (π h) := by
  rw [diagonalizableKernelMap_def, BialgHom.comp_apply]

include hπ in
/-- `D(X ⧸ p(Y)) → G` is a closed immersion when `D(X) → G` is. -/
theorem diagonalizableKernelMap_surjective : Function.Surjective (π.diagonalizableKernelMap p) :=
  (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R
    (QuotientGroup.mk'_surjective p.range)).comp hπ

end Bialgebra

variable {R H X Y : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X)

/-- The closed subgroup `D(X ⧸ p(Y))` of `G`, the kernel of `D(X) → D(Y)`, as a Hopf ideal in the
functions on `G`. -/
noncomputable def diagonalizableKernel : HopfIdeal R H :=
  HopfIdeal.kerOfSurjective (π.diagonalizableKernelMap p)
    (π.diagonalizableKernelMap_surjective hπ p)

theorem diagonalizableKernel_def :
    π.diagonalizableKernel hπ p =
      HopfIdeal.kerOfSurjective (π.diagonalizableKernelMap p)
        (π.diagonalizableKernelMap_surjective hπ p) :=
  (rfl)

@[simp]
theorem mem_diagonalizableKernel {h : H} :
    h ∈ π.diagonalizableKernel hπ p ↔ π.diagonalizableKernelMap p h = 0 :=
  HopfIdeal.mem_kerOfSurjective _ _

/-- As a closed subgroup of `G`, the group `D(X ⧸ p(Y))` is the kernel of the homomorphism
`D(X) → D(Y)` given by `p`. -/
theorem diagonalizableKernel_eq_comapOfSurjective_kernelHopfIdeal {R : Type u} {H : Type*}
    {X Y : Type v} [CommRing R] [Ring H] [HopfAlgebra R H] [CommGroup X] [CommGroup Y]
    (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π) (p : Y →* X) :
    π.diagonalizableKernel hπ p =
      (CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom R p))).comapOfSurjective π hπ := by
  ext h
  rw [mem_diagonalizableKernel, diagonalizableKernelMap_apply, HopfIdeal.mem_comapOfSurjective,
    DiagonalizableGroup.kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p _
      (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _).symm]
  exact (HopfIdeal.mem_kerOfSurjective _ _).symm

/-- The points of `G` which lie in the closed subgroup `D(X ⧸ p(Y))` are the images of the points of
`D(X ⧸ p(Y))`. -/
theorem quotientPointsSubgroup_diagonalizableKernel {R H X Y : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommGroup X] [CommGroup Y] (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) (p : Y →* X) (A : CommAlgCat R) :
    CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
        (π.diagonalizableKernel hπ p) A =
      ((π.diagonalizableKernelMap p).mapDomain (A := A)).range := by
  rw [diagonalizableKernel_def]
  exact HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ _ A

/-- The subgroup `D(X ⧸ p(Y))` is contained in `D(X)`. -/
theorem kerOfSurjective_le_diagonalizableKernel :
    HopfIdeal.kerOfSurjective π hπ ≤ π.diagonalizableKernel hπ p := fun h hh ↦ by
  rw [HopfIdeal.mem_kerOfSurjective] at hh
  rw [mem_diagonalizableKernel, diagonalizableKernelMap_apply, hh, map_zero]

/-- `D(X ⧸ p(Y))` is finite over the base when `p` has finite cokernel. -/
instance moduleFinite_quotient_diagonalizableKernel [Finite (X ⧸ p.range)] :
    Module.Finite R (H ⧸ (π.diagonalizableKernel hπ p).toIdeal) := by
  rw [diagonalizableKernel_def]
  infer_instance

/-- The coordinate algebra of `D(X ⧸ p(Y))` is a free module over the base. -/
instance moduleFree_quotient_diagonalizableKernel :
    Module.Free R (H ⧸ (π.diagonalizableKernel hπ p).toIdeal) := by
  rw [diagonalizableKernel_def]
  infer_instance

/-- **The closed subgroup `D(X ⧸ p(Y))` of `G` commutes with base change.** -/
theorem baseChangeHopfIdeal_diagonalizableKernel {R H X Y : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [CommGroup X] [CommGroup Y] (π : H →ₐc[R] MonoidAlgebra R X)
    (hπ : Function.Surjective π) (p : Y →* X) (S : Type*) [CommRing S] [Algebra R S] :
    CommHopfAlgCat.baseChangeHopfIdeal (K := S) (H := _root_.CommHopfAlgCat.of R H)
        (π.diagonalizableKernel hπ p) =
      (π.monoidAlgebraBaseChange S).diagonalizableKernel
        (monoidAlgebraBaseChange_surjective S hπ) p := by
  have h : (π.diagonalizableKernelMap p).monoidAlgebraBaseChange S =
      (π.monoidAlgebraBaseChange S).diagonalizableKernelMap p := by
    rw [diagonalizableKernelMap_def, diagonalizableKernelMap_def, monoidAlgebraBaseChange_comp,
      monoidAlgebraBaseChange_def, monoidAlgebraBaseChange_def, ← comp_assoc,
      MonoidAlgebra.mapDomainBialgHom_comp_scalarTensorBialgEquiv]
  simp only [diagonalizableKernel_def, ← h]
  exact baseChangeHopfIdeal_kerOfSurjective_monoidAlgebraBaseChange _ _ S

end BialgHom
