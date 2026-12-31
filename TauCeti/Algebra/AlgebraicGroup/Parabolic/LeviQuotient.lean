/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Unipotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Quotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# Levi quotients of closed subgroups

Let `G` be an affine group of finite type over a field `F`, and let `P` be a closed subgroup, for
instance a parabolic subgroup. A *Levi quotient* of `P` is a quotient homomorphism `P → M` whose
kernel is the unipotent radical `R_u(P)`. If `P = L ⋉ R_u(P)` for a Levi subgroup `L`, the
projection `P → L` is one. No splitting is part of the definition.

The inverse image in `P` of a parabolic subgroup `Q` of `M` is a parabolic subgroup of `G` if `P` is
one. Its unipotent radical maps into that of `Q`. This is the group theory behind the transitivity
of parabolic induction and restriction.

## Main definitions

* `TauCeti.HopfIdeal.IsLeviQuotient I p`: the homomorphism with coordinate map `p`, from the closed
  subgroup that `I` cuts out, is a Levi quotient.

## Main results

* `TauCeti.HopfIdeal.IsLeviQuotient.isParabolic_comapOfSurjective_map`: inverse images of parabolic
  subgroups of `M` are parabolic subgroups of `G`.
* `TauCeti.HopfIdeal.quotientPointsMap_mem_unipotentRadicalPoints`: on rational points, the
  unipotent radical of the inverse image of `Q` maps into the unipotent radical of `Q`.
* `TauCeti.HopfIdeal.IsLeviQuotient.unipotentRadicalDefiningIdeal_eq_augmentation`: the group `M`
  has trivial unipotent radical.
* `TauCeti.HopfIdeal.IsLeviQuotient.ker_quotientPointsMap`: the kernel of `P(F) → M(F)` is
  `R_u(P)(F)`.
* `TauCeti.HopfIdeal.IsLeviQuotient.quotientPointsMap_surjective`: the map `P(F) → M(F)` is
  surjective if `F` has characteristic zero.
* `TauCeti.HopfIdeal.exists_isLeviQuotient`: every closed subgroup has a Levi quotient.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.22.
-/

public section

open CategoryTheory
open TauCeti.PointTopology (quotientPointsMap)
open scoped TauCeti.PointTopology

namespace TauCeti.HopfIdeal

universe u

variable {F : Type u} [Field F] {G M : FiniteTypeCommHopfAlgCat.{u, u} F}

/-- Let `I` cut out a closed subgroup `P` of `G`, and let `p` be the coordinate map of a
homomorphism `P → M`. This homomorphism is a *Levi quotient* of `P` if it is a quotient
homomorphism, that is, if `p` is injective, and its kernel is the unipotent radical of `P`. -/
structure IsLeviQuotient (I : HopfIdeal F G) (p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I) :
    Prop where
  /-- The homomorphism `P → M` is a quotient homomorphism. -/
  injective : Function.Injective p.hom
  /-- The kernel of `P → M` is the unipotent radical of `P`. -/
  kernelHopfIdeal_eq : CommHopfAlgCat.kernelHopfIdeal p =
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient G I)

variable {I : HopfIdeal F G} {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I}

/-- Let `P → M` be a quotient homomorphism from a closed subgroup `P` of `G`, and let `P'` be the
inverse image in `P` of a closed subgroup `Q` of `M`. The map `P(F) → M(F)` takes the rational
points of `R_u(P')` into those of `R_u(Q)`. -/
theorem quotientPointsMap_mem_unipotentRadicalPoints [TopologicalSpace F]
    (hp : Function.Injective p.hom) {J : HopfIdeal F M}
    (g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F))
    (hg : g.val ∈ HopfIdeal.unipotentRadicalPoints (G := G) ((J.map p.hom).comapOfSurjective
      (CommHopfAlgCat.mkQuotient G.obj I).hom (CommHopfAlgCat.mkQuotient_surjective _ _))) :
    quotientPointsMap F p g ∈ J.unipotentRadicalPoints := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg ⊢
  intro a ha
  obtain ⟨x, hx⟩ := CommHopfAlgCat.mkQuotient_surjective G.obj I (p.hom a)
  rw [PointTopology.quotientPointsMap_apply_apply_of_eq p g hx.symm]
  refine hg x ?_
  rw [unipotentRadical_comapOfSurjective (Q := FiniteTypeCommHopfAlgCat.quotient G I),
    mem_comapOfSurjective, hx]
  have hJ : (J.map p.hom).comap p.hom = J := SetLike.ext fun x ↦ mem_comap.trans
    (mem_map_iff_of_faithfullyFlat p.hom (p.faithfullyFlat_of_injective hp))
  exact mem_comap.mp (unipotentRadical_comap_le (Q := M)
    (G := FiniteTypeCommHopfAlgCat.quotient G I) (J.map p.hom) p (hJ.symm ▸ ha))

namespace IsLeviQuotient

open FiniteTypeCommHopfAlgCat in
/-- The target of a Levi quotient has trivial unipotent radical. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation (hp : I.IsLeviQuotient p) :
    unipotentRadicalDefiningIdeal M = HopfIdeal.augmentation F M :=
  unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_unipotentRadical
    (G := FiniteTypeCommHopfAlgCat.quotient G I) p (p.faithfullyFlat_of_injective hp.injective)
    hp.kernelHopfIdeal_eq

/-- **Parabolic subgroups of a Levi quotient.** Let `P → M` be a Levi quotient of a parabolic
subgroup `P` of `G`. The inverse image in `P` of a parabolic subgroup of `M` is a parabolic subgroup
of `G`. -/
theorem isParabolic_comapOfSurjective_map (hp : I.IsLeviQuotient p) (hI : I.IsParabolic F G.obj)
    {J : HopfIdeal F M} (hJ : J.IsParabolic F M.obj) :
    ((J.map p.hom).comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).IsParabolic F G.obj := by
  have hN := FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G I)
  rw [← hp.kernelHopfIdeal_eq] at hN
  have hJ' := IsParabolic.map (G := FiniteTypeCommHopfAlgCat.quotient G I) hJ p hp.injective
    ((smoothCommHopfAlgProperty_iff _).mpr
      ((smoothUnipotentCommHopfAlgProperty_iff _ _).mp hN.smoothUnipotent).1)
  have hI' : (kerOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).IsParabolic F G.obj := by
    simpa only [CommHopfAlgCat.hom_mkQuotient, kerOfSurjective_mkBialgHom] using hI
  exact IsParabolic.comapOfSurjective (Q := FiniteTypeCommHopfAlgCat.quotient G I) _ _ hI' hJ'

/-- The kernel of the map `P(F) → M(F)` given by a Levi quotient consists of the rational points of
the unipotent radical of `P`. -/
theorem ker_quotientPointsMap [TopologicalSpace F] (hp : I.IsLeviQuotient p) :
    (quotientPointsMap F p : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →*
      WithConv (M →ₐ[F] F)).ker = I.unipotentRadicalPoints.subgroupOf _ := by
  rw [PointTopology.ker_quotientPointsMap, hp.kernelHopfIdeal_eq, ← unipotentRadical_def]

/-- **Levi quotients are surjective on rational points** in characteristic zero: if `P → M` is a
Levi quotient, then `P(F) → M(F)` is surjective. -/
theorem quotientPointsMap_surjective [CharZero F] [TopologicalSpace F] (hp : I.IsLeviQuotient p) :
    Function.Surjective (quotientPointsMap F p) := by
  have hN := (FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G I)).smoothUnipotent
  rw [← hp.kernelHopfIdeal_eq] at hN
  have : Algebra.FiniteType F (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  intro y
  obtain ⟨x, rfl⟩ := p.mapDomain_surjective_of_unipotent_kernel hp.injective
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp hN).2 y
  exact ⟨PointTopology.quotientPointsSubgroupContinuousMulEquiv F G.obj I x,
    PointTopology.quotientPointsMap_quotientPointsSubgroupContinuousMulEquiv p x⟩

end IsLeviQuotient

/-- **Levi quotients exist**: every closed subgroup `P` of `G` has the Levi quotient
`P → P ⧸ R_u(P)`. -/
theorem exists_isLeviQuotient (I : HopfIdeal F G) :
    ∃ (M : FiniteTypeCommHopfAlgCat.{u, u} F) (p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I),
      I.IsLeviQuotient p := by
  have hN := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G I)
  have : Algebra.FiniteType F (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  exact ⟨⟨CommHopfAlgCat.coinvariants hN,
    (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩,
    CommHopfAlgCat.coinvariantsι hN,
    (CommHopfAlgCat.coinvariantsι hN).faithfullyFlat_iff_injective.mp
      (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN),
    CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN⟩

/-- **Levi factors give Levi quotients.** Let `p` and `q` be the coordinate maps of homomorphisms
`P → M` and `M → P` whose composite `M → P → M` is the identity, and suppose that the kernel of
`P → M` is the unipotent radical of `P`. Then `P → M` is a Levi quotient. -/
theorem isLeviQuotient_of_comp_eq_id {I : HopfIdeal F G}
    {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} {q : CommHopfAlgCat.quotient G.obj I ⟶ M.obj}
    (hpq : p ≫ q = 𝟙 _) (hker : CommHopfAlgCat.kernelHopfIdeal p =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G I)) : I.IsLeviQuotient p where
  injective := Function.LeftInverse.injective (g := q.hom) fun x ↦ congr($(hpq).hom x)
  kernelHopfIdeal_eq := hker

end TauCeti.HopfIdeal
