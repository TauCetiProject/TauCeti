/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Unipotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints

/-!
# Levi quotients of closed subgroups

Let `G` be an affine group of finite type over a field `F`, and let `P` be a closed subgroup, for
instance a parabolic subgroup. A *Levi quotient* of `P` is a quotient homomorphism `P → M` whose
kernel is the unipotent radical `R_u(P)`. If `P = L ⋉ R_u(P)` for a Levi subgroup `L`, the
projection `P → L` is one. No splitting is part of the definition.

The kernel of a Levi quotient is smooth. So if `P` is parabolic, the inverse images in `P` of
parabolic subgroups of `M` are parabolic subgroups of `G`, by
`TauCeti.HopfIdeal.IsParabolic.comapOfSurjective_map` in
`TauCeti/Algebra/AlgebraicGroup/Parabolic/Quotient.lean`.

## Main definitions

* `TauCeti.HopfIdeal.IsLeviQuotient I p`: the homomorphism with coordinate map `p`, from the closed
  subgroup that `I` cuts out, is a Levi quotient.

## Main results

* `TauCeti.HopfIdeal.IsLeviQuotient.unipotentRadicalDefiningIdeal_eq_augmentation`: the group `M`
  has trivial unipotent radical.
* `TauCeti.HopfIdeal.IsLeviQuotient.smooth_kernel`: the kernel of `P → M` is smooth.
* `TauCeti.HopfIdeal.IsLeviQuotient.ker_quotientPointsMap`: the kernel of `P(F) → M(F)` is
  `R_u(P)(F)`.
* `TauCeti.HopfIdeal.IsLeviQuotient.quotientPointsMap_surjective`: the map `P(F) → M(F)` is
  surjective if `F` has characteristic zero.
* `TauCeti.HopfIdeal.exists_isLeviQuotient`: every closed subgroup has a Levi quotient.
* `TauCeti.HopfIdeal.IsLeviQuotient.existsUnique_comp_iff`,
  `TauCeti.HopfIdeal.IsLeviQuotient.existsUnique_iso`: the universal property of a Levi quotient,
  and its uniqueness up to a unique isomorphism.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.22.
-/

public section

open CategoryTheory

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

namespace IsLeviQuotient

/-- **The universal property of a Levi quotient** `P → M`: a homomorphism from `P` to an affine
group factors uniquely through `P → M` exactly when its kernel contains `R_u(P)`. -/
theorem existsUnique_comp_iff (hp : I.IsLeviQuotient p) {K : _root_.CommHopfAlgCat.{u} F}
    (g : K ⟶ CommHopfAlgCat.quotient G.obj I) :
    (∃! ψ : K ⟶ M.obj, ψ ≫ p = g) ↔ CommHopfAlgCat.kernelHopfIdeal g ≤
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G I) := by
  rw [← hp.kernelHopfIdeal_eq]
  exact CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat p g
    (p.faithfullyFlat_of_injective hp.injective)

/-- **Levi quotients are unique**: two Levi quotients of `P` are isomorphic by a unique isomorphism
that is compatible with the homomorphisms from `P`. -/
theorem existsUnique_iso (hp : I.IsLeviQuotient p) {M' : FiniteTypeCommHopfAlgCat.{u, u} F}
    {p' : M'.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp' : I.IsLeviQuotient p') :
    ∃! e : M.obj ≅ M'.obj, e.hom ≫ p' = p := by
  have : Mono p := ConcreteCategory.mono_of_injective p hp.injective
  have : Mono p' := ConcreteCategory.mono_of_injective p' hp'.injective
  obtain ⟨ψ, hψ, -⟩ := (hp'.existsUnique_comp_iff p).mpr hp.kernelHopfIdeal_eq.le
  obtain ⟨ψ', hψ', -⟩ := (hp.existsUnique_comp_iff p').mpr hp'.kernelHopfIdeal_eq.le
  exact ⟨⟨ψ, ψ', by rw [← cancel_mono p, Category.assoc, hψ', hψ, Category.id_comp],
    by rw [← cancel_mono p', Category.assoc, hψ, hψ', Category.id_comp]⟩, hψ,
    fun e he ↦ Iso.ext ((cancel_mono p').mp (he.trans hψ.symm))⟩

open FiniteTypeCommHopfAlgCat in
/-- The target of a Levi quotient has trivial unipotent radical. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation (hp : I.IsLeviQuotient p) :
    unipotentRadicalDefiningIdeal M = HopfIdeal.augmentation F M :=
  unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_unipotentRadical
    (G := FiniteTypeCommHopfAlgCat.quotient G I) p (p.faithfullyFlat_of_injective hp.injective)
    hp.kernelHopfIdeal_eq

/-- The kernel of a Levi quotient is smooth and unipotent, because it is the unipotent radical. -/
theorem smoothUnipotent_kernel (hp : I.IsLeviQuotient p) :
    smoothUnipotentCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G I) (CommHopfAlgCat.kernelHopfIdeal p)) := by
  rw [hp.kernelHopfIdeal_eq]
  exact FiniteTypeCommHopfAlgCat.smoothUnipotent_unipotentRadical _

/-- The kernel of a Levi quotient is smooth. -/
theorem smooth_kernel (hp : I.IsLeviQuotient p) :
    smoothCommHopfAlgProperty F (CommHopfAlgCat.quotient (CommHopfAlgCat.quotient G.obj I)
      (CommHopfAlgCat.kernelHopfIdeal p)) :=
  (smoothCommHopfAlgProperty_iff _).mpr
    ((smoothUnipotentCommHopfAlgProperty_iff _ _).mp hp.smoothUnipotent_kernel).1

/-- The kernel of the map `P(F) → M(F)` given by a Levi quotient consists of the rational points of
the unipotent radical of `P`. -/
theorem ker_quotientPointsMap (hp : I.IsLeviQuotient p) :
    (CommHopfAlgCat.quotientPointsMap F p).ker = I.unipotentRadicalPoints.subgroupOf _ := by
  rw [CommHopfAlgCat.ker_quotientPointsMap, hp.kernelHopfIdeal_eq, ← unipotentRadical_def]

/-- **Levi quotients are surjective on rational points** in characteristic zero: if `P → M` is a
Levi quotient, then `P(F) → M(F)` is surjective. -/
theorem quotientPointsMap_surjective [CharZero F] (hp : I.IsLeviQuotient p) :
    Function.Surjective (CommHopfAlgCat.quotientPointsMap F p) := by
  have : Algebra.FiniteType F (CommHopfAlgCat.quotient G.obj I) :=
    (FiniteTypeCommHopfAlgCat.quotient G I).property
  exact (CommHopfAlgCat.quotientPointsMap_surjective_iff p).mpr
    (p.mapDomain_surjective_of_unipotent_kernel hp.injective
      ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
        hp.smoothUnipotent_kernel).2)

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

/-- **Split homomorphisms with kernel `R_u(P)` are Levi quotients.** Let `p` and `q` be the
coordinate maps of homomorphisms `P → M` and `M → P` whose composite `M → P → M` is the identity.
Then `P → M` is a quotient homomorphism. If its kernel is the unipotent radical of `P`, it is a Levi
quotient. This applies to the projection of `P = L ⋉ R_u(P)` onto the Levi factor `L`. -/
theorem isLeviQuotient_of_comp_eq_id {I : HopfIdeal F G}
    {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} {q : CommHopfAlgCat.quotient G.obj I ⟶ M.obj}
    (hpq : p ≫ q = 𝟙 _) (hker : CommHopfAlgCat.kernelHopfIdeal p =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G I)) : I.IsLeviQuotient p where
  injective := Function.LeftInverse.injective (g := q.hom) fun x ↦ by
    simpa using congr($(hpq).hom x)
  kernelHopfIdeal_eq := hker

end TauCeti.HopfIdeal
