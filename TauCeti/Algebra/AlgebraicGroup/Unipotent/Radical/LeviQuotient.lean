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
# Levi quotients

Let `P` be an affine group of finite type over a field `F`, for instance a parabolic subgroup of a
reductive group. A *Levi quotient* of `P` is a quotient homomorphism `P → M` whose kernel is the
unipotent radical `R_u(P)`. If `P = L ⋉ R_u(P)` for a Levi subgroup `L`, the projection `P → L` is
one. No splitting is part of the definition.

The kernel of a Levi quotient is smooth. So if `P` is a parabolic subgroup of `G`, the inverse
images in `P` of parabolic subgroups of `M` are parabolic subgroups of `G`, by
`TauCeti.HopfIdeal.IsParabolic.comapOfSurjective_map` in
`TauCeti/Algebra/AlgebraicGroup/Parabolic/Quotient.lean`.

A closed subgroup of `G` that is cut out by a Hopf ideal `I` is the group
`P = FiniteTypeCommHopfAlgCat.quotient G I`. For it the points `P(A)` with values in an `F`-algebra
`A` are also described as a subgroup of `G(A)`.

## Main definitions

* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient p`: the homomorphism with coordinate map `p` is a
  Levi quotient.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.unipotentRadicalDefiningIdeal_eq_augmentation`:
  the group `M` has trivial unipotent radical.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.smooth_kernel`: the kernel of `P → M` is smooth.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.mapDomain_surjective`,
  `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.quotientPointsMap_surjective`: the map
  `P(L) → M(L)` is surjective for every field `L` over `F`, if `F` has characteristic zero.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.ker_quotientPointsMap`: the kernel of
  `P(A) → M(A)` is `R_u(P)(A)`, for every `F`-algebra `A`.
* `TauCeti.FiniteTypeCommHopfAlgCat.exists_isLeviQuotient`: every group `P` has a Levi quotient.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.existsUnique_comp_iff`,
  `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.existsUnique_iso`: the universal property of a
  Levi quotient, and its uniqueness up to a unique isomorphism.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.exists_comp_eq_id`: if one Levi quotient of `P`
  has a section, then all have.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.22.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u w

variable {F : Type u} [Field F] {P M : FiniteTypeCommHopfAlgCat.{u, u} F}

/-- Let `p` be the coordinate map of a homomorphism `P → M`. This homomorphism is a *Levi quotient*
of `P` if it is a quotient homomorphism, that is, if `p` is injective, and its kernel is the
unipotent radical of `P`. -/
structure IsLeviQuotient (p : M.obj ⟶ P.obj) : Prop where
  /-- The homomorphism `P → M` is a quotient homomorphism. -/
  injective : Function.Injective p.hom
  /-- The kernel of `P → M` is the unipotent radical of `P`. -/
  kernelHopfIdeal_eq : CommHopfAlgCat.kernelHopfIdeal p = unipotentRadicalDefiningIdeal P

variable {p : M.obj ⟶ P.obj}

namespace IsLeviQuotient

/-- **The universal property of a Levi quotient** `P → M`: a homomorphism from `P` to an affine
group factors uniquely through `P → M` exactly when its kernel contains `R_u(P)`. -/
theorem existsUnique_comp_iff (hp : IsLeviQuotient p) {K : _root_.CommHopfAlgCat.{u} F}
    (g : K ⟶ P.obj) :
    (∃! ψ : K ⟶ M.obj, ψ ≫ p = g) ↔
      CommHopfAlgCat.kernelHopfIdeal g ≤ unipotentRadicalDefiningIdeal P := by
  rw [← hp.kernelHopfIdeal_eq]
  exact CommHopfAlgCat.existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat p g
    (p.faithfullyFlat_of_injective hp.injective)

/-- **Levi quotients are unique**: two Levi quotients of `P` are isomorphic by a unique isomorphism
that is compatible with the homomorphisms from `P`. -/
theorem existsUnique_iso (hp : IsLeviQuotient p) {M' : FiniteTypeCommHopfAlgCat.{u, u} F}
    {p' : M'.obj ⟶ P.obj} (hp' : IsLeviQuotient p') : ∃! e : M.obj ≅ M'.obj, e.hom ≫ p' = p :=
  CommHopfAlgCat.existsUnique_iso_of_kernelHopfIdeal_eq_of_faithfullyFlat p p'
    (p.faithfullyFlat_of_injective hp.injective) (p'.faithfullyFlat_of_injective hp'.injective)
    (hp.kernelHopfIdeal_eq.trans hp'.kernelHopfIdeal_eq.symm)

/-- **All Levi quotients split if one does**: if some Levi quotient of `P` has a section, for
instance the projection of `P = L ⋉ R_u(P)` onto the Levi factor `L`, then every Levi quotient of
`P` has one. -/
theorem exists_comp_eq_id (hp : IsLeviQuotient p) {M' : FiniteTypeCommHopfAlgCat.{u, u} F}
    {p' : M'.obj ⟶ P.obj} (hp' : IsLeviQuotient p') {q' : P.obj ⟶ M'.obj} (hq' : p' ≫ q' = 𝟙 _) :
    ∃ q : P.obj ⟶ M.obj, p ≫ q = 𝟙 _ := by
  obtain ⟨e, rfl, -⟩ := hp.existsUnique_iso hp'
  exact ⟨q' ≫ e.inv, by rw [Category.assoc, reassoc_of% hq', e.hom_inv_id]⟩

/-- The target of a Levi quotient has trivial unipotent radical. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation (hp : IsLeviQuotient p) :
    unipotentRadicalDefiningIdeal M = HopfIdeal.augmentation F M :=
  unipotentRadicalDefiningIdeal_eq_augmentation_of_kernel_eq_unipotentRadical p
    (p.faithfullyFlat_of_injective hp.injective) hp.kernelHopfIdeal_eq

/-- The kernel of a Levi quotient is smooth and unipotent, because it is the unipotent radical. -/
theorem smoothUnipotent_kernel (hp : IsLeviQuotient p) :
    smoothUnipotentCommHopfAlgProperty F (quotient P (CommHopfAlgCat.kernelHopfIdeal p)) := by
  rw [hp.kernelHopfIdeal_eq]
  exact smoothUnipotent_unipotentRadical _

/-- The kernel of a Levi quotient is smooth. -/
theorem smooth_kernel (hp : IsLeviQuotient p) : smoothCommHopfAlgProperty F
    (CommHopfAlgCat.quotient P.obj (CommHopfAlgCat.kernelHopfIdeal p)) :=
  (smoothCommHopfAlgProperty_iff _).mpr
    ((smoothUnipotentCommHopfAlgProperty_iff _ _).mp hp.smoothUnipotent_kernel).1

/-- **Levi quotients are surjective on points over fields** in characteristic zero: if `P → M` is a
Levi quotient, then `P(L) → M(L)` is surjective for every field `L` over `F`. -/
theorem mapDomain_surjective [CharZero F] (hp : IsLeviQuotient p) (L : Type w) [Field L]
    [Algebra F L] : Function.Surjective (BialgHom.mapDomain (A := L) p.hom) :=
  p.mapDomain_surjective_of_unipotent_kernel hp.injective
    ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      hp.smoothUnipotent_kernel).2 L

section ClosedSubgroup

variable {G : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G}
  {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I}

/-- Let `P` be the closed subgroup of `G` that `I` cuts out. The kernel of the map `P(A) → M(A)`
given by a Levi quotient consists of the `A`-points of the unipotent radical of `P`, for every
`F`-algebra `A`. For `A = F` they are `I.unipotentRadicalPoints`. -/
theorem ker_quotientPointsMap (hp : IsLeviQuotient (P := quotient G I) p) (A : Type w) [CommRing A]
    [Algebra F A] : (CommHopfAlgCat.quotientPointsMap A p).ker =
      (CommHopfAlgCat.quotientPointsSubgroup G.obj I.unipotentRadical
        (CommAlgCat.of F A)).subgroupOf _ := by
  rw [CommHopfAlgCat.ker_quotientPointsMap, hp.kernelHopfIdeal_eq, ← HopfIdeal.unipotentRadical_def]

/-- **Levi quotients of closed subgroups are surjective on points over fields** in characteristic
zero: if `P → M` is a Levi quotient of the closed subgroup `P` of `G` that `I` cuts out, then
`P(L) → M(L)` is surjective for every field `L` over `F`, for `P(L)` realised as a subgroup of
`G(L)`. -/
theorem quotientPointsMap_surjective [CharZero F] (hp : IsLeviQuotient (P := quotient G I) p)
    (L : Type w) [Field L] [Algebra F L] :
    Function.Surjective (CommHopfAlgCat.quotientPointsMap L p) :=
  (CommHopfAlgCat.quotientPointsMap_surjective_iff p).mpr (hp.mapDomain_surjective L)

end ClosedSubgroup

end IsLeviQuotient

/-- **Levi quotients exist**: every affine group `P` of finite type has the Levi quotient
`P → P ⧸ R_u(P)`. -/
theorem exists_isLeviQuotient (P : FiniteTypeCommHopfAlgCat.{u, u} F) :
    ∃ (M : FiniteTypeCommHopfAlgCat.{u, u} F) (p : M.obj ⟶ P.obj), IsLeviQuotient p := by
  have hN := isNormal_unipotentRadicalDefiningIdeal P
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
theorem isLeviQuotient_of_comp_eq_id {q : P.obj ⟶ M.obj} (hpq : p ≫ q = 𝟙 _)
    (hker : CommHopfAlgCat.kernelHopfIdeal p = unipotentRadicalDefiningIdeal P) :
    IsLeviQuotient p where
  injective := Function.LeftInverse.injective (g := q.hom) fun x ↦ by
    simpa using congr($(hpq).hom x)
  kernelHopfIdeal_eq := hker

end TauCeti.FiniteTypeCommHopfAlgCat
