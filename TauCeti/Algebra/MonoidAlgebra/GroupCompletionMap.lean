/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.GroupCompletion

/-!
# Functoriality of monomial localization

For an additive submonoid `S` of an abelian group, write `L_S` for the subgroup it generates.
Localizing the semigroup algebra `R[S]` at its monomials gives `R[L_S]`. A homomorphism
`f : S →+ T` induces an algebra map between these localizations, even when no map between
the ambient groups has been specified. On Laurent monomials it sends the difference of two
exponents to the difference of their images.
-/

public section

namespace AddMonoidAlgebra

variable (R : Type*) [CommSemiring R]
  {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
  {S : AddSubmonoid G} {T : AddSubmonoid H} {U : AddSubmonoid K}

/-- The map of monomial localizations induced by an additive homomorphism of semigroups. -/
noncomputable def mapGroupClosure (f : S →+ T) :
    AddMonoidAlgebra R (AddSubgroup.closure (S : Set G)) →ₐ[R]
      AddMonoidAlgebra R (AddSubgroup.closure (T : Set H)) := by
  letI := (mapDomainRingHom R S.toGroupClosure).toAlgebra
  haveI := S.isLocalization_addMonoidAlgebra_groupClosure R
  haveI : IsScalarTower R (AddMonoidAlgebra R S)
      (AddMonoidAlgebra R (AddSubgroup.closure (S : Set G))) :=
    .of_algebraMap_eq fun c ↦ by simp [RingHom.algebraMap_toAlgebra]
  refine IsLocalization.liftAlgHom (M := MonoidHom.mrange (of R S))
    (f := mapDomainAlgHom R R (T.toGroupClosure.comp f)) ?_
  rintro ⟨_, m, rfl⟩
  simp only [of_apply, mapDomainAlgHom_apply, mapDomain_single]
  exact (Group.isUnit (Multiplicative.ofAdd (T.toGroupClosure (f m.toAdd)))).map
    (of R (AddSubgroup.closure (T : Set H)))

/-- The localization square commutes on every element of the semigroup algebra. -/
@[simp]
theorem mapGroupClosure_mapDomain_toGroupClosure (f : S →+ T) (p : AddMonoidAlgebra R S) :
    mapGroupClosure R f (mapDomain S.toGroupClosure p) =
      mapDomain T.toGroupClosure (mapDomain f p) := by
  let := (mapDomainRingHom R S.toGroupClosure).toAlgebra
  have := S.isLocalization_addMonoidAlgebra_groupClosure R
  simp only [mapGroupClosure, IsLocalization.coe_liftAlgHom]
  change IsLocalization.lift _ (algebraMap (AddMonoidAlgebra R S) _ p) = _
  rw [IsLocalization.lift_eq]
  exact DFunLike.congr_fun (mapDomainAlgHom_comp (R := R) (A := R) f T.toGroupClosure) p

/-- On exponents from the original semigroup the localized map acts by `f`. -/
@[simp]
theorem mapGroupClosure_single_toGroupClosure (f : S →+ T) (a : S) (r : R) :
    mapGroupClosure R f (single (S.toGroupClosure a) r) =
      single (T.toGroupClosure (f a)) r := by
  rw [← mapDomain_single, mapGroupClosure_mapDomain_toGroupClosure, mapDomain_single,
    mapDomain_single]

/-- On a Laurent monomial the localized map sends the exponent `a - b` to `f a - f b`. -/
@[simp]
theorem mapGroupClosure_single_sub_toGroupClosure (f : S →+ T) (a b : S) (r : R) :
    mapGroupClosure R f (single (S.toGroupClosure a - S.toGroupClosure b) r) =
      single (T.toGroupClosure (f a) - T.toGroupClosure (f b)) r := by
  have h : IsUnit (single (T.toGroupClosure (f b)) (1 : R)) :=
    (Group.isUnit (Multiplicative.ofAdd (T.toGroupClosure (f b)))).map
      (of R (AddSubgroup.closure (T : Set H)))
  apply h.mul_left_inj.mp
  rw [single_mul_single, sub_add_cancel, mul_one, ← mapGroupClosure_single_toGroupClosure R f b,
    ← map_mul, single_mul_single, sub_add_cancel, mul_one, mapGroupClosure_single_toGroupClosure]

/-- The commutative square with the semigroup algebras determines the localized map. -/
theorem mapGroupClosure_unique (f : S →+ T)
    (φ : AddMonoidAlgebra R (AddSubgroup.closure (S : Set G)) →ₐ[R]
      AddMonoidAlgebra R (AddSubgroup.closure (T : Set H)))
    (h : ∀ p : AddMonoidAlgebra R S, φ (mapDomain S.toGroupClosure p) =
      mapDomain T.toGroupClosure (mapDomain f p)) :
    mapGroupClosure R f = φ := by
  let := (mapDomainRingHom R S.toGroupClosure).toAlgebra
  have := S.isLocalization_addMonoidAlgebra_groupClosure R
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (MonoidHom.mrange (of R S)) (RingHom.ext fun p ↦ ?_)
  exact (mapGroupClosure_mapDomain_toGroupClosure R f p).trans (h p).symm

/-- Localizing the identity gives the identity. -/
@[simp]
theorem mapGroupClosure_id (S : AddSubmonoid G) :
    mapGroupClosure R (AddMonoidHom.id S) = AlgHom.id R _ := by
  apply mapGroupClosure_unique
  intro p
  rw [← mapDomainAlgHom_apply R R (AddMonoidHom.id S), mapDomainAlgHom_id]
  rfl

/-- The map on monomial localizations respects composition. -/
theorem mapGroupClosure_comp (g : T →+ U) (f : S →+ T) :
    mapGroupClosure R (g.comp f) = (mapGroupClosure R g).comp (mapGroupClosure R f) := by
  apply mapGroupClosure_unique
  intro p
  rw [AlgHom.comp_apply, mapGroupClosure_mapDomain_toGroupClosure,
    mapGroupClosure_mapDomain_toGroupClosure]
  rw [← mapDomainAlgHom_apply R R (g.comp f), mapDomainAlgHom_comp]
  rfl

end AddMonoidAlgebra
