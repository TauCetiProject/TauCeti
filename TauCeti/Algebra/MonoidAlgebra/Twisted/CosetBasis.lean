/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CosetBasis
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Center

/-!
# Twisted group algebras over ordinary central subgroup algebras

An injective group homomorphism whose image has trivial mixed twist embeds the ordinary
group algebra of its source into the center of the target twisted group algebra. The twisted
algebra is free over this ordinary group algebra, with basis the monomials at coset
representatives. The subgroup need not be a direct summand.

The construction transports the ordinary coset basis `TauCeti.MonoidAlgebra.basisCosets`
through the coefficient identification. The mixed-twist hypothesis makes this identification
linear for the subgroup action.
-/

public section

namespace TauCeti.TwistedMonoidAlgebra

open _root_.MonoidAlgebra

variable {R H G : Type*} [CommSemiring R] [CommGroup H] [CommGroup G]
  {α : G → G → Rˣ} [IsFactorSet α]

/-- The inclusion into the center sends ordinary monomials to normalized monomials
when both mixed twists are trivial. -/
noncomputable def centralGroupAlgHom (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    MonoidAlgebra R H →ₐ[R] Subalgebra.center R (twistedMonoidAlgebra R G α) :=
  MonoidAlgebra.lift R _ H
    { toFun := fun a ↦ ⟨of (p a), (of_mem_center_iff _).2 fun b ↦ (hl a b).trans (hr a b).symm⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [of_mul_of, hl a (p b)]) }

/-- The central subgroup inclusion equips the twisted algebra with an algebra structure
over the ordinary subgroup algebra. -/
@[instance_reducible]
noncomputable def centralGroupAlgebra (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    Algebra (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) :=
  let f := centralGroupAlgHom p hl hr
  ((Subalgebra.center R _).val.comp f).toRingHom.toAlgebra' fun a b ↦
    ((Subalgebra.mem_center_iff.mp (f a).property) b).symm

/-- The scalar map is the ambient value of the central subgroup inclusion. -/
theorem algebraMap_centralGroupAlgebra (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (x : MonoidAlgebra R H) :
    letI := centralGroupAlgebra p hl hr
    algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) x =
      (centralGroupAlgHom p hl hr x).val :=
  (rfl)

/-- The central scalar map sends a single coefficient to that coefficient times the
included normalized monomial. -/
@[simp]
theorem algebraMap_centralGroupAlgebra_single (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (a : H) (r : R) :
    letI := centralGroupAlgebra p hl hr
    algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) (single a r) =
      r • of (p a) := by
  let := centralGroupAlgebra p hl hr
  rw [algebraMap_centralGroupAlgebra]
  simp [centralGroupAlgHom, MonoidAlgebra.lift_single]

private noncomputable def coeffEquiv :
    MonoidAlgebra R G ≃ₗ[R] twistedMonoidAlgebra R G α :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (basis R G α).repr.symm

private theorem coeffEquiv_single (a : G) (r : R) :
    coeffEquiv (α := α) (single a r) = r • of a := by
  rw [coeffEquiv, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, ← Finsupp.smul_single_one, map_smul,
    ← (basis R G α).repr_self a, LinearEquiv.symm_apply_apply, basis_apply]

private theorem coeffEquiv_mapDomain_mul (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1)
    (a : MonoidAlgebra R H) (x : MonoidAlgebra R G) :
    letI := centralGroupAlgebra p hl hr
    coeffEquiv (α := α) (mapDomain p a * x) = a • coeffEquiv x := by
  let := centralGroupAlgebra p hl hr
  simp only [Algebra.smul_def (R := MonoidAlgebra R H)]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, add_mul, ha, hb]
  | single a r =>
    rw [algebraMap_centralGroupAlgebra_single, mapDomain_single]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [mul_add, hx, hy]
    | single b s =>
      rw [single_mul_single, coeffEquiv_single, coeffEquiv_single, smul_mul_assoc, mul_smul_comm,
        of_mul_of, hl a b, Units.val_one, one_smul, smul_smul]

/-- The central scalar map is injective when the exponent map is injective. -/
theorem algebraMap_centralGroupAlgebra_injective (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := centralGroupAlgebra p hl hr
    Function.Injective (algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α)) := by
  let := centralGroupAlgebra p hl hr
  have he (a : MonoidAlgebra R H) :
      coeffEquiv (α := α) (mapDomain p a) =
        algebraMap (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) a := by
    have hone : coeffEquiv (α := α) (1 : MonoidAlgebra R G) = 1 := by
      rw [MonoidAlgebra.one_def, coeffEquiv_single, one_smul, of_one]
    simpa only [mul_one, hone, Algebra.smul_def (R := MonoidAlgebra R H)] using
      coeffEquiv_mapDomain_mul p hl hr a 1
  intro a b hab
  exact mapDomain_injective hp (coeffEquiv.injective ((he a).trans (hab.trans (he b).symm)))

private noncomputable def cosetLinearEquiv (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := (mapDomainRingHom R p).toModule
    letI := centralGroupAlgebra p hl hr
    MonoidAlgebra R G ≃ₗ[MonoidAlgebra R H] twistedMonoidAlgebra R G α := by
  letI := (mapDomainRingHom R p).toModule
  letI := centralGroupAlgebra p hl hr
  exact { coeffEquiv (α := α) with
    map_smul' := fun a x ↦ coeffEquiv_mapDomain_mul p hl hr a x }

/-- The normalized monomials at the inverses of chosen coset representatives form a basis
over the ordinary central group algebra of the source of the inclusion. -/
noncomputable def basisCosets (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := centralGroupAlgebra p hl hr
    Module.Basis (G ⧸ p.range) (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) := by
  letI := (mapDomainRingHom R p).toModule
  letI := centralGroupAlgebra p hl hr
  exact (TauCeti.MonoidAlgebra.basisCosets R p hp).map (cosetLinearEquiv p hl hr)

/-- The coset basis monomial has exponent the inverse of the chosen representative. -/
@[simp]
theorem basisCosets_apply (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (q : G ⧸ p.range) :
    basisCosets p hp hl hr q = of q.out⁻¹ := by
  let := (mapDomainRingHom R p).toModule
  let := centralGroupAlgebra p hl hr
  rw [basisCosets, Module.Basis.map_apply, TauCeti.MonoidAlgebra.basisCosets_apply]
  exact (coeffEquiv_single q.out⁻¹ 1).trans (one_smul R _)

/-- The coefficient of the coset coordinate at the source exponent is the ambient
coefficient at the corresponding translated exponent. -/
@[simp]
theorem coeff_basisCosets_repr (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1)
    (x : twistedMonoidAlgebra R G α) (q : G ⧸ p.range) (a : H) :
    letI := centralGroupAlgebra p hl hr
    ((basisCosets p hp hl hr).repr x q).coeff a = (basis R G α).repr x (p a * q.out⁻¹) := by
  let := (mapDomainRingHom R p).toModule
  let := centralGroupAlgebra p hl hr
  rw [basisCosets, Module.Basis.map_repr, LinearEquiv.trans_apply,
    TauCeti.MonoidAlgebra.coeff_basisCosets_repr]
  -- The inverse transport takes the twisted basis coefficients as ordinary coefficients.
  exact (rfl)

/-- A twisted group algebra is free over the ordinary group algebra of an injectively
included subgroup with trivial mixed twist. -/
theorem free_centralGroupAlgebra (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := centralGroupAlgebra p hl hr
    Module.Free (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) := by
  let := centralGroupAlgebra p hl hr
  exact Module.Free.of_basis (basisCosets p hp hl hr)

end TauCeti.TwistedMonoidAlgebra
