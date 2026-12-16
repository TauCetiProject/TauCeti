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
group algebra of its source into the center of the target twisted group algebra (via
`TauCeti.TwistedMonoidAlgebra.centralMonoidAlgebra`). The twisted algebra is free over this
ordinary group algebra, with basis the monomials at coset representatives. The subgroup need
not be a direct summand.

The construction transports the ordinary coset basis `TauCeti.MonoidAlgebra.basisCosets`
through the coefficient identification `cosetLinearEquiv`. The mixed-twist hypothesis makes
this identification linear for the subgroup action even at the level of commutative monoids.
-/

public section

namespace TauCeti.TwistedMonoidAlgebra

open _root_.MonoidAlgebra

section Monoid

variable {R G : Type*} [CommSemiring R] [Monoid G]
  {α : G → G → Rˣ} [IsFactorSet α]

private noncomputable def coeffEquiv :
    MonoidAlgebra R G ≃ₗ[R] twistedMonoidAlgebra R G α :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (basis R G α).repr.symm

private theorem coeffEquiv_single (a : G) (r : R) :
    coeffEquiv (α := α) (single a r) = r • of a := by
  rw [coeffEquiv, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, ← Finsupp.smul_single_one, map_smul,
    ← (basis R G α).repr_self a, LinearEquiv.symm_apply_apply, basis_apply]

end Monoid

section CommMonoid

variable {R H G : Type*} [CommSemiring R] [CommMonoid H] [CommMonoid G]
  {α : G → G → Rˣ} [IsFactorSet α]

private theorem coeffEquiv_mapDomain_mul (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1)
    (a : MonoidAlgebra R H) (x : MonoidAlgebra R G) :
    letI := centralMonoidAlgebra p hl hr
    coeffEquiv (α := α) (mapDomain p a * x) = a • coeffEquiv x := by
  let := centralMonoidAlgebra p hl hr
  simp only [Algebra.smul_def (R := MonoidAlgebra R H)]
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, add_mul, ha, hb]
  | single a r =>
    rw [algebraMap_centralMonoidAlgebra_single, mapDomain_single]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [mul_add, hx, hy]
    | single b s =>
      rw [single_mul_single, coeffEquiv_single, coeffEquiv_single, smul_mul_assoc, mul_smul_comm,
        of_mul_of, hl a b, Units.val_one, one_smul, smul_smul]

private noncomputable def cosetLinearEquiv (p : H →* G)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := (mapDomainRingHom R p).toModule
    letI := centralMonoidAlgebra p hl hr
    MonoidAlgebra R G ≃ₗ[MonoidAlgebra R H] twistedMonoidAlgebra R G α := by
  letI := (mapDomainRingHom R p).toModule
  letI := centralMonoidAlgebra p hl hr
  exact { coeffEquiv (α := α) with
    map_smul' := fun a x ↦ coeffEquiv_mapDomain_mul p hl hr a x }

end CommMonoid

section CommGroup

variable {R H G : Type*} [CommSemiring R] [CommGroup H] [CommGroup G]
  {α : G → G → Rˣ} [IsFactorSet α]

/-- The normalized monomials at the inverses of chosen coset representatives form a basis
over the ordinary central group algebra of the source of the inclusion. -/
noncomputable def basisCosets (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := centralMonoidAlgebra p hl hr
    Module.Basis (G ⧸ p.range) (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) := by
  letI := (mapDomainRingHom R p).toModule
  letI := centralMonoidAlgebra p hl hr
  exact (TauCeti.MonoidAlgebra.basisCosets R p hp).map (cosetLinearEquiv p hl hr)

/-- The coset basis monomial has exponent the inverse of the chosen representative. -/
@[simp]
theorem basisCosets_apply (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) (q : G ⧸ p.range) :
    basisCosets p hp hl hr q = of q.out⁻¹ := by
  let := (mapDomainRingHom R p).toModule
  let := centralMonoidAlgebra p hl hr
  rw [basisCosets, Module.Basis.map_apply, TauCeti.MonoidAlgebra.basisCosets_apply]
  exact (coeffEquiv_single q.out⁻¹ 1).trans (one_smul R _)

/-- The coefficient of the coset coordinate at the source exponent is the ambient
coefficient at the corresponding translated exponent. -/
@[simp]
theorem coeff_basisCosets_repr (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1)
    (x : twistedMonoidAlgebra R G α) (q : G ⧸ p.range) (a : H) :
    letI := centralMonoidAlgebra p hl hr
    ((basisCosets p hp hl hr).repr x q).coeff a = (basis R G α).repr x (p a * q.out⁻¹) := by
  let := (mapDomainRingHom R p).toModule
  let := centralMonoidAlgebra p hl hr
  rw [basisCosets, Module.Basis.map_repr, LinearEquiv.trans_apply,
    TauCeti.MonoidAlgebra.coeff_basisCosets_repr]
  -- The inverse transport takes the twisted basis coefficients as ordinary coefficients.
  exact (rfl)

/-- A twisted group algebra is free over the ordinary group algebra of an injectively
included subgroup with trivial mixed twist. -/
theorem free_centralMonoidAlgebra (p : H →* G) (hp : Function.Injective p)
    (hl : ∀ a b, α (p a) b = 1) (hr : ∀ a b, α b (p a) = 1) :
    letI := centralMonoidAlgebra p hl hr
    Module.Free (MonoidAlgebra R H) (twistedMonoidAlgebra R G α) := by
  let := centralMonoidAlgebra p hl hr
  exact Module.Free.of_basis (basisCosets p hp hl hr)

end CommGroup

end TauCeti.TwistedMonoidAlgebra
