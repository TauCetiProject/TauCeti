/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Vector
public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Cyclotomic eigenspaces before projection to a label

For a representation on `V` over `ℚ_p`, a vector of degree `m` in `ℂ_p ⊗[ℚ_p] V` transforms
by the `m`-th power of the cyclotomic character under every element of `Γ`. For instance, if
`Γ` acts on `v` by the cyclotomic character, then `1 ⊗ₜ[ℚ_[p]] v` belongs to degree `1`.
If `V` also has a coefficient field, this condition is imposed before projection to a coefficient
embedding. An individual factor of the tensor product need not be stable under the action.

We use the convention of Buzzard–Gee, §2.4. The cyclotomic character has Hodge–Tate
weight `+1`. Degree `m` corresponds to invariants after twisting by `−m` and to filtration
index `−m`. In `PadicComplex.hodgeTateVectors` the index `u` specifies the eigencharacter
with exponent `−u` near the identity. Thus the inclusion below uses `u = −m`, while the
equation for the cyclotomic eigenspace holds on the whole group.
-/

public noncomputable section

open TensorProduct

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

namespace MonoidHom

open PadicComplex TauCeti

variable {V : Type*} [AddCommMonoid V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Γ V)

/-- The simultaneous eigenspace of the diagonal period action for the character
`χ_cyc^m`. In particular `m = 1` is the cyclotomic weight. -/
def cyclotomicWeightSpace (m : ℤ) : Submodule ℚ_[p] (ℂ_[p] ⊗[ℚ_[p]] V) :=
  letI := MulSemiringAction.compHom ℂ_[p] j
  letI := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  (ρ.periodRepresentation ℂ_[p]).weightSpace
    ((Units.coeHom ℚ_[p]).comp
      ((padicIntUnitsInclusion p).toMonoidHom.comp (GaloisRep.cyclotomicCharacterComp j) ^ m))

/-- The weight for the period representation is the rational cyclotomic character
raised to the specified integer power. -/
theorem cyclotomicWeightSpace_def (m : ℤ) :
    letI := MulSemiringAction.compHom ℂ_[p] j
    letI := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
    cyclotomicWeightSpace j ρ m = (ρ.periodRepresentation ℂ_[p]).weightSpace
      ((Units.coeHom ℚ_[p]).comp
        ((padicIntUnitsInclusion p).toMonoidHom.comp (GaloisRep.cyclotomicCharacterComp j) ^ m)) :=
  (rfl)

variable {j ρ} in
/-- A vector of degree `m` transforms under every element of `Γ` by the scalar of `ℂ_p(m)`. -/
@[simp]
theorem mem_cyclotomicWeightSpace {m : ℤ} {x : ℂ_[p] ⊗[ℚ_[p]] V} :
    x ∈ cyclotomicWeightSpace j ρ m ↔ ∀ g,
      TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) x =
        twist m (j g).toRingEquiv • x := by
  let := MulSemiringAction.compHom ℂ_[p] j
  have := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  rw [cyclotomicWeightSpace_def, Representation.mem_weightSpace]
  refine forall_congr' fun g ↦ ?_
  rw [MonoidHom.comp_apply, Units.coeHom_apply, pow_apply, MonoidHom.comp_apply,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, ← map_zpow,
    coe_padicIntUnitsInclusion_apply, GaloisRep.cyclotomicCharacterComp_apply,
    twist_def, algebraMap_smul]
  rw [Representation.periodRepresentation_apply, Representation.periodAction_apply]
  have he : (MulSemiringAction.toAlgHom ℚ_[p] ℂ_[p] g).toLinearMap =
      (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    rw [AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      MulSemiringAction.toAlgHom_apply, MulSemiringAction.toAlgEquiv_apply,
      MulAction.compHom_smul_def j]
  rw [he]

/-- A vector in the cyclotomic eigenspace of degree `m` satisfies the Hodge–Tate condition
of index `−m` near the identity, since it satisfies the equation on all of `Γ`. -/
theorem cyclotomicWeightSpace_le_hodgeTateVectors (m : ℤ) :
    cyclotomicWeightSpace j ρ m ≤ (hodgeTateVectors j ρ (-m)).restrictScalars ℚ_[p] := by
  intro x hx
  rw [Submodule.restrictScalars_mem, mem_hodgeTateVectors, neg_neg]
  exact Filter.Eventually.of_forall (mem_cyclotomicWeightSpace.mp hx)

end MonoidHom
