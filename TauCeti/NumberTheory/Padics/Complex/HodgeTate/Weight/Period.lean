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

Let `Γ` be a monoid with a homomorphism `j : Γ → Gal(PadicAlgCl p / ℚ_p)`, and let `ρ` be a
representation of `Γ` on a `ℚ_p`-module `V`. The action of `j g` extends to the completion `ℂ_p`.
Thus `g` acts on `ℂ_p ⊗[ℚ_p] V` by `j g ⊗ ρ g`. Write `χ` for the cyclotomic character. If
`ρ g v = χ(j g) • v` for all `g`, then `1 ⊗ₜ[ℚ_[p]] v` has degree `1` for this action.

Suppose `V` is a vector space over a finite extension `E` of `ℚ_p` and `ρ` is `E`-linear.
Each `ℚ_p`-embedding `i : E → ℂ_p` gives a label and a projection from `ℂ_p ⊗[ℚ_p] V` to
`ℂ_p ⊗_{E,i} V`. The semilinear action can permute these direct factors, so we impose
the eigenvector equation before projecting to a label.

We use the convention of Buzzard–Gee, §2.4. The cyclotomic character has Hodge–Tate
weight `+1`. Degree `m` corresponds to invariants after twisting by `−m` and to filtration
index `−m`. In `PadicComplex.hodgeTateVectors` the index `u` specifies the eigencharacter
with exponent `−u` near the identity. Thus the inclusion below uses `u = −m`, while the
equation for the cyclotomic eigenspace holds on all of `Γ`.

## References

* K. Buzzard and T. Gee, [The conjectural connections between automorphic representations
  and Galois representations](https://arxiv.org/abs/1009.0785), §2.4.
-/

public noncomputable section

open TensorProduct

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

namespace MonoidHom

open PadicComplex TauCeti

variable {V : Type*} [AddCommMonoid V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Γ V)

/-- The `ℚ_p`-subspace of vectors `x` satisfying `(j g ⊗ ρ g) x = χ(j g)^m • x` for every
`g : Γ`, where `χ` is the cyclotomic character. The cyclotomic character has weight `+1`. -/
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
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, pow_apply,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]
  rw [← map_zpow]
  simp only [coe_padicIntUnitsInclusion_apply, GaloisRep.cyclotomicCharacterComp_apply,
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
