/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Vector
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.WeightSpace

/-!
# Cyclotomic eigenspaces before projection to a label

For a representation on `V` over `ℚ_p`, a vector of degree `m` in `ℂ_p ⊗[ℚ_p] V` transforms
by the `m`-th power of the cyclotomic character under every group element. If `V` also has
a coefficient field, this condition is imposed before projection to a coefficient embedding.
An individual factor of the tensor product need not be stable under the group.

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

namespace TauCeti

/-- The cyclotomic character pulled back along `j`, with values in the units of `ℚ_p`. -/
@[expose] def rationalCyclotomicCharacter : Γ →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp
    ((localCyclotomicCharacter p ℚ_[p]).comp j)

/-- The value at `g` is the image of the integral cyclotomic character of `j g`. -/
theorem rationalCyclotomicCharacter_apply (g : Γ) :
    rationalCyclotomicCharacter j g = Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
      (cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv) :=
  congrArg (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom)
    (localCyclotomicCharacter_apply p ℚ_[p] (j g))

/-- The power acting on rational periods becomes the usual Tate twist scalar over `ℂ_p`. -/
theorem algebraMap_rationalCyclotomicCharacter_zpow (g : Γ) (m : ℤ) :
    algebraMap ℚ_[p] ℂ_[p] ((rationalCyclotomicCharacter j g ^ m : ℚ_[p]ˣ) : ℚ_[p]) =
      PadicComplex.twist m (j g).toRingEquiv := by
  rw [rationalCyclotomicCharacter_apply, ← map_zpow, Units.coe_map, PadicComplex.twist_def]
  rfl

end TauCeti

namespace PadicComplex

open TauCeti

variable {V : Type*} [AddCommMonoid V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Γ V)

/-- The simultaneous eigenspace of the diagonal period action for the character
`χ_cyc^m`. In particular `m = 1` is the cyclotomic weight. -/
@[expose] def cyclotomicWeightSpace (m : ℤ) : Submodule ℚ_[p] (ℂ_[p] ⊗[ℚ_[p]] V) :=
  letI := MulSemiringAction.compHom ℂ_[p] j
  letI := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  (ρ.periodRepresentation ℂ_[p]).weightSpace
    ((Units.coeHom ℚ_[p]).comp (rationalCyclotomicCharacter j ^ m))

variable {j ρ} in
/-- A vector of degree `m` transforms under every group element by the scalar of `ℂ_p(m)`. -/
theorem mem_cyclotomicWeightSpace {m : ℤ} {x : ℂ_[p] ⊗[ℚ_[p]] V} :
    x ∈ cyclotomicWeightSpace j ρ m ↔ ∀ g,
      TensorProduct.map (MulSemiringAction.toAlgEquiv ℚ_[p] ℂ_[p] (j g)).toLinearMap (ρ g) x =
        twist m (j g).toRingEquiv • x := by
  let := MulSemiringAction.compHom ℂ_[p] j
  have := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  rw [cyclotomicWeightSpace, Representation.mem_weightSpace]
  refine forall_congr' fun g ↦ ?_
  rw [MonoidHom.comp_apply, pow_apply, Units.coeHom_apply,
    ← algebraMap_rationalCyclotomicCharacter_zpow, algebraMap_smul]
  rw [Representation.periodRepresentation_apply, Representation.periodAction_apply]
  rfl

/-- The cyclotomic eigenspace for the full group of degree `m` consists of Hodge–Tate vectors of
index `−m` in the convention for the condition near the identity. -/
theorem cyclotomicWeightSpace_le_hodgeTateVectors (m : ℤ) :
    cyclotomicWeightSpace j ρ m ≤ (hodgeTateVectors j ρ (-m)).restrictScalars ℚ_[p] := by
  intro x hx
  change x ∈ hodgeTateVectors j ρ (-m)
  rw [mem_hodgeTateVectors, neg_neg]
  exact Filter.Eventually.of_forall (mem_cyclotomicWeightSpace.mp hx)

end PadicComplex
