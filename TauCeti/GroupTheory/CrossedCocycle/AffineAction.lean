/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.SemidirectProduct.Action
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# The affine action of a crossed cocycle

Let a group `Γ` act on a group `H` through `α : Γ →* MulAut H`, and let `c` be a crossed cocycle
for `α`. Then `γ ⋆ h = c γ * α γ h` is an action of `Γ` on the set `H`, the **affine action** of
`c`. Its linear part is `α`, and the affine action of the unit cocycle is the action through `α`
itself. The set `H` with this action is the torsor under `H` defined by `c`. It is the action of the
semidirect product `H ⋊[α] Γ` on `H` (`SemidirectProduct.AffineAction`), restricted along the
splitting `γ ↦ (c γ, γ)`.

Left translation by `a : H` is an equivariant bijection from the affine action of `c` to that of
the gauge transform `a • c`. So the orbits of the two actions correspond. In particular a fixed
point `a` of the affine action, which is the same as an expression `c = a • 1` of `c` as a
coboundary (`TauCeti.CrossedCocycle.eq_smul_one_iff`), identifies the orbits of `α` with the affine
orbits of `c`.

## Main definitions

* `TauCeti.CrossedCocycle.affineAction`: the affine action, as a homomorphism to the permutations
  of `H`.
* `TauCeti.CrossedCocycle.AffineOrbits`: its set of orbits.
* `TauCeti.CrossedCocycle.affineOrbitsEquivOfEqSMul`: translation by `a` identifies the orbits for
  `c` with those for `c' = a • c`.

## Main results

* `TauCeti.CrossedCocycle.affineAction_smul_mul`: left translation by `a` is equivariant.
-/

public section

open scoped SemidirectProduct.AffineAction Pointwise

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H}

/-- The **affine action** of a crossed cocycle `c`: the element `γ` acts on the set `H` by
`h ↦ c γ * α γ h`. -/
def affineAction (c : CrossedCocycle α) : Γ →* Equiv.Perm H :=
  (MulAction.toPermHom (H ⋊[α] Γ) H).comp c.toSplitting.toMonoidHom

@[simp]
theorem affineAction_apply (c : CrossedCocycle α) (γ : Γ) (h : H) :
    c.affineAction γ h = c γ * α γ h :=
  -- The left side is by definition of `MulAction.toPermHom` the action of `c.toSplitting γ` on `h`.
  (SemidirectProduct.smul_def (c.toSplitting γ) h).trans (by rw [toSplitting_apply])

/-- The affine action of the unit cocycle is the action through `α`. -/
theorem affineAction_one_apply (γ : Γ) (h : H) :
    (1 : CrossedCocycle α).affineAction γ h = α γ h := by
  simp

/-- **Left translation by `a` is equivariant** from the affine action of `c` to the affine action
of its gauge transform `a • c`. -/
theorem affineAction_smul_mul (a : H) (c : CrossedCocycle α) (γ : Γ) (h : H) :
    (a • c).affineAction γ (a * h) = a * c.affineAction γ h := by
  simp [mul_assoc]

/-- The orbits of the affine action of `c`. For `c = 1` these are the orbits of `α`. -/
abbrev AffineOrbits (c : CrossedCocycle α) : Type _ :=
  MulAction.orbitRel.Quotient c.affineAction.range H

/-- Two elements have the same affine orbit exactly when the affine action carries one to the
other. -/
theorem affineOrbits_mk_eq_mk_iff {c : CrossedCocycle α} {h h' : H} :
    (Quotient.mk'' h : c.AffineOrbits) = Quotient.mk'' h' ↔ ∃ γ, c.affineAction γ h' = h := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists]
  simp [Subgroup.smul_def]

/-- The affine action does not change the orbit. -/
theorem affineOrbits_mk_affineAction (c : CrossedCocycle α) (γ : Γ) (h : H) :
    (Quotient.mk'' (c.affineAction γ h) : c.AffineOrbits) = Quotient.mk'' h :=
  affineOrbits_mk_eq_mk_iff.mpr ⟨γ, rfl⟩

/-- For a gauge transform `c' = a • c`, the group of permutations of the affine action of `c'` is
the conjugate by translation by `a` of that for `c`. -/
theorem conj_smul_range_affineAction {c c' : CrossedCocycle α} {a : H} (h : c' = a • c) :
    ConjAct.toConjAct (Equiv.mulLeft a) • c.affineAction.range = c'.affineAction.range := by
  have key (γ : Γ) :
      ConjAct.toConjAct (Equiv.mulLeft a) • c.affineAction γ = c'.affineAction γ := by
    ext x
    simp [h, ConjAct.smul_def, mul_assoc]
  ext σ
  simp [Subgroup.mem_smul_pointwise_iff_exists, key]

/-- **Translation by `a` identifies the affine orbits of `c` with those of its gauge transform**
`c' = a • c`. For `c = 1` it takes the orbits of `α` to the affine orbits of a cocycle `c'` that is
trivialized by `a`. -/
noncomputable def affineOrbitsEquivOfEqSMul {c c' : CrossedCocycle α} {a : H} (h : c' = a • c) :
    c.AffineOrbits ≃ c'.AffineOrbits :=
  MulAction.orbitRelQuotientSMulEquiv (Equiv.mulLeft a) (conj_smul_range_affineAction h)

@[simp]
theorem affineOrbitsEquivOfEqSMul_mk {c c' : CrossedCocycle α} {a : H} (h : c' = a • c) (x : H) :
    affineOrbitsEquivOfEqSMul h (Quotient.mk'' x) = Quotient.mk'' (a * x) := by
  simp [affineOrbitsEquivOfEqSMul]

@[simp]
theorem affineOrbitsEquivOfEqSMul_symm_mk {c c' : CrossedCocycle α} {a : H} (h : c' = a • c)
    (x : H) : (affineOrbitsEquivOfEqSMul h).symm (Quotient.mk'' x) = Quotient.mk'' (a⁻¹ * x) := by
  rw [Equiv.symm_apply_eq, affineOrbitsEquivOfEqSMul_mk, mul_inv_cancel_left]

end TauCeti.CrossedCocycle
