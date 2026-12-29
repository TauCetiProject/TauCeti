/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# The affine action of a crossed cocycle

Let a group `Γ` act on a group `H` through `α : Γ →* MulAut H`, and let `c` be a crossed cocycle
for `α`. Then `γ ⋆ h = c γ * α γ h` is an action of `Γ` on the set `H`, the **affine action** of
`c`. Its linear part is `α`, and the affine action of the unit cocycle is the action through `α`
itself. The set `H` with this action is the torsor under `H` defined by `c`.

Left translation by `a : H` is an equivariant bijection from the affine action of `c` to that of
the gauge transform `a • c`. So the orbits of the two actions correspond. In particular a fixed
point `a` of the affine action, which is the same as an expression `c = a • 1` of `c` as a
coboundary, identifies the orbits of `α` with the affine orbits of `c`.

## Main definitions

* `TauCeti.CrossedCocycle.affineAction`: the affine action, as a homomorphism to the permutations
  of `H`.
* `TauCeti.CrossedCocycle.AffineOrbits`: its set of orbits.
* `TauCeti.CrossedCocycle.affineOrbitsSMulEquiv`: translation by `a` identifies the orbits for `c`
  with those for `a • c`.

## Main results

* `TauCeti.CrossedCocycle.affineAction_smul_mul`: left translation by `a` is equivariant.
* `TauCeti.CrossedCocycle.eq_smul_one_iff_affineAction`: the fixed points of the affine action are
  the trivializations of `c`.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Group Γ] [Group H] {α : Γ →* MulAut H}

/-- The **affine action** of a crossed cocycle `c`: the element `γ` acts on the set `H` by
`h ↦ c γ * α γ h`. -/
def affineAction (c : CrossedCocycle α) : Γ →* Equiv.Perm H where
  toFun γ := (α γ).toEquiv.trans (Equiv.mulLeft (c γ))
  map_one' := by ext; simp
  map_mul' γ δ := by ext; simp [c.apply_mul]

@[simp]
theorem affineAction_apply (c : CrossedCocycle α) (γ : Γ) (h : H) :
    c.affineAction γ h = c γ * α γ h :=
  (rfl)

/-- The affine action of the unit cocycle is the action through `α`. -/
theorem affineAction_one_apply (γ : Γ) (h : H) :
    (1 : CrossedCocycle α).affineAction γ h = α γ h := by
  simp

/-- **Left translation by `a` is equivariant** from the affine action of `c` to the affine action
of its gauge transform `a • c`. -/
theorem affineAction_smul_mul (a : H) (c : CrossedCocycle α) (γ : Γ) (h : H) :
    (a • c).affineAction γ (a * h) = a * c.affineAction γ h := by
  simp [mul_assoc]

/-- An element `a` is fixed by the affine action of `c` exactly when `c` is the gauge transform of
the unit cocycle by `a`. -/
theorem eq_smul_one_iff_affineAction {c : CrossedCocycle α} {a : H} :
    c = a • (1 : CrossedCocycle α) ↔ ∀ γ, c.affineAction γ a = a :=
  eq_smul_one_iff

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

/-- **Translation by `a` identifies the affine orbits of `c` with those of `a • c`.** -/
def affineOrbitsSMulEquiv (a : H) (c : CrossedCocycle α) :
    c.AffineOrbits ≃ (a • c).AffineOrbits :=
  Quotient.congr (Equiv.mulLeft a) fun h h' ↦ by
    rw [← Quotient.eq, ← Quotient.eq]
    exact affineOrbits_mk_eq_mk_iff.trans <| .trans
      (exists_congr fun γ ↦ by
        rw [Equiv.coe_mulLeft, affineAction_smul_mul, mul_right_inj])
      affineOrbits_mk_eq_mk_iff.symm

@[simp]
theorem affineOrbitsSMulEquiv_mk (a : H) (c : CrossedCocycle α) (h : H) :
    affineOrbitsSMulEquiv a c (Quotient.mk'' h) = Quotient.mk'' (a * h) :=
  (rfl)

@[simp]
theorem affineOrbitsSMulEquiv_symm_mk (a : H) (c : CrossedCocycle α) (h : H) :
    (affineOrbitsSMulEquiv a c).symm (Quotient.mk'' h) = Quotient.mk'' (a⁻¹ * h) := by
  rw [Equiv.symm_apply_eq, affineOrbitsSMulEquiv_mk, mul_inv_cancel_left]

/-- Equal cocycles have the same affine orbits. -/
def affineOrbitsCongr {c c' : CrossedCocycle α} (h : c = c') : c.AffineOrbits ≃ c'.AffineOrbits :=
  Quotient.congrRight fun _ _ ↦ by rw [h]

@[simp]
theorem affineOrbitsCongr_mk {c c' : CrossedCocycle α} (h : c = c') (x : H) :
    affineOrbitsCongr h (Quotient.mk'' x) = Quotient.mk'' x :=
  (rfl)

end TauCeti.CrossedCocycle
