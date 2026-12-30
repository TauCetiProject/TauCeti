/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The disjoint union of the orbits of a family of points

Let a group `G` act on `X`, and let `x i` be a family of points of `X`. The disjoint union of the
orbits of the points `x i` maps bijectively to `X` exactly when the family contains one point of
each orbit. Mathlib's `MulAction.selfEquivSigmaOrbits` is the decomposition for the representatives
that `Quotient.out` chooses. Here the representatives are arbitrary.

## Main definitions and results

* `TauCeti.MulAction.orbitInclusion`: the inclusion of an orbit, as an equivariant map.
* `TauCeti.MulAction.bijective_sigma_orbit_iff`: the criterion above.
* `TauCeti.MulAction.sigmaQuotientStabilizerEquiv`: for such a family, `X` is the disjoint union of
  the coset spaces of the stabilizers of the points `x i`, as a set with an action of `G`.
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

variable (G : Type*) {X ι : Type*}

section Monoid

variable [Monoid G] [MulAction G X]

/-- The inclusion of the orbit of `x`, as an equivariant map. -/
@[to_additive TauCeti.AddAction.orbitInclusion
  /-- The inclusion of the orbit of `x`, as an equivariant map. -/]
def orbitInclusion (x : X) : orbit G x →[G] X where
  toFun := Subtype.val
  map_smul' _ _ := rfl

@[to_additive (attr := simp) TauCeti.AddAction.orbitInclusion_apply]
theorem orbitInclusion_apply (x : X) (y : orbit G x) : orbitInclusion G x y = y :=
  (rfl)

end Monoid

/-- The disjoint union of the orbits of the points `x i` maps bijectively to `X` if and only if the
family `x` contains exactly one point of each orbit. -/
@[to_additive TauCeti.AddAction.bijective_sigma_orbit_iff
  /-- The disjoint union of the orbits of the points `x i` maps bijectively to `X` if and only if
  the family `x` contains exactly one point of each orbit. -/]
theorem bijective_sigma_orbit_iff [Group G] [MulAction G X] {x : ι → X} :
    Function.Bijective (fun y : Σ i, orbit G (x i) ↦ (y.2 : X)) ↔
      Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X) := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩, fun h ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · exact congrArg Sigma.fst <| h.injective (a₁ := ⟨i, x i, mem_orbit_self _⟩)
      (a₂ := ⟨j, x i, orbitRel_apply.1 (Quotient.eq''.1 hij)⟩) rfl
  · induction q using Quotient.inductionOn with
    | h y =>
      obtain ⟨⟨i, z, hz⟩, rfl⟩ := h.surjective y
      exact ⟨i, (Quotient.sound' (orbitRel_apply.2 hz)).symm⟩
  · rintro ⟨i, y, hy⟩ ⟨j, z, hz⟩ hyz
    obtain rfl : y = z := hyz
    obtain rfl : i = j := h.injective <|
      (Quotient.sound' (orbitRel_apply.2 hy)).symm.trans (Quotient.sound' (orbitRel_apply.2 hz))
    rfl
  · obtain ⟨i, hi⟩ := h.surjective (Quotient.mk'' y)
    exact ⟨⟨i, y, orbitRel_apply.1 (Quotient.eq''.1 hi.symm)⟩, rfl⟩

section Family

variable [Group G] [MulAction G X] {x : ι → X}

/-- **A `G`-set as a disjoint union of coset spaces.** If the family `x` contains exactly one point
of each orbit, the map `⟨i, gG_i⟩ ↦ g • x i`, for `G_i` the stabilizer of `x i`, is a bijection from
the disjoint union of the coset spaces `G ⧸ G_i` to `X`. -/
@[to_additive TauCeti.AddAction.sigmaQuotientStabilizerEquiv
  /-- If the family `x` contains exactly one point of each orbit, the disjoint union of the coset
  spaces of the stabilizers of the points `x i` maps bijectively to `X`. -/]
noncomputable def sigmaQuotientStabilizerEquiv
    (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) :
    (Σ i, G ⧸ stabilizer G (x i)) ≃ X :=
  (Equiv.sigmaCongrRight fun i ↦ (orbitEquivQuotientStabilizer G (x i)).symm).trans
    (.ofBijective _ ((bijective_sigma_orbit_iff G).2 hx))

/-- The bijection sends the coset of `g` in the summand of `i` to `g • x i`. -/
@[to_additive (attr := simp) TauCeti.AddAction.sigmaQuotientStabilizerEquiv_mk
  /-- The bijection sends the coset of `g` in the summand of `i` to `g +ᵥ x i`. -/]
theorem sigmaQuotientStabilizerEquiv_mk
    (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) (i : ι)
    (g : G) : sigmaQuotientStabilizerEquiv G hx ⟨i, (g : G ⧸ stabilizer G (x i))⟩ = g • x i := by
  rw [sigmaQuotientStabilizerEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.ofBijective_apply, orbitEquivQuotientStabilizer_symm_apply]

/-- The inverse bijection sends `g • x i` to the coset of `g` in the summand of `i`. -/
@[to_additive (attr := simp) TauCeti.AddAction.sigmaQuotientStabilizerEquiv_symm_vadd
  /-- The inverse bijection sends `g +ᵥ x i` to the coset of `g` in the summand of `i`. -/]
theorem sigmaQuotientStabilizerEquiv_symm_smul
    (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) (i : ι)
    (g : G) :
    (sigmaQuotientStabilizerEquiv G hx).symm (g • x i) = ⟨i, (g : G ⧸ stabilizer G (x i))⟩ := by
  rw [Equiv.symm_apply_eq, sigmaQuotientStabilizerEquiv_mk]

/-- The bijection is equivariant. -/
@[to_additive TauCeti.AddAction.sigmaQuotientStabilizerEquiv_vadd
  /-- The bijection is equivariant. -/]
theorem sigmaQuotientStabilizerEquiv_smul
    (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) (g : G)
    (z : Σ i, G ⧸ stabilizer G (x i)) :
    sigmaQuotientStabilizerEquiv G hx (g • z) = g • sigmaQuotientStabilizerEquiv G hx z := by
  obtain ⟨i, q⟩ := z
  induction q using QuotientGroup.induction_on with | H h =>
  rw [Sigma.smul_mk, Quotient.smul_coe, sigmaQuotientStabilizerEquiv_mk,
    sigmaQuotientStabilizerEquiv_mk, smul_eq_mul, mul_smul]

end Family

end TauCeti.MulAction
