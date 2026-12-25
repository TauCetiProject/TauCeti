/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential

/-!
# The action of curves on the combinatorial hat complex

Ozsváth and Szabó let the first homology of a three-manifold act on its Floer homology. A closed
curve `γ` on the Heegaard surface, in general position with respect to the `α`-curves, gives the
map `A_γ` of the hat chain group whose coefficient from `x` to `y` counts the disks from `x` to `y`
of Maslov index one avoiding the basepoints, each weighted by the intersection number
`a(γ, D) = γ · ∂_α D` of `γ` with the part `∂_α D` of the boundary of its domain `D` on the
`α`-curves. On homology `A_γ` depends only on the class of `γ` in `H₁(Y)`, it squares to zero,
and these maps make `HF̂(Y)` a module over the exterior algebra of `H₁(Y) / Tors`.

This file defines the combinatorial count, on the incidence data `TauCeti.HeegaardRegionSystem`,
with coefficients modulo two. Modulo two, the curve enters only through its weight
`ζ : Point → ZMod 2`, the number modulo two of times it crosses the `α`-arc starting at each
intersection point. The pairing `TauCeti.HeegaardRegionSystem.alphaPairing ζ D` is then the sum
over the `α`-arcs of `ζ` times the coefficient of `∂_α D`
(`TauCeti.HeegaardRegionSystem.alphaBoundary`), and the coefficient
`TauCeti.HeegaardRegionSystem.hatCurveCoefficient χ ζ x y` is its sum over the domains counted by
the hat differential (`TauCeti.HeegaardRegionSystem.hatDomains`), so that the hat differential
counts the same domains with weight one. The map `TauCeti.HeegaardRegionSystem.hatCurveAction χ ζ`
is the linear map on the hat chain group with these coefficients. When the diagram is weakly
admissible only finitely many domains are counted, and the action is additive in the weight
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`).

As for the hat differential, these are counts of domains rather than of holomorphic disks, and the
weights are arbitrary functions on the `α`-arcs; which weights come from closed curves is not
addressed.

**Curve classes.** The weights also pair with the periodic domains
(`TauCeti.HeegaardRegionSystem.periodicPairing`), and the weights modulo those pairing to zero with
every periodic domain form the group `TauCeti.HeegaardRegionSystem.CurveClass` of curve classes, the
counterpart of `H₁(Y) / Tors` modulo two. When the diagram is weakly admissible and its twisted
hat differential squares to zero, the action is a chain map, depends on homology only on the curve
class, and makes the hat homology a module over the exterior algebra of the curve classes; this is
`TauCeti.LowDimTopology.Heegaard.HomologyAction.Exterior`. In the diagrams of `#ᵏ (S¹ × S²)` the
hat differential vanishes, and the action is computed in
`TauCeti.LowDimTopology.Heegaard.ConnectedSum.DualCurveAction`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.alphaPairing`: the intersection number modulo two of a curve with
  the `α`-part of the boundary of a domain.
* `TauCeti.HeegaardRegionSystem.hatCurveCoefficient`: the weighted count of the domains counted by
  the hat differential.
* `TauCeti.HeegaardRegionSystem.hatCurveAction`: the linear map on the hat chain group with these
  coefficients.
* `TauCeti.HeegaardRegionSystem.periodicPairing`: the intersection numbers of curves with the
  periodic domains.
* `TauCeti.HeegaardRegionSystem.CurveClass`: the weights modulo those pairing to zero with the
  periodic domains.

## Main results

* `TauCeti.HeegaardRegionSystem.hatCurveAction_single_apply`: the matrix coefficients of the
  action.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`: in a weakly admissible
  diagram the action is additive in the weight.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of
  `H₁(Y; ℤ) / Tors` on the Floer homologies).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [Fintype Point]

section Pairing

variable (H) in
/-- The intersection number, modulo two, of a curve with the part `∂_α D` of the boundary of a
domain `D` on the `α`-curves, when the curve crosses the `α`-arc starting at `p` a number of times
congruent to `ζ p` modulo two: the sum over the `α`-arcs of `ζ` times the coefficient of
`∂_α D` (`TauCeti.HeegaardRegionSystem.alphaBoundary`). -/
def alphaPairing (ζ : Point → ZMod 2) : (Region → ℤ) →+ ZMod 2 where
  toFun D := ∑ p, ζ p * (H.alphaBoundary D p : ZMod 2)
  map_zero' := by simp
  map_add' D E := by
    simp only [map_add, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

@[simp]
theorem alphaPairing_apply (ζ : Point → ZMod 2) (D : Region → ℤ) :
    H.alphaPairing ζ D = ∑ p, ζ p * (H.alphaBoundary D p : ZMod 2) :=
  (rfl)

/-- The pairing with the zero weight vanishes. -/
theorem alphaPairing_zero (D : Region → ℤ) : H.alphaPairing 0 D = 0 := by
  simp

/-- The pairing is additive in the weight. -/
theorem alphaPairing_add (ζ ζ' : Point → ZMod 2) (D : Region → ℤ) :
    H.alphaPairing (ζ + ζ') D = H.alphaPairing ζ D + H.alphaPairing ζ' D := by
  simp [add_mul, Finset.sum_add_distrib]

/-! ### Curve classes -/

variable (H) in
/-- The intersection numbers, modulo two, of curves with the periodic domains: the weight `ζ` goes
to the function `P ↦ ζ · ∂_α P` on the periodic domains. -/
def periodicPairing : (Point → ZMod 2) →ₗ[ZMod 2] H.periodicDomains → ZMod 2 where
  toFun ζ P := H.alphaPairing ζ P
  map_add' ζ ζ' := funext fun P => alphaPairing_add (H := H) ζ ζ' P
  map_smul' a ζ := funext fun P => by simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem periodicPairing_apply (ζ : Point → ZMod 2) (P : H.periodicDomains) :
    H.periodicPairing ζ P = H.alphaPairing ζ P :=
  (rfl)

/-- A weight pairs to zero with the periodic domains when its pairing with each of them does. -/
theorem mem_ker_periodicPairing_iff {ζ : Point → ZMod 2} :
    ζ ∈ LinearMap.ker H.periodicPairing ↔ ∀ P ∈ H.periodicDomains, H.alphaPairing ζ P = 0 := by
  simp only [LinearMap.mem_ker, funext_iff, periodicPairing_apply, Pi.zero_apply, Subtype.forall]

variable (H) in
/-- The **curve classes** of a Heegaard diagram: the weights of curves modulo those pairing to zero
with every periodic domain. On a geometric singly pointed diagram of `Y` the periodic domains are
`H₂(Y; ℤ)`, and this is `H₁(Y; ℤ) / Tors` with coefficients modulo two. -/
abbrev CurveClass : Type u :=
  (Point → ZMod 2) ⧸ LinearMap.ker H.periodicPairing

end Pairing

variable [DecidableEq Region] [Fintype Region]

section Coefficient

variable (H) in
/-- The coefficient of the generator `y` in the action of a curve with weight `ζ` on the generator
`x`: the sum, over the domains counted by the hat differential from `x` to `y`
(`TauCeti.HeegaardRegionSystem.hatDomains`), of their intersection numbers modulo two with the
curve (`TauCeti.HeegaardRegionSystem.alphaPairing`). This is meaningful when only finitely many
domains are counted, for instance in a weakly admissible diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.finite_hatDomains`). -/
noncomputable def hatCurveCoefficient (χ : Region → ℤ) (ζ : Point → ZMod 2)
    (x y : H.Generator) : ZMod 2 :=
  ∑ᶠ D ∈ H.hatDomains χ x y, H.alphaPairing ζ D

variable {χ : Region → ℤ} {ζ ζ' : Point → ZMod 2} {x y : H.Generator}

theorem hatCurveCoefficient_def :
    H.hatCurveCoefficient χ ζ x y = ∑ᶠ D ∈ H.hatDomains χ x y, H.alphaPairing ζ D :=
  (rfl)

/-- When only finitely many domains are counted, the coefficient is a finite sum over them. -/
theorem hatCurveCoefficient_eq_sum (h : (H.hatDomains χ x y).Finite) :
    H.hatCurveCoefficient χ ζ x y = ∑ D ∈ h.toFinset, H.alphaPairing ζ D :=
  finsum_mem_eq_finite_toFinset_sum _ h

/-- The action has coefficient zero from `x` to `y` when no domain from `x` to `y` is counted. -/
theorem hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty (h : H.hatDomains χ x y = ∅) :
    H.hatCurveCoefficient χ ζ x y = 0 := by
  rw [hatCurveCoefficient_def, h, finsum_mem_empty]

/-- A nonzero coefficient of the action from `x` to `y` comes from a domain counted by the hat
differential from `x` to `y`. -/
theorem nonempty_hatDomains_of_hatCurveCoefficient_ne_zero
    (h : H.hatCurveCoefficient χ ζ x y ≠ 0) : (H.hatDomains χ x y).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun he =>
    h (hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty he)

/-- The zero weight acts with zero coefficients. -/
@[simp]
theorem hatCurveCoefficient_zero : H.hatCurveCoefficient χ 0 x y = 0 := by
  simp [hatCurveCoefficient_def]

/-- In a weakly admissible diagram the coefficients are additive in the weight. -/
theorem WeaklyAdmissible.hatCurveCoefficient_add (hW : H.WeaklyAdmissible) :
    H.hatCurveCoefficient χ (ζ + ζ') x y =
      H.hatCurveCoefficient χ ζ x y + H.hatCurveCoefficient χ ζ' x y := by
  simp only [hatCurveCoefficient_eq_sum (hW.finite_hatDomains χ x y), alphaPairing_add,
    Finset.sum_add_distrib]

end Coefficient

section Action

variable (H) in
/-- The action of a curve with weight `ζ` on the hat chain group: the `ZMod 2`-linear endomorphism
of the free module on generators whose coefficient from `x` to `y` is the count of the domains
counted by the hat differential, weighted by their intersection numbers with the curve
(`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`). -/
noncomputable def hatCurveAction (χ : Region → ℤ) (ζ : Point → ZMod 2) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    Finsupp.equivFunOnFinite.symm (H.hatCurveCoefficient χ ζ x)

variable {χ : Region → ℤ} {ζ ζ' : Point → ZMod 2}

/-- The action of a curve is the linear map on the free module on generators with matrix
coefficients `TauCeti.HeegaardRegionSystem.hatCurveCoefficient`. -/
theorem hatCurveAction_def :
    H.hatCurveAction χ ζ = Finsupp.linearCombination (ZMod 2) fun x =>
      Finsupp.equivFunOnFinite.symm (H.hatCurveCoefficient χ ζ x) :=
  (rfl)

/-- The matrix coefficients of the action of a curve are the weighted counts
`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`. -/
@[simp]
theorem hatCurveAction_single_apply (x y : H.Generator) (a : ZMod 2) :
    H.hatCurveAction χ ζ (Finsupp.single x a) y = a * H.hatCurveCoefficient χ ζ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the action of a curve on a chain `c`. -/
theorem hatCurveAction_apply (c : H.Generator →₀ ZMod 2) (y : H.Generator) :
    H.hatCurveAction χ ζ c y = c.sum fun x a => a * H.hatCurveCoefficient χ ζ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- The action of a curve vanishes exactly when all of its coefficients do. -/
theorem hatCurveAction_eq_zero_iff :
    H.hatCurveAction χ ζ = 0 ↔ ∀ x y, H.hatCurveCoefficient χ ζ x y = 0 :=
  Finsupp.linearCombination_equivFunOnFinite_symm_eq_zero_iff

/-- The zero weight acts by zero. -/
@[simp]
theorem hatCurveAction_zero : H.hatCurveAction χ 0 = 0 :=
  hatCurveAction_eq_zero_iff.mpr fun _ _ => hatCurveCoefficient_zero

/-- In a weakly admissible diagram the action is additive in the weight. -/
theorem WeaklyAdmissible.hatCurveAction_add (hW : H.WeaklyAdmissible) :
    H.hatCurveAction χ (ζ + ζ') = H.hatCurveAction χ ζ + H.hatCurveAction χ ζ' := by
  ext x y
  simp [hW.hatCurveCoefficient_add]

end Action

end HeegaardRegionSystem

end TauCeti
