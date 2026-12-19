/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HatDifferential

/-!
# The action of curves on the hat complex

Ozsváth and Szabó make `H₁(Y; ℤ) / Tors` act on the Heegaard Floer homology of a closed
`3`-manifold `Y`. A class `ζ` is represented by a closed curve `γ` on the Heegaard surface in
general position with the `α`- and `β`-curves, and on the hat complex it acts by

`A_γ(x) = ∑_y ∑_φ a(γ, φ) #M̂(φ) · y`,

the sum running over the Whitney disks `φ` from `x` to `y` of Maslov index one avoiding the
basepoints, where `a(γ, φ)` is the intersection number of `γ` with the part `∂D(φ) ∩ α` of the
boundary of the domain of `φ` on the `α`-curves. On homology the action depends only on `ζ`,
squares to zero, and makes `HF̂(Y)` a module over the exterior algebra `Λ^* (H₁(Y; ℤ) / Tors)`.

This file defines the combinatorial form of `A_γ` on the incidence data
`TauCeti.HeegaardRegionSystem`, with the counts of domains of
`TauCeti.HeegaardRegionSystem.hatDifferential` in place of the counts of holomorphic disks.

* **Curves.** A closed oriented curve on the surface, in general position, crosses each `α`-arc
  and each `β`-arc a signed number of times. These numbers form a pair `c` of functions on the
  arcs, indexed by their starting points, and the net number of times the curve enters any region
  is zero. Equivalently `c` pairs to zero with the boundary of every domain:
  `⟨c.1, ∂D ∩ α⟩ + ⟨c.2, ∂D ∩ β⟩ = 0`. These are the `1`-cycles of the dual graph, whose vertices
  are the regions and whose edges cross the arcs
  (`TauCeti.HeegaardRegionSystem.dualCycles`). Every such cycle is the crossing data of a closed
  oriented multicurve.
* **Intersection numbers.** The intersection number of a curve crossing the `α`-arc starting at
  `p` exactly `c p` times with `∂D ∩ α` is
  `⟨c, ∂D ∩ α⟩ = ∑_p c p (D(left of p) - D(right of p))`
  (`TauCeti.HeegaardRegionSystem.alphaBoundaryPairing`), and similarly on the `β`-arcs
  (`TauCeti.HeegaardRegionSystem.betaBoundaryPairing`).
* **The action.** The coefficient of `A_γ` from `x` to `y` is the sum, modulo two, of the
  intersection numbers `⟨γ, ∂D ∩ α⟩` over the domains `D` counted by the hat differential
  (`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`), and `A_γ` is the linear map on the hat
  chain group with these coefficients (`TauCeti.HeegaardRegionSystem.hatCurveAction`). In a
  weakly admissible diagram these are finite sums and `A_γ` is additive in `γ`
  (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`).

As for the hat differential, the agreement of these counts with the holomorphic ones applies only
to incidence data realized by a genuine nice Heegaard diagram, and it is not formalized here.
Neither are the chain-map property of `A_γ`, its independence of the curve within its homology
class, nor the vanishing of its square on homology, which come from the ends of the moduli spaces
of Maslov index two. For the diagrams of `#ᵏ (S¹ × S²)`, where the hat differential vanishes, the
action is computed in `TauCeti.LowDimTopology.Heegaard.ConnectedSum.Action`, and it makes the hat
homology the exterior algebra on `k` generators in
`TauCeti.LowDimTopology.Heegaard.ConnectedSum.Exterior`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.alphaBoundaryPairing`,
  `TauCeti.HeegaardRegionSystem.betaBoundaryPairing`: the intersection numbers of a curve with
  the `α`- and `β`-parts of the boundary of a domain.
* `TauCeti.HeegaardRegionSystem.dualCycles`: the crossing data of closed curves, the cycles of the
  dual graph.
* `TauCeti.HeegaardRegionSystem.hatCurveCoefficient`: the matrix coefficients of the action of a
  curve on the hat complex.
* `TauCeti.HeegaardRegionSystem.hatCurveAction`: the action of a curve on the hat chain group.

## Main results

* `TauCeti.HeegaardRegionSystem.mem_dualCycles_iff`: the characterization of the dual cycles.
* `TauCeti.HeegaardRegionSystem.hatCurveAction_single_apply`: the matrix coefficients of the
  action are the counts `TauCeti.HeegaardRegionSystem.hatCurveCoefficient`.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveCoefficient_add` and
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`: in a weakly admissible
  diagram the action is additive in the curve.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of
  `H₁(Y; ℤ) / Tors`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 (the `Λ^* (H₁(Y; ℤ) / Tors)`-module
  structure and the Floer homology of `#ᵏ (S¹ × S²)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section DualCycles

variable [Fintype Point]

/-- The intersection number `⟨c, ∂D ∩ α⟩` of a curve crossing the `α`-arc starting at `p`
exactly `c p` times, counted with sign, with the `α`-part of the boundary of a domain `D`:
`∑_p c p (D(left of p) - D(right of p))`. -/
def alphaBoundaryPairing (c : Point → ℤ) (D : Region → ℤ) : ℤ :=
  ∑ p, c p * H.alphaBoundary D p

/-- The intersection number `⟨c, ∂D ∩ β⟩` of a curve crossing the `β`-arc starting at `p`
exactly `c p` times, counted with sign, with the `β`-part of the boundary of a domain `D`:
`∑_p c p (D(left of p) - D(right of p))`. -/
def betaBoundaryPairing (c : Point → ℤ) (D : Region → ℤ) : ℤ :=
  ∑ p, c p * H.betaBoundary D p

theorem alphaBoundaryPairing_def (c : Point → ℤ) (D : Region → ℤ) :
    H.alphaBoundaryPairing c D = ∑ p, c p * (D (H.alphaLeft p) - D (H.alphaRight p)) := by
  simp only [alphaBoundaryPairing, alphaBoundary_apply]

theorem betaBoundaryPairing_def (c : Point → ℤ) (D : Region → ℤ) :
    H.betaBoundaryPairing c D = ∑ p, c p * (D (H.betaLeft p) - D (H.betaRight p)) := by
  simp only [betaBoundaryPairing, betaBoundary_apply]

@[simp]
theorem alphaBoundaryPairing_zero_left (D : Region → ℤ) : H.alphaBoundaryPairing 0 D = 0 := by
  simp [alphaBoundaryPairing]

@[simp]
theorem alphaBoundaryPairing_zero_right (c : Point → ℤ) : H.alphaBoundaryPairing c 0 = 0 := by
  simp [alphaBoundaryPairing]

theorem alphaBoundaryPairing_add_left (c c' : Point → ℤ) (D : Region → ℤ) :
    H.alphaBoundaryPairing (c + c') D = H.alphaBoundaryPairing c D + H.alphaBoundaryPairing c' D :=
  by simp [alphaBoundaryPairing, add_mul, Finset.sum_add_distrib]

theorem alphaBoundaryPairing_neg_left (c : Point → ℤ) (D : Region → ℤ) :
    H.alphaBoundaryPairing (-c) D = -H.alphaBoundaryPairing c D := by
  simp [alphaBoundaryPairing]

@[simp]
theorem betaBoundaryPairing_zero_left (D : Region → ℤ) : H.betaBoundaryPairing 0 D = 0 := by
  simp [betaBoundaryPairing]

@[simp]
theorem betaBoundaryPairing_zero_right (c : Point → ℤ) : H.betaBoundaryPairing c 0 = 0 := by
  simp [betaBoundaryPairing]

theorem betaBoundaryPairing_add_left (c c' : Point → ℤ) (D : Region → ℤ) :
    H.betaBoundaryPairing (c + c') D = H.betaBoundaryPairing c D + H.betaBoundaryPairing c' D := by
  simp [betaBoundaryPairing, add_mul, Finset.sum_add_distrib]

theorem betaBoundaryPairing_neg_left (c : Point → ℤ) (D : Region → ℤ) :
    H.betaBoundaryPairing (-c) D = -H.betaBoundaryPairing c D := by
  simp [betaBoundaryPairing]

/-- The **crossing data of closed curves**: the pairs `c` of signed numbers of crossings with the
`α`-arcs and with the `β`-arcs, each arc indexed by its starting point, that pair to zero with the
boundary of every domain, `⟨c.1, ∂D ∩ α⟩ + ⟨c.2, ∂D ∩ β⟩ = 0`. Taking for `D` a single region, this
says that the curve enters every region as often as it leaves it. These are the `1`-cycles of the
dual graph of the diagram, whose vertices are the regions and whose edges cross the arcs, and each
of them is the crossing data of a closed oriented multicurve in general position. -/
def dualCycles : AddSubgroup ((Point → ℤ) × (Point → ℤ)) where
  carrier := {c | ∀ D, H.alphaBoundaryPairing c.1 D + H.betaBoundaryPairing c.2 D = 0}
  add_mem' {c c'} hc hc' D := by
    rw [Prod.fst_add, Prod.snd_add, alphaBoundaryPairing_add_left, betaBoundaryPairing_add_left,
      add_add_add_comm, hc D, hc' D, add_zero]
  zero_mem' D := by simp
  neg_mem' {c} hc D := by
    rw [Prod.fst_neg, Prod.snd_neg, alphaBoundaryPairing_neg_left, betaBoundaryPairing_neg_left,
      ← neg_add, hc D, neg_zero]

variable {H} in
@[simp]
theorem mem_dualCycles_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c ∈ H.dualCycles ↔ ∀ D, H.alphaBoundaryPairing c.1 D + H.betaBoundaryPairing c.2 D = 0 :=
  Iff.rfl

end DualCycles

section Action

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

variable {H}

/-- The coefficient from `x` to `y` of the action of a curve `γ` on the hat complex: the sum,
modulo two, of the intersection numbers `⟨γ, ∂D ∩ α⟩` of the curve with the `α`-parts of the
boundaries of the domains `D` counted by the hat differential from `x` to `y`
(`TauCeti.HeegaardRegionSystem.hatDomains`). The sum is finite in a weakly admissible diagram;
for an infinite set of domains the coefficient is `0`, by the convention of `finsum`. -/
noncomputable def hatCurveCoefficient (χ : Region → ℤ) (γ : H.dualCycles) (x y : H.Generator) :
    ZMod 2 :=
  ∑ᶠ D ∈ H.hatDomains χ x y, (H.alphaBoundaryPairing (γ : (Point → ℤ) × (Point → ℤ)).1 D : ZMod 2)

variable {χ : Region → ℤ} {x y : H.Generator}

theorem hatCurveCoefficient_def (γ : H.dualCycles) :
    H.hatCurveCoefficient χ γ x y =
      ∑ᶠ D ∈ H.hatDomains χ x y,
        (H.alphaBoundaryPairing (γ : (Point → ℤ) × (Point → ℤ)).1 D : ZMod 2) :=
  (rfl)

/-- The action of a curve has coefficient zero from `x` to `y` when no domain from `x` to `y` is
counted by the hat differential. -/
theorem hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty (γ : H.dualCycles)
    (h : H.hatDomains χ x y = ∅) : H.hatCurveCoefficient χ γ x y = 0 := by
  simp [hatCurveCoefficient_def, h]

/-- In a weakly admissible diagram the coefficients of the action are additive in the curve. -/
theorem WeaklyAdmissible.hatCurveCoefficient_add (hW : H.WeaklyAdmissible) (γ γ' : H.dualCycles)
    (x y : H.Generator) :
    H.hatCurveCoefficient χ (γ + γ') x y =
      H.hatCurveCoefficient χ γ x y + H.hatCurveCoefficient χ γ' x y := by
  simp only [hatCurveCoefficient_def, AddSubgroup.coe_add, Prod.fst_add,
    alphaBoundaryPairing_add_left, Int.cast_add]
  exact finsum_mem_add_distrib (hW.finite_hatDomains χ x y)

variable (H) in
/-- The **action of a curve `γ` on the hat chain group**: the `ZMod 2`-linear endomorphism of the
free module on generators whose coefficient from `x` to `y` is
`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`, the count modulo two of the domains of the
hat differential from `x` to `y`, each weighted by the intersection number of `γ` with the
`α`-part of its boundary. -/
noncomputable def hatCurveAction (χ : Region → ℤ) (γ : H.dualCycles) :
    (H.Generator →₀ ZMod 2) →ₗ[ZMod 2] H.Generator →₀ ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    Finsupp.equivFunOnFinite.symm (H.hatCurveCoefficient χ γ x)

/-- The action of a curve is the linear map on the free module on generators with matrix
coefficients `TauCeti.HeegaardRegionSystem.hatCurveCoefficient`. -/
theorem hatCurveAction_def (γ : H.dualCycles) :
    H.hatCurveAction χ γ = Finsupp.linearCombination (ZMod 2) fun x =>
      Finsupp.equivFunOnFinite.symm (H.hatCurveCoefficient χ γ x) :=
  (rfl)

/-- The matrix coefficients of the action of a curve are the counts
`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`. -/
@[simp]
theorem hatCurveAction_single_apply (γ : H.dualCycles) (x y : H.Generator) (a : ZMod 2) :
    H.hatCurveAction χ γ (Finsupp.single x a) y = a * H.hatCurveCoefficient χ γ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the action of a curve on a chain `c`. -/
theorem hatCurveAction_apply (γ : H.dualCycles) (c : H.Generator →₀ ZMod 2) (y : H.Generator) :
    H.hatCurveAction χ γ c y = c.sum fun x a => a * H.hatCurveCoefficient χ γ x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

/-- In a weakly admissible diagram the action is additive in the curve. -/
theorem WeaklyAdmissible.hatCurveAction_add (hW : H.WeaklyAdmissible) (γ γ' : H.dualCycles) :
    H.hatCurveAction χ (γ + γ') = H.hatCurveAction χ γ + H.hatCurveAction χ γ' :=
  Finsupp.lhom_ext fun x a => Finsupp.ext fun y => by
    simp [hW.hatCurveCoefficient_add, mul_add]

end Action

end HeegaardRegionSystem

end TauCeti
