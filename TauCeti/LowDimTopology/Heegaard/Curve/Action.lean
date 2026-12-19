/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Curve.Homology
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
`TauCeti.HeegaardRegionSystem.hatDifferential` in place of the counts of holomorphic disks. The
curves and their intersection numbers with boundaries of domains come from
`TauCeti.LowDimTopology.Heegaard.Curve.Homology`.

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
  `⟨c, ∂D ∩ α⟩ = ∑_p c p (D(left of p) - D(right of p))`, the dot product
  `c ⬝ᵥ H.alphaBoundary D` with `TauCeti.HeegaardRegionSystem.alphaBoundary`, and similarly on
  the `β`-arcs with `TauCeti.HeegaardRegionSystem.betaBoundary`.
* **The action.** The coefficient of `A_γ` from `x` to `y` is the sum, modulo two, of the
  intersection numbers `⟨γ, ∂D ∩ α⟩` over the domains `D` counted by the hat differential
  (`TauCeti.HeegaardRegionSystem.hatCurveCoefficient`), and `A_γ` is the linear map on the hat
  chain group with these coefficients (`TauCeti.HeegaardRegionSystem.hatCurveAction`). In a
  weakly admissible diagram these are finite sums and `A_γ` is additive in `γ`
  (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCurveAction_add`). In any diagram the zero
  curve acts by zero and reversing a curve does not change its action
  (`TauCeti.HeegaardRegionSystem.hatCurveAction_zero`,
  `TauCeti.HeegaardRegionSystem.hatCurveAction_neg`).

As for the hat differential, the agreement of these counts with the holomorphic ones applies only
to incidence data realized by a genuine nice Heegaard diagram, and it is not formalized here.
Neither are the chain-map property of `A_γ`, its independence of the curve within its homology
class, nor the vanishing of its square on homology, which come from the ends of the moduli spaces
of Maslov index two. For the diagrams of `#ᵏ (S¹ × S²)`, where the hat differential vanishes, the
action is computed in `TauCeti.LowDimTopology.Heegaard.ConnectedSum.Action`, and it makes the hat
homology the exterior algebra on `k` generators in
`TauCeti.LowDimTopology.Heegaard.ConnectedSum.Exterior`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.hatCurveCoefficient`: the matrix coefficients of the action of a
  curve on the hat complex.
* `TauCeti.HeegaardRegionSystem.hatCurveAction`: the action of a curve on the hat chain group.

## Main results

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
  ∑ᶠ D ∈ H.hatDomains χ x y,
    (((γ : (Point → ℤ) × (Point → ℤ)).1 ⬝ᵥ H.alphaBoundary D : ℤ) : ZMod 2)

variable {χ : Region → ℤ} {x y : H.Generator}

theorem hatCurveCoefficient_def (γ : H.dualCycles) :
    H.hatCurveCoefficient χ γ x y =
      ∑ᶠ D ∈ H.hatDomains χ x y,
        (((γ : (Point → ℤ) × (Point → ℤ)).1 ⬝ᵥ H.alphaBoundary D : ℤ) : ZMod 2) :=
  (rfl)

/-- The action of a curve has coefficient zero from `x` to `y` when no domain from `x` to `y` is
counted by the hat differential. -/
theorem hatCurveCoefficient_eq_zero_of_hatDomains_eq_empty (γ : H.dualCycles)
    (h : H.hatDomains χ x y = ∅) : H.hatCurveCoefficient χ γ x y = 0 := by
  simp [hatCurveCoefficient_def, h]

/-- The zero curve acts with coefficient zero. -/
@[simp]
theorem hatCurveCoefficient_zero (x y : H.Generator) : H.hatCurveCoefficient χ 0 x y = 0 := by
  simp [hatCurveCoefficient_def]

/-- Reversing a curve does not change the coefficients of its action, since they are counted
modulo two. -/
@[simp]
theorem hatCurveCoefficient_neg (γ : H.dualCycles) (x y : H.Generator) :
    H.hatCurveCoefficient χ (-γ) x y = H.hatCurveCoefficient χ γ x y := by
  simp only [hatCurveCoefficient_def, AddSubgroup.coe_neg, Prod.fst_neg, neg_dotProduct,
    Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- In a weakly admissible diagram the coefficients of the action are additive in the curve. -/
theorem WeaklyAdmissible.hatCurveCoefficient_add (hW : H.WeaklyAdmissible) (γ γ' : H.dualCycles)
    (x y : H.Generator) :
    H.hatCurveCoefficient χ (γ + γ') x y =
      H.hatCurveCoefficient χ γ x y + H.hatCurveCoefficient χ γ' x y := by
  simp only [hatCurveCoefficient_def, AddSubgroup.coe_add, Prod.fst_add,
    add_dotProduct, Int.cast_add]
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

/-- The zero curve acts by zero. -/
@[simp]
theorem hatCurveAction_zero : H.hatCurveAction χ 0 = 0 :=
  Finsupp.lhom_ext fun x a => Finsupp.ext fun y => by simp

/-- Reversing a curve does not change its action, since the coefficients are counted modulo
two. -/
@[simp]
theorem hatCurveAction_neg (γ : H.dualCycles) : H.hatCurveAction χ (-γ) = H.hatCurveAction χ γ :=
  Finsupp.lhom_ext fun x a => Finsupp.ext fun y => by simp

end Action

end HeegaardRegionSystem

end TauCeti
