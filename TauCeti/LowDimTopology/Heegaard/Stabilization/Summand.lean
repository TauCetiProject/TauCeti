/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Stabilization
public import TauCeti.LowDimTopology.Heegaard.Summand

/-!
# Stabilization, curve homology and the `ε`-classes

Stabilization (`TauCeti.HeegaardRegionSystem.stabilize`) takes the connected sum of the Heegaard
surface with a torus carrying a new `α`-curve and a new `β`-curve that meet in a single new point
`x₀`. Geometrically it does not change the three-manifold `Y` presented by the diagram. This file
shows that on the incidence data it does not change the group
`TauCeti.HeegaardRegionSystem.CurveHomology` in which the classes `ε(x, y)` live (for an actual
diagram, the image of `H₁(α ∪ β)` in `H₁(Y; ℤ)`), nor the classes themselves, nor the `ε`-classes
of generators.

**Curve homology.** Each new curve is a single arc from `x₀` back to itself, with the region `r₀`
on both of its sides. Extending a `1`-chain on `α ∪ β` by zero on the two new arcs
(`TauCeti.HeegaardRegionSystem.inlChain`) keeps its boundary, so it carries cycles to cycles.
The regions are unchanged and the new arcs contribute nothing to the boundary of a domain, so the
boundary of a domain in the stabilized diagram is the extension of its old boundary
(`TauCeti.HeegaardRegionSystem.domainBoundary_stabilize`); hence extension by zero carries
relations to relations and reflects them
(`TauCeti.HeegaardRegionSystem.inlChain_mem_arcRelations_stabilize_iff`). Every `1`-chain of the
stabilized diagram differs from the extension of its restriction to the old arcs by a chain on the
two new arcs, that is, by a combination of the two new whole curves
(`TauCeti.HeegaardRegionSystem.sub_inlChain_mem_curveCycles_stabilize`). So extension by zero
identifies the two curve homology groups
(`TauCeti.HeegaardRegionSystem.stabilizeCurveHomologyEquiv`, an instance of
`TauCeti.HeegaardRegionSystem.CurveHomology.inlEquiv`).

**The classes `ε`.** A chain connecting `x` to `y` extends to a chain connecting `x ∪ {x₀}` to
`y ∪ {x₀}`, so `ε(x ∪ {x₀}, y ∪ {x₀})` is the image of `ε(x, y)`
(`TauCeti.HeegaardRegionSystem.epsilon_stabilizeGenerator`). Stabilization does not change which
generators are joined by domains, so it identifies the `ε`-classes
(`TauCeti.HeegaardRegionSystem.EpsilonClass`) of a diagram with those of its stabilization
(`TauCeti.HeegaardRegionSystem.stabilizeEpsilonClassEquiv`), compatibly with their differences
(`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_stabilizeEpsilonClassEquiv`), and its
identification of the hat chain groups carries each summand
`TauCeti.HeegaardRegionSystem.epsilonSummand` onto the corresponding summand
(`TauCeti.HeegaardRegionSystem.map_stabilizeChainEquiv_epsilonSummand`). With any coefficients,
the identification of chain groups intertwines the projections onto the summands
(`TauCeti.HeegaardRegionSystem.epsilonProjection_stabilizeChainEquiv`). On an actual diagram
`ε(x, y)` is the Poincaré dual of `s_z(y) - s_z(x)`, so the `ε`-classes are the spin^c structures
represented by generators, and these statements are their incidence-level form.

## Main definitions

* `TauCeti.HeegaardRegionSystem.stabilizeCurveHomologyEquiv`: the identification of the curve
  homology groups of a diagram and of its stabilization.
* `TauCeti.HeegaardRegionSystem.stabilizeEpsilonClassEquiv`: the identification of the
  `ε`-classes of a diagram with those of its stabilization.

## Main results

* `TauCeti.HeegaardRegionSystem.inlChain_mem_arcRelations_stabilize_iff`: an old chain is a
  relation of the stabilized diagram exactly when it is one of the old diagram.
* `TauCeti.HeegaardRegionSystem.sub_inlChain_mem_curveCycles_stabilize`: every chain of the
  stabilized diagram is an old one up to whole new curves.
* `TauCeti.HeegaardRegionSystem.epsilon_stabilizeGenerator`: `ε(x ∪ {x₀}, y ∪ {x₀})` is the image
  of `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_stabilizeGenerator_eq_iff`: stabilization preserves
  and reflects lying in the same `ε`-class.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_stabilizeEpsilonClassEquiv`: the
  identification of `ε`-classes carries differences to differences.
* `TauCeti.HeegaardRegionSystem.map_stabilizeChainEquiv_epsilonSummand`: the identification of
  the hat chain groups carries summands onto summands.
* `TauCeti.HeegaardRegionSystem.epsilonProjection_stabilizeChainEquiv`: the identification of
  the chain groups intertwines the projections onto the summands.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`) and
  §10 (stabilization).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Chain

variable (r₀ : Region)

/-- The boundary of an old chain in the stabilized diagram is its old boundary, with no
coefficient at the new point. -/
theorem arcBoundary_stabilize_inlChain (c : (Point → ℤ) × (Point → ℤ)) :
    (H.stabilize r₀).arcBoundary (inlChain c) = Sum.elim (H.arcBoundary c) 0 := by
  ext (q | u) <;> simp

/-- The boundary of a domain in the stabilized diagram is its old boundary, extended by zero on
the new arcs, which have `r₀` on both sides. -/
theorem domainBoundary_stabilize (D : Region → ℤ) :
    (H.stabilize r₀).domainBoundary D = inlChain (H.domainBoundary D) := by
  simp [Prod.ext_iff]

variable {r₀} in
/-- An old chain is a cycle of the stabilized diagram exactly when it is a cycle of the old
diagram. -/
theorem inlChain_mem_arcCycles_stabilize_iff {c : (Point → ℤ) × (Point → ℤ)} :
    inlChain c ∈ (H.stabilize r₀).arcCycles ↔ c ∈ H.arcCycles := by
  simp [funext_iff, Sum.forall]

variable {r₀} in
/-- A cycle of the stabilized diagram restricts on the old arcs to a cycle of the old diagram. -/
theorem comp_inl_mem_arcCycles_of_mem_arcCycles_stabilize
    {e : (Point ⊕ Unit → ℤ) × (Point ⊕ Unit → ℤ)} (he : e ∈ (H.stabilize r₀).arcCycles) :
    (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈ H.arcCycles := by
  rw [mem_arcCycles_iff] at he ⊢
  funext q
  simpa using congrFun he (Sum.inl q)

variable {r₀} in
/-- An old chain is a combination of whole curves of the stabilized diagram exactly when it is a
combination of whole old curves, the new curves being taken with coefficient zero. -/
theorem inlChain_mem_curveCycles_stabilize_iff {c : (Point → ℤ) × (Point → ℤ)} :
    inlChain c ∈ (H.stabilize r₀).curveCycles ↔ c ∈ H.curveCycles := by
  simp [funext_iff, Sum.forall]

variable {r₀} in
/-- An old chain is a relation of the stabilized diagram exactly when it is a relation of the old
diagram: the regions, and the boundaries of domains on the old arcs, are the same. -/
@[simp]
theorem inlChain_mem_arcRelations_stabilize_iff {c : (Point → ℤ) × (Point → ℤ)} :
    inlChain c ∈ (H.stabilize r₀).arcRelations ↔ c ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff, domainBoundary_stabilize, ← map_sub,
    inlChain_mem_curveCycles_stabilize_iff]

/-- **Every chain of the stabilized diagram is an old one up to whole new curves**: it differs
from the extension of its restriction to the old arcs by a chain on the two new arcs, each of which
is a whole curve. -/
theorem sub_inlChain_mem_curveCycles_stabilize (e : (Point ⊕ Unit → ℤ) × (Point ⊕ Unit → ℤ)) :
    e - inlChain (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈ (H.stabilize r₀).curveCycles := by
  refine mem_curveCycles_iff_exists.mpr
    ⟨⟨Fin.lastCases (e.1 (Sum.inr ())) 0, ?_⟩, ⟨Fin.lastCases (e.2 (Sum.inr ())) 0, ?_⟩⟩ <;>
    rintro (p | u) <;> simp

end Chain

section CurveHomology

variable (r₀ : Region)

/-- **Stabilization does not change curve homology.** Extending old cycles by zero on the two new
arcs (`TauCeti.HeegaardRegionSystem.inlChain`) identifies the group of the old diagram in
which the classes `ε` live with that of its stabilization. -/
noncomputable def stabilizeCurveHomologyEquiv :
    H.CurveHomology ≃+ (H.stabilize r₀).CurveHomology :=
  CurveHomology.inlEquiv H (H.stabilize r₀)
    (fun _ hc => (H.inlChain_mem_arcCycles_stabilize_iff).mpr hc)
    (fun _ => H.inlChain_mem_arcRelations_stabilize_iff)
    (fun _ he => H.comp_inl_mem_arcCycles_of_mem_arcCycles_stabilize he)
    (fun e _ => (H.stabilize r₀).curveCycles_le_arcRelations
      (H.sub_inlChain_mem_curveCycles_stabilize r₀ e))

/-- The identification sends the class of a cycle to the class of its extension by zero. -/
@[simp]
theorem stabilizeCurveHomologyEquiv_mk (c : H.arcCycles) :
    H.stabilizeCurveHomologyEquiv r₀ (CurveHomology.mk H c) =
      CurveHomology.mk (H.stabilize r₀)
        ⟨inlChain c, (H.inlChain_mem_arcCycles_stabilize_iff).mpr c.property⟩ :=
  CurveHomology.inlEquiv_mk _ _ _ _ _ _ c

/-- The inverse identification sends the class of a cycle of the stabilized diagram to the class
of its restriction to the old arcs. -/
@[simp]
theorem stabilizeCurveHomologyEquiv_symm_mk (e : (H.stabilize r₀).arcCycles) :
    (H.stabilizeCurveHomologyEquiv r₀).symm (CurveHomology.mk _ e) =
      CurveHomology.mk H
        ⟨(e.val.1 ∘ Sum.inl, e.val.2 ∘ Sum.inl),
          H.comp_inl_mem_arcCycles_of_mem_arcCycles_stabilize e.property⟩ :=
  CurveHomology.inlEquiv_symm_mk _ _ _ _ _ _ e

variable {H r₀} in
/-- A chain connecting two generators, extended by zero on the new arcs, connects the
corresponding generators of the stabilized diagram, which share the new point. -/
theorem IsConnectingChain.stabilize {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) :
    (H.stabilize r₀).IsConnectingChain (H.stabilizeGenerator r₀ x) (H.stabilizeGenerator r₀ y)
      (inlChain c) := by
  obtain ⟨hα, hβ⟩ := isConnectingChain_iff.mp hc
  rw [isConnectingChain_iff]
  constructor <;> ext (q | u)
  · simpa using congrFun hα q
  · simp
  · simpa using congrFun hβ q
  · simp

/-- **Stabilization transports the classes `ε`**: the class `ε(x ∪ {x₀}, y ∪ {x₀})` in the
stabilized diagram is the image of `ε(x, y)`. -/
@[simp]
theorem epsilon_stabilizeGenerator (x y : H.Generator) :
    (H.stabilize r₀).epsilon (H.stabilizeGenerator r₀ x) (H.stabilizeGenerator r₀ y) =
      H.stabilizeCurveHomologyEquiv r₀ (H.epsilon x y) := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [(hc.stabilize (r₀ := r₀)).epsilon_eq, hc.epsilon_eq, stabilizeCurveHomologyEquiv_mk]

end CurveHomology

section Stabilization

variable (r₀ : Region)

/-- Stabilization does not change the `ε`-classes: `x ∪ {x₀}` and `y ∪ {x₀}` lie in the same
class of the stabilized diagram exactly when `x` and `y` lie in the same class. -/
@[simp]
theorem epsilonClass_stabilizeGenerator_eq_iff {x y : H.Generator} :
    (H.stabilize r₀).epsilonClass (H.stabilizeGenerator r₀ x) =
        (H.stabilize r₀).epsilonClass (H.stabilizeGenerator r₀ y) ↔
      H.epsilonClass x = H.epsilonClass y := by
  simp only [epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween, isDomainBetween_stabilize_iff]

/-- The identification of the `ε`-classes of a diagram with those of its stabilization, sending
the class of `x` to the class of `x ∪ {x₀}`. -/
noncomputable def stabilizeEpsilonClassEquiv : H.EpsilonClass ≃ (H.stabilize r₀).EpsilonClass :=
  EpsilonClass.equivOfSurjective (H.stabilizeGenerator r₀)
    (fun _ _ => H.epsilonClass_stabilizeGenerator_eq_iff r₀)
    ((epsilonClass_surjective _).comp (H.stabilizeGenerator_surjective r₀))

/-- The identification sends the class of `x` to the class of `x ∪ {x₀}`. -/
@[simp]
theorem stabilizeEpsilonClassEquiv_epsilonClass (x : H.Generator) :
    H.stabilizeEpsilonClassEquiv r₀ (H.epsilonClass x) =
      (H.stabilize r₀).epsilonClass (H.stabilizeGenerator r₀ x) :=
  EpsilonClass.equivOfSurjective_epsilonClass _ _ _ x

/-- **Stabilization transports the differences of `ε`-classes**: the difference of the images of
two `ε`-classes is the image of their difference under the identification of curve homology
groups. -/
@[simp]
theorem EpsilonClass.epsilon_stabilizeEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon (H.stabilize r₀) (H.stabilizeEpsilonClassEquiv r₀ c)
        (H.stabilizeEpsilonClassEquiv r₀ d) =
      H.stabilizeCurveHomologyEquiv r₀ (EpsilonClass.epsilon H c d) := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y => simp

/-- The identification of the hat chain groups by stabilization carries the summand of each
`ε`-class onto the summand of the corresponding class of the stabilized diagram. -/
theorem map_stabilizeChainEquiv_epsilonSummand (c : H.EpsilonClass) :
    (H.epsilonSummand (ZMod 2) c).map (H.stabilizeChainEquiv (ZMod 2) r₀).toLinearMap =
      (H.stabilize r₀).epsilonSummand (ZMod 2) (H.stabilizeEpsilonClassEquiv r₀ c) := by
  induction c using EpsilonClass.ind with
  | h z =>
    simp only [epsilonSummand_eq_supported, Finsupp.supported_eq_span_single, Submodule.map_span,
      ← Set.image_comp]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      stabilizeChainEquiv_single, stabilizeEpsilonClassEquiv_epsilonClass]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (H.epsilonClass_stabilizeGenerator_eq_iff r₀).mpr hx, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨x, rfl⟩ := (H.stabilizeGeneratorEquiv r₀).surjective g
      rw [stabilizeGeneratorEquiv_apply] at hg ⊢
      exact ⟨x, (H.epsilonClass_stabilizeGenerator_eq_iff r₀).mp hg, rfl⟩

/-- The identification of the chain groups by stabilization, with coefficients in any semiring
`R`, intertwines the projections onto the summands of corresponding `ε`-classes.

This is not a simp lemma: `epsilonProjection_apply` already unfolds its left-hand side. -/
theorem epsilonProjection_stabilizeChainEquiv {R S : Type*} [Semiring R] [Semiring S] [Module S R]
    [DecidableEq H.EpsilonClass] [DecidableEq (H.stabilize r₀).EpsilonClass]
    (c : H.EpsilonClass) (v : H.Generator →₀ R) :
    (H.stabilize r₀).epsilonProjection S R (H.stabilizeEpsilonClassEquiv r₀ c)
        (H.stabilizeChainEquiv R r₀ v) =
      H.stabilizeChainEquiv R r₀ (H.epsilonProjection S R c v) := by
  ext g
  obtain ⟨x, rfl⟩ := H.stabilizeGenerator_surjective r₀ g
  induction c using EpsilonClass.ind with
  | h z =>
    simp only [epsilonProjection_apply, Finsupp.filter_apply,
      stabilizeChainEquiv_apply_stabilizeGenerator, stabilizeEpsilonClassEquiv_epsilonClass,
      epsilonClass_stabilizeGenerator_eq_iff]

end Stabilization

end HeegaardRegionSystem

end TauCeti
