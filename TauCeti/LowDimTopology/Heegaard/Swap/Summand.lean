/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Summand
public import TauCeti.LowDimTopology.Heegaard.Swap.Basic

/-!
# Exchanging `α` and `β`, curve homology and the `ε`-classes

Exchanging the roles of the `α`- and `β`-curves of a pointed Heegaard diagram of `Y`
(`TauCeti.HeegaardRegionSystem.swap`) gives a diagram of `-Y`, which has the same first homology
as `Y`. This file shows that on the incidence data the exchange identifies the groups
`TauCeti.HeegaardRegionSystem.CurveHomology` in which the classes `ε(x, y)` live, reverses the
classes themselves, and identifies the `ε`-classes of generators of the two diagrams.

**Curve homology.** A `1`-chain on `α ∪ β` is a pair of coefficient functions, one on the
`α`-arcs and one on the `β`-arcs. Exchanging the two (`Prod.swap`) is the same `1`-chain
read in the exchanged diagram, whose `α`-arcs are the `β`-arcs of the original one. It keeps the
boundary, exchanges the `α`- and `β`-parts of the boundaries of domains
(`TauCeti.HeegaardRegionSystem.domainBoundary_swap`) and of the combinations of whole curves, so it
carries cycles and relations exactly onto cycles and relations
(`TauCeti.HeegaardRegionSystem.swap_mem_arcCycles_swap_iff`,
`TauCeti.HeegaardRegionSystem.swap_mem_arcRelations_swap_iff`), and identifies the two curve
homology groups (`TauCeti.HeegaardRegionSystem.swapCurveHomologyEquiv`).

**The classes `ε`.** A chain connecting `x` to `y` runs from `x` to `y` along `α` and back along
`β`. In the exchanged diagram the class `ε(x, y)` is formed by running from `x` to `y` along the
old `β`-curves and back along the old `α`-curves, which is the old loop for `ε(y, x)`: the
exchanged reversed chain connects `x` to `y` in the exchanged diagram
(`TauCeti.HeegaardRegionSystem.IsConnectingChain.swap`). So the class `ε(x, y)` of the exchanged
diagram is the image of `ε(y, x) = -ε(x, y)`
(`TauCeti.HeegaardRegionSystem.epsilon_swapGeneratorEquiv`). In particular the exchange preserves
and reflects lying in the same `ε`-class, and identifies the `ε`-classes of the two diagrams
(`TauCeti.HeegaardRegionSystem.swapEpsilonClassEquiv`), reversing their differences
(`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_swapEpsilonClassEquiv`). On an actual diagram
`ε(x, y)` is the Poincaré dual of `s_z(y) - s_z(x)`, so the `ε`-classes are the spin^c structures
represented by generators, and this matches those of `Y` and of `-Y` represented by the same
generators.

## Main definitions

* `TauCeti.HeegaardRegionSystem.swapCurveHomologyEquiv`: the identification of the curve homology
  groups of a diagram and of the diagram with `α` and `β` exchanged.
* `TauCeti.HeegaardRegionSystem.swapEpsilonClassEquiv`: the identification of their `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.swap_mem_arcRelations_swap_iff`: a chain is a relation of the
  exchanged diagram exactly when the exchanged chain is a relation of the original one.
* `TauCeti.HeegaardRegionSystem.epsilon_swapGeneratorEquiv`: `ε(x, y)` in the exchanged diagram
  is the image of `ε(y, x)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_swapGeneratorEquiv_eq_iff`: the exchange preserves
  and reflects lying in the same `ε`-class.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_swapEpsilonClassEquiv`: the identification
  of `ε`-classes reverses differences.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 (the diagram `(Σ, β, α, z)`
  represents `-Y`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Chain

/-- The boundary of a domain in the exchanged diagram is its boundary in the original one, with
the `α`- and `β`-parts exchanged. -/
theorem domainBoundary_swap (D : Region → ℤ) :
    H.swap.domainBoundary D = (H.domainBoundary D).swap := by
  simp

variable {H}

/-- A chain read in the exchanged diagram, its `α`-part becoming its `β`-part, is a cycle exactly
when it is a cycle of the original one. -/
theorem swap_mem_arcCycles_swap_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c.swap ∈ H.swap.arcCycles ↔ c ∈ H.arcCycles := by
  simp only [mem_arcCycles_iff, Prod.fst_swap, Prod.snd_swap, alphaArcBoundary_swap,
    betaArcBoundary_swap]
  rw [add_comm]

/-- A chain read in the exchanged diagram is a combination of whole curves exactly when it is one
in the original diagram: the whole `α`-curves of either diagram are the whole `β`-curves of the
other. -/
theorem swap_mem_curveCycles_swap_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c.swap ∈ H.swap.curveCycles ↔ c ∈ H.curveCycles := by
  simp only [mem_curveCycles_iff, Prod.fst_swap, Prod.snd_swap, alphaArcBoundary_swap,
    betaArcBoundary_swap]
  exact and_comm

/-- **Relations of the exchanged diagram.** A chain read in the exchanged diagram is a relation
exactly when it is a relation of the original one: the domains are the same, with their boundaries
read in the exchanged diagram. -/
@[simp]
theorem swap_mem_arcRelations_swap_iff {c : (Point → ℤ) × (Point → ℤ)} :
    c.swap ∈ H.swap.arcRelations ↔ c ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff, domainBoundary_swap, ← Prod.swap_sub,
    swap_mem_curveCycles_swap_iff]

end Chain

section CurveHomology

/-- **Exchanging `α` and `β` does not change curve homology.** Reading `1`-cycles in the exchanged
diagram (`Prod.swap`) identifies the group of a diagram in which the classes `ε` live with
that of the diagram with `α` and `β` exchanged. -/
noncomputable def swapCurveHomologyEquiv : H.CurveHomology ≃+ H.swap.CurveHomology :=
  AddEquiv.ofBijective
    (CurveHomology.map H H.swap
      (AddEquiv.prodComm (M := Point → ℤ) (N := Point → ℤ)).toAddMonoidHom
      (fun _ hc => by simpa using swap_mem_arcCycles_swap_iff.mpr hc)
      (fun _ hc => by simpa using swap_mem_arcRelations_swap_iff.mpr hc))
    ⟨CurveHomology.map_injective _ _ _ _ _ fun _ _ h =>
      swap_mem_arcRelations_swap_iff.mp (by simpa using h),
    fun a => by
      obtain ⟨e, rfl⟩ := CurveHomology.mk_surjective _ a
      -- Exchanging twice is the identity, so `e` is the reading of the exchanged cycle.
      have he : e.val.swap.swap ∈ H.swap.arcCycles := by
        simp
      refine ⟨CurveHomology.mk H ⟨_, swap_mem_arcCycles_swap_iff.mp he⟩, ?_⟩
      rw [CurveHomology.map_mk]
      exact congrArg (CurveHomology.mk H.swap) (Subtype.ext (by simp))⟩

/-- The identification sends the class of a cycle to the class of the same cycle read in the
exchanged diagram. -/
@[simp]
theorem swapCurveHomologyEquiv_mk (c : H.arcCycles) :
    H.swapCurveHomologyEquiv (CurveHomology.mk H c) =
      CurveHomology.mk H.swap
        ⟨c.val.swap, swap_mem_arcCycles_swap_iff.mpr c.property⟩ :=
  CurveHomology.map_mk _ _ _ _ _ c

/-- The inverse identification sends the class of a cycle of the exchanged diagram to the class
of the same cycle read in the original one. -/
@[simp]
theorem swapCurveHomologyEquiv_symm_mk (e : H.swap.arcCycles) :
    H.swapCurveHomologyEquiv.symm (CurveHomology.mk H.swap e) =
      CurveHomology.mk H ⟨e.val.swap, swap_mem_arcCycles_swap_iff.mp (by simp)⟩ := by
  rw [AddEquiv.symm_apply_eq, swapCurveHomologyEquiv_mk]
  exact congrArg (CurveHomology.mk H.swap) (Subtype.ext (by simp))

variable {H} in
/-- **Connecting chains of the exchanged diagram.** If `c` connects `x` to `y`, running from `x`
to `y` along `α` and back along `β`, then the reversed chain read in the exchanged diagram runs
from `x` to `y` along the old `β`-curves and back along the old `α`-curves, so it connects `x` to
`y` in the exchanged diagram. -/
theorem IsConnectingChain.swap {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) :
    H.swap.IsConnectingChain (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y)
      (-c).swap := by
  obtain ⟨hα, hβ⟩ := isConnectingChain_iff.mp hc
  rw [isConnectingChain_iff]
  simp [hα, hβ]

/-- **Exchanging `α` and `β` reverses the classes `ε`**: the class `ε(x, y)` of the exchanged
diagram is the image of `ε(y, x) = -ε(x, y)`. -/
@[simp]
theorem epsilon_swapGeneratorEquiv (x y : H.Generator) :
    H.swap.epsilon (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) =
      H.swapCurveHomologyEquiv (H.epsilon y x) := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.swap.epsilon_eq, hc.neg.epsilon_eq, swapCurveHomologyEquiv_mk]

end CurveHomology

section EpsilonClass

/-- Exchanging `α` and `β` does not change the `ε`-classes: two generators lie in the same class
of the exchanged diagram exactly when they lie in the same class of the original one. -/
@[simp]
theorem epsilonClass_swapGeneratorEquiv_eq_iff {x y : H.Generator} :
    H.swap.epsilonClass (H.swapGeneratorEquiv x) = H.swap.epsilonClass (H.swapGeneratorEquiv y) ↔
      H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_eq_epsilonClass_iff, epsilonClass_eq_epsilonClass_iff,
    epsilon_swapGeneratorEquiv, AddEquivClass.map_eq_zero_iff, ← neg_epsilon, neg_eq_zero]

/-- The identification of the `ε`-classes of a diagram with those of the diagram with `α` and `β`
exchanged, sending the class of `x` to the class of the same generator of the exchanged
diagram. -/
noncomputable def swapEpsilonClassEquiv : H.EpsilonClass ≃ H.swap.EpsilonClass :=
  EpsilonClass.equivOfSurjective H.swapGeneratorEquiv
    (fun _ _ => H.epsilonClass_swapGeneratorEquiv_eq_iff)
    ((epsilonClass_surjective _).comp H.swapGeneratorEquiv.surjective)

/-- The identification sends the class of `x` to the class of the same generator of the
exchanged diagram. -/
@[simp]
theorem swapEpsilonClassEquiv_epsilonClass (x : H.Generator) :
    H.swapEpsilonClassEquiv (H.epsilonClass x) =
      H.swap.epsilonClass (H.swapGeneratorEquiv x) :=
  EpsilonClass.equivOfSurjective_epsilonClass _ _ _ x

/-- **Exchanging `α` and `β` reverses the differences of `ε`-classes**: the difference `ε(c, d)`
of the images of two `ε`-classes is the image of their difference `ε(d, c)` in the other order. -/
@[simp]
theorem EpsilonClass.epsilon_swapEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon H.swap (H.swapEpsilonClassEquiv c) (H.swapEpsilonClassEquiv d) =
      H.swapCurveHomologyEquiv (EpsilonClass.epsilon H d c) := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y => simp

end EpsilonClass

end HeegaardRegionSystem

end TauCeti
