/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Nice

/-!
# Exchanging the roles of the `α`- and `β`-curves

A pointed Heegaard diagram `(Σ, α, β, z)` of `Y` gives the diagram `(Σ, β, α, z)` with the roles
of the two sets of attaching curves exchanged, a diagram of `-Y`. This file performs the exchange
on the incidence data `TauCeti.HeegaardRegionSystem` (`TauCeti.HeegaardRegionSystem.swap`): the
two curve labels of the intersection points, the two successor permutations and the region labels
along the two kinds of arcs are exchanged, and the regions and the basepoints are kept. The four
region labels at each crossing stay compatible
(`TauCeti.HeegaardRegionSystem.IsCrossingCompatible.swap`), with the two local orientations of the
crossing exchanged.

The exchange is an involution (`TauCeti.HeegaardRegionSystem.swap_swap`) and transports the theory
of domains:

* A generator is the same set of intersection points, read along the other curves
  (`TauCeti.HeegaardRegionSystem.swapGeneratorEquiv`), with the same `0`-chain.
* The `α`- and `β`-parts of the boundary of a domain are exchanged, so a domain connects `x` to
  `y` in the exchanged diagram exactly when it connects `y` to `x` in the original one
  (`TauCeti.HeegaardRegionSystem.isDomainBetween_swap`), and the periodic domains are the same
  (`TauCeti.HeegaardRegionSystem.periodicDomains_swap`).
* The point measures are the same, since the four corners at a crossing can be read along either
  curve (`TauCeti.HeegaardRegionSystem.pointMeasure_swap`), and so are the Euler measures and the
  Maslov indices (`TauCeti.HeegaardRegionSystem.maslovIndex_swap`).
* The regions have the same numbers of corners, so one diagram is nice exactly when the other one is
  (`TauCeti.HeegaardRegionSystem.isNice_swap`).

So every statement about the `α`-curves has a `β`-counterpart, obtained by applying it to the
exchanged diagram. For instance the components of `Σ - β` are the components of `Σ - α` of the
exchanged diagram.

## Main definitions

* `TauCeti.HeegaardRegionSystem.swap`: the diagram with the roles of the `α`- and `β`-curves
  exchanged.
* `TauCeti.HeegaardRegionSystem.swapGeneratorEquiv`: the generators of the two diagrams.

## Main results

* `TauCeti.HeegaardRegionSystem.isDomainBetween_swap`: the domains of the exchanged diagram are
  the reversed domains of the original one.
* `TauCeti.HeegaardRegionSystem.periodicDomains_swap`,
  `TauCeti.HeegaardRegionSystem.weaklyAdmissible_swap`: the periodic domains and weak
  admissibility are unchanged.
* `TauCeti.HeegaardRegionSystem.pointMeasure_swap`,
  `TauCeti.HeegaardRegionSystem.generatorPointMeasure_swap`,
  `TauCeti.HeegaardRegionSystem.eulerMeasure_swap`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_swap`: the point measures, the Euler measures and the
  Maslov indices are unchanged.
* `TauCeti.HeegaardRegionSystem.cornerCount_swap`, `TauCeti.HeegaardRegionSystem.isNice_swap`: the
  numbers of corners of the regions and niceness are unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §2 (the diagram `(Σ, β, α, z)`
  represents `-Y`).
-/

public section

namespace TauCeti

universe u v w

namespace HeegaardRegionSystem

section Crossing

variable {A B R : Type*} {aNext : Equiv.Perm A} {aLeft aRight : A → R} {bNext : Equiv.Perm B}
  {bLeft bRight : B → R} {a₀ : A} {b₀ : B}

/-- Crossing compatibility does not depend on which of the two curves is read first: exchanging
them exchanges the two local orientations of the crossing. -/
theorem IsCrossingCompatible.swap
    (h : IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight a₀ b₀) :
    IsCrossingCompatible bNext bLeft bRight aNext aLeft aRight b₀ a₀ := by
  rcases isCrossingCompatible_iff.1 h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · exact isCrossingCompatible_iff.2 (Or.inr ⟨h₂.symm, h₄.symm, h₁.symm, h₃.symm⟩)
  · exact isCrossingCompatible_iff.2 (Or.inl ⟨h₃.symm, h₁.symm, h₄.symm, h₂.symm⟩)

end Crossing

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- **The diagram `(Σ, β, α, z)`.** The region incidence data with the roles of the `α`- and
`β`-curves exchanged: the `β`-curves, with their successor permutation and the regions on the two
sides of their arcs, become the `α`-curves, and conversely. The regions and the basepoints are
unchanged. For a diagram of `Y` this is a diagram of `-Y`. -/
def swap : HeegaardRegionSystem n Point Region Basepoint where
  pointFintype := H.pointFintype
  alpha := H.beta
  beta := H.alpha
  alphaNext := H.betaNext
  alphaNext_isCycleOn := H.betaNext_isCycleOn
  betaNext := H.alphaNext
  betaNext_isCycleOn := H.alphaNext_isCycleOn
  alphaLeft := H.betaLeft
  alphaRight := H.betaRight
  betaLeft := H.alphaLeft
  betaRight := H.alphaRight
  regionNonempty := H.regionNonempty
  crossingCompatible p := (H.crossingCompatible p).swap
  regionCovered r := by
    rcases H.regionCovered r with ⟨p, hp⟩ | h
    · exact Or.inl ⟨p, by tauto⟩
    · exact Or.inr h
  basepoint := H.basepoint

@[simp]
theorem swap_alpha : H.swap.alpha = H.beta :=
  (rfl)

@[simp]
theorem swap_beta : H.swap.beta = H.alpha :=
  (rfl)

@[simp]
theorem swap_alphaNext : H.swap.alphaNext = H.betaNext :=
  (rfl)

@[simp]
theorem swap_betaNext : H.swap.betaNext = H.alphaNext :=
  (rfl)

@[simp]
theorem swap_alphaLeft : H.swap.alphaLeft = H.betaLeft :=
  (rfl)

@[simp]
theorem swap_alphaRight : H.swap.alphaRight = H.betaRight :=
  (rfl)

@[simp]
theorem swap_betaLeft : H.swap.betaLeft = H.alphaLeft :=
  (rfl)

@[simp]
theorem swap_betaRight : H.swap.betaRight = H.alphaRight :=
  (rfl)

@[simp]
theorem swap_basepoint : H.swap.basepoint = H.basepoint :=
  (rfl)

/-- Exchanging the curves twice gives back the original diagram. -/
@[simp]
theorem swap_swap : H.swap.swap = H :=
  (rfl)

/-! ### Generators -/

/-- **The generators of the exchanged diagram** are those of the original one: the same
intersection points, indexed by the `β`-curves of `H`, which are the `α`-curves of `H.swap`. -/
def swapGeneratorEquiv : H.Generator ≃ H.swap.Generator where
  toFun x := ⟨x.1.symm, fun j => ⟨x.2 (x.1.symm j), by simp [swap], by simp [swap]⟩⟩
  invFun y := ⟨y.1.symm, fun i => ⟨y.2 (y.1.symm i),
    (HeegaardIntersectionSystem.beta_coe _ y _).trans (Equiv.apply_symm_apply _ _),
    HeegaardIntersectionSystem.alpha_coe _ y _⟩⟩
  -- The point of a generator on its `α`-curve `i` is its point on its `β`-curve matched with `i`.
  left_inv x := HeegaardIntersectionSystem.Generator.ext _ fun i =>
    congrArg (fun j => (x.2 j : Point)) (x.1.symm_apply_apply i)
  right_inv y := HeegaardIntersectionSystem.Generator.ext _ fun j =>
    congrArg (fun i => (y.2 i : Point)) (y.1.symm_apply_apply j)

/-- The point of the exchanged generator on the `α`-curve `j` of `H.swap` is the point of `x` on
the `β`-curve `j` of `H`. -/
@[simp]
theorem coe_swapGeneratorEquiv_snd_apply (x : H.Generator) (j : Fin n) :
    ((H.swapGeneratorEquiv x).2 j : Point) = x.2 (x.1.symm j) :=
  (rfl)

@[simp]
theorem swapGeneratorEquiv_fst (x : H.Generator) : (H.swapGeneratorEquiv x).1 = x.1.symm :=
  (rfl)

/-- The point of the generator of `H` attached to a generator `y` of the exchanged diagram, on the
`α`-curve `i` of `H`, is the point of `y` on the `β`-curve `i` of `H.swap`. -/
@[simp]
theorem coe_swapGeneratorEquiv_symm_snd_apply (y : H.swap.Generator) (i : Fin n) :
    ((H.swapGeneratorEquiv.symm y).2 i : Point) = y.2 (y.1.symm i) :=
  (rfl)

@[simp]
theorem swapGeneratorEquiv_symm_fst (y : H.swap.Generator) :
    (H.swapGeneratorEquiv.symm y).1 = y.1.symm :=
  (rfl)

/-- The exchanged generator has the same `0`-chain. -/
@[simp]
theorem generatorChain_swapGeneratorEquiv (x : H.Generator) :
    H.swap.generatorChain (H.swapGeneratorEquiv x) = H.generatorChain x := by
  classical
  ext q
  simp only [HeegaardIntersectionSystem.generatorChain_apply,
    HeegaardIntersectionSystem.point_apply, coe_swapGeneratorEquiv_snd_apply, swap_alpha]
  -- The point of `x` on the `β`-curve of `q` is `q` exactly when the point of `x` on the
  -- `α`-curve of `q` is.
  by_cases hq : x.2 (H.alpha q) = q
  · have hβ : x.1.symm (H.beta q) = H.alpha q := by
      rw [Equiv.symm_apply_eq, ← HeegaardIntersectionSystem.beta_coe, hq]
    rw [hβ]
  · have hβ : (x.2 (x.1.symm (H.beta q)) : Point) ≠ q := fun h => hq (by
      rw [← h, HeegaardIntersectionSystem.alpha_coe])
    simp [hq, hβ]

/-! ### Boundaries and domains -/

/-- The `α`-part of the boundary of a domain in the exchanged diagram is its `β`-part in the
original one. -/
@[simp]
theorem alphaBoundary_swap : H.swap.alphaBoundary = H.betaBoundary :=
  AddMonoidHom.ext fun D => funext fun p => by simp

/-- The `β`-part of the boundary of a domain in the exchanged diagram is its `α`-part in the
original one. -/
@[simp]
theorem betaBoundary_swap : H.swap.betaBoundary = H.alphaBoundary :=
  AddMonoidHom.ext fun D => funext fun p => by simp

@[simp]
theorem alphaArcBoundary_swap : H.swap.alphaArcBoundary = H.betaArcBoundary :=
  AddMonoidHom.ext fun c => funext fun q => by simp

@[simp]
theorem betaArcBoundary_swap : H.swap.betaArcBoundary = H.alphaArcBoundary :=
  AddMonoidHom.ext fun c => funext fun q => by simp

/-- **Domains of the exchanged diagram.** A domain connects the generators `x` to `y` in the
exchanged diagram exactly when it connects `y` to `x` in the original one: the corner conditions on
the `α`- and on the `β`-part of its boundary are exchanged. -/
theorem isDomainBetween_swap {x y : H.Generator} {D : Region → ℤ} :
    H.swap.IsDomainBetween (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) D ↔
      H.IsDomainBetween y x D := by
  simp only [isDomainBetween_iff, alphaBoundary_swap, betaBoundary_swap, alphaArcBoundary_swap,
    betaArcBoundary_swap, generatorChain_swapGeneratorEquiv]
  exact and_comm

/-- The exchanged diagram has the same periodic domains. -/
@[simp]
theorem periodicDomains_swap : H.swap.periodicDomains = H.periodicDomains := by
  ext P
  simp only [mem_periodicDomains_iff, swap_basepoint, alphaBoundary_swap, betaBoundary_swap,
    alphaArcBoundary_swap, betaArcBoundary_swap]
  tauto

/-- The exchanged diagram is weakly admissible exactly when the original one is. -/
@[simp]
theorem weaklyAdmissible_swap : H.swap.WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp only [weaklyAdmissible_iff, periodicDomains_swap]

/-! ### Point measures and Maslov indices -/

/-- The exchanged diagram has the same point measures: the four corners at a crossing are the
regions on the two sides of the `α`-arcs and also those of the `β`-arcs there. -/
@[simp]
theorem pointMeasure_swap : H.swap.pointMeasure = H.pointMeasure :=
  AddMonoidHom.ext fun D => funext fun p => by
    rw [pointMeasure_apply, pointMeasure_apply_beta]
    simp

/-- The exchanged generator has the same point measures. -/
@[simp]
theorem generatorPointMeasure_swap (x : H.Generator) :
    H.swap.generatorPointMeasure (H.swapGeneratorEquiv x) = H.generatorPointMeasure x :=
  AddMonoidHom.ext fun D => by
    simp only [generatorPointMeasure_apply, pointMeasure_swap,
      HeegaardIntersectionSystem.point_apply, coe_swapGeneratorEquiv_snd_apply]
    exact Equiv.sum_comp x.1.symm fun i => H.pointMeasure D (x.2 i)

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- The exchanged diagram has the same Euler measures. -/
@[simp]
theorem eulerMeasure_swap (χ : Region → ℤ) : H.swap.eulerMeasure χ = H.eulerMeasure χ :=
  AddMonoidHom.ext fun D => by
    rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
      pointMeasure_swap]

omit [Fintype Region] in
/-- The regions of the exchanged diagram have the same numbers of corners. -/
@[simp]
theorem cornerCount_swap (r : Region) : H.swap.cornerCount r = H.cornerCount r := by
  have := H.finite_region
  have := Fintype.ofFinite Region
  have h := DFunLike.congr_fun (H.eulerMeasure_swap 0) (Pi.single r 1)
  rw [eulerMeasure_single, eulerMeasure_single] at h
  have h' : (H.swap.cornerCount r : ℚ) = H.cornerCount r := by linarith
  exact_mod_cast h'

omit [Fintype Region] in
/-- The exchanged diagram is nice exactly when the original one is. -/
@[simp]
theorem isNice_swap {χ : Region → ℤ} : H.swap.IsNice χ ↔ H.IsNice χ := by
  simp only [isNice_iff, swap_basepoint, cornerCount_swap]

/-- **The Maslov indices of the exchanged diagram.** At the exchanged generators, a domain has the
same Maslov index in the two diagrams. -/
@[simp]
theorem maslovIndex_swap (χ : Region → ℤ) (x y : H.Generator) :
    H.swap.maslovIndex χ (H.swapGeneratorEquiv x) (H.swapGeneratorEquiv y) =
      H.maslovIndex χ x y :=
  AddMonoidHom.ext fun D => by
    simp only [maslovIndex_apply, eulerMeasure_swap, generatorPointMeasure_swap]

end HeegaardRegionSystem

end TauCeti
