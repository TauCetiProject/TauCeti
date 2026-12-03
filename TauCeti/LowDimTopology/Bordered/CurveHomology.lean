/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.LowDimTopology.Bordered.Domain
import Mathlib.Tactic.Abel

/-!
# The class `ε(x, y)` of a pair of generators of a bordered Heegaard diagram

Let `H` be a bordered Heegaard diagram of a bordered `3`-manifold `Y`, with generators `x`, `y`.
As for closed diagrams, Lipshitz, Ozsváth and Thurston attach to them a class `ε(x, y)`: join the
points of `x` to those of `y` by paths in the `α`-curves, join the points of `y` back to those of
`x` by paths in the `β`-circles, and take the class of the resulting `1`-chain. Unlike in a closed
diagram, `x` and `y` may occupy different `α`-arcs, so the paths along the `α`-arcs are allowed to
run into the boundary `∂Σ`: the chain is a relative cycle of `(Σ, ∂Σ)`, and its class lives in
`H₁(Σ, ∂Σ) / ⟨[αᵢ], [βⱼ]⟩`, where the `α`-arcs are among the relations. The class vanishes
exactly when some domain connects `x` to `y`, so it sorts the generators into the classes that
underlie the spin^c decomposition of the bordered invariants and on which their gradings are
defined.

This file develops `ε` for the incidence data `TauCeti.BorderedHeegaardRegionSystem`. A `1`-chain
on `α ∪ β` is a pair of integer functions: a coefficient on the `α`-segment starting at each node
of `Point ⊕ Arc`, the boundary nodes `Sum.inr a` included, and one on the `β`-segment starting at
each intersection point. It is a relative cycle when its boundary vanishes at every intersection
point; nothing is asked at the boundary nodes. The class `ε(x, y)` lives in
`TauCeti.BorderedHeegaardRegionSystem.CurveHomology`, the group of relative cycles modulo the
`α`- and `β`-parts of the boundaries of domains and the chains supported on whole curves: whole
`α`-arcs, `α`-circles and `β`-circles. The part `∂^∂ D` of the boundary of a domain along `∂Σ` is
not recorded, as for relative cycles. For the incidence data of an actual bordered diagram in
which every `α`-circle and every `β`-circle meets the other family of curves, the group is the
image of the relative cycles of `α ∪ β` in `H₁(Σ, ∂Σ) / ⟨[αᵢ], [βⱼ]⟩`; that identification, and
its comparison with the homology of `Y`, are geometric and are not formalized here.

The construction adapts the closed-diagram formalization: the chains, `CurveHomology` and `ε`
follow `TauCeti.LowDimTopology.Heegaard.CurveHomology`, and the `ε`-classes follow
`TauCeti.LowDimTopology.Heegaard.Summand`.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.arcBoundary`: the boundary at the intersection points of a
  `1`-chain on `α ∪ β`.
* `TauCeti.BorderedHeegaardRegionSystem.domainBoundary`: the `α`- and `β`-parts of the boundary of
  a domain, as a `1`-chain.
* `TauCeti.BorderedHeegaardRegionSystem.arcCycles`: the relative `1`-cycles of `α ∪ β`.
* `TauCeti.BorderedHeegaardRegionSystem.curveCycles`: the `1`-chains supported on whole curves.
* `TauCeti.BorderedHeegaardRegionSystem.arcRelations`: boundaries of domains plus whole curves.
* `TauCeti.BorderedHeegaardRegionSystem.CurveHomology`: the relative cycles modulo
  `arcRelations`, with its class map `CurveHomology.mk` and universal property
  `CurveHomology.lift`.
* `TauCeti.BorderedHeegaardRegionSystem.IsConnectingChain`: a `1`-chain made of paths from `x` to
  `y` along `α` and from `y` to `x` along `β`.
* `TauCeti.BorderedHeegaardRegionSystem.epsilon`: the class `ε(x, y)`.
* `TauCeti.BorderedHeegaardRegionSystem.EpsilonClass`: the classes of generators under
  `ε(x, y) = 0`, with the class `epsilonClass x` of a generator.
* `TauCeti.BorderedHeegaardRegionSystem.EpsilonClass.lift`: a function on generators that is
  constant on `ε`-classes, as a function on classes.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.exists_isConnectingChain`: any two generators, even with
  different occupancies, are joined by a connecting chain.
* `TauCeti.BorderedHeegaardRegionSystem.IsConnectingChain.epsilon_eq`: `ε(x, y)` is the class of
  every connecting chain.
* `TauCeti.BorderedHeegaardRegionSystem.epsilon_add_epsilon`: `ε(x, y) + ε(y, w) = ε(x, w)`.
* `TauCeti.BorderedHeegaardRegionSystem.epsilon_eq_zero_iff`: `ε(x, y) = 0` exactly when some
  domain connects `x` to `y`, and
  `TauCeti.BorderedHeegaardRegionSystem.epsilon_eq_zero_iff_exists_basepoint_eq`: exactly when
  some domain of any prescribed basepoint multiplicity does.
* `TauCeti.BorderedHeegaardRegionSystem.epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween`:
  two generators lie in the same `ε`-class exactly when some domain connects them.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 4:
  the homology classes `π₂(x, y)` of bordered diagrams, the class `ε(x, y)` and the spin^c
  structures of generators.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4: Definition 2.11 of `ε(x, y)`
  and Proposition 2.15 for closed diagrams, whose combinatorial form is
  `TauCeti.LowDimTopology.Heegaard.CurveHomology`.
-/

public section

open Finset

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)

section Chains

/-- The boundary at the intersection points of a `1`-chain on `α ∪ β`, given by its `α`-part on
the segments starting at the nodes of `Point ⊕ Arc` and its `β`-part. The boundary at the boundary
nodes is not recorded: the chains are relative to `∂Σ`. -/
def arcBoundary : (Point ⊕ Arc → ℤ) × (Point → ℤ) →+ (Point → ℤ) where
  toFun c q := H.alphaArcBoundary c.1 (.inl q) + H.betaArcBoundary c.2 q
  map_zero' := by ext; simp
  map_add' c d := by
    ext q
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
    abel

@[simp]
theorem arcBoundary_apply (c : (Point ⊕ Arc → ℤ) × (Point → ℤ)) (q : Point) :
    H.arcBoundary c q = H.alphaArcBoundary c.1 (.inl q) + H.betaArcBoundary c.2 q :=
  (rfl)

/-- The `α`- and `β`-parts `∂D ∩ α` and `∂D ∩ β` of the boundary of a domain, as a `1`-chain on
`α ∪ β`. The part `∂^∂ D` along the boundary is dropped, as for a relative chain. -/
def domainBoundary : (Region → ℤ) →+ (Point ⊕ Arc → ℤ) × (Point → ℤ) :=
  H.alphaBoundary.prod H.betaBoundary

@[simp]
theorem domainBoundary_apply (D : Region → ℤ) :
    H.domainBoundary D = (H.alphaBoundary D, H.betaBoundary D) :=
  (rfl)

/-- The boundary of a domain is a relative cycle. -/
theorem arcBoundary_domainBoundary (D : Region → ℤ) : H.arcBoundary (H.domainBoundary D) = 0 :=
  funext <| H.boundary_boundary_eq_zero D

/-- The relative `1`-cycles of `α ∪ β`: the chains whose boundary vanishes at every intersection
point. -/
def arcCycles : AddSubgroup ((Point ⊕ Arc → ℤ) × (Point → ℤ)) :=
  H.arcBoundary.ker

variable {H} in
@[simp]
theorem mem_arcCycles_iff {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)} :
    c ∈ H.arcCycles ↔ ∀ q, H.alphaArcBoundary c.1 (.inl q) + H.betaArcBoundary c.2 q = 0 := by
  simp [arcCycles, funext_iff]

/-- The `1`-chains that are combinations of whole curves, that is, whose `α`- and `β`-parts are
both cycles: on each `α`-arc the coefficient is constant, from boundary to boundary. -/
def curveCycles : AddSubgroup ((Point ⊕ Arc → ℤ) × (Point → ℤ)) :=
  H.alphaArcBoundary.ker.prod H.betaArcBoundary.ker

variable {H} in
/-- A `1`-chain is a combination of whole curves exactly when its `α`- and `β`-parts are
cycles. -/
@[simp]
theorem mem_curveCycles_iff {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)} :
    c ∈ H.curveCycles ↔ H.alphaArcBoundary c.1 = 0 ∧ H.betaArcBoundary c.2 = 0 :=
  Iff.rfl

variable {H} in
/-- A `1`-chain is a combination of whole curves exactly when its `α`-part is constant along each
`α`-arc and each `α`-circle and its `β`-part is constant along each `β`-circle. -/
theorem mem_curveCycles_iff_exists {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)} :
    c ∈ H.curveCycles ↔ (∃ a : Arc ⊕ AlphaCircle → ℤ, ∀ v, c.1 v = a (H.alphaCurve v)) ∧
      ∃ b : Fin g → ℤ, ∀ p, c.2 p = b (H.beta p) := by
  rw [mem_curveCycles_iff, alphaArcBoundary_eq_zero_iff, betaArcBoundary_eq_zero_iff]

/-- The relations defining `CurveHomology`: boundaries of domains plus combinations of whole
curves. -/
def arcRelations : AddSubgroup ((Point ⊕ Arc → ℤ) × (Point → ℤ)) :=
  H.domainBoundary.range ⊔ H.curveCycles

variable {H} in
/-- A `1`-chain is a relation exactly when it differs from the boundary of some domain by a
combination of whole curves. -/
theorem mem_arcRelations_iff {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)} :
    c ∈ H.arcRelations ↔ ∃ D, c - H.domainBoundary D ∈ H.curveCycles := by
  simp only [arcRelations, AddSubgroup.mem_sup, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨D, rfl⟩, e, he, rfl⟩
    exact ⟨D, by simpa using he⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, ⟨D, rfl⟩, _, hD, add_sub_cancel _ _⟩

/-- The boundary of a domain is a relation. -/
theorem domainBoundary_mem_arcRelations (D : Region → ℤ) :
    H.domainBoundary D ∈ H.arcRelations :=
  AddSubgroup.mem_sup_left ⟨D, rfl⟩

/-- Combinations of whole curves are relations. -/
theorem curveCycles_le_arcRelations : H.curveCycles ≤ H.arcRelations :=
  le_sup_right

/-- Every relation is a relative cycle. -/
theorem arcRelations_le_arcCycles : H.arcRelations ≤ H.arcCycles := by
  refine sup_le ?_ fun c hc => ?_
  · rintro _ ⟨D, rfl⟩
    exact H.arcBoundary_domainBoundary D
  · rw [mem_curveCycles_iff] at hc
    rw [mem_arcCycles_iff]
    intro q
    rw [hc.1, hc.2, Pi.zero_apply, Pi.zero_apply, add_zero]

end Chains

section CurveHomology

/-- The relative `1`-cycles of `α ∪ β` modulo boundaries of domains and combinations of whole
curves: the group in which the classes `ε(x, y)` live. For the incidence data of an actual
bordered diagram whose circles all meet the other family of curves, it is the image of the
relative cycles of `α ∪ β` in `H₁(Σ, ∂Σ) / ⟨[αᵢ], [βⱼ]⟩`. -/
def CurveHomology : Type (max w u) :=
  H.arcCycles ⧸ H.arcRelations.addSubgroupOf H.arcCycles

instance : AddCommGroup H.CurveHomology :=
  inferInstanceAs (AddCommGroup (H.arcCycles ⧸ H.arcRelations.addSubgroupOf H.arcCycles))

/-- The class of a relative `1`-cycle of `α ∪ β` in `CurveHomology`. -/
def CurveHomology.mk : H.arcCycles →+ H.CurveHomology :=
  QuotientAddGroup.mk' _

/-- Every element of `CurveHomology` is the class of a relative cycle. -/
theorem CurveHomology.mk_surjective : Function.Surjective (CurveHomology.mk H) :=
  QuotientAddGroup.mk'_surjective _

/-- A relative cycle has class zero exactly when it is a relation. -/
@[simp]
theorem CurveHomology.mk_eq_zero_iff {c : H.arcCycles} :
    CurveHomology.mk H c = 0 ↔ (c : (Point ⊕ Arc → ℤ) × (Point → ℤ)) ∈ H.arcRelations :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- Two relative cycles have the same class exactly when they differ by a relation. -/
@[simp]
theorem CurveHomology.mk_eq_mk_iff {c d : H.arcCycles} :
    CurveHomology.mk H c = CurveHomology.mk H d ↔
      (c - d : (Point ⊕ Arc → ℤ) × (Point → ℤ)) ∈ H.arcRelations := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Two additive homomorphisms out of `CurveHomology` agree once they agree on classes of
relative cycles. -/
@[ext]
theorem CurveHomology.hom_ext {A : Type*} [AddMonoid A] {f f' : H.CurveHomology →+ A}
    (h : f.comp (CurveHomology.mk H) = f'.comp (CurveHomology.mk H)) : f = f' :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- An additive homomorphism on relative `1`-cycles that vanishes on the relations descends to
`CurveHomology`. -/
def CurveHomology.lift {A : Type*} [AddMonoid A] (f : H.arcCycles →+ A)
    (hf : ∀ c : H.arcCycles, (c : (Point ⊕ Arc → ℤ) × (Point → ℤ)) ∈ H.arcRelations → f c = 0) :
    H.CurveHomology →+ A :=
  QuotientAddGroup.lift _ f fun c hc => hf c (AddSubgroup.mem_addSubgroupOf.mp hc)

@[simp]
theorem CurveHomology.lift_mk {A : Type*} [AddMonoid A] (f : H.arcCycles →+ A)
    (hf : ∀ c : H.arcCycles, (c : (Point ⊕ Arc → ℤ) × (Point → ℤ)) ∈ H.arcRelations → f c = 0)
    (c : H.arcCycles) : CurveHomology.lift H f hf (CurveHomology.mk H c) = f c :=
  (rfl)

end CurveHomology

section ConnectingChain

variable {H}

/-- `c` connects the generator `x` to the generator `y`: at every intersection point the boundary
of its `α`-part is `y - x` and that of its `β`-part is `x - y`. Concretely, `c` runs from the
points of `x` to those of `y` along the `α`-curves, possibly through the boundary along the
`α`-arcs, and back along the `β`-circles. Nothing is asked at the boundary nodes, as for the
domains of `TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween`. -/
def IsConnectingChain (x y : H.Generator) (c : (Point ⊕ Arc → ℤ) × (Point → ℤ)) : Prop :=
  (∀ q, H.alphaArcBoundary c.1 (.inl q) = H.generatorChain y q - H.generatorChain x q) ∧
    H.betaArcBoundary c.2 = H.generatorChain x - H.generatorChain y

/-- Unfolding `IsConnectingChain` into its two boundary conditions. -/
@[simp]
theorem isConnectingChain_iff {x y : H.Generator} {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)} :
    H.IsConnectingChain x y c ↔
      (∀ q, H.alphaArcBoundary c.1 (.inl q) = H.generatorChain y q - H.generatorChain x q) ∧
        H.betaArcBoundary c.2 = H.generatorChain x - H.generatorChain y :=
  Iff.rfl

/-- The boundary of a domain connects `x` to `y` exactly when the domain does. -/
theorem isConnectingChain_domainBoundary_iff {x y : H.Generator} {D : Region → ℤ} :
    H.IsConnectingChain x y (H.domainBoundary D) ↔ H.IsDomainBetween x y D := by
  rw [isConnectingChain_iff, isDomainBetween_iff, domainBoundary_apply]

/-- The `α`- and `β`-parts of the boundary of a domain from `x` to `y` connect `x` to `y`. -/
theorem IsDomainBetween.isConnectingChain {x y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) : H.IsConnectingChain x y (H.domainBoundary D) :=
  isConnectingChain_domainBoundary_iff.mpr hD

/-- The chains connecting a generator to itself are the combinations of whole curves. -/
theorem isConnectingChain_self_iff [Finite Point] {x : H.Generator}
    {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)} : H.IsConnectingChain x x c ↔ c ∈ H.curveCycles := by
  simp [mem_curveCycles_iff, H.alphaArcBoundary_eq_zero_iff_forall_inl]

namespace IsConnectingChain

variable {x y w : H.Generator} {c d : (Point ⊕ Arc → ℤ) × (Point → ℤ)}

/-- A connecting chain is a relative cycle. -/
theorem mem_arcCycles (hc : H.IsConnectingChain x y c) : c ∈ H.arcCycles := by
  rw [mem_arcCycles_iff]
  intro q
  rw [hc.1 q, hc.2, Pi.sub_apply]
  abel

/-- Concatenating a chain from `x` to `y` with one from `y` to `w` gives a chain from `x` to
`w`. -/
theorem add (hc : H.IsConnectingChain x y c) (hd : H.IsConnectingChain y w d) :
    H.IsConnectingChain x w (c + d) := by
  refine ⟨fun q => ?_, ?_⟩
  · simp only [Prod.fst_add, map_add, Pi.add_apply, hc.1, hd.1]
    abel
  · simp only [Prod.snd_add, map_add, hc.2, hd.2]
    abel

/-- Reversing a chain from `x` to `y` gives a chain from `y` to `x`. -/
theorem neg (hc : H.IsConnectingChain x y c) : H.IsConnectingChain y x (-c) := by
  refine ⟨fun q => ?_, ?_⟩
  · simp only [Prod.fst_neg, map_neg, Pi.neg_apply, hc.1, neg_sub]
  · simp only [Prod.snd_neg, map_neg, hc.2, neg_sub]

/-- Two chains connecting `x` to `y` differ by a combination of whole curves. -/
theorem sub_mem_curveCycles [Finite Point] (hc : H.IsConnectingChain x y c)
    (hd : H.IsConnectingChain x y d) : c - d ∈ H.curveCycles := by
  rw [mem_curveCycles_iff, H.alphaArcBoundary_eq_zero_iff_forall_inl]
  refine ⟨fun q => ?_, ?_⟩
  · rw [Prod.fst_sub, map_sub, Pi.sub_apply, hc.1, hd.1, sub_self]
  · rw [Prod.snd_sub, map_sub, hc.2, hd.2, sub_self]

end IsConnectingChain

variable [Finite Point]

/-- **Any two generators are connected by a chain**, even when they occupy different `α`-arcs:
the `α`-part may run from a point on an arc to the boundary, or from the boundary to a point. -/
theorem exists_isConnectingChain (x y : H.Generator) : ∃ c, H.IsConnectingChain x y c := by
  classical
  have := Fintype.ofFinite Point
  have : Finite Arc := Finite.of_injective _ (H.arcEnd.injective.comp Sum.inl_injective)
  have := Fintype.ofFinite Arc
  -- The `α`-part has boundary `y - x` at the points and the balancing occupancy difference at the
  -- boundary node of each arc, so that its total along every `α`-curve vanishes.
  set bα : Point ⊕ Arc → ℤ := Sum.elim (H.generatorChain y - H.generatorChain x)
    fun a => (if a ∈ H.occupied x then 1 else 0) - if a ∈ H.occupied y then 1 else 0
  obtain ⟨a, ha⟩ := (H.alphaNext.exists_comp_symm_sub_eq_iff_forall_sum_eq_zero
    H.alphaNext_isCycleOn_alphaCurve bα).mpr fun C => by
      rw [sum_filter, Fintype.sum_sum_type]
      simp only [alphaCurve_inl, alphaCurve_inr, bα, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply]
      rw [← sum_filter, sum_sub_distrib, ← StrandGradingGroup.pushBoundary_apply,
        ← StrandGradingGroup.pushBoundary_apply]
      rcases C with a₀ | c₀
      · simp only [Sum.inl.injEq, sum_ite_eq', mem_univ, ↓reduceIte,
          H.pushBoundary_alpha_generatorChain_inl]
        abel
      · simp [H.pushBoundary_alpha_generatorChain_inr]
  obtain ⟨b, hb⟩ := (H.betaNext.exists_comp_symm_sub_eq_iff_forall_sum_eq_zero H.betaNext_isCycleOn
    (H.generatorChain x - H.generatorChain y)).mpr fun j => by
      rw [← StrandGradingGroup.pushBoundary_apply, map_sub, Pi.sub_apply,
        H.pushBoundary_beta_generatorChain, H.pushBoundary_beta_generatorChain, sub_self]
  exact ⟨(a, b), fun q => by simpa [bα] using ha (.inl q), funext fun q => by simpa using hb q⟩

end ConnectingChain

section Epsilon

variable [Finite Point]

/-- The class `ε(x, y)` of a pair of generators of a bordered diagram: the class in
`CurveHomology` of any chain connecting `x` to `y` (see `IsConnectingChain.epsilon_eq`). -/
noncomputable def epsilon (x y : H.Generator) : H.CurveHomology :=
  CurveHomology.mk H ⟨_, (H.exists_isConnectingChain x y).choose_spec.mem_arcCycles⟩

variable {H} {x y w : H.Generator}

/-- `ε(x, y)` is the class of every chain connecting `x` to `y`. -/
theorem IsConnectingChain.epsilon_eq {c : (Point ⊕ Arc → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) : H.epsilon x y = CurveHomology.mk H ⟨c, hc.mem_arcCycles⟩ :=
  (CurveHomology.mk_eq_mk_iff H).mpr <| H.curveCycles_le_arcRelations <|
    (H.exists_isConnectingChain x y).choose_spec.sub_mem_curveCycles hc

/-- `ε(x, x) = 0`. -/
@[simp]
theorem epsilon_self (x : H.Generator) : H.epsilon x x = 0 := by
  rw [(isConnectingChain_self_iff.mpr (zero_mem H.curveCycles)).epsilon_eq,
    CurveHomology.mk_eq_zero_iff]
  exact zero_mem _

/-- The classes `ε` are additive along a chain of generators: `ε(x, y) + ε(y, w) = ε(x, w)`. -/
@[simp]
theorem epsilon_add_epsilon (x y w : H.Generator) :
    H.epsilon x y + H.epsilon y w = H.epsilon x w := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  obtain ⟨d, hd⟩ := H.exists_isConnectingChain y w
  rw [hc.epsilon_eq, hd.epsilon_eq, (hc.add hd).epsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Exchanging the generators negates `ε`: `-ε(x, y) = ε(y, x)`. -/
@[simp]
theorem neg_epsilon (x y : H.Generator) : -H.epsilon x y = H.epsilon y x :=
  neg_eq_of_add_eq_zero_right (by rw [epsilon_add_epsilon, epsilon_self])

/-- **`ε(x, y)` vanishes exactly when some domain connects `x` to `y`.** -/
@[simp]
theorem epsilon_eq_zero_iff : H.epsilon x y = 0 ↔ ∃ D, H.IsDomainBetween x y D := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  rw [hc.epsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ⟨fun h => ?_, fun h => hc.sub_mem_curveCycles h.isConnectingChain⟩
  rw [mem_curveCycles_iff] at h
  have h_alpha : H.alphaArcBoundary c.1 = H.alphaArcBoundary (H.domainBoundary D).1 :=
    sub_eq_zero.mp (by simpa only [Prod.fst_sub, map_sub] using h.1)
  have h_beta : H.betaArcBoundary c.2 = H.betaArcBoundary (H.domainBoundary D).2 :=
    sub_eq_zero.mp (by simpa only [Prod.snd_sub, map_sub] using h.2)
  apply isConnectingChain_domainBoundary_iff.mp
  exact ⟨fun q => (congrFun h_alpha (.inl q)).symm.trans (hc.1 q), h_beta.symm.trans hc.2⟩

/-- If a domain connects `x` to `y`, then `ε(x, y) = 0`. -/
theorem IsDomainBetween.epsilon_eq_zero {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    H.epsilon x y = 0 :=
  epsilon_eq_zero_iff.mpr ⟨D, hD⟩

/-- `ε(x, y)` vanishes exactly when some domain with any prescribed basepoint multiplicity `m`
connects `x` to `y`: adding a multiple of the whole surface changes the basepoint multiplicity
of a domain without changing its boundary. -/
theorem epsilon_eq_zero_iff_exists_basepoint_eq (m : ℤ) :
    H.epsilon x y = 0 ↔ ∃ D, H.IsDomainBetween x y D ∧ D (H.borderRegion 0) = m := by
  refine ⟨fun h => ?_, fun ⟨D, hD, _⟩ => hD.epsilon_eq_zero⟩
  obtain ⟨D, hD⟩ := epsilon_eq_zero_iff.mp h
  have hconst : H.IsDomainBetween y y ((m - D (H.borderRegion 0)) • 1) := by
    simp only [isDomainBetween_iff, map_zsmul, alphaBoundary_one, betaBoundary_one, smul_zero,
      map_zero, sub_self, Pi.zero_apply, implies_true, and_self]
  exact ⟨D + (m - D (H.borderRegion 0)) • 1, hD.add hconst, by simp⟩

end Epsilon

section EpsilonClass

variable [Finite Point]

/-- The relation `ε(x, y) = 0` on the generators of a bordered diagram. It is an equivalence
relation since `ε(x, x) = 0`, `ε(y, x) = -ε(x, y)` and `ε(x, y) + ε(y, w) = ε(x, w)`. -/
def epsilonSetoid : Setoid H.Generator where
  r x y := H.epsilon x y = 0
  iseqv :=
    { refl := H.epsilon_self
      symm := fun {x y} h => by rw [← neg_epsilon, h, neg_zero]
      trans := fun {x y w} h₁ h₂ => by rw [← H.epsilon_add_epsilon x y w, h₁, h₂, add_zero] }

/-- The **`ε`-classes** of generators of a bordered diagram: the classes of the relation
`ε(x, y) = 0`, that is, of generators connected by a domain. On an actual bordered diagram these
are the spin^c structures represented by generators. -/
def EpsilonClass : Type w :=
  Quotient H.epsilonSetoid

/-- The `ε`-class of a generator. -/
def epsilonClass (x : H.Generator) : H.EpsilonClass :=
  Quotient.mk H.epsilonSetoid x

variable {H} in
/-- The relation of `epsilonSetoid` is `ε(x, y) = 0`. -/
theorem epsilonSetoid_apply {x y : H.Generator} : H.epsilonSetoid x y ↔ H.epsilon x y = 0 :=
  Iff.rfl

instance : Finite H.EpsilonClass :=
  inferInstanceAs (Finite (Quotient H.epsilonSetoid))

variable {H} {x y : H.Generator}

/-- Two generators lie in the same `ε`-class exactly when `ε(x, y) = 0`. -/
theorem epsilonClass_eq_epsilonClass_iff :
    H.epsilonClass x = H.epsilonClass y ↔ H.epsilon x y = 0 :=
  Quotient.eq

/-- Two generators lie in the same `ε`-class exactly when some domain connects them. -/
theorem epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween :
    H.epsilonClass x = H.epsilonClass y ↔ ∃ D, H.IsDomainBetween x y D := by
  rw [epsilonClass_eq_epsilonClass_iff, epsilon_eq_zero_iff]

/-- Generators joined by a domain lie in the same `ε`-class. -/
theorem IsDomainBetween.epsilonClass_eq {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff.mpr hD.epsilon_eq_zero

variable (H) in
/-- Every `ε`-class is the class of a generator. -/
theorem epsilonClass_surjective : Function.Surjective H.epsilonClass :=
  Quotient.mk_surjective

/-- Induction on `ε`-classes: a property of all classes of generators holds for all classes. -/
@[elab_as_elim]
theorem EpsilonClass.ind {motive : H.EpsilonClass → Prop} (h : ∀ x, motive (H.epsilonClass x))
    (c : H.EpsilonClass) : motive c :=
  Quotient.ind h c

/-- A function on generators that is constant on `ε`-classes descends to the `ε`-classes. -/
def EpsilonClass.lift {β : Sort*} (f : H.Generator → β)
    (hf : ∀ x y, H.epsilonClass x = H.epsilonClass y → f x = f y) : H.EpsilonClass → β :=
  Quotient.lift f fun x y h => hf x y (Quotient.sound h)

/-- The descended function takes the value `f x` on the class of `x`. -/
@[simp]
theorem EpsilonClass.lift_epsilonClass {β : Sort*} (f : H.Generator → β)
    (hf : ∀ x y, H.epsilonClass x = H.epsilonClass y → f x = f y) (x : H.Generator) :
    EpsilonClass.lift f hf (H.epsilonClass x) = f x :=
  (rfl)

end EpsilonClass

end BorderedHeegaardRegionSystem

end TauCeti
