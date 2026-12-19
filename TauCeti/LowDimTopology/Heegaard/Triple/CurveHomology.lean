/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.LowDimTopology.Heegaard.Triple.Basic
import Mathlib.Tactic.Abel

/-!
# The class `ε(x, y, w)` of a triple of generators

Let `(Σ, α, β, γ, z)` be a pointed Heegaard triple diagram, with generators `x ∈ T_α ∩ T_β`,
`y ∈ T_β ∩ T_γ` and `w ∈ T_α ∩ T_γ`. Ozsváth and Szabó attach to them a class
`ε(x, y, w) ∈ H₁(X_{αβγ}; ℤ)`, where `X_{αβγ}` is the four-manifold of the triple: join the points
of `x` to those of `w` by paths in the `α`-curves, those of `w` to those of `y` by paths in the
`γ`-curves and those of `y` back to those of `x` by paths in the `β`-curves, and take the class of
the resulting loop in `H₁(Σ) / ⟨[α₁], …, [β₁], …, [γ₁], …⟩ ≅ H₁(X_{αβγ})`. Changing the paths
changes the loop by whole curves, so the class is well defined, and it vanishes exactly when
there is a Whitney triangle with corners `x`, `y` and `w` (Ozsváth–Szabó, Proposition 8.3). So `ε`
decides which triples of generators carry triangle classes, the classes from which the triangle
maps are counted and the reference classes of the absolute grading are chosen.

This file develops `ε` for the incidence data `TauCeti.HeegaardTripleRegionSystem`, as
`TauCeti.LowDimTopology.Heegaard.Curve.Homology` does for a pair of curve families. A `1`-chain on
`α ∪ β ∪ γ` is a triple of integer functions, recording the coefficients of the `α`-, `β`- and
`γ`-arcs starting at the intersection points (`TauCeti.HeegaardTripleRegionSystem.ArcChain`). The
class `ε(x, y, w)` lives in `TauCeti.HeegaardTripleRegionSystem.CurveHomology`, the group of
`1`-cycles of `α ∪ β ∪ γ` modulo boundaries of domains and the cycles supported on whole curves. For
the incidence data of an actual triple whose arcs cover `α ∪ β ∪ γ`, this is the image of
`H₁(α ∪ β ∪ γ)` in `H₁(Σ) / ⟨[αᵢ], [βⱼ], [γₖ]⟩ ≅ H₁(X_{αβγ})`; as for pairs, that identification is
geometric and is not formalized here.

A triangle domain is a domain whose boundary is a chain of this kind
(`TauCeti.HeegaardTripleRegionSystem.isTriangleChain_domainBoundary_iff`), and conversely a chain of
this kind is the boundary of a domain up to whole curves exactly when `ε(x, y, w) = 0`; the whole
curves can then be absorbed, because chains with the same corners differ by whole curves. The
same construction applied to chains along two of the three families gives the images in
`H₁(X_{αβγ})` of the classes `ε` of the three Heegaard diagrams `(α, β)`, `(β, γ)` and `(α, γ)` of
the triple, and changing one corner of a triangle changes `ε(x, y, w)` by the class of the
corresponding pair, as juxtaposing a disk with a triangle changes its corner.

## Main definitions

* `TauCeti.HeegaardTripleRegionSystem.ArcChain`: the `1`-chains on `α ∪ β ∪ γ`.
* `TauCeti.HeegaardTripleRegionSystem.arcBoundary`: the boundary of a `1`-chain.
* `TauCeti.HeegaardTripleRegionSystem.domainBoundary`: the boundary of a domain, as a `1`-chain.
* `TauCeti.HeegaardTripleRegionSystem.arcCycles`, `curveCycles` and `arcRelations`: the
  `1`-cycles, the combinations of whole curves, and the relations, boundaries of domains plus
  whole curves.
* `TauCeti.HeegaardTripleRegionSystem.CurveHomology`: the `1`-cycles modulo the relations.
* `TauCeti.HeegaardTripleRegionSystem.IsTriangleChain`: a `1`-chain running from `x` to `w` along
  `α`, from `w` to `y` along `γ` and from `y` to `x` along `β`.
* `TauCeti.HeegaardTripleRegionSystem.epsilon`: the class `ε(x, y, w)`.
* `TauCeti.HeegaardTripleRegionSystem.alphaBetaEpsilon`, `betaGammaEpsilon` and
  `alphaGammaEpsilon`: the classes of pairs of generators of the three Heegaard diagrams of the
  triple, in `CurveHomology`.

## Main results

* `TauCeti.HeegaardTripleRegionSystem.exists_isTriangleChain`: any three generators are the
  corners of a triangle chain.
* `TauCeti.HeegaardTripleRegionSystem.epsilon_eq_zero_iff`: `ε(x, y, w) = 0` exactly when some
  triangle domain has corners `x`, `y` and `w`.
* `TauCeti.HeegaardTripleRegionSystem.alphaBetaEpsilon_add_epsilon`,
  `TauCeti.HeegaardTripleRegionSystem.betaGammaEpsilon_add_epsilon` and
  `TauCeti.HeegaardTripleRegionSystem.epsilon_add_alphaGammaEpsilon`: changing a corner changes
  `ε(x, y, w)` by the class of the corresponding pair of generators.
* `TauCeti.HeegaardTripleRegionSystem.alphaBetaEpsilon_eq_zero_iff` and its two counterparts: the
  class of a pair vanishes exactly when some domain joins the pair up to whole curves of the third
  family.
* `TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.alphaBetaEpsilon_eq_zero` and its two
  counterparts: the class of a pair joined by a domain of its diagram vanishes.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.1: the class `ε(x, y, w)` and
  Proposition 8.3 (`π₂(x, y, w)` is nonempty exactly when `ε(x, y, w) = 0`); §2.4 for the class
  `ε(x, y)` of a pair.
-/

public section

namespace TauCeti

namespace HeegaardTripleRegionSystem

universe u₁ u₂ u₃ v w

variable {n : ℕ} {PointAB : Type u₁} {PointBC : Type u₂} {PointAC : Type u₃} {Region : Type v}
  {Basepoint : Type w}
  (T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint)

section Chains

variable (PointAB PointBC PointAC) in
/-- The `1`-chains on `α ∪ β ∪ γ`: an `α`-part, a `β`-part and a `γ`-part, each recording the
coefficient of the arc of its family starting at each point on that family. -/
abbrev ArcChain : Type (max u₁ u₂ u₃) :=
  (PointAB ⊕ PointAC → ℤ) × (PointAB ⊕ PointBC → ℤ) × (PointBC ⊕ PointAC → ℤ)

/-- The boundary of a `1`-chain on `α ∪ β ∪ γ`, as a `0`-chain on the points of `α ∩ β`, `β ∩ γ`
and `α ∩ γ`. At each point it adds the boundaries of the two families through it. -/
def arcBoundary :
    ArcChain PointAB PointBC PointAC →+ (PointAB → ℤ) × (PointBC → ℤ) × (PointAC → ℤ) where
  toFun c :=
    (fun p => T.alphaArcBoundary c.1 (.inl p) + T.betaArcBoundary c.2.1 (.inl p),
      fun p => T.betaArcBoundary c.2.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inl p),
      fun p => T.alphaArcBoundary c.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inr p))
  map_zero' := by ext <;> simp
  map_add' c d := by
    ext p <;> simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply] <;> abel

@[simp]
theorem arcBoundary_apply (c : ArcChain PointAB PointBC PointAC) :
    T.arcBoundary c =
      (fun p => T.alphaArcBoundary c.1 (.inl p) + T.betaArcBoundary c.2.1 (.inl p),
        fun p => T.betaArcBoundary c.2.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inl p),
        fun p => T.alphaArcBoundary c.1 (.inr p) + T.gammaArcBoundary c.2.2 (.inr p)) :=
  (rfl)

/-- The boundary of a domain as a `1`-chain on `α ∪ β ∪ γ`: its `α`-, `β`- and `γ`-parts. -/
def domainBoundary : (Region → ℤ) →+ ArcChain PointAB PointBC PointAC :=
  T.alphaBoundary.prod (T.betaBoundary.prod T.gammaBoundary)

@[simp]
theorem domainBoundary_apply (D : Region → ℤ) :
    T.domainBoundary D = (T.alphaBoundary D, T.betaBoundary D, T.gammaBoundary D) :=
  (rfl)

/-- The boundary of a domain is a cycle. -/
theorem arcBoundary_domainBoundary (D : Region → ℤ) : T.arcBoundary (T.domainBoundary D) = 0 := by
  ext p
  · exact T.boundary_boundary_alphaBeta_eq_zero D p
  · exact T.boundary_boundary_betaGamma_eq_zero D p
  · exact T.boundary_boundary_alphaGamma_eq_zero D p

/-- The `1`-cycles of `α ∪ β ∪ γ`. -/
def arcCycles : AddSubgroup (ArcChain PointAB PointBC PointAC) :=
  T.arcBoundary.ker

variable {T} in
@[simp]
theorem mem_arcCycles_iff {c : ArcChain PointAB PointBC PointAC} :
    c ∈ T.arcCycles ↔ T.arcBoundary c = 0 :=
  AddMonoidHom.mem_ker

/-- The `1`-chains that are combinations of whole `α`-, `β`- and `γ`-curves, that is, whose three
parts are all cycles. -/
def curveCycles : AddSubgroup (ArcChain PointAB PointBC PointAC) :=
  T.alphaArcBoundary.ker.prod (T.betaArcBoundary.ker.prod T.gammaArcBoundary.ker)

variable {T} in
/-- A `1`-chain is a combination of whole curves exactly when its three parts are cycles. -/
@[simp]
theorem mem_curveCycles_iff {c : ArcChain PointAB PointBC PointAC} :
    c ∈ T.curveCycles ↔ T.alphaArcBoundary c.1 = 0 ∧ T.betaArcBoundary c.2.1 = 0 ∧
      T.gammaArcBoundary c.2.2 = 0 :=
  Iff.rfl

/-- The relations defining `CurveHomology`: boundaries of domains plus combinations of whole
curves. -/
def arcRelations : AddSubgroup (ArcChain PointAB PointBC PointAC) :=
  T.domainBoundary.range ⊔ T.curveCycles

variable {T} in
/-- A `1`-chain is a relation exactly when it differs from the boundary of some domain by a
combination of whole curves. -/
theorem mem_arcRelations_iff {c : ArcChain PointAB PointBC PointAC} :
    c ∈ T.arcRelations ↔ ∃ D, c - T.domainBoundary D ∈ T.curveCycles := by
  simp only [arcRelations, AddSubgroup.mem_sup, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨D, rfl⟩, e, he, rfl⟩
    exact ⟨D, by simpa using he⟩
  · rintro ⟨D, hD⟩
    exact ⟨_, ⟨D, rfl⟩, _, hD, add_sub_cancel _ _⟩

/-- The boundary of a domain is a relation. -/
theorem domainBoundary_mem_arcRelations (D : Region → ℤ) :
    T.domainBoundary D ∈ T.arcRelations :=
  AddSubgroup.mem_sup_left ⟨D, rfl⟩

/-- Combinations of whole curves are relations. -/
theorem curveCycles_le_arcRelations : T.curveCycles ≤ T.arcRelations :=
  le_sup_right

/-- Every relation is a cycle. -/
theorem arcRelations_le_arcCycles : T.arcRelations ≤ T.arcCycles := by
  refine sup_le ?_ fun c hc => ?_
  · rintro _ ⟨D, rfl⟩
    exact T.arcBoundary_domainBoundary D
  · rw [mem_curveCycles_iff] at hc
    rw [mem_arcCycles_iff]
    ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero, add_zero]

end Chains

section CurveHomology

/-- The `1`-cycles of `α ∪ β ∪ γ` modulo boundaries of domains and combinations of whole curves.
For the incidence data of a pointed Heegaard triple diagram whose arcs cover `α ∪ β ∪ γ`, this is
the image of `H₁(α ∪ β ∪ γ)` in `H₁(Σ) / ⟨[αᵢ], [βⱼ], [γₖ]⟩ ≅ H₁(X_{αβγ}; ℤ)`, the group in which
the classes `ε(x, y, w)` live. -/
def CurveHomology : Type (max u₁ u₂ u₃) :=
  T.arcCycles ⧸ T.arcRelations.addSubgroupOf T.arcCycles

instance : AddCommGroup T.CurveHomology :=
  inferInstanceAs (AddCommGroup (T.arcCycles ⧸ T.arcRelations.addSubgroupOf T.arcCycles))

/-- The class of a `1`-cycle of `α ∪ β ∪ γ` in `CurveHomology`. -/
def CurveHomology.mk : T.arcCycles →+ T.CurveHomology :=
  QuotientAddGroup.mk' _

/-- Every element of `CurveHomology` is the class of a cycle. -/
theorem CurveHomology.mk_surjective : Function.Surjective (CurveHomology.mk T) :=
  QuotientAddGroup.mk'_surjective _

/-- A cycle has class zero exactly when it is a relation. -/
@[simp]
theorem CurveHomology.mk_eq_zero_iff {c : T.arcCycles} :
    CurveHomology.mk T c = 0 ↔ (c : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- Two cycles have the same class exactly when they differ by a relation. -/
@[simp]
theorem CurveHomology.mk_eq_mk_iff {c d : T.arcCycles} :
    CurveHomology.mk T c = CurveHomology.mk T d ↔
      (c - d : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Two additive homomorphisms out of `CurveHomology` agree once they agree on classes of
cycles. -/
@[ext]
theorem CurveHomology.hom_ext {A : Type*} [AddMonoid A] {f g : T.CurveHomology →+ A}
    (h : f.comp (CurveHomology.mk T) = g.comp (CurveHomology.mk T)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- An additive homomorphism on `1`-cycles that vanishes on the relations descends to
`CurveHomology`. -/
def CurveHomology.lift {A : Type*} [AddMonoid A] (f : T.arcCycles →+ A)
    (hf : ∀ c : T.arcCycles, (c : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations → f c = 0) :
    T.CurveHomology →+ A :=
  QuotientAddGroup.lift _ f fun c hc => hf c (AddSubgroup.mem_addSubgroupOf.mp hc)

@[simp]
theorem CurveHomology.lift_mk {A : Type*} [AddMonoid A] (f : T.arcCycles →+ A)
    (hf : ∀ c : T.arcCycles, (c : ArcChain PointAB PointBC PointAC) ∈ T.arcRelations → f c = 0)
    (c : T.arcCycles) : CurveHomology.lift T f hf (CurveHomology.mk T c) = f c :=
  (rfl)

end CurveHomology

section TriangleChain

variable {T}
variable {x x' : T.alphaBeta.Generator} {y y' : T.betaGamma.Generator}
  {w w' : T.alphaGamma.Generator} {c d : ArcChain PointAB PointBC PointAC}

/-- `c` is a triangle chain with corners `x`, `y` and `w`: the boundary of its `α`-part is `w - x`,
that of its `β`-part is `x - y` and that of its `γ`-part is `y - w`. Concretely, `c` runs from the
points of `x` to those of `w` along the `α`-curves, from those of `w` to those of `y` along the
`γ`-curves and from those of `y` back to those of `x` along the `β`-curves, like the boundary of a
triangle domain (`TauCeti.HeegaardTripleRegionSystem.isTriangleChain_domainBoundary_iff`). -/
def IsTriangleChain (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) (c : ArcChain PointAB PointBC PointAC) : Prop :=
  T.alphaArcBoundary c.1 =
      Sum.elim (-T.alphaBeta.generatorChain x) (T.alphaGamma.generatorChain w) ∧
    T.betaArcBoundary c.2.1 =
      Sum.elim (T.alphaBeta.generatorChain x) (-T.betaGamma.generatorChain y) ∧
    T.gammaArcBoundary c.2.2 =
      Sum.elim (T.betaGamma.generatorChain y) (-T.alphaGamma.generatorChain w)

/-- Unfolding `IsTriangleChain` into its three boundary conditions. -/
@[simp]
theorem isTriangleChain_iff :
    T.IsTriangleChain x y w c ↔
      T.alphaArcBoundary c.1 =
          Sum.elim (-T.alphaBeta.generatorChain x) (T.alphaGamma.generatorChain w) ∧
        T.betaArcBoundary c.2.1 =
          Sum.elim (T.alphaBeta.generatorChain x) (-T.betaGamma.generatorChain y) ∧
        T.gammaArcBoundary c.2.2 =
          Sum.elim (T.betaGamma.generatorChain y) (-T.alphaGamma.generatorChain w) :=
  Iff.rfl

/-- The boundary of a domain is a triangle chain with corners `x`, `y` and `w` exactly when the
domain is a triangle domain with these corners. -/
theorem isTriangleChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsTriangleChain x y w (T.domainBoundary D) ↔ T.IsTriangleDomain x y w D := by
  rw [isTriangleChain_iff, isTriangleDomain_iff, domainBoundary_apply]

alias ⟨_, IsTriangleDomain.isTriangleChain⟩ := isTriangleChain_domainBoundary_iff

namespace IsTriangleChain

/-- A triangle chain is a cycle. -/
theorem mem_arcCycles (hc : T.IsTriangleChain x y w c) : c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- Two triangle chains with the same corners differ by a combination of whole curves. -/
theorem sub_mem_curveCycles (hc : T.IsTriangleChain x y w c) (hd : T.IsTriangleChain x y w d) :
    c - d ∈ T.curveCycles := by
  simp [hc.1, hc.2.1, hc.2.2, hd.1, hd.2.1, hd.2.2]

end IsTriangleChain

variable (T)

/-- Two choices `u` and `v` of one point on each `α`-curve are joined by an `α`-chain whose
boundary is `v - u`. -/
theorem exists_alphaArcBoundary_eq_sum_sub_sum [DecidableEq PointAB] [DecidableEq PointAC]
    {u v : Fin n → PointAB ⊕ PointAC}
    (hu : ∀ i, Sum.elim T.alphaBeta.alpha T.alphaGamma.alpha (u i) = i)
    (hv : ∀ i, Sum.elim T.alphaBeta.alpha T.alphaGamma.alpha (v i) = i) :
    ∃ a, T.alphaArcBoundary a = ∑ i, Pi.single (v i) 1 - ∑ i, Pi.single (u i) 1 := by
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (fun i => (T.alphaNext_isCycleOn i).2 (hu i) (hv i)) fun _ => (1 : ℤ)
  exact ⟨a, (funext (T.alphaArcBoundary_apply a)).trans ha⟩

/-- Two choices `u` and `v` of one point on each `β`-curve are joined by a `β`-chain whose
boundary is `v - u`. -/
theorem exists_betaArcBoundary_eq_sum_sub_sum [DecidableEq PointAB] [DecidableEq PointBC]
    {u v : Fin n → PointAB ⊕ PointBC}
    (hu : ∀ j, Sum.elim T.alphaBeta.beta T.betaGamma.alpha (u j) = j)
    (hv : ∀ j, Sum.elim T.alphaBeta.beta T.betaGamma.alpha (v j) = j) :
    ∃ b, T.betaArcBoundary b = ∑ j, Pi.single (v j) 1 - ∑ j, Pi.single (u j) 1 := by
  obtain ⟨b, hb⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (fun j => (T.betaNext_isCycleOn j).2 (hu j) (hv j)) fun _ => (1 : ℤ)
  exact ⟨b, (funext (T.betaArcBoundary_apply b)).trans hb⟩

/-- Two choices `u` and `v` of one point on each `γ`-curve are joined by a `γ`-chain whose
boundary is `v - u`. -/
theorem exists_gammaArcBoundary_eq_sum_sub_sum [DecidableEq PointBC] [DecidableEq PointAC]
    {u v : Fin n → PointBC ⊕ PointAC}
    (hu : ∀ k, Sum.elim T.betaGamma.beta T.alphaGamma.beta (u k) = k)
    (hv : ∀ k, Sum.elim T.betaGamma.beta T.alphaGamma.beta (v k) = k) :
    ∃ e, T.gammaArcBoundary e = ∑ k, Pi.single (v k) 1 - ∑ k, Pi.single (u k) 1 := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_comp_symm_sub_eq_sum
    (fun k => (T.gammaNext_isCycleOn k).2 (hu k) (hv k)) fun _ => (1 : ℤ)
  exact ⟨e, (funext (T.gammaArcBoundary_apply e)).trans he⟩

/-- Any three generators `x`, `y` and `w` are the corners of a triangle chain. -/
theorem exists_isTriangleChain (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) : ∃ c, T.IsTriangleChain x y w c := by
  classical
  obtain ⟨a, ha⟩ := T.exists_alphaArcBoundary_eq_sum_sub_sum
    (u := fun i => .inl (T.alphaBeta.point x i)) (v := fun i => .inr (T.alphaGamma.point w i))
    (by simp) (by simp)
  obtain ⟨b, hb⟩ := T.exists_betaArcBoundary_eq_sum_sub_sum
    (u := fun j => .inr (T.betaGamma.point y j)) (v := fun j => .inl (T.alphaBeta.betaPoint x j))
    (by simp) (by simp)
  obtain ⟨e, he⟩ := T.exists_gammaArcBoundary_eq_sum_sub_sum
    (u := fun k => .inr (T.alphaGamma.betaPoint w k))
    (v := fun k => .inl (T.betaGamma.betaPoint y k)) (by simp) (by simp)
  refine ⟨(a, b, e), ?_, ?_, ?_⟩
  · rw [ha, T.alphaBeta.generatorChain_eq_sum_single, T.alphaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [hb, T.alphaBeta.generatorChain_eq_sum_single_betaPoint,
      T.betaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [he, T.betaGamma.generatorChain_eq_sum_single_betaPoint,
      T.alphaGamma.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

end TriangleChain

section PairChain

variable {T}
variable {x x' x'' : T.alphaBeta.Generator} {y y' y'' : T.betaGamma.Generator}
  {w w' w'' : T.alphaGamma.Generator} {c d : ArcChain PointAB PointBC PointAC}

/-- `c` connects `x` to `x'` in the Heegaard diagram `(Σ, α, β)` of the triple: it has no
`γ`-part, the boundary of its `α`-part is `x' - x` and that of its `β`-part is `x - x'`. -/
def IsAlphaBetaConnectingChain (x x' : T.alphaBeta.Generator)
    (c : ArcChain PointAB PointBC PointAC) : Prop :=
  T.alphaArcBoundary c.1 =
      Sum.elim (T.alphaBeta.generatorChain x' - T.alphaBeta.generatorChain x) 0 ∧
    T.betaArcBoundary c.2.1 =
      Sum.elim (T.alphaBeta.generatorChain x - T.alphaBeta.generatorChain x') 0 ∧
    c.2.2 = 0

/-- `c` connects `y` to `y'` in the Heegaard diagram `(Σ, β, γ)` of the triple: it has no
`α`-part, the boundary of its `β`-part is `y' - y` and that of its `γ`-part is `y - y'`. -/
def IsBetaGammaConnectingChain (y y' : T.betaGamma.Generator)
    (c : ArcChain PointAB PointBC PointAC) : Prop :=
  c.1 = 0 ∧
    T.betaArcBoundary c.2.1 =
      Sum.elim (0 : PointAB → ℤ) (T.betaGamma.generatorChain y' - T.betaGamma.generatorChain y) ∧
    T.gammaArcBoundary c.2.2 =
      Sum.elim (T.betaGamma.generatorChain y - T.betaGamma.generatorChain y') 0

/-- `c` connects `w` to `w'` in the Heegaard diagram `(Σ, α, γ)` of the triple: it has no
`β`-part, the boundary of its `α`-part is `w' - w` and that of its `γ`-part is `w - w'`. -/
def IsAlphaGammaConnectingChain (w w' : T.alphaGamma.Generator)
    (c : ArcChain PointAB PointBC PointAC) : Prop :=
  T.alphaArcBoundary c.1 =
      Sum.elim (0 : PointAB → ℤ) (T.alphaGamma.generatorChain w' - T.alphaGamma.generatorChain w) ∧
    c.2.1 = 0 ∧
    T.gammaArcBoundary c.2.2 =
      Sum.elim (0 : PointBC → ℤ) (T.alphaGamma.generatorChain w - T.alphaGamma.generatorChain w')

@[simp]
theorem isAlphaBetaConnectingChain_iff :
    T.IsAlphaBetaConnectingChain x x' c ↔
      T.alphaArcBoundary c.1 =
          Sum.elim (T.alphaBeta.generatorChain x' - T.alphaBeta.generatorChain x) 0 ∧
        T.betaArcBoundary c.2.1 =
          Sum.elim (T.alphaBeta.generatorChain x - T.alphaBeta.generatorChain x') 0 ∧
        c.2.2 = 0 :=
  Iff.rfl

@[simp]
theorem isBetaGammaConnectingChain_iff :
    T.IsBetaGammaConnectingChain y y' c ↔
      c.1 = 0 ∧
        T.betaArcBoundary c.2.1 = Sum.elim (0 : PointAB → ℤ)
          (T.betaGamma.generatorChain y' - T.betaGamma.generatorChain y) ∧
        T.gammaArcBoundary c.2.2 =
          Sum.elim (T.betaGamma.generatorChain y - T.betaGamma.generatorChain y') 0 :=
  Iff.rfl

@[simp]
theorem isAlphaGammaConnectingChain_iff :
    T.IsAlphaGammaConnectingChain w w' c ↔
      T.alphaArcBoundary c.1 = Sum.elim (0 : PointAB → ℤ)
          (T.alphaGamma.generatorChain w' - T.alphaGamma.generatorChain w) ∧
        c.2.1 = 0 ∧
        T.gammaArcBoundary c.2.2 = Sum.elim (0 : PointBC → ℤ)
          (T.alphaGamma.generatorChain w - T.alphaGamma.generatorChain w') :=
  Iff.rfl

/-- The boundary of a domain connects `x` to `x'` in `(Σ, α, β)` exactly when the domain is a
domain from `x` to `x'` of that diagram. -/
theorem isAlphaBetaConnectingChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsAlphaBetaConnectingChain x x' (T.domainBoundary D) ↔ T.IsAlphaBetaDomainBetween x x' D := by
  rw [isAlphaBetaConnectingChain_iff, isAlphaBetaDomainBetween_iff, domainBoundary_apply]

/-- The boundary of a domain connects `y` to `y'` in `(Σ, β, γ)` exactly when the domain is a
domain from `y` to `y'` of that diagram. -/
theorem isBetaGammaConnectingChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsBetaGammaConnectingChain y y' (T.domainBoundary D) ↔ T.IsBetaGammaDomainBetween y y' D := by
  rw [isBetaGammaConnectingChain_iff, isBetaGammaDomainBetween_iff, domainBoundary_apply]

/-- The boundary of a domain connects `w` to `w'` in `(Σ, α, γ)` exactly when the domain is a
domain from `w` to `w'` of that diagram. -/
theorem isAlphaGammaConnectingChain_domainBoundary_iff {D : Region → ℤ} :
    T.IsAlphaGammaConnectingChain w w' (T.domainBoundary D) ↔
      T.IsAlphaGammaDomainBetween w w' D := by
  rw [isAlphaGammaConnectingChain_iff, isAlphaGammaDomainBetween_iff, domainBoundary_apply]

alias ⟨_, IsAlphaBetaDomainBetween.isAlphaBetaConnectingChain⟩ :=
  isAlphaBetaConnectingChain_domainBoundary_iff

alias ⟨_, IsBetaGammaDomainBetween.isBetaGammaConnectingChain⟩ :=
  isBetaGammaConnectingChain_domainBoundary_iff

alias ⟨_, IsAlphaGammaDomainBetween.isAlphaGammaConnectingChain⟩ :=
  isAlphaGammaConnectingChain_domainBoundary_iff

/-- A connecting chain of `(Σ, α, β)` is a cycle. -/
theorem IsAlphaBetaConnectingChain.mem_arcCycles (hc : T.IsAlphaBetaConnectingChain x x' c) :
    c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- A connecting chain of `(Σ, β, γ)` is a cycle. -/
theorem IsBetaGammaConnectingChain.mem_arcCycles (hc : T.IsBetaGammaConnectingChain y y' c) :
    c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- A connecting chain of `(Σ, α, γ)` is a cycle. -/
theorem IsAlphaGammaConnectingChain.mem_arcCycles (hc : T.IsAlphaGammaConnectingChain w w' c) :
    c ∈ T.arcCycles := by
  rw [mem_arcCycles_iff]
  ext p <;> simp only [arcBoundary_apply, hc.1, hc.2.1, hc.2.2] <;> simp

/-- Concatenating connecting chains of `(Σ, α, β)` from `x` to `x'` and from `x'` to `x''` gives
one from `x` to `x''`. -/
theorem IsAlphaBetaConnectingChain.add (hc : T.IsAlphaBetaConnectingChain x x' c)
    (hd : T.IsAlphaBetaConnectingChain x' x'' d) : T.IsAlphaBetaConnectingChain x x'' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.snd_add, hc.2.2, hd.2.2, add_zero]

/-- Concatenating connecting chains of `(Σ, β, γ)` from `y` to `y'` and from `y'` to `y''` gives
one from `y` to `y''`. -/
theorem IsBetaGammaConnectingChain.add (hc : T.IsBetaGammaConnectingChain y y' c)
    (hd : T.IsBetaGammaConnectingChain y' y'' d) : T.IsBetaGammaConnectingChain y y'' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, hc.1, hd.1, add_zero]
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp

/-- Concatenating connecting chains of `(Σ, α, γ)` from `w` to `w'` and from `w'` to `w''` gives
one from `w` to `w''`. -/
theorem IsAlphaGammaConnectingChain.add (hc : T.IsAlphaGammaConnectingChain w w' c)
    (hd : T.IsAlphaGammaConnectingChain w' w'' d) :
    T.IsAlphaGammaConnectingChain w w'' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.fst_add, hc.2.1, hd.2.1, add_zero]
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp

/-- Concatenating a connecting chain of `(Σ, α, β)` from `x` to `x'` with a triangle chain at the
corner `x'` gives a triangle chain at the corner `x`. -/
theorem IsAlphaBetaConnectingChain.add_isTriangleChain (hc : T.IsAlphaBetaConnectingChain x x' c)
    (hd : T.IsTriangleChain x' y w d) : T.IsTriangleChain x y w (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
    abel
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.snd_add, hc.2.2, zero_add, hd.2.2]

/-- Concatenating a connecting chain of `(Σ, β, γ)` from `y` to `y'` with a triangle chain at the
corner `y'` gives a triangle chain at the corner `y`. -/
theorem IsBetaGammaConnectingChain.add_isTriangleChain (hc : T.IsBetaGammaConnectingChain y y' c)
    (hd : T.IsTriangleChain x y' w d) : T.IsTriangleChain x y w (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, hc.1, zero_add, hd.1]
  · rw [Prod.snd_add, Prod.fst_add, map_add, hc.2.1, hd.2.1]
    ext (p | p) <;> simp
    abel
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp

/-- Concatenating a triangle chain at the corner `w` with a connecting chain of `(Σ, α, γ)` from
`w` to `w'` gives a triangle chain at the corner `w'`. -/
theorem IsTriangleChain.add_isAlphaGammaConnectingChain (hc : T.IsTriangleChain x y w c)
    (hd : T.IsAlphaGammaConnectingChain w w' d) : T.IsTriangleChain x y w' (c + d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.fst_add, map_add, hc.1, hd.1]
    ext (p | p) <;> simp
  · rw [Prod.snd_add, Prod.fst_add, hd.2.1, add_zero, hc.2.1]
  · rw [Prod.snd_add, Prod.snd_add, map_add, hc.2.2, hd.2.2]
    ext (p | p) <;> simp
    abel

variable (T)

/-- Any two generators of `(Σ, α, β)` are joined by a connecting chain. -/
theorem exists_isAlphaBetaConnectingChain (x x' : T.alphaBeta.Generator) :
    ∃ c, T.IsAlphaBetaConnectingChain x x' c := by
  classical
  obtain ⟨a, ha⟩ := T.exists_alphaArcBoundary_eq_sum_sub_sum
    (u := fun i => .inl (T.alphaBeta.point x i)) (v := fun i => .inl (T.alphaBeta.point x' i))
    (by simp) (by simp)
  obtain ⟨b, hb⟩ := T.exists_betaArcBoundary_eq_sum_sub_sum
    (u := fun j => .inl (T.alphaBeta.betaPoint x' j))
    (v := fun j => .inl (T.alphaBeta.betaPoint x j)) (by simp) (by simp)
  refine ⟨(a, b, 0), ?_, ?_, rfl⟩
  · rw [ha, T.alphaBeta.generatorChain_eq_sum_single, T.alphaBeta.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [hb, T.alphaBeta.generatorChain_eq_sum_single_betaPoint,
      T.alphaBeta.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

/-- Any two generators of `(Σ, β, γ)` are joined by a connecting chain. -/
theorem exists_isBetaGammaConnectingChain (y y' : T.betaGamma.Generator) :
    ∃ c, T.IsBetaGammaConnectingChain y y' c := by
  classical
  obtain ⟨b, hb⟩ := T.exists_betaArcBoundary_eq_sum_sub_sum
    (u := fun j => .inr (T.betaGamma.point y j)) (v := fun j => .inr (T.betaGamma.point y' j))
    (by simp) (by simp)
  obtain ⟨e, he⟩ := T.exists_gammaArcBoundary_eq_sum_sub_sum
    (u := fun k => .inl (T.betaGamma.betaPoint y' k))
    (v := fun k => .inl (T.betaGamma.betaPoint y k)) (by simp) (by simp)
  refine ⟨(0, b, e), rfl, ?_, ?_⟩
  · rw [hb, T.betaGamma.generatorChain_eq_sum_single, T.betaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [he, T.betaGamma.generatorChain_eq_sum_single_betaPoint,
      T.betaGamma.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

/-- Any two generators of `(Σ, α, γ)` are joined by a connecting chain. -/
theorem exists_isAlphaGammaConnectingChain (w w' : T.alphaGamma.Generator) :
    ∃ c, T.IsAlphaGammaConnectingChain w w' c := by
  classical
  obtain ⟨a, ha⟩ := T.exists_alphaArcBoundary_eq_sum_sub_sum
    (u := fun i => .inr (T.alphaGamma.point w i)) (v := fun i => .inr (T.alphaGamma.point w' i))
    (by simp) (by simp)
  obtain ⟨e, he⟩ := T.exists_gammaArcBoundary_eq_sum_sub_sum
    (u := fun k => .inr (T.alphaGamma.betaPoint w' k))
    (v := fun k => .inr (T.alphaGamma.betaPoint w k)) (by simp) (by simp)
  refine ⟨(a, 0, e), ?_, rfl, ?_⟩
  · rw [ha, T.alphaGamma.generatorChain_eq_sum_single, T.alphaGamma.generatorChain_eq_sum_single]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]
  · rw [he, T.alphaGamma.generatorChain_eq_sum_single_betaPoint,
      T.alphaGamma.generatorChain_eq_sum_single_betaPoint]
    ext (q | q) <;> simp [Finset.sum_apply, Pi.single_apply]

end PairChain

section Epsilon

/-- The class `ε(x, y, w)` of Ozsváth and Szabó: the class in `CurveHomology` of any triangle chain
with corners `x`, `y` and `w` (see `IsTriangleChain.epsilon_eq`). -/
noncomputable def epsilon (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isTriangleChain x y w).choose_spec.mem_arcCycles⟩

variable {T}
variable {x : T.alphaBeta.Generator} {y : T.betaGamma.Generator} {w : T.alphaGamma.Generator}

/-- `ε(x, y, w)` is the class of every triangle chain with corners `x`, `y` and `w`. -/
theorem IsTriangleChain.epsilon_eq {c : ArcChain PointAB PointBC PointAC}
    (hc : T.IsTriangleChain x y w c) :
    T.epsilon x y w = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ :=
  (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations <|
    (T.exists_isTriangleChain x y w).choose_spec.sub_mem_curveCycles hc

/-- `ε(x, y, w)` vanishes exactly when some triangle domain has corners `x`, `y` and `w`: the
combinatorial form of Ozsváth and Szabó's criterion that `π₂(x, y, w)` is nonempty exactly when
`ε(x, y, w) = 0`. -/
@[simp]
theorem epsilon_eq_zero_iff : T.epsilon x y w = 0 ↔ ∃ D, T.IsTriangleDomain x y w D := by
  obtain ⟨c, hc⟩ := T.exists_isTriangleChain x y w
  rw [hc.epsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ⟨fun h => ?_, fun h => hc.sub_mem_curveCycles h.isTriangleChain⟩
  rw [mem_curveCycles_iff] at h
  obtain ⟨hα, hβ, hγ⟩ := h
  simp only [domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub, sub_eq_zero] at hα hβ hγ
  exact isTriangleChain_domainBoundary_iff.mp ⟨hα ▸ hc.1, hβ ▸ hc.2.1, hγ ▸ hc.2.2⟩

/-- If a triangle domain has corners `x`, `y` and `w`, then `ε(x, y, w) = 0`. -/
theorem IsTriangleDomain.epsilon_eq_zero {D : Region → ℤ} (hD : T.IsTriangleDomain x y w D) :
    T.epsilon x y w = 0 :=
  epsilon_eq_zero_iff.mpr ⟨D, hD⟩

end Epsilon

section PairEpsilon

/-- The class in `CurveHomology` of the pair of generators `x`, `x'` of the Heegaard diagram
`(Σ, α, β)` of the triple: the class of any chain connecting `x` to `x'` in that diagram
(see `IsAlphaBetaConnectingChain.alphaBetaEpsilon_eq`). On a geometric triple it is the image
of the class `ε(x, x') ∈ H₁(Y_{αβ})` in `H₁(X_{αβγ})`. -/
noncomputable def alphaBetaEpsilon (x x' : T.alphaBeta.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isAlphaBetaConnectingChain x x').choose_spec.mem_arcCycles⟩

/-- The class in `CurveHomology` of the pair of generators `y`, `y'` of the Heegaard diagram
`(Σ, β, γ)` of the triple: the class of any chain connecting `y` to `y'` in that diagram
(see `IsBetaGammaConnectingChain.betaGammaEpsilon_eq`). -/
noncomputable def betaGammaEpsilon (y y' : T.betaGamma.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isBetaGammaConnectingChain y y').choose_spec.mem_arcCycles⟩

/-- The class in `CurveHomology` of the pair of generators `w`, `w'` of the Heegaard diagram
`(Σ, α, γ)` of the triple: the class of any chain connecting `w` to `w'` in that diagram
(see `IsAlphaGammaConnectingChain.alphaGammaEpsilon_eq`). -/
noncomputable def alphaGammaEpsilon (w w' : T.alphaGamma.Generator) : T.CurveHomology :=
  CurveHomology.mk T ⟨_, (T.exists_isAlphaGammaConnectingChain w w').choose_spec.mem_arcCycles⟩

variable {T}
variable {x x' x'' : T.alphaBeta.Generator} {y y' y'' : T.betaGamma.Generator}
  {w w' w'' : T.alphaGamma.Generator} {c : ArcChain PointAB PointBC PointAC}

/-- The class of `x`, `x'` is the class of every chain connecting them in `(Σ, α, β)`. -/
theorem IsAlphaBetaConnectingChain.alphaBetaEpsilon_eq
    (hc : T.IsAlphaBetaConnectingChain x x' c) :
    T.alphaBetaEpsilon x x' = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ := by
  refine (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations ?_
  obtain ⟨hα, hβ, hγ⟩ := (T.exists_isAlphaBetaConnectingChain x x').choose_spec
  simp [hα, hβ, hγ, hc.1, hc.2.1, hc.2.2]

/-- The class of `y`, `y'` is the class of every chain connecting them in `(Σ, β, γ)`. -/
theorem IsBetaGammaConnectingChain.betaGammaEpsilon_eq
    (hc : T.IsBetaGammaConnectingChain y y' c) :
    T.betaGammaEpsilon y y' = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ := by
  refine (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations ?_
  obtain ⟨hα, hβ, hγ⟩ := (T.exists_isBetaGammaConnectingChain y y').choose_spec
  simp [hα, hβ, hγ, hc.1, hc.2.1, hc.2.2]

/-- The class of `w`, `w'` is the class of every chain connecting them in `(Σ, α, γ)`. -/
theorem IsAlphaGammaConnectingChain.alphaGammaEpsilon_eq
    (hc : T.IsAlphaGammaConnectingChain w w' c) :
    T.alphaGammaEpsilon w w' = CurveHomology.mk T ⟨c, hc.mem_arcCycles⟩ := by
  refine (CurveHomology.mk_eq_mk_iff T).mpr <| T.curveCycles_le_arcRelations ?_
  obtain ⟨hα, hβ, hγ⟩ := (T.exists_isAlphaGammaConnectingChain w w').choose_spec
  simp [hα, hβ, hγ, hc.1, hc.2.1, hc.2.2]

/-- The class of a pair of generators of `(Σ, α, β)` is additive along a chain of generators. -/
@[simp]
theorem alphaBetaEpsilon_add_alphaBetaEpsilon (x x' x'' : T.alphaBeta.Generator) :
    T.alphaBetaEpsilon x x' + T.alphaBetaEpsilon x' x'' = T.alphaBetaEpsilon x x'' := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaBetaConnectingChain x x'
  obtain ⟨d, hd⟩ := T.exists_isAlphaBetaConnectingChain x' x''
  rw [hc.alphaBetaEpsilon_eq, hd.alphaBetaEpsilon_eq, (hc.add hd).alphaBetaEpsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a pair of generators of `(Σ, β, γ)` is additive along a chain of generators. -/
@[simp]
theorem betaGammaEpsilon_add_betaGammaEpsilon (y y' y'' : T.betaGamma.Generator) :
    T.betaGammaEpsilon y y' + T.betaGammaEpsilon y' y'' = T.betaGammaEpsilon y y'' := by
  obtain ⟨c, hc⟩ := T.exists_isBetaGammaConnectingChain y y'
  obtain ⟨d, hd⟩ := T.exists_isBetaGammaConnectingChain y' y''
  rw [hc.betaGammaEpsilon_eq, hd.betaGammaEpsilon_eq, (hc.add hd).betaGammaEpsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a pair of generators of `(Σ, α, γ)` is additive along a chain of generators. -/
@[simp]
theorem alphaGammaEpsilon_add_alphaGammaEpsilon (w w' w'' : T.alphaGamma.Generator) :
    T.alphaGammaEpsilon w w' + T.alphaGammaEpsilon w' w'' = T.alphaGammaEpsilon w w'' := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaGammaConnectingChain w w'
  obtain ⟨d, hd⟩ := T.exists_isAlphaGammaConnectingChain w' w''
  rw [hc.alphaGammaEpsilon_eq, hd.alphaGammaEpsilon_eq, (hc.add hd).alphaGammaEpsilon_eq,
    ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a generator of `(Σ, α, β)` with itself vanishes. -/
@[simp]
theorem alphaBetaEpsilon_self (x : T.alphaBeta.Generator) : T.alphaBetaEpsilon x x = 0 :=
  add_eq_left.mp (T.alphaBetaEpsilon_add_alphaBetaEpsilon x x x)

/-- The class of a generator of `(Σ, β, γ)` with itself vanishes. -/
@[simp]
theorem betaGammaEpsilon_self (y : T.betaGamma.Generator) : T.betaGammaEpsilon y y = 0 :=
  add_eq_left.mp (T.betaGammaEpsilon_add_betaGammaEpsilon y y y)

/-- The class of a generator of `(Σ, α, γ)` with itself vanishes. -/
@[simp]
theorem alphaGammaEpsilon_self (w : T.alphaGamma.Generator) : T.alphaGammaEpsilon w w = 0 :=
  add_eq_left.mp (T.alphaGammaEpsilon_add_alphaGammaEpsilon w w w)

/-- Exchanging two generators of `(Σ, α, β)` negates their class. -/
@[simp]
theorem neg_alphaBetaEpsilon (x x' : T.alphaBeta.Generator) :
    -T.alphaBetaEpsilon x x' = T.alphaBetaEpsilon x' x :=
  neg_eq_of_add_eq_zero_right (by rw [alphaBetaEpsilon_add_alphaBetaEpsilon, alphaBetaEpsilon_self])

/-- Exchanging two generators of `(Σ, β, γ)` negates their class. -/
@[simp]
theorem neg_betaGammaEpsilon (y y' : T.betaGamma.Generator) :
    -T.betaGammaEpsilon y y' = T.betaGammaEpsilon y' y :=
  neg_eq_of_add_eq_zero_right (by rw [betaGammaEpsilon_add_betaGammaEpsilon, betaGammaEpsilon_self])

/-- Exchanging two generators of `(Σ, α, γ)` negates their class. -/
@[simp]
theorem neg_alphaGammaEpsilon (w w' : T.alphaGamma.Generator) :
    -T.alphaGammaEpsilon w w' = T.alphaGammaEpsilon w' w :=
  neg_eq_of_add_eq_zero_right
    (by rw [alphaGammaEpsilon_add_alphaGammaEpsilon, alphaGammaEpsilon_self])

/-- The class of `x`, `x'` vanishes exactly when some domain runs from `x` to `x'` along the `α`-
and `β`-curves and its `γ`-boundary is a combination of whole `γ`-curves. Since the whole
`γ`-curves are relations in `CurveHomology`, this is weaker than the existence of a domain of
`(Σ, α, β)` from `x` to `x'` (`IsAlphaBetaDomainBetween`), whose `γ`-boundary vanishes. -/
@[simp]
theorem alphaBetaEpsilon_eq_zero_iff :
    T.alphaBetaEpsilon x x' = 0 ↔ ∃ D : Region → ℤ,
      T.alphaArcBoundary (T.alphaBoundary D) =
          Sum.elim (T.alphaBeta.generatorChain x' - T.alphaBeta.generatorChain x) 0 ∧
        T.betaArcBoundary (T.betaBoundary D) =
          Sum.elim (T.alphaBeta.generatorChain x - T.alphaBeta.generatorChain x') 0 ∧
        T.gammaArcBoundary (T.gammaBoundary D) = 0 := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaBetaConnectingChain x x'
  rw [hc.alphaBetaEpsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ?_
  simp only [mem_curveCycles_iff, domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub,
    hc.1, hc.2.1, hc.2.2, zero_sub, map_neg, neg_eq_zero, sub_eq_zero]
  exact and_congr eq_comm (and_congr eq_comm Iff.rfl)

/-- The class of `y`, `y'` vanishes exactly when some domain runs from `y` to `y'` along the `β`-
and `γ`-curves and its `α`-boundary is a combination of whole `α`-curves. Since the whole
`α`-curves are relations in `CurveHomology`, this is weaker than the existence of a domain of
`(Σ, β, γ)` from `y` to `y'` (`IsBetaGammaDomainBetween`), whose `α`-boundary vanishes. -/
@[simp]
theorem betaGammaEpsilon_eq_zero_iff :
    T.betaGammaEpsilon y y' = 0 ↔ ∃ D : Region → ℤ,
      T.alphaArcBoundary (T.alphaBoundary D) = 0 ∧
        T.betaArcBoundary (T.betaBoundary D) = Sum.elim (0 : PointAB → ℤ)
          (T.betaGamma.generatorChain y' - T.betaGamma.generatorChain y) ∧
        T.gammaArcBoundary (T.gammaBoundary D) =
          Sum.elim (T.betaGamma.generatorChain y - T.betaGamma.generatorChain y') 0 := by
  obtain ⟨c, hc⟩ := T.exists_isBetaGammaConnectingChain y y'
  rw [hc.betaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ?_
  simp only [mem_curveCycles_iff, domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub,
    hc.1, hc.2.1, hc.2.2, zero_sub, map_neg, neg_eq_zero, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr eq_comm eq_comm)

/-- The class of `w`, `w'` vanishes exactly when some domain runs from `w` to `w'` along the `α`-
and `γ`-curves and its `β`-boundary is a combination of whole `β`-curves. Since the whole
`β`-curves are relations in `CurveHomology`, this is weaker than the existence of a domain of
`(Σ, α, γ)` from `w` to `w'` (`IsAlphaGammaDomainBetween`), whose `β`-boundary vanishes. -/
@[simp]
theorem alphaGammaEpsilon_eq_zero_iff :
    T.alphaGammaEpsilon w w' = 0 ↔ ∃ D : Region → ℤ,
      T.alphaArcBoundary (T.alphaBoundary D) = Sum.elim (0 : PointAB → ℤ)
          (T.alphaGamma.generatorChain w' - T.alphaGamma.generatorChain w) ∧
        T.betaArcBoundary (T.betaBoundary D) = 0 ∧
        T.gammaArcBoundary (T.gammaBoundary D) = Sum.elim (0 : PointBC → ℤ)
          (T.alphaGamma.generatorChain w - T.alphaGamma.generatorChain w') := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaGammaConnectingChain w w'
  rw [hc.alphaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff, mem_arcRelations_iff]
  refine exists_congr fun D => ?_
  simp only [mem_curveCycles_iff, domainBoundary_apply, Prod.fst_sub, Prod.snd_sub, map_sub,
    hc.1, hc.2.1, hc.2.2, zero_sub, map_neg, neg_eq_zero, sub_eq_zero]
  exact and_congr eq_comm (and_congr Iff.rfl eq_comm)

/-- If a domain of `(Σ, α, β)` joins `x` to `x'`, then their class vanishes. -/
theorem IsAlphaBetaDomainBetween.alphaBetaEpsilon_eq_zero {D : Region → ℤ}
    (hD : T.IsAlphaBetaDomainBetween x x' D) : T.alphaBetaEpsilon x x' = 0 := by
  rw [hD.isAlphaBetaConnectingChain.alphaBetaEpsilon_eq, CurveHomology.mk_eq_zero_iff]
  exact T.domainBoundary_mem_arcRelations D

/-- If a domain of `(Σ, β, γ)` joins `y` to `y'`, then their class vanishes. -/
theorem IsBetaGammaDomainBetween.betaGammaEpsilon_eq_zero {D : Region → ℤ}
    (hD : T.IsBetaGammaDomainBetween y y' D) : T.betaGammaEpsilon y y' = 0 := by
  rw [hD.isBetaGammaConnectingChain.betaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff]
  exact T.domainBoundary_mem_arcRelations D

/-- If a domain of `(Σ, α, γ)` joins `w` to `w'`, then their class vanishes. -/
theorem IsAlphaGammaDomainBetween.alphaGammaEpsilon_eq_zero {D : Region → ℤ}
    (hD : T.IsAlphaGammaDomainBetween w w' D) : T.alphaGammaEpsilon w w' = 0 := by
  rw [hD.isAlphaGammaConnectingChain.alphaGammaEpsilon_eq, CurveHomology.mk_eq_zero_iff]
  exact T.domainBoundary_mem_arcRelations D

/-- Moving the `α ∩ β` corner of a triangle from `x'` to `x` changes `ε` by the class of the pair
`x`, `x'`: `ε(x, x') + ε(x', y, w) = ε(x, y, w)`. -/
@[simp]
theorem alphaBetaEpsilon_add_epsilon (x x' : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) :
    T.alphaBetaEpsilon x x' + T.epsilon x' y w = T.epsilon x y w := by
  obtain ⟨c, hc⟩ := T.exists_isAlphaBetaConnectingChain x x'
  obtain ⟨d, hd⟩ := T.exists_isTriangleChain x' y w
  rw [hc.alphaBetaEpsilon_eq, hd.epsilon_eq, (hc.add_isTriangleChain hd).epsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Moving the `β ∩ γ` corner of a triangle from `y'` to `y` changes `ε` by the class of the pair
`y`, `y'`: `ε(y, y') + ε(x, y', w) = ε(x, y, w)`. -/
@[simp]
theorem betaGammaEpsilon_add_epsilon (x : T.alphaBeta.Generator) (y y' : T.betaGamma.Generator)
    (w : T.alphaGamma.Generator) :
    T.betaGammaEpsilon y y' + T.epsilon x y' w = T.epsilon x y w := by
  obtain ⟨c, hc⟩ := T.exists_isBetaGammaConnectingChain y y'
  obtain ⟨d, hd⟩ := T.exists_isTriangleChain x y' w
  rw [hc.betaGammaEpsilon_eq, hd.epsilon_eq, (hc.add_isTriangleChain hd).epsilon_eq, ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

/-- Moving the `α ∩ γ` corner of a triangle from `w` to `w'` changes `ε` by the class of the pair
`w`, `w'`: `ε(x, y, w) + ε(w, w') = ε(x, y, w')`. -/
@[simp]
theorem epsilon_add_alphaGammaEpsilon (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator)
    (w w' : T.alphaGamma.Generator) :
    T.epsilon x y w + T.alphaGammaEpsilon w w' = T.epsilon x y w' := by
  obtain ⟨c, hc⟩ := T.exists_isTriangleChain x y w
  obtain ⟨d, hd⟩ := T.exists_isAlphaGammaConnectingChain w w'
  rw [hc.epsilon_eq, hd.alphaGammaEpsilon_eq, (hc.add_isAlphaGammaConnectingChain hd).epsilon_eq,
    ← map_add]
  exact congrArg _ (Subtype.ext (by simp))

end PairEpsilon

end HeegaardTripleRegionSystem

end TauCeti
