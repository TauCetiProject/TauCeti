/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Cayley.WordMetric
public import TauCeti.Geometry.Group.WordMetric.Space
public import TauCeti.Topology.MetricSpace.Hyperbolic.Graph

/-!
# Hyperbolic groups

A group is hyperbolic if it has a finite generating set whose word metric is Gromov hyperbolic. The
word metric is defined on the group itself, so no realisation of the Cayley graph as a geodesic
space is needed. Hyperbolic groups may have torsion, and finite groups are hyperbolic.

Hyperbolicity of a word metric can be read off from the Cayley graph: it holds if and only if, for
some `δ`, all triangles of shortest walks in the Cayley graph are `δ`-slim.

Hyperbolicity for one finite generating set implies it for all of them, by the quasi-isometry
invariance of hyperbolicity for geodesic spaces. That theorem is not proved here. So the results
below that conclude hyperbolicity of a group start from one finite generating family, and a failure
of hyperbolicity for one family is a statement about that family only.

## Main definitions

* `Group.IsHyperbolic G`: some finite generating set of `G` has a Gromov hyperbolic word metric.

## Main results

* `Group.Generators.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith`: a word metric is Gromov
  hyperbolic if and only if triangles of shortest walks in the Cayley graph are uniformly slim. The
  generating family may be infinite.
* `Group.isHyperbolic_iff_exists_isRipsHyperbolicWith`: the resulting description of hyperbolic
  groups by their Cayley graphs.
* `Group.isHyperbolic_iff_exists_generators_fin`: the description by families indexed by `Fin n`.
* `MulEquiv.isHyperbolic_iff`: hyperbolicity is invariant under group isomorphisms.

Hyperbolic groups are finitely generated and finite groups are hyperbolic, both as instances.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definition 11.120 and Example 11.121.
* Hang Lu Su and Katerina Hristova, *define hyperbolic groups*,
  [mathlib4#44339](https://github.com/leanprover-community/mathlib4/pull/44339), a proposed Mathlib
  file `Geometry/Group/Hyperbolic.lean`, for the class `Group.IsHyperbolic`, its name and its two
  instances. The class there quantifies over families indexed by `Fin n`;
  `Group.isHyperbolic_iff_exists_generators_fin` shows that the two definitions agree.
-/

public section

open Metric

/-- An additive group is *hyperbolic* if, for some finite set generating it, the additive word
metric is Gromov hyperbolic. -/
class AddGroup.IsHyperbolic (G : Type*) [AddGroup G] : Prop where
  /-- Some finite generating set has a Gromov hyperbolic word metric. -/
  exists_isGromovHyperbolic (G) : ∃ (S : Set G) (hS : AddSubgroup.closure S = ⊤),
    S.Finite ∧ IsGromovHyperbolic (AddGroup.Generators.ofSet hS).WithWordMetric

namespace Group

variable {G H ι κ : Type*} [Group G] [Group H]

/-- A group is *hyperbolic* if, for some finite set generating it, the word metric is Gromov
hyperbolic. -/
@[to_additive]
class IsHyperbolic (G : Type*) [Group G] : Prop where
  /-- Some finite generating set has a Gromov hyperbolic word metric. -/
  exists_isGromovHyperbolic (G) : ∃ (S : Set G) (hS : Subgroup.closure S = ⊤),
    S.Finite ∧ IsGromovHyperbolic (Generators.ofSet hS).WithWordMetric

namespace Generators

variable (P : Generators G ι)

/-- Gromov hyperbolicity of the word metric depends only on the set of generators. -/
@[to_additive /-- Gromov hyperbolicity of the additive word metric depends only on the set of
generators. -/]
theorem isGromovHyperbolic_iff_of_range_eq (Q : Generators G κ)
    (h : Set.range P.val = Set.range Q.val) :
    IsGromovHyperbolic P.WithWordMetric ↔ IsGromovHyperbolic Q.WithWordMetric :=
  ⟨fun hP ↦ hP.of_isometry <| Q.isometry_map P (MonoidHom.id G) (P.wordLength_eq_of_range_eq Q h),
    fun hQ ↦ hQ.of_isometry <| P.isometry_map Q (MonoidHom.id G)
      (Q.wordLength_eq_of_range_eq P h.symm)⟩

/-- A group with a finite generating family whose word metric is Gromov hyperbolic is
hyperbolic. -/
@[to_additive /-- An additive group with a finite generating family whose word metric is Gromov
hyperbolic is hyperbolic. -/]
theorem isHyperbolic [Finite ι] (h : IsGromovHyperbolic P.WithWordMetric) : IsHyperbolic G where
  exists_isGromovHyperbolic := ⟨_, P.closure_eq_top, Set.finite_range _,
    (P.isGromovHyperbolic_iff_of_range_eq _ Subtype.range_coe.symm).1 h⟩

/-- **Hyperbolicity through the Cayley graph.** The word metric of a generating family, finite or
not, is Gromov hyperbolic if and only if, for some `δ`, all triangles of shortest walks in the
Cayley graph are `δ`-slim. -/
@[to_additive /-- **Hyperbolicity through the additive Cayley graph.** The additive word metric of a
generating family, finite or not, is Gromov hyperbolic if and only if, for some `δ`, all triangles
of shortest walks in the additive Cayley graph are `δ`-slim. -/]
theorem isGromovHyperbolic_iff_exists_isRipsHyperbolicWith :
    IsGromovHyperbolic P.WithWordMetric ↔
      ∃ δ : ℝ, (SimpleGraph.mulCayley (Set.range P.val)).IsRipsHyperbolicWith δ :=
  SimpleGraph.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith
    (fun g h ↦ by rw [P.dist_toWithWordMetric, P.dist_cayleySimpleGraph])
    P.toWithWordMetric.surjective

end Generators

/-- A group is hyperbolic if and only if it has a generating family indexed by some `Fin n` whose
word metric is Gromov hyperbolic. -/
@[to_additive /-- An additive group is hyperbolic if and only if it has a generating family indexed
by some `Fin n` whose word metric is Gromov hyperbolic. -/]
theorem isHyperbolic_iff_exists_generators_fin : IsHyperbolic G ↔
    ∃ (n : ℕ) (P : Generators G (Fin n)), IsGromovHyperbolic P.WithWordMetric := by
  refine ⟨fun h ↦ ?_, fun ⟨_, P, hP⟩ ↦ P.isHyperbolic hP⟩
  obtain ⟨S, hS, hfin, h⟩ := h.exists_isGromovHyperbolic
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  exact ⟨n, (Generators.ofSet hS).reindex e.symm.surjective,
    (Generators.isGromovHyperbolic_iff_of_range_eq _ _ (by simp)).1 h⟩

/-- A group is hyperbolic if and only if it has a finite generating set `S` such that, for some `δ`,
all triangles of shortest walks in the Cayley graph of `S` are `δ`-slim. -/
@[to_additive /-- An additive group is hyperbolic if and only if it has a finite generating set `S`
such that, for some `δ`, all triangles of shortest walks in the additive Cayley graph of `S` are
`δ`-slim. -/]
theorem isHyperbolic_iff_exists_isRipsHyperbolicWith : IsHyperbolic G ↔
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ∃ δ : ℝ, (SimpleGraph.mulCayley S).IsRipsHyperbolicWith δ := by
  have key {S : Set G} (hS : Subgroup.closure S = ⊤) :=
    (Generators.ofSet hS).isGromovHyperbolic_iff_exists_isRipsHyperbolicWith
  simp only [Generators.ofSet_val, Subtype.range_coe] at key
  constructor
  · rintro ⟨S, hS, hfin, h⟩
    exact ⟨S, hfin, hS, (key hS).1 h⟩
  · rintro ⟨S, hfin, hS, h⟩
    exact ⟨S, hS, hfin, (key hS).2 h⟩

/-- Hyperbolic groups are finitely generated. -/
@[to_additive /-- Hyperbolic additive groups are finitely generated. -/]
instance [h : IsHyperbolic G] : IsMulFG G := by
  obtain ⟨S, hS, hfin, -⟩ := h.exists_isGromovHyperbolic
  have := hfin.to_subtype
  exact (Generators.ofSet hS).fg

/-- Finite groups are hyperbolic. For every generating family the diameter of the word metric is a
constant, by `Metric.isHyperbolicWith_diam`. -/
@[to_additive /-- Finite additive groups are hyperbolic. For every generating family the diameter of
the word metric is a constant, by `Metric.isHyperbolicWith_diam`. -/]
instance [Finite G] : IsHyperbolic G := by
  obtain ⟨n, ⟨P⟩⟩ := fg_iff_nonempty_finite_generators.1 (inferInstance : IsMulFG G)
  have : Finite P.WithWordMetric := .of_equiv G P.toWithWordMetric.toEquiv
  exact P.isHyperbolic isHyperbolicWith_diam.isGromovHyperbolic

end Group

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

open Group

/-- A group isomorphic to a hyperbolic group is hyperbolic. -/
@[to_additive /-- An additive group isomorphic to a hyperbolic one is hyperbolic. -/]
theorem isHyperbolic (e : G ≃* H) [h : IsHyperbolic G] : IsHyperbolic H := by
  obtain ⟨n, P, hP⟩ := isHyperbolic_iff_exists_generators_fin.1 h
  refine (P.map (e : G →* H) e.surjective).isHyperbolic <|
    hP.of_isometry <| Generators.isometry_map _ P (e.symm : H →* G) fun g ↦ ?_
  simpa using (P.wordLength_map_mulEquiv e (e.symm g)).symm

/-- Hyperbolicity is invariant under group isomorphisms. -/
@[to_additive /-- Hyperbolicity is invariant under isomorphisms of additive groups. -/]
theorem isHyperbolic_iff (e : G ≃* H) : IsHyperbolic G ↔ IsHyperbolic H :=
  ⟨fun _ ↦ e.isHyperbolic, fun _ ↦ e.symm.isHyperbolic⟩

end MulEquiv
