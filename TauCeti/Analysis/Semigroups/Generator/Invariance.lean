/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic

/-!
# Invariance of the generator domain

This file proves that every operator of a strongly continuous semigroup preserves the domain
of its infinitesimal generator and commutes with the generator there.  The mechanism is
`StronglyContinuousSemigroup.tendsto_genQuot_map_of_commute`: a bounded operator commuting with
the semigroup pushes the generator difference quotient through, so it maps the generator domain to
itself and commutes with the generator.

## References

The argument follows Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
Lemma II.1.3(ii): apply the bounded semigroup operator to the defining difference-quotient
limit.
-/

public section

open scoped NNReal Topology

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- A bounded operator commuting with the semigroup pushes the generator difference quotient
through: the quotient based at `T x` is `T` applied to the quotient based at `x`. -/
theorem tendsto_genQuot_map_of_commute (S : StronglyContinuousSemigroup X) (T : X →L[ℝ] X)
    (hT : ∀ (s : ℝ≥0) (x : X), S s (T x) = T (S s x)) {x y : X}
    (h : Filter.Tendsto (fun t => (1 / t) • (S.realOperator t x - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y)) :
    Filter.Tendsto (fun t => (1 / t) • (S.realOperator t (T x) - T x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (T y)) := by
  refine (T.continuous.continuousAt.tendsto.comp h).congr'
    (Filter.Eventually.of_forall fun t => ?_)
  -- Beta-reduce the applied lambda.
  dsimp only
  rw [Function.comp_apply, S.realOperator_def, hT, map_smul, map_sub]

/-- The difference quotient based at `S s x` is `S s` applied to the difference quotient
based at `x`. -/
private theorem tendsto_genQuot_apply (S : StronglyContinuousSemigroup X) (s : ℝ≥0) {x y : X}
    (h : Filter.Tendsto (fun t => (1 / t) • (S.realOperator t x - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y)) :
    Filter.Tendsto (fun t => (1 / t) • (S.realOperator t (S s x) - S s x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (S s y)) :=
  S.tendsto_genQuot_map_of_commute (S s)
    (fun r x => by rw [← S.map_add_apply, add_comm, S.map_add_apply]) h

/-- Every semigroup operator preserves the domain of the infinitesimal generator. -/
theorem map_mem_domain (S : StronglyContinuousSemigroup X) (s : ℝ≥0) {x : X} (hx : x ∈ S.domain) :
    S s x ∈ S.domain := by
  rw [S.mem_domain_iff_tendsto] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨S s y, S.tendsto_genQuot_apply s hy⟩

/-- Every semigroup operator preserves the domain of the infinitesimal generator, as the domain of
the partially defined operator `S.generator`. -/
theorem map_mem_generator_domain (S : StronglyContinuousSemigroup X) (s : ℝ≥0) {x : X}
    (hx : x ∈ S.generator.domain) : S s x ∈ S.generator.domain := by
  rw [S.generator_domain] at hx ⊢
  exact S.map_mem_domain s hx

/-- The infinitesimal generator commutes with every semigroup operator on its domain. -/
theorem generator_map (S : StronglyContinuousSemigroup X) (s : ℝ≥0) (x : S.domain) :
    S.generator ⟨S s x, by
      rw [S.generator_domain]
      exact S.map_mem_domain s x.property⟩ =
      S s (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) := by
  apply S.generator_eq_of_tendsto (S.map_mem_domain s x.property)
  exact S.tendsto_genQuot_apply s (S.generator_tendsto x)

/-- The generator commutes with the semigroup on its domain. This is `generator_map` for elements of
the domain of the generator as a partially defined linear map. -/
theorem generator_map_generator_domain (S : StronglyContinuousSemigroup X) (s : ℝ≥0)
    (x : S.generator.domain) :
    S.generator ⟨S s x, S.map_mem_generator_domain s x.property⟩ = S s (S.generator x) :=
  S.generator_map s ⟨x, S.generator_domain ▸ x.property⟩

/-- Real-time form of domain invariance. At negative times the real-time operator is the
identity. -/
theorem realOperator_mem_domain (S : StronglyContinuousSemigroup X) {s : ℝ}
    {x : X} (hx : x ∈ S.domain) :
    S.realOperator s x ∈ S.domain := by
  rw [S.realOperator_def]
  exact S.map_mem_domain s.toNNReal hx

/-- Real-time form of generator commutation. At negative times the real-time operator is the
identity. -/
theorem realOperator_generator_map (S : StronglyContinuousSemigroup X) {s : ℝ}
    (x : S.domain) :
    S.generator ⟨S.realOperator s x, by
      rw [S.generator_domain]
      exact S.realOperator_mem_domain x.property⟩ =
      S.realOperator s (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) := by
  have hop : S.realOperator s = S s.toNNReal := S.realOperator_def s
  calc
    _ = S.generator ⟨S s.toNNReal x, by
        rw [S.generator_domain]
        exact S.map_mem_domain s.toNNReal x.property⟩ := by
      apply congrArg S.generator
      apply Subtype.ext
      exact congrArg (fun f : X →L[ℝ] X => f x) hop
    _ = S s.toNNReal (S.generator ⟨x, by
        rw [S.generator_domain]
        exact x.property⟩) := S.generator_map s.toNNReal x
    _ = _ := by rw [← hop]

/-- A bounded operator commuting with a strongly continuous semigroup preserves the generator
domain and intertwines the generator there. -/
theorem generator_commute_of_commute (S : StronglyContinuousSemigroup X) (T : X →L[ℝ] X)
    (hT : ∀ (s : ℝ≥0) (y : X), S s (T y) = T (S s y)) (x : S.domain) :
    ∃ hmem : T (x : X) ∈ S.domain,
      S.generator ⟨T (x : X), by rw [S.generator_domain]; exact hmem⟩ =
        T (S.generator ⟨(x : X), by rw [S.generator_domain]; exact x.property⟩) := by
  have hlim := S.tendsto_genQuot_map_of_commute T hT (S.generator_tendsto x)
  have hmem : T (x : X) ∈ S.domain :=
    (S.mem_domain_iff_tendsto _).mpr ⟨_, hlim⟩
  exact ⟨hmem, S.generator_eq_of_tendsto hmem hlim⟩

end StronglyContinuousSemigroup

end TauCeti.Semigroups
