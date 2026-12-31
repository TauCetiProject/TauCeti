/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Cuspidal
public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Basic

/-!
# Constant terms and finite Hecke operators

Let `G` be a real Lie group, `D` a topological group, `Γ` and `N` subgroups of `G × D` for which
constant terms are defined. Right translation by `D` commutes with the constant term along `N`,
which is an integral over left translations. Hence so do the finite Hecke operators: for a locally
constant function `a` with compact support on `D`,

`R(a) f_N = (R(a) f)_N`, where `R(a) f (x, t) = ∫ a(s) f (x, t s) dν(s)`,

and likewise for the operators `∑ b(t) f (x, s t)` of the Hecke algebra of a pair `(D, J)`, which
are finite sums over representatives `t` of cosets of `J`. In particular both preserve the cuspidal
functions.

## Main results

* `TauCeti.adelicSmoothFunctions.integratedAction_constantTerm`: the constant term commutes with
  `R(a)`.
* `TauCeti.adelicSmoothFunctions.heckeOperator_constantTerm`: it commutes with the Hecke operators
  of a pair `(D, J)`.
* `TauCeti.adelicSmoothFunctions.integratedAction_mem_cuspidalFunctions`,
  `TauCeti.adelicSmoothFunctions.heckeOperator_mem_cuspidalFunctions`: the cuspidal functions are
  stable under both.

## References

* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §3.4, p. 18, and Definition 6.13,
  p. 31.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.10, p. 19.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.adelicSmoothFunctions

open HaarMeasureWithValues LocallyConstant Representation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] {Γ : Subgroup (G × D)}

section Hecke

variable [ContinuousConstSMul (ConjAct D) D] {J : Subgroup D}

/-- The Hecke operators of functions on `D` preserve left invariance under a subgroup `Γ` of
`G × D`. -/
theorem heckeOperator_mem_leftInvariant (b : D → ℂ) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariant I Γ) :
    (finiteRightTranslate I G D).heckeOperator J b f ∈ leftInvariant I Γ :=
  heckeOperator_apply_mem (fun t _ _ hf ↦ finiteRightTranslate_mem_leftInvariant hf t) hf

end Hecke

variable [IsTopologicalGroup G] [IsTopologicalGroup D]

section ConstantTerm

variable {N : Subgroup (G × D)} [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

/-- **The constant term commutes with the finite Hecke operators**: `R(a) f_N = (R(a) f)_N` for
every locally constant function `a` with compact support on `D`. -/
theorem integratedAction_constantTerm (ν : HaarMeasureWithValues ℂ D)
    (a : compactlySupported ℂ D ℂ) (f : leftInvariant I Γ) :
    integratedAction ν (finiteRightTranslate I G D) a (constantTerm I Γ N f) =
      constantTerm I Γ N ⟨integratedAction ν (finiteRightTranslate I G D) a f,
        integratedAction_mem_leftInvariant ν a f.property⟩ := by
  have h := map_integratedAction ν _ (constantTermFiniteIntertwiningMap I Γ N) a
    ⟨f, mem_leftInvariantFiniteSubrepresentation.2 f.property⟩
  rw [constantTermFiniteIntertwiningMap_apply, constantTermFiniteIntertwiningMap_apply] at h
  rw [← h]
  exact congrArg _ (Subtype.ext <|
    coe_integratedAction_toRepresentation ν _ (leftInvariantFiniteSubrepresentation I Γ) a _)

/-- **The constant term commutes with the Hecke operators of a pair** `(D, J)`: for a function `b`
on `D`, the sum `∑ b(t) f (x, s t)` over representatives `t` of the cosets of `J` commutes with the
constant term. If `b` is supported on infinitely many cosets, the operator is `0` by convention. -/
theorem heckeOperator_constantTerm (J : Subgroup D) (b : D → ℂ) (f : leftInvariant I Γ) :
    (finiteRightTranslate I G D).heckeOperator J b (constantTerm I Γ N f) =
      constantTerm I Γ N ⟨(finiteRightTranslate I G D).heckeOperator J b f,
        heckeOperator_mem_leftInvariant b f.property⟩ := by
  by_cases hb : (support fun q : D ⧸ J ↦ b q.out).Finite
  swap
  · simp only [heckeOperator_eq_zero_of_infinite_support hb, LinearMap.zero_apply]
    exact (map_zero _).symm
  have h := heckeOperator_apply_map (ρ' := finiteRightTranslate I G D) hb
    (constantTermFiniteIntertwiningMap I Γ N).toLinearMap
    (fun t _ ↦ (constantTermFiniteIntertwiningMap I Γ N).isIntertwining _ _ t)
    ⟨f, mem_leftInvariantFiniteSubrepresentation.2 f.property⟩
  have h' := heckeOperator_apply_map (ρ' := finiteRightTranslate I G D) hb
    (leftInvariantFiniteSubrepresentation I Γ).subtype.toLinearMap
    (fun t _ ↦ (leftInvariantFiniteSubrepresentation I Γ).subtype.isIntertwining _ _ t)
    ⟨f, mem_leftInvariantFiniteSubrepresentation.2 f.property⟩
  simp only [IntertwiningMap.toLinearMap_apply, constantTermFiniteIntertwiningMap_apply] at h
  rw [← h]
  exact congrArg _ (Subtype.ext (by simpa using h'))

end ConstantTerm

section Cuspidal

variable {ι : Type*} {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  {f : leftInvariant I Γ}

/-- Cuspidal functions are stable under the finite Hecke operators `R(a)`. -/
theorem integratedAction_mem_cuspidalFunctions (hf : f ∈ cuspidalFunctions I Γ N)
    (ν : HaarMeasureWithValues ℂ D) (a : compactlySupported ℂ D ℂ) :
    ⟨integratedAction ν (finiteRightTranslate I G D) a f,
      integratedAction_mem_leftInvariant ν a f.property⟩ ∈ cuspidalFunctions I Γ N := by
  rw [mem_cuspidalFunctions_iff] at hf ⊢
  intro i
  rw [← integratedAction_constantTerm, hf i, map_zero]

/-- Cuspidal functions are stable under the Hecke operators of a pair `(D, J)`. -/
theorem heckeOperator_mem_cuspidalFunctions (hf : f ∈ cuspidalFunctions I Γ N) (J : Subgroup D)
    (b : D → ℂ) :
    ⟨(finiteRightTranslate I G D).heckeOperator J b f,
      heckeOperator_mem_leftInvariant b f.property⟩ ∈ cuspidalFunctions I Γ N := by
  rw [mem_cuspidalFunctions_iff] at hf ⊢
  intro i
  rw [← heckeOperator_constantTerm, hf i, map_zero]

end Cuspidal

end TauCeti.adelicSmoothFunctions
