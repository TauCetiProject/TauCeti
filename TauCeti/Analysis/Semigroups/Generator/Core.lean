/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Core

/-!
# Cores of semigroup generators

For a strongly continuous contraction semigroup with generator `A`, a submodule of `D(A)` is
a core if the range of its restriction of `λ • I - A` is dense for some `λ > 0`. In that case
the submodule itself is dense, and the shifted range is dense for every `λ > 0`.

For any strongly continuous semigroup, a dense invariant submodule of the generator domain
is a core. The Laplace resolvent preserves the closure of the shifted range and sends the
shift of each vector of the submodule back to that vector.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Chapter 1, Propositions 3.1 and 3.3, p. 17.
-/

public section

open scoped NNReal

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A dense submodule of the generator domain which is invariant under every semigroup
operator is a core of the generator. -/
theorem StronglyContinuousSemigroup.generator_hasCore_of_invariant
    (S : StronglyContinuousSemigroup X) {D : Submodule ℝ X} (hD : D ≤ S.generator.domain)
    (hd : Dense (D : Set X)) (hInv : ∀ (t : ℝ≥0) ⦃x : X⦄, x ∈ D → S t x ∈ D) :
    S.generator.HasCore D := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let lambda := ω + 1
  have hlambda : ω < lambda := by simp [lambda]
  have hR := S.isResolventAt_generator hb hlambda
  let B := S.generator.domRestrict D
  let K := (LinearMap.range (B.smulSub lambda)).topologicalClosure
  refine (LinearPMap.hasCore_iff_denseRange_smulSub hD hR.mem_continuousResolventSet).2 ?_
  -- Use the Laplace integral to send the shift of a vector of D back into K.
  refine dense_closure.1 (hd.mono fun x hx ↦ ?_)
  let u : B.domain := ⟨x, LinearPMap.domRestrict_domain S.generator ▸ ⟨hx, hD hx⟩⟩
  let v : S.generator.domain := ⟨x, hD hx⟩
  have hu : B u = S.generator v := LinearPMap.domRestrict_apply rfl
  have hmem (t : ℝ) : S.realOperator t (B.smulSub lambda u) ∈ K := by
    rw [S.realOperator_def]
    let w : B.domain := ⟨S t.toNNReal x, LinearPMap.domRestrict_domain S.generator ▸
      ⟨hInv t.toNNReal hx, hD (hInv t.toNNReal hx)⟩⟩
    have hw : B w = S.generator ⟨S t.toNNReal x, S.map_mem_generator_domain _ (hD hx)⟩ :=
      LinearPMap.domRestrict_apply rfl
    apply Submodule.le_topologicalClosure
    refine ⟨w, ?_⟩
    rw [LinearPMap.smulSub_apply, LinearPMap.smulSub_apply, map_sub, map_smul, hu, hw,
      ← S.generator_map_generator_domain t.toNNReal v]
  have hIntegral : S.resolvent hb lambda hlambda (B.smulSub lambda u) ∈ K := by
    rw [S.resolvent_apply]
    exact MeasureTheory.integral_mem_of_isClosed (𝕜 := ℝ)
      (Submodule.isClosed_topologicalClosure _)
      (Filter.Eventually.of_forall fun t ↦ K.smul_mem _ (hmem t))
  rw [LinearPMap.smulSub_apply, hu, hR.apply_smul_sub v] at hIntegral
  have hxK : x ∈ (K : Set X) := hIntegral
  simpa only [K, B, Submodule.topologicalClosure_coe, LinearMap.coe_range] using hxK

namespace ContractionSemigroup

/-- At each positive shift, a submodule of the generator domain of a contraction semigroup is
a core exactly when the shift of the restriction has dense range. -/
theorem generator_hasCore_iff_denseRange_smulSub (S : ContractionSemigroup X)
    {D : Submodule ℝ X} (hD : D ≤ S.toStronglyContinuousSemigroup.generator.domain)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    S.toStronglyContinuousSemigroup.generator.HasCore D ↔
      DenseRange ((S.toStronglyContinuousSemigroup.generator.domRestrict D).smulSub lambda) :=
  LinearPMap.hasCore_iff_denseRange_smulSub hD (S.mem_continuousResolventSet_generator hlambda)

/-- A submodule of the generator domain of a contraction semigroup is a core exactly
when it is dense and some positive shift of the restriction has dense range. -/
theorem generator_hasCore_iff_exists_denseRange_smulSub (S : ContractionSemigroup X)
    {D : Submodule ℝ X} (hD : D ≤ S.toStronglyContinuousSemigroup.generator.domain) :
    S.toStronglyContinuousSemigroup.generator.HasCore D ↔
      Dense (D : Set X) ∧
        ∃ lambda : ℝ, 0 < lambda ∧
          DenseRange ((S.toStronglyContinuousSemigroup.generator.domRestrict D).smulSub lambda) :=
  ⟨fun h ↦ ⟨h.dense S.toStronglyContinuousSemigroup.dense_generator_domain,
      1, one_pos, (S.generator_hasCore_iff_denseRange_smulSub hD one_pos).1 h⟩,
    fun ⟨_, _, hlambda, h⟩ ↦ (S.generator_hasCore_iff_denseRange_smulSub hD hlambda).2 h⟩

end ContractionSemigroup

end TauCeti.Semigroups
