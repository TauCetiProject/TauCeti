/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Amenable.FixedPoint
public import TauCeti.MeasureTheory.Measure.RadonProbability.Basic
public import TauCeti.Topology.Algebra.Group.UCB.Orbit
import TauCeti.GroupTheory.Amenable.Solvable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Action

/-!
# Invariant probability measures for actions of amenable and solvable groups

Let a topological group `G` act on a compact Hausdorff space `X`, with the action map
`G × X → X` jointly continuous, and give `X` its Borel σ-algebra. For a mean `m` on `UCB G` and a
point `x ∈ X`, the functional

```text
h ↦ m (g ↦ h (g • x))
```

on `C(X, ℝ)` is linear, nonnegative on nonnegative functions and takes the value `1` at `1`,
because the orbit functions `g ↦ h (g • x)` lie in `UCB G` (`TauCeti.UCB.compOrbitAlgHom`). By the
Riesz–Markov–Kakutani theorem it is integration against a regular Borel probability measure on `X`,
the *orbit probability* `m.orbitRadonProbability x`: the push-forward of `m` along the orbit map
`g ↦ g • x`. For the mean of evaluation at `g` it is the Dirac mass at `g • x`.

Pushing the orbit probability forward along `g • ·` gives the orbit probability of `g • m`, where
`G` acts on its means by `(g • m) f = m (L_(g⁻¹) f)`. A left-invariant mean is a fixed point of
that action, so its orbit probability is invariant under `G`. Hence every jointly continuous action
of an amenable topological group on a nonempty compact Hausdorff space preserves a regular Borel
probability measure. No separation or countability hypothesis on `G` and no metrizability of `X`
is needed.

A solvable group needs no topology at all. If it acts on `X` by homeomorphisms, give it the
discrete topology: the action map `G × X → X` is then jointly continuous, and the group is amenable
because every solvable topological group is (`TauCeti.Amenable.of_isSolvable`). So the action
preserves a regular Borel probability measure.

## Main definitions

* `TauCeti.Mean.orbitRadonProbability m x`: the regular Borel probability on `X` integrating `h`
  to `m (g ↦ h (g • x))`.

## Main results

* `TauCeti.Mean.integral_orbitRadonProbability`: its integrals of continuous functions.
* `TauCeti.Mean.map_smul_orbitRadonProbability`: pushing the orbit probability forward along
  `g • ·` gives the orbit probability of `g • m`.
* `TauCeti.Mean.IsLeftInvariant.smulInvariantMeasure_orbitRadonProbability`: the orbit
  probability of a left-invariant mean is invariant.
* `TauCeti.exists_regular_smulInvariantMeasure_of_amenable`: a jointly continuous action of an
  amenable topological group on a nonempty compact Hausdorff space preserves a regular Borel
  probability measure.
* `TauCeti.exists_regular_smulInvariantMeasure_of_isSolvable`: an action of a solvable group by
  homeomorphisms of a nonempty compact Hausdorff space preserves a regular Borel probability
  measure.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.1.
* F. P. Greenleaf, *Invariant means on topological groups and their applications* (1969).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

section Amenable

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]

namespace Mean

/-- The orbit probability of a mean `m` on `UCB G` at a point `x`: the regular Borel probability
measure on `X` that integrates each continuous `h : X → ℝ` to `m (g ↦ h (g • x))`. It is the
push-forward of `m` along the orbit map `g ↦ g • x`. -/
def orbitRadonProbability (m : Mean G) (x : X) : RadonProbability X :=
  RadonProbability.ofFunctional
    ((m.toContinuousLinearMap : UCB G →ₗ[ℝ] ℝ) ∘ₗ (UCB.compOrbitAlgHom x).toLinearMap)
    (by simp [m.map_one])
    fun h hh ↦ by
      have : (0 : UCB G) ≤ UCB.compOrbitAlgHom x h :=
        UCB.le_def.2 fun g ↦ by simpa using hh (g • x)
      simpa using map_nonneg m this

/-- The orbit probability of `m` at `x` integrates `h` to `m (g ↦ h (g • x))`. -/
@[simp]
theorem integral_orbitRadonProbability (m : Mean G) (x : X) (h : C(X, ℝ)) :
    ∫ y, h y ∂(m.orbitRadonProbability x).toMeasure = m (UCB.compOrbitAlgHom x h) := by
  simp [orbitRadonProbability]

/-- The orbit probability of the evaluation mean at `g` is the Dirac mass at `g • x`. -/
@[simp]
theorem orbitRadonProbability_eval (g : G) (x : X) :
    (eval G g).orbitRadonProbability x = RadonProbability.dirac (g • x) :=
  RadonProbability.ext_of_integral_eq_on_continuousMap fun h ↦ by simp

/-- **Equivariance.** Pushing the orbit probability of `m` forward along `g • ·` gives the orbit
probability of `g • m`. -/
@[simp]
theorem map_smul_orbitRadonProbability (g : G) (m : Mean G) (x : X) :
    RadonProbability.map ⟨(g • ·), continuous_const_smul g⟩ (m.orbitRadonProbability x) =
      (g • m).orbitRadonProbability x :=
  RadonProbability.ext_of_integral_eq_on_continuousMap fun h ↦ by
    rw [integral_orbitRadonProbability, smul_apply, UCB.leftTranslation_compOrbitAlgHom,
      ← integral_orbitRadonProbability, RadonProbability.integral_map]
    simp

/-- The orbit probability of a left-invariant mean is invariant under the action of `G`. -/
theorem IsLeftInvariant.smulInvariantMeasure_orbitRadonProbability {m : Mean G}
    (hm : m.IsLeftInvariant) (x : X) :
    SMulInvariantMeasure G X (m.orbitRadonProbability x).toMeasure := by
  rw [← RadonProbability.coe_toProbabilityMeasure,
    ProbabilityMeasure.smulInvariantMeasure_iff_forall_smul_eq]
  refine fun g ↦ ProbabilityMeasure.toMeasure_injective ?_
  -- Equivariance and `g • m = m`: pushing forward along `g • ·` fixes the orbit probability.
  have hg := congrArg RadonProbability.toMeasure (map_smul_orbitRadonProbability g m x)
  rw [RadonProbability.toMeasure_map, isLeftInvariant_iff_forall_smul_eq.1 hm g] at hg
  simpa using hg

end Mean

/-- **Invariant measures for amenable groups.** A jointly continuous action of an amenable
topological group on a nonempty compact Hausdorff space preserves a regular Borel probability
measure. -/
theorem exists_regular_smulInvariantMeasure_of_amenable [Amenable G] [Nonempty X] :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X).Regular ∧
      SMulInvariantMeasure G X (μ : Measure X) := by
  obtain ⟨m, hm⟩ := (amenable_iff G).1 ‹_›
  let x : X := Classical.arbitrary X
  refine ⟨(m.orbitRadonProbability x).toProbabilityMeasure, ?_, ?_⟩ <;>
    rw [RadonProbability.coe_toProbabilityMeasure]
  · infer_instance
  · exact hm.smulInvariantMeasure_orbitRadonProbability x

end Amenable

/-- **Invariant measures for solvable groups.** An action of a solvable group on a nonempty
compact Hausdorff space by homeomorphisms preserves a regular Borel probability measure. The group
carries no topology. -/
theorem exists_regular_smulInvariantMeasure_of_isSolvable {G X : Type*} [Group G]
    [Group.IsSolvable G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X).Regular ∧
      SMulInvariantMeasure G X (μ : Measure X) := by
  -- With the discrete topology `G` is an amenable topological group acting jointly continuously.
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : ContinuousSMul G X := ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩
  exact exists_regular_smulInvariantMeasure_of_amenable (G := G)

end TauCeti
