/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.Continuity
import TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Averages

/-!
# Pushforwards of a pseudodifferential operator by a compact group depend continuously on the group

Let `M` be a compact manifold of positive dimension on which a compact Lie group `G` acts smoothly
by diffeomorphisms `ρ g`. The pushforward `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` of a classical
pseudodifferential operator `P` of order `m` on `C^∞(M, ℂ)` is one of order `m`. This file proves
that it depends continuously on `g` in the topology of the classical pseudodifferential operators of
order `m`: the chart symbols of `(ρ g)_* P` converge in every coefficient and remainder seminorm
(`TauCeti.continuous_pushforwardOperator_classicalPseudodifferentialOperators`).

The values `((ρ g)_* P) u (x)` depend continuously on `g`, because `P` maps smooth families of
functions to continuous families
(`TauCeti.continuous_apply_of_mem_classicalPseudodifferentialOperators`). The average of the
pushforwards over any finite measure on `G` is a classical pseudodifferential operator of order `m`
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`).
By `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_exists_eq_integral` these two
facts imply continuity in every seminorm. The version for operators between vector bundles is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Continuity`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (the conjugates of an operator by a compact group depend
  continuously on the group element, so that they can be averaged).
-/

public section

noncomputable section

open Diffeomorph MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G] [FiniteDimensional ℝ E] [I.Boundaryless] [NeZero n]

/-- **Conjugation continuity.** Let a compact Lie group `G` act on a compact manifold `M` of
positive dimension by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth. For a classical
pseudodifferential operator `P` of order `m` on the complex-valued smooth functions on `M`, the
pushforward `(ρ g)_* P`, `u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹`, depends continuously on `g` in the topology of
the classical pseudodifferential operators of order `m`. -/
theorem continuous_pushforwardOperator_classicalPseudodifferentialOperators
    {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
    (hρ : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    Continuous fun g ↦ (⟨(ρ g).pushforwardOperator P,
      pushforwardOperator_mem_classicalPseudodifferentialOperators (ρ g) hP⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  borelize G
  refine classicalPseudodifferentialOperators.continuous_of_forall_exists_eq_integral
    (fun u x ↦ ?_) fun ν _ ↦ ?_
  · -- `(g, x) ↦ ρ g x` is smooth, being `(g, x) ↦ (ρ g⁻¹)⁻¹ x`.
    have hρ' : ContMDiff (I.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
        fun p : G × M ↦ ρ p.1 p.2 :=
      (hρ.comp (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)).congr fun p ↦ by
        simp only [Function.comp_apply, map_inv]
        rfl
    have h := continuous_apply_of_mem_classicalPseudodifferentialOperators hP (I := I)
      (u := fun g : G ↦ (ρ g).compRightComplexAlgEquiv u)
      ((u.contMDiff.comp hρ').congr fun z ↦ by simp)
    simp only [pushforwardOperator_apply_apply]
    exact h.comp (continuous_id.prodMk
      (hρ.continuous.comp (continuous_id.prodMk continuous_const)))
  · obtain ⟨Q, hQm, hQ⟩ :=
      exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator ν hρ hP
    exact ⟨⟨Q, hQm⟩, fun u x ↦ (hQ u x).2⟩

end TauCeti
