/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Transverse
public import TauCeti.Dynamics.Ergodic.OrbitChart.Visits
public import TauCeti.Geometry.Lie.Subgroup.AnalyticNull
public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Returns
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Transverse returns outside an algebraic set

Let `N ≤ H` be subgroups of `G`. Let `μ` be an `N`-invariant probability measure
with minimal algebraic support `H` at `x`. Suppose the action of `N` is jointly
measurable and the `H`-orbit of `x` has full measure.
`TauCeti.IsMinimalAlgebraicSupport.exists_transverse_returns_tendsto_one_notMem`
gives a sequence of returns to any set whose complement has sufficiently small measure.
The group elements lie in `H` and tend to the identity. They avoid any prescribed
algebraic set that does not contain `H` and is stable under right multiplication
by `N`. Their matrix displacements have zero projection onto the tangent space
of `N`. The case `H = ⊤` gives returns for full minimal algebraic support in `G`.

First pass to a measurable subset of the target with the same measure of the
complement. Choose a small return outside the algebraic set. Multiply it on both sides
by elements of `N` to put it in the transverse slice. Simultaneous visits preserve
the return property. Almost every left parameter preserves avoidance of the
algebraic set. These returns supply the sequence for the negative weight space
argument in the proof of measure classification.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
  groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  §3, pp. 356–358 and §10, pp. 386–387. We use minimal algebraic support
  for the first return and a linear projection for the transverse slice.
-/

public section

open MvPolynomial Subgroup
open Set Filter Topology MeasureTheory MulAction
open scoped ENNReal Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti.IsMinimalAlgebraicSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [MulAction G X]
  {N H : Subgroup G} [MeasurableSpace N] [BorelSpace N] [MeasurableSMul₂ N X]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure N X μ] {x : X}

/-- Let `μ` be an `N`-invariant probability measure with minimal algebraic support
`H` at `x`. Suppose `N ≤ H`, the action of `N` is jointly measurable, and the `H`-orbit
of `x` has full measure. There is `ε > 0` such that the following holds for every
set `Q` with `μ Qᶜ < ε`.
Let `S` be an algebraic set that does not contain `H` and is stable under right
multiplication by `N`. There is a sequence in `H` outside `S` that tends to the
identity. Each element sends some point of `Q` into `Q`, and the projection `π`
of its matrix displacement onto the tangent space of `N` is zero. -/
theorem exists_transverse_returns_tendsto_one_notMem
    (hmin : IsMinimalAlgebraicSupport (matrixCoordinates ρ) x μ (H : Set G))
    (hNH : N ≤ H)
    (hρ : IsClosedEmbedding ρ) (hN : IsClosed (N : Set G))
    (π : Matrix ι ι ℝ →ₗ[ℝ] linearTangent ρ N)
    (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)
    (hs : μ (orbit H x)ᶜ = 0) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, μ Qᶜ < ε →
      ∀ S : Set G, IsAlgebraicSet (matrixCoordinates ρ) S → ¬ (H : Set G) ⊆ S →
      (∀ g ∈ S, ∀ n ∈ N, g * n ∈ S) →
      ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧
        ∀ i, g i ∈ H ∧ g i ∉ S ∧ π ((ρ (g i)).val - 1) = 0 ∧ ∃ y ∈ Q, g i • y ∈ Q := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  obtain ⟨k, B, P, h, hp⟩ := exists_isTangentFrame_of_projection hN π hπ
  have hmem := h.linearExp_mem hρ.injective
  let f (u : Fin k → ℝ) : N := ⟨_, hmem u⟩
  have hμ (u) : MeasurePreserving (f u • ·) μ μ := measurePreserving_smul (f u) μ
  obtain ⟨r, hr, hcorr⟩ := h.exists_transverse_correction hρ
  have hcont : Continuous f :=
    (continuous_linearExp hρ.isEmbedding B.continuous h.mem).subtype_mk hmem
  obtain ⟨ε, hε, hpair⟩ :=
    exists_pos_measure_set_simultaneous_visits (R := 1)
      ((hcont.measurable.comp measurable_fst).smul measurable_snd) hμ 2 hr
  refine ⟨ε, hε, fun Q hq S hS hproper hn ↦ ?_⟩
  have hsub : (toMeasurable μ Qᶜ)ᶜ ⊆ Q := compl_subset_comm.mpr (subset_toMeasurable μ _)
  obtain ⟨A, -, ha, hA⟩ := hpair (toMeasurable μ Qᶜ)ᶜ (measurableSet_toMeasurable _ _).compl
    (by rwa [compl_compl, measure_toMeasurable])
  obtain ⟨z, ⟨hz, _⟩, hret⟩ :=
    hmin.exists_forall_mem_nhds_exists_return_notMem
      (hasAlgebraicTranslates_matrixCoordinates ρ) hs ha
  suffices hsmall : ∃ᶠ b in 𝓝 (1 : G),
      b ∈ H ∧ b ∉ S ∧ π ((ρ b).val - 1) = 0 ∧ ∃ y ∈ Q, b • y ∈ Q from
    exists_seq_forall_of_frequently hsmall
  refine frequently_iff.mpr ?_
  intro V hv
  obtain ⟨a, haH, ⟨θ, ht, hi, hc⟩, hnot, haz⟩ := hret _ (hcorr V hv) S hS hproper
  obtain ⟨u, hu, hgood, hx, hy⟩ := hA _ haz _ hz θ ht hi _
    (TauCeti.ae_linearExp_mul_notMem_of_isAlgebraicSet hρ.injective h.mem hS hnot)
  simp only [f, Subgroup.mk_smul] at hx hy
  obtain ⟨hv', he⟩ := hc u hu
  refine ⟨_, hv', ?_, ?_, (hp _).mp he, _, hsub hy, ?_⟩
  · exact H.mul_mem (H.mul_mem (hNH (hmem u)) haH) (H.inv_mem (hNH (hmem (θ u))))
  · intro hbad
    have hh := hn _ hbad _ (hmem (θ u))
    rw [inv_mul_cancel_right] at hh
    exact hgood hh
  rw [mul_smul, inv_smul_smul, mul_smul]
  exact hsub hx

end TauCeti.IsMinimalAlgebraicSupport
