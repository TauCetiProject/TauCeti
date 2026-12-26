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

Let `μ` be an `N`-invariant probability with full minimal algebraic support in `G`.
Suppose the orbit of the base point has full measure.
`TauCeti.IsMinimalAlgebraicSupport.exists_transverse_returns_tendsto_one_notMem`
gives a sequence of returns to any measurable set of sufficiently large measure.
The group elements tend to the identity and avoid any prescribed proper algebraic
set stable under right multiplication by `N`. Their matrix displacements have zero
projection onto the tangent space of `N`.

First choose a small return outside the algebraic set. Multiply it on both sides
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

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  {N : Subgroup G} {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure N X μ] {x : X}

/-- Let `μ` be an `N`-invariant probability with full minimal algebraic support in `G`.
Suppose the orbit of `x` has full measure. There is `ε > 0` such that for each
measurable `Q` with `μ Qᶜ < ε` and each proper algebraic set `S` stable under right
multiplication by `N`, there is a sequence of group elements outside `S` that tends
to the identity. Each element sends some point of `Q` into `Q`, and the projection
`π` of its matrix displacement onto the tangent space of `N` is zero. -/
theorem exists_transverse_returns_tendsto_one_notMem
    (hmin : IsMinimalAlgebraicSupport (matrixCoordinates ρ) x μ univ)
    (hρ : IsClosedEmbedding ρ) (hN : IsClosed (N : Set G))
    (π : Matrix ι ι ℝ →ₗ[ℝ] linearTangent ρ N)
    (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)
    (hs : μ (orbit G x)ᶜ = 0) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∀ S : Set G, IsAlgebraicSet (matrixCoordinates ρ) S → S ≠ univ →
      (∀ g ∈ S, ∀ n ∈ N, g * n ∈ S) →
      ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧
        ∀ i, g i ∉ S ∧ π ((ρ (g i)).val - 1) = 0 ∧ ∃ y ∈ Q, g i • y ∈ Q := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  obtain ⟨k, B, P, h, hp⟩ := exists_isTangentFrame_of_projection hN π hπ
  let f (u) := linearExp ρ (B u)
  have hμ (u) : MeasurePreserving (f u • ·) μ μ :=
    measurePreserving_smul (⟨_, h.linearExp_mem hρ.injective u⟩ : N) μ
  obtain ⟨r, hr, hcorr⟩ := h.exists_transverse_correction hρ
  have hcont : Continuous f := continuous_linearExp hρ.isEmbedding B.continuous h.mem
  obtain ⟨ε, hε, hpair⟩ :=
    exists_pos_measure_set_simultaneous_visits (R := 1)
      ((hcont.measurable.comp measurable_fst).smul measurable_snd) hμ 2 hr
  refine ⟨ε, hε, fun Q hQ hq S hS hproper hn ↦ ?_⟩
  obtain ⟨A, -, ha, hA⟩ := hpair Q hQ hq
  have horb : orbit (⊤ : Subgroup G) x = orbit G x :=
    (Subgroup.topEquiv (G := G)).surjective.range_comp (fun g : G ↦ g • x)
  obtain ⟨z, ⟨hz, _⟩, hret⟩ :=
    exists_forall_mem_nhds_exists_return_notMem (H := ⊤) hmin
      (hasAlgebraicTranslates_matrixCoordinates ρ) (by rwa [horb]) ha
  suffices hsmall : ∃ᶠ b in 𝓝 (1 : G), b ∉ S ∧ π ((ρ b).val - 1) = 0 ∧ ∃ y ∈ Q, b • y ∈ Q from
    exists_seq_forall_of_frequently hsmall
  refine frequently_iff.mpr ?_
  intro V hv
  obtain ⟨a, _, ⟨θ, ht, hi, hc⟩, hnot, haz⟩ := hret _ (hcorr V hv) S hS
    (fun he ↦ hproper (eq_univ_of_forall fun g ↦ he (Subgroup.mem_top g)))
  obtain ⟨u, hu, hgood, hx, hy⟩ := hA _ haz _ hz θ ht hi _
    (TauCeti.ae_linearExp_mul_notMem_of_isAlgebraicSet hρ.injective h.mem hS hnot)
  obtain ⟨hv', he⟩ := hc u hu
  refine ⟨_, hv', ?_, (hp _).mp he, _, hy, ?_⟩
  · intro hbad
    have hh := hn _ hbad _ (h.linearExp_mem hρ.injective (θ u))
    rw [inv_mul_cancel_right] at hh
    exact hgood hh
  rw [mul_smul, inv_smul_smul, mul_smul]
  exact hx

end TauCeti.IsMinimalAlgebraicSupport
