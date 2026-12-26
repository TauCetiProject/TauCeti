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

/-!
# Transverse returns outside an algebraic set

`Subgroup.exists_adjusted_returns` gives returns to a set of large measure
that tend to the identity in a transverse slice. The slice is the zero
set of a projection of the displacement onto the tangent space.
This supplies the return sequence for the negative weight space argument
in the proof of measure classification.

First choose a small return outside the
exceptional algebraic set. Correct this return on the left and right
by elements of the invariant subgroup. Simultaneous visits preserve
the return property. Analyticity preserves avoidance for almost all
left parameters.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
  groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  §3, pp. 356–358 and §10, pp. 386–387. We use minimal algebraic support
  for the first return and a linear projection for the transverse slice.
-/

public section

open MvPolynomial TauCeti
open Set Filter Topology MeasureTheory MulAction
open scoped ENNReal Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}

variable [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  [IsPretransitive G X] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) (hN : IsClosed (N : Set G))
  (π : Matrix ι ι ℝ →ₗ[ℝ] linearTangent ρ N)
  (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)
  (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure N X μ]
  (x : X) (hmin : TauCeti.IsMinimalAlgebraicSupport (matrixCoordinates ρ) x μ univ)

include hρ hN hπ hmin in
/-- Every sufficiently large measurable set has small returns whose
displacements are transverse to the invariant subgroup and avoid the
specified proper right-invariant algebraic set. -/
theorem exists_adjusted_returns :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, MeasurableSet Q → μ Qᶜ < ε →
      ∀ S : Set G, IsAlgebraicSet (matrixCoordinates ρ) S → S ≠ univ →
      (∀ g ∈ S, ∀ n ∈ N, g * n ∈ S) →
      ∃ g : ℕ → G, Tendsto g atTop (𝓝 1) ∧
        ∀ i, g i ∉ S ∧ π ((ρ (g i)).val - 1) = 0 ∧ ∃ y ∈ Q, g i • y ∈ Q := by
  have : SecondCountableTopology (Matrix.GeneralLinearGroup ι ℝ) :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have := hρ.isEmbedding.secondCountableTopology
  obtain ⟨k, B, P, h, hp⟩ := exists_isTangentFrame_of_projection hN π hπ
  let f (u) := linearExp ρ (B u)
  have hμ (u) : MeasurePreserving (f u • ·) μ μ :=
    measurePreserving_smul (⟨_, h.linearExp_mem hρ.injective u⟩ : N) μ
  obtain ⟨r, hr, hcorr⟩ := h.exists_transverse_correction hρ
  have hcont := TauCeti.continuous_linearExp hρ.isEmbedding B.continuous h.mem
  obtain ⟨ε, hε, hpair⟩ :=
    exists_pos_measure_set_simultaneous_visits (R := 1)
      ((hcont.comp continuous_fst).smul continuous_snd).measurable hμ 2 hr
  refine ⟨ε, hε, fun Q hQ hq S hS hs hn ↦ ?_⟩
  obtain ⟨A, -, ha, hA⟩ := hpair Q hQ hq
  have horb : orbit (⊤ : Subgroup G) x = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨⟨g, trivial⟩, rfl⟩
  obtain ⟨z, ⟨hz, _⟩, hret⟩ :=
    TauCeti.IsMinimalAlgebraicSupport.exists_forall_mem_nhds_exists_return_notMem
      (H := ⊤) hmin (hasAlgebraicTranslates_matrixCoordinates ρ) (by simp [horb]) ha
  have hsmall (V : Set G) (hv : V ∈ 𝓝 (1 : G)) :
      ∃ b ∈ V, b ∉ S ∧ π ((ρ b).val - 1) = 0 ∧ ∃ y ∈ Q, b • y ∈ Q := by
    obtain ⟨a, _, ⟨θ, ht, hi, hc⟩, hnot, haz⟩ := hret _ (hcorr V hv) S hS
      (fun he ↦ hs (eq_univ_of_forall fun g ↦ he (Subgroup.mem_top g)))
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
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose g hg hg' using fun i ↦ hsmall (V i) (hV.mem i)
  exact ⟨g, hV.tendsto hg, hg'⟩

end Subgroup
