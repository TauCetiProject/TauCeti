/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.Evaluation
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.StarConvex
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.Topology.UniformSpace.Extension

/-!
# Continuity up to the boundary of `W^{k,p}` functions on star-shaped domains

Let `Ω ⊆ ℝⁿ` be a bounded open set star-shaped with respect to every point of a ball, and let
`n < k p`, or `p = 1` and `n ≤ k` (`1 ≤ p ≤ ∞`). The continuous representative of
`u ∈ W^{k,p}(Ω)`, its precise representative, is then uniformly continuous on `Ω`, and so extends
continuously to the closure of `Ω`: a Sobolev function above the critical exponent has boundary
values.

For `p < ∞`, restrictions of test functions on `ℝⁿ` are dense in `W^{k,p}(Ω)`
(`TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_forall_starConvex`), and they are
uniformly continuous. Point evaluation is bounded uniformly in the point
(`TauCeti.Wkp.exists_norm_evalL_le`), so the continuous representative is a uniform limit on `Ω` of
uniformly continuous functions. For `p = ∞`, where test functions are not dense, the finite
exponent `r = n + 1` is used instead, through the inclusion `W^{k,∞}(Ω) ⊆ W^{k,r}(Ω)`.

The same holds for every derivative below the critical order: if `u ∈ W^{k+j+1,p}(Ω)`, the
multilinear evaluation of the weak derivative `D^{j+1} u` at directions `m₀, …, m_j` is the value
of an element of `W^{k,p}(Ω)`, the iterated directional derivative, and so it has a uniformly
continuous representative.

## Main results

* `TauCeti.Wkp.uniformContinuousOn_preciseRepresentative`: the precise representative of
  `u ∈ W^{k,p}(Ω)` is uniformly continuous on `Ω`.
* `TauCeti.Wkp.exists_continuousOn_closure_eqOn_preciseRepresentative`: it extends continuously to
  the closure of `Ω`.
* `TauCeti.Wkp.exists_uniformContinuousOn_ae_eq_evalTupleL_iteratedGradient`: the components of
  the weak derivatives below the critical order have uniformly continuous representatives.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.3.4.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory Set Metric TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {x₀ : EuclideanSpace ℝ ι}
  {ρ : ℝ}

/-- The case `p < ∞` of `TauCeti.Wkp.uniformContinuousOn_preciseRepresentative`: on `Ω` the
precise representative is a uniform limit of test functions, through the density of their
restrictions and the uniform bound on point evaluation. -/
private theorem uniformContinuousOn_preciseRepresentative_of_ne_top (hp : p ≠ ∞)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) (u : Wkp μ Ω p k) :
    UniformContinuousOn (preciseRepresentative μ (value k u)) Ω := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_evalL_le μ k p (diam (Ω : Set (EuclideanSpace ℝ ι)) / ρ) hkp
  set M : ℝ := C * ∑ j : Fin (k + 1),
    diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((j : ℝ) - Fintype.card ι / p.toReal)
  have hM : 0 ≤ M := mul_nonneg hC0 (Finset.sum_nonneg fun j _ => by positivity)
  have hev (x : Ω) : ‖evalL (μ := μ) hkp x‖ ≤ M :=
    hC Ω x₀ ρ hb hρ hstar (div_mul_cancel₀ _ hρ.ne').ge x
  refine uniformContinuousOn_of_uniform_approx_of_uniformContinuousOn fun U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have hδ : 0 < ε / (M + 1) := div_pos hε (by positivity)
  obtain ⟨ψ, hψ⟩ := (denseRange_restrictL_ofTestFunctionₗ_top_of_forall_starConvex (mu := μ) hp k
    hρ hstar).exists_dist_lt u hδ
  refine ⟨ψ, (ψ.hasCompactSupport.uniformContinuous_of_continuous ψ.continuous).uniformContinuousOn,
    fun y hy => hεU ?_⟩
  set w := restrictL (le_top : Ω ≤ ⊤) k (ofTestFunctionₗ (mu := μ) (p := p) k ψ)
  -- Evaluating the restricted test function gives the test function itself.
  have hw : evalL hkp ⟨y, hy⟩ w = ψ y :=
    evalL_eq_of_continuousOn hkp ψ.continuous.continuousOn
      ((value_restrictL_ae _ k _).trans (ae_restrict_of_ae (value_ofTestFunctionₗ_top_ae k ψ)))
      ⟨y, hy⟩
  rw [← hw, ← evalL_apply hkp ⟨y, hy⟩, dist_eq_norm, ← map_sub]
  calc ‖evalL hkp ⟨y, hy⟩ (u - w)‖ ≤ M * ‖u - w‖ :=
        ((evalL hkp ⟨y, hy⟩).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hev _) (norm_nonneg _))
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hψ.le) hM
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **Uniform continuity on star-shaped domains.** Let `Ω ⊆ ℝⁿ` be a bounded open set star-shaped
with respect to every point of a ball of radius `ρ > 0`, and let `n < k p`, or `p = 1` and `n ≤ k`.
Then the precise representative of every `u ∈ W^{k,p}(Ω)`, its continuous representative on `Ω`,
is uniformly continuous on `Ω`. -/
theorem uniformContinuousOn_preciseRepresentative
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) (u : Wkp μ Ω p k) :
    UniformContinuousOn (preciseRepresentative μ (value k u)) Ω := by
  by_cases hp : p = ∞
  · subst hp
    -- Test functions are not dense in `W^{k,∞}(Ω)`; pass to the finite exponent `r = n + 1`.
    set r : ℝ≥0∞ := ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞) with hr
    have : Fact (1 ≤ r) := ⟨by simp [r]⟩
    have : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    have hk : k ≠ 0 := by
      rintro rfl
      rcases hkp with h | ⟨h, -⟩
      · simp at h
      · exact ENNReal.top_ne_one h
    have hkr : (Fintype.card ι : ℝ≥0∞) < k * r := by
      rw [hr]
      exact_mod_cast (Nat.lt_succ_self _).trans_le
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))
    refine (uniformContinuousOn_preciseRepresentative_of_ne_top (ENNReal.natCast_ne_top _) hb hρ
      hstar (Or.inl hkr) (ofExponentLEL le_top k u)).congr fun x hx => ?_
    exact preciseRepresentative_congr_ae_nhds (Ω.isOpen.mem_nhds hx)
      (value_ofExponentLEL_ae le_top k u)
  · exact uniformContinuousOn_preciseRepresentative_of_ne_top hp hb hρ hstar hkp u

/-- **Continuity up to the boundary.** Under the hypotheses of
`TauCeti.Wkp.uniformContinuousOn_preciseRepresentative`, the continuous representative of every
`u ∈ W^{k,p}(Ω)` extends to a function continuous on the closure of `Ω`. -/
theorem exists_continuousOn_closure_eqOn_preciseRepresentative
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) (u : Wkp μ Ω p k) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ ι))) ∧
      EqOn g (preciseRepresentative μ (value k u)) Ω :=
  (uniformContinuousOn_preciseRepresentative hb hρ hstar hkp u).exists_continuousOn_closure_eqOn

/-- **Uniform continuity of the derivatives below the critical order.** Under the hypotheses of
`TauCeti.Wkp.uniformContinuousOn_preciseRepresentative` on the order `k`, for
`u ∈ W^{k+j+1,p}(Ω)` and directions `m₀, …, m_j`, the multilinear evaluation of the weak
derivative `D^{j+1} u` at these directions agrees almost everywhere on `Ω` with some function
uniformly continuous on `Ω`. Such a function exists because this evaluation is almost everywhere
the value of the iterated directional derivative `∂_{m₀} ⋯ ∂_{m_j} u ∈ W^{k,p}(Ω)`, whose precise
representative is uniformly continuous on `Ω`. -/
theorem exists_uniformContinuousOn_ae_eq_evalTupleL_iteratedGradient
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι)))
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) {j : ℕ}
    (m : Fin (j + 1) → EuclideanSpace ℝ ι) (u : Wkp μ Ω p (k + (j + 1))) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, UniformContinuousOn g Ω ∧
      (fun x => IteratedGradient.evalTupleL j (m ∘ Fin.rev)
        (iteratedGradient j (toOrderL (Nat.le_add_left (j + 1) k) u) x)) =ᵐ[μ.restrict Ω] g := by
  refine ⟨_, uniformContinuousOn_preciseRepresentative hb hρ hstar hkp
    (iteratedLineDerivL k (j + 1) m u), ?_⟩
  filter_upwards [value_iteratedLineDerivL_ae k j m u,
    ae_eq_preciseRepresentative k (iteratedLineDerivL k (j + 1) m u)] with x hx hpr
  rw [← hx, hpr]

end TauCeti.Wkp
