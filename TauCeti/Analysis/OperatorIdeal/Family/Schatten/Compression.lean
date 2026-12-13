/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.StrongConvergence
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Instances.ENNReal

/-!
# The compression bound for Schatten gauges

Let `X : E → F` be a bounded operator between Hilbert spaces and let `T_i : E → F` converge
strongly to `X` along a filter. Then for `1 ≤ p < ∞`

  `‖X‖_p ≤ liminf_i ‖T_i‖_p`

(`TauCeti.schattenGauge_le_liminf_schattenGauge_of_tendsto`). Each approximation number of `X` is
at most the lower limit of those of the `T_i`
(`TauCeti.singularValue_le_liminf_singularValue_of_tendsto`), and Fatou's lemma for the sums
`Σ aₙ^p`, through their finite partial sums, gives the gauge bound.

The compression bound is the case `T_i = Q_i X P_i`, where `P_i` on `E` converges strongly to the
identity and eventually uniformly bounded `Q_i` on `F` converge strongly to the identity, for
instance finite-rank orthogonal projections increasing to the identities
(`TauCeti.schattenGauge_le_liminf_schattenGauge_comp_comp`).

At `p = ∞` only the case `n = 0` survives: `‖X‖ ≤ liminf ‖T_i‖`
(`ContinuousLinearMap.enorm_le_liminf_enorm_of_tendsto`). The extended gauge bound fails at
`p = ∞` for every non-compact `X` when the `P_i` and `Q_i` are finite-rank orthogonal projections:
the compressions have finite rank and, both factors being contractions, `‖Q_i X P_i‖_∞ ≤ ‖X‖`,
while `‖X‖_∞ = ∞`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS, 1969, Chapter III.
-/

public section

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {ι : Type*} {l : Filter ι}

/-- **Fatou's property of Schatten gauges.** If `T_i` converges strongly to `X`, then for
`1 ≤ p < ∞`, `‖X‖_p ≤ liminf_i ‖T_i‖_p`. -/
theorem schattenGauge_le_liminf_schattenGauge_of_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp' : p ≠ ∞) {T : ι → E →L[𝕜] F} {X : E →L[𝕜] F}
    (hT : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (X x))) :
    schattenGauge p X ≤ liminf (fun i ↦ schattenGauge p (T i)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hq : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp'
  -- Fatou's lemma for `Σ aₙ^p`, through its finite partial sums.
  have hsum : ∑' n, (X.singularValue n : ℝ≥0∞) ^ p.toReal ≤
      liminf (fun i ↦ ∑' n, ((T i).singularValue n : ℝ≥0∞) ^ p.toReal) l := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun k ↦ ?_
    calc ∑ n ∈ Finset.range k, (X.singularValue n : ℝ≥0∞) ^ p.toReal
        ≤ ∑ n ∈ Finset.range k,
            liminf (fun i ↦ ((T i).singularValue n : ℝ≥0∞) ^ p.toReal) l := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [← ENNReal.liminf_rpow _ hq.le]
          exact ENNReal.rpow_le_rpow (singularValue_le_liminf_singularValue_of_tendsto hT n) hq.le
      _ ≤ liminf (fun i ↦ ∑ n ∈ Finset.range k,
            ((T i).singularValue n : ℝ≥0∞) ^ p.toReal) l :=
          ENNReal.sum_liminf_le_liminf_sum _ _
      _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i ↦ sum_le_tsum _)
  simp only [schattenGauge_eq_tsum_of_ne_top p hp']
  rw [← ENNReal.liminf_rpow _ (one_div_nonneg.2 hq.le)]
  exact ENNReal.rpow_le_rpow hsum (one_div_nonneg.2 hq.le)

/-- **The compression bound.** If `P_i` on `E` converges strongly to the identity and eventually
uniformly bounded `Q_i` on `F` converge strongly to the identity, for instance finite-rank
orthogonal projections increasing strongly to the identities, then for `1 ≤ p < ∞` and every
bounded `X`, `‖X‖_p ≤ liminf_i ‖Q_i X P_i‖_p`. -/
theorem schattenGauge_le_liminf_schattenGauge_comp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp' : p ≠ ∞) {P : ι → E →L[𝕜] E} {Q : ι → F →L[𝕜] F} {C : ℝ} (hQ : ∀ᶠ i in l, ‖Q i‖ ≤ C)
    (hQt : ∀ y, Tendsto (fun i ↦ Q i y) l (𝓝 y)) (hPt : ∀ x, Tendsto (fun i ↦ P i x) l (𝓝 x))
    (X : E →L[𝕜] F) :
    schattenGauge p X ≤ liminf (fun i ↦ schattenGauge p ((Q i).comp (X.comp (P i)))) l :=
  schattenGauge_le_liminf_schattenGauge_of_tendsto p hp'
    (ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le
      (T := fun i ↦ X.comp (P i)) (S₀ := ContinuousLinearMap.id 𝕜 F) hQt
      (fun x ↦ (X.continuous.tendsto x).comp (hPt x)) hQ)

end TauCeti
