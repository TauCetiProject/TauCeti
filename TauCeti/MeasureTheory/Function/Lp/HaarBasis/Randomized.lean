/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Convergence
public import TauCeti.Analysis.Normed.Module.RademacherSum.Coordinate
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Symmetrization
import TauCeti.Analysis.Normed.Module.ProjectionFamily.LpSeries

/-!
# Randomized Banach-valued Haar expansions

Assume finite upper and lower randomized martingale bounds at an exponent 1 ≤ p < ∞.
For a Bochner Lᵖ function on the unit interval, the independently signed Haar expansion,
including its mean component, converges unconditionally in the Bochner
Lᵖ space of Lᵖ-valued random variables. Its norm is bounded above by the upper randomized
martingale constant times the input norm, and bounds the input norm below with the
lower randomized martingale constant. The two constants are retained separately.

Randomization uses the countable product of uniform real signs, also for complex
fibres regarded as real spaces. No separability assumption on the Banach space is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem haarProjection_prefix_random_bound {upper : Bool} {C : ℝ≥0}
    (hC : UMD.RandomBound E upper p C) (hp : p ≠ ∞)
    (f : Lp E p (volume : Measure I)) (n : ℕ) :
    (if upper then rademacherMoment p.toReal (fun i : Fin n ↦ haarProjection ℝ E p i f)
      else ‖∑ i : Fin n, haarProjection ℝ E p i f‖) ≤
      C * (if upper then ‖∑ i : Fin n, haarProjection ℝ E p i f‖
        else rademacherMoment p.toReal (fun i : Fin n ↦ haarProjection ℝ E p i f)) := by
  cases n with
  | zero =>
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    simp [rademacherMoment_of_isEmpty hp0.ne']
  | succ n =>
    let F := dyadicFiltration.comp (τ := fun j : ℕ ↦ j + 1) (monotone_id.add_const 1)
    let g (j : ℕ) := volume[f | F j]
    let x (i : Fin (n + 1)) := haarProjection ℝ E p i f
    have hx (i : Fin (n + 1)) : x i =ᵐ[volume] fun ω ↦ jumpDiff g i ω := by
      simpa only [x, g, F, Filtration.comp_apply] using
        (haarProjection_ae_eq_jumpDiff_condExp (𝕜 := ℝ) i f)
    have hr := ofReal_rademacherMoment_toLp hp (fun i : Fin (n + 1) ↦ Lp.memLp (x i))
    simp only [Lp.toLp_coeFn] at hr
    rw [rademacherELpNorm_congr_ae _ _ _ hx] at hr
    have hsum : (∑ i, x i) =ᵐ[volume] g n := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ x,
        eventually_all.mpr hx] with ω hs ht
      rw [hs, Finset.sum_congr rfl (fun i _ ↦ ht i), sum_jumpDiff]
    have hb := hC.with_initial_value (martingale_condExp f F volume) Fact.out hp
      (n := n) ((Lp.memLp f).condExp Fact.out)
    dsimp only at hb
    rw [← hr, ← eLpNorm_congr_ae hsum] at hb
    cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;>
      simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def,
        ENNReal.toReal_ofReal (rademacherMoment_nonneg _ _)] using
          ENNReal.toReal_mono (by finiteness) hb

/-- The independently signed Haar expansion of a Bochner function, including its mean,
converges unconditionally when finite upper and lower randomized martingale bounds
are available at the given exponent 1 ≤ p < ∞. Its norm retains both bounds separately. -/
theorem exists_hasSum_randomized_haarProjection {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (f : Lp E p (volume : Measure I)) :
    ∃ F : Lp (Lp E p (volume : Measure I)) p
        (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set ℤˣ)),
      HasSum (fun n ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (haarProjection ℝ E p n f)).compLp
          (rademacherCoordinateLp p n)) F ∧
        ‖F‖ ≤ B * ‖f‖ ∧ ‖f‖ ≤ A * ‖F‖ := by
  have hmoment (n : ℕ) := norm_sum_compLp_rademacherCoordinateLp
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    ⟨Fin.val, Fin.val_injective⟩ (fun i : Fin n ↦ haarProjection ℝ E p i f)
  simp only [Function.Embedding.coeFn_mk] at hmoment
  let ν := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set ℤˣ)
  have hD : (haarProjectionFamily ℝ E p).Unconditional := by
    rw [ProjectionFamily.unconditional_iff]
    intro g
    simpa only [haarProjectionFamily_component] using
      (hB.cubeBound hA).hasSum_haarProjection hp g
  simp only [← haarProjectionFamily_component (𝕜 := ℝ)]
  apply hD.exists_hasSum_compLp_toSpanSingleton Finset.range tendsto_finset_range
    (rademacherCoordinateLp p)
    (G := Lp.const p ν (1 : ℝ)) (fun n ↦ by
      filter_upwards [norm_rademacherCoordinateLp_ae p n, Lp.coeFn_const p ν (1 : ℝ)]
        with ε hn hG
      rw [hn, hG]
      simp) f
  · simp only [haarProjectionFamily_component]
    intro n
    rw [← Fin.sum_univ_eq_sum_range, hmoment n]
    have hcontract : ‖∑ i : Fin n, haarProjection ℝ E p i f‖ ≤ ‖f‖ := by
      simpa only [ProjectionFamily.partialSum_apply,
        haarProjectionFamily_component, ← Fin.sum_univ_eq_sum_range] using
        norm_haarProjectionFamily_partialSum_range_le (𝕜 := ℝ) f n
    exact (haarProjection_prefix_random_bound hB hp f n).trans
      (mul_le_mul_of_nonneg_left hcontract B.coe_nonneg)
  · simp only [ProjectionFamily.partialSum_apply, haarProjectionFamily_component]
    intro n
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      hmoment n]
    exact haarProjection_prefix_random_bound hA hp f n

end TauCeti.unitInterval
