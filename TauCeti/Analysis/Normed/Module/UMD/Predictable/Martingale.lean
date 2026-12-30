/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.Transform.Basic
import TauCeti.Analysis.Normed.Module.UMD.Predictable.FiniteRange
import TauCeti.Probability.Martingale.OnCover.SimpleApproximation
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.Instances.ENNReal
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Predictable contractions on general martingales

For `1 ≤ p < ∞`, a UMD cube bound controls predictable scalar contractions with the same constant,
including a coefficient measurable at the initial level acting on the initial value.
The path may be a martingale on a cover, the measure may be infinite, and only the
initial conditioning measure must be sigma-finite. No terminal Lᵖ assumption is needed.

Finite-range predictable phase estimates extend to contractions by grouping the
increments according to the finitely many values of their coefficients. Joint simple
approximation of the path and its multiplied increments then preserves the constant.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.4, pp. 300–301 and 324–328.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m}
  {f : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}

private theorem CubeBound.eLpNorm_scalarTransform_predictable_le_add_error
    [SigmaFinite (μ.trim (F.le 0))]
    (hC : CubeBound 𝕜 E p C) (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hL : ∀ j ≤ n, MemLp (f j) p μ) (v : ℕ → Ω → 𝕜)
    (hv : ∀ j ≤ n, StronglyMeasurable[F (j - 1)] (v j))
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    eLpNorm (scalarTransform v f n) p μ ≤
      C * eLpNorm (f n) p μ + ((C : ℝ≥0∞) + (n + 1)) * δ := by
  obtain ⟨s, G, g, w, -, hμs, hg, -, -, hGfin, hgfin, hw0, hw, -, hwB,
      hfg, hinit, hincr, -⟩ :=
    hf.exists_simple_martingale_eLpNorm_sub_lt_and_eLpNorm_smul_increment_sub_lt hp hptop hL
      (hv 0 (Nat.zero_le n)) (fun j hj ↦ by simpa using hv (j + 1) (by omega))
      (fun j hj ↦ ((hB j hj).trans_lt (by simp)).ne) hδ
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
  have hwm (j : ℕ) (hj : j ≤ n) : StronglyMeasurable[G (j - 1)] (w j) := by
    cases j with
    | zero => exact hw0
    | succ j => simpa only [Nat.add_sub_cancel] using hw j (by omega)
  have htest := hC.eLpNorm_scalarTransform_predictable_le_of_finite_range hg hp hptop
    (fun j _ ↦ (hgfin j).1) w hwm
    (fun j hj ↦ (hwm j hj).finite_range_of_finite_measurableSet (hGfin _))
    (fun j hj ω ↦ by
      have h := (hwB j hj ω).trans (hB j hj)
      rw [eNorm_eq_nnNorm] at h
      exact_mod_cast h)
  rw [eLpNorm_restrict_eq_of_ae_compl_eq_zero (.of_forall (hgfin n).2),
    eLpNorm_restrict_eq_of_ae_compl_eq_zero (.of_forall (fun ω hω ↦
      scalarTransform_apply_eq_zero w (fun j ↦ (hgfin j).2 ω hω) n))] at htest
  have herr : eLpNorm (scalarTransform v f n - scalarTransform w g n) p μ ≤ (n + 1) * δ := by
    refine (eLpNorm_scalarTransform_sub_le hp v w f g n).trans ?_
    calc
      _ ≤ δ + ∑ _j ∈ Finset.range n, δ :=
        add_le_add hinit.le (Finset.sum_le_sum fun j hj ↦ (hincr j (Finset.mem_range.mp hj)).le)
      _ = _ := by simp [add_mul, add_comm]
  exact (eLpNorm_le_mul_add_of_approx hp (hfg n le_rfl).le herr htest).trans_eq (by ring)

/-- For `1 ≤ p < ∞`, a UMD cube bound controls every predictable scalar contraction with the same
constant, including its initial coefficient. The path may be a martingale on a cover
on an infinite measure space; only the initial conditioning measure must be sigma-finite.
No Lᵖ membership assumption is needed. Almost-everywhere predictability and essential
coefficient bounds are required only through the terminal time. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (v : ℕ → Ω → 𝕜) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v f n) p μ ≤ C * eLpNorm (f n) p μ := by
  let w (j : ℕ) := if hj : j ≤ n then (hv j hj).mk (v j) else 0
  have hw (j : ℕ) (hj : j ≤ n) : StronglyMeasurable[F (j - 1)] (w j) := by
    simpa only [w, dite_eq_left hj] using (hv j hj).stronglyMeasurable_mk
  have heq (j : ℕ) (hj : j ≤ n) : v j =ᵐ[μ] w j := by
    simpa only [w, dite_eq_left hj] using (hv j hj).ae_eq_mk
  rw [eLpNorm_congr_ae (scalarTransform_congr_coeff_ae f heq)]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (scalarTransform w f n) 0]
  have hCpos : C ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (hC.one_le (zero_lt_one.trans_le hp).ne'))
  by_cases htop : eLpNorm (f n) p μ = ∞
  · simp [htop, hCpos]
  have hfn : MemLp (f n) p μ := (memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le hp).ne').2 (lt_top_iff_ne_top.2 htop)
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (F.le j)) := sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    exact hf.memLp_of_le hj hp hfn
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := (C : ℝ≥0∞) + (n + 1))
    (by finiteness) fun ε hε ↦ ?_
  rw [mul_comm (ENNReal.ofReal ε)]
  exact hC.eLpNorm_scalarTransform_predictable_le_add_error hf hp hptop hL w hw
    (fun j hj ↦ (eLpNorm_congr_ae (heq j hj)).symm.le.trans (hB j hj)) (ENNReal.ofReal_pos.2 hε).ne'

end TauCeti.UMD
