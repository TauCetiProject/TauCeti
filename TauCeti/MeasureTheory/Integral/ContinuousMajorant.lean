/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousOn.Majorant
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Integral approximation from above by continuous functions

For a finite outer regular measure on a normal space, bounded real data continuous outside a
closed null set admit continuous pointwise majorants with arbitrarily small integral error.
The majorants have the same upper bound and are constant on an open neighbourhood of the
exceptional set. Thus discontinuities at a finite set of boundary endpoints can be removed
without losing an integral bound.

`ContinuousOn.le_exp_integral_of_forall_continuous_majorant` transfers exponential integral
bounds from these continuous majorants to the original data. Applied to regularized logarithms
of boundary norms on a circle, it is the approximation step in logarithmic interpolation
estimates. Continuity of the data at the exceptional endpoints is not required.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976,
  Lemma 4.3.2.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Lemma C.2.10.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

variable {α : Type*} [TopologicalSpace α] [NormalSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [μ.OuterRegular]
  {f : α → ℝ} {K : Set α} {M : ℝ}

/-- Bounded real data continuous off a closed null set have continuous majorants with the same
upper bound and arbitrarily small integral error. Each majorant is constant on an open
neighbourhood of the exceptional set. -/
theorem ContinuousOn.exists_continuous_majorant_integral_sub_lt (hf : ContinuousOn f Kᶜ)
    (hK : IsClosed K) (hμK : μ K = 0) (hM : ∀ x, ‖f x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : C(α, ℝ)) (V : Set α), IsOpen V ∧ K ⊆ V ∧ EqOn g (fun _ => M) V ∧
      (∀ x, f x ≤ g x ∧ g x ≤ M) ∧ (∫ x, g x ∂μ) - ∫ x, f x ∂μ < ε := by
  let B : ℝ := 2 * |M| + 1
  have hB : 0 < B := by positivity
  obtain ⟨U, hKU, hU, hμU⟩ := K.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (ε / B))
    (by rw [hμK]; exact ENNReal.ofReal_pos.2 (div_pos hε hB))
  obtain ⟨g, V, hV, hKV, hgV, hgU, hg⟩ := hf.exists_continuous_majorant_eqOn_compl hK
    (fun x => (le_abs_self (f x)).trans (hM x)) hU hKU
  have hgn (x : α) : ‖g x‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨((abs_le.1 (hM x)).1).trans (hg x).1, (hg x).2⟩
  have hfm : AEStronglyMeasurable f μ := by
    have h := (hf.aemeasurable hK.measurableSet.compl (μ := μ)).aestronglyMeasurable
    rwa [Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.1 hμK)] at h
  have hfi : Integrable f μ := ⟨hfm, .of_bounded (ae_of_all _ hM)⟩
  have hgi : Integrable (g : α → ℝ) μ :=
    ⟨g.continuous.aestronglyMeasurable, .of_bounded (ae_of_all _ hgn)⟩
  have hbound : ∀ x, ‖g x - f x‖ ≤ B := fun x =>
    (norm_sub_le _ _).trans ((add_le_add (hgn x) (hM x)).trans
      (by dsimp [B]; linarith [le_abs_self M]))
  have hμU' : μ.real U < ε / B := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (div_pos hε hB).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ U) ENNReal.ofReal_ne_top).2 hμU
  refine ⟨g, V, hV, hKV, hgV, hg, ?_⟩
  calc
    (∫ x, g x ∂μ) - ∫ x, f x ∂μ = ∫ x, g x - f x ∂μ := (integral_sub hgi hfi).symm
    _ = ∫ x in U, g x - f x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => sub_eq_zero.2 (hgU hx)).symm
    _ ≤ ‖∫ x in U, g x - f x ∂μ‖ := le_abs_self _
    _ ≤ B * μ.real U :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top μ U) fun x _ => hbound x
    _ < ε := (mul_lt_mul_of_pos_left hμU' hB).trans_eq (mul_div_cancel₀ ε hB.ne')

/-- An exponential integral bound tested on all continuous pointwise majorants, bounded above
by `M` and constant near the closed null exceptional set, also holds for bounded data
continuous off that set. -/
theorem ContinuousOn.le_exp_integral_of_forall_continuous_majorant (hf : ContinuousOn f Kᶜ)
    (hK : IsClosed K) (hμK : μ K = 0) (hM : ∀ x, ‖f x‖ ≤ M) {a : ℝ}
    (ha : ∀ (g : C(α, ℝ)) (V : Set α), IsOpen V → K ⊆ V → EqOn g (fun _ => M) V →
      (∀ x, f x ≤ g x ∧ g x ≤ M) → a ≤ Real.exp (∫ x, g x ∂μ)) :
    a ≤ Real.exp (∫ x, f x ∂μ) := by
  apply Real.le_of_forall_pos_le_exp_mul (c := 1)
  intro ε hε
  rw [mul_one, ← Real.exp_add]
  obtain ⟨g, V, hV, hKV, hgV, hg, hεg⟩ :=
    hf.exists_continuous_majorant_integral_sub_lt hK hμK hM hε
  exact (ha g V hV hKV hgV hg).trans (Real.exp_le_exp.2 (by linarith))
