/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Exponential.TraceInequalities
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Trace.Basic
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.MeasureTheory.Integral.Matrix
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Integrability and expectations of matrix exponentials

Integrability, positive definiteness, and cumulant generating function (CGF) helpers for random
matrix exponentials `ω ↦ exp (Z ω)` under almost-everywhere scalar Loewner upper bounds
`Z ω ≤ M • 1`, together with Tropp's single-step Lieb–Jensen expectation inequality.

## Main results

* `AEMeasurable.integrable_exp_of_ae_le_smul_one`,
  `AEMeasurable.integrable_exp_apply_of_ae_le_smul_one`,
  `AEMeasurable.integrable_re_trace_exp_of_ae_le_smul_one`,
  `AEMeasurable.integrable_re_trace_exp`: Bochner, entrywise, and real-trace integrability of
  `exp (Z ω)`.
* `AEMeasurable.posDef_integral_exp`: positive definiteness of `E[exp X]` under an a.e. scalar
  Loewner upper bound.
* `AEMeasurable.cfc_log_integral_exp_le_of_le_one_add` and
  `TauCeti.re_trace_exp_sum_cfc_log_le_of_sum_le`: shared CGF comparison and trace-CGF summing
  helpers for matrix concentration inequalities.
* `Matrix.IsHermitian.integral_re_trace_exp_add_le`: the single-step Lieb–Jensen inequality.
-/

public section

open MeasureTheory Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace AEMeasurable

section

variable {Ω 𝕜 n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [RCLike 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype n] [DecidableEq n]

/-- Under `Matrix.Norms.L2Operator`, `ω ↦ exp (Z ω)` is Bochner integrable whenever `Z` is
a.e. measurable and satisfies an a.e. upper Loewner bound `Z ≤ M • 1`. -/
theorem integrable_exp_of_ae_le_smul_one [IsFiniteMeasure P] {Z : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable Z P) {M : ℝ} (hupper : ∀ᵐ ω ∂P, Z ω ≤ M • (1 : Matrix n n 𝕜)) :
    Integrable (fun ω ↦ NormedSpace.exp (Z ω)) P := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  refine Integrable.of_bound
    ((NormedSpace.exp_continuous (𝔸 := Matrix n n 𝕜)).measurable.comp_aemeasurable
      hmeas).aestronglyMeasurable
    (Real.exp M) (hupper.mono fun ω hU ↦ ?_)
  have hH := TauCeti.isHermitian_of_le_smul_one hU
  exact hH.posDef_exp.posSemidef.l2_opNorm_le_of_le_smul_one (Real.exp_pos M).le
    (TauCeti.exp_le_exp_smul_one hU)

/-- Entrywise integrability of `ω ↦ exp (Z ω)` under an a.e. upper Loewner bound `Z ≤ M • 1`. -/
theorem integrable_exp_apply_of_ae_le_smul_one [IsFiniteMeasure P] {Z : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable Z P) {M : ℝ} (hupper : ∀ᵐ ω ∂P, Z ω ≤ M • (1 : Matrix n n 𝕜))
    (i j : n) :
    Integrable (fun ω ↦ (NormedSpace.exp (Z ω)) i j) P :=
  (TauCeti.integrable_l2Op_matrix_iff.1 (hmeas.integrable_exp_of_ae_le_smul_one hupper)) i j

/-- Integrability of `ω ↦ Re Tr (exp (Z ω))` under an a.e. upper Loewner bound `Z ≤ M • 1`. -/
theorem integrable_re_trace_exp_of_ae_le_smul_one [IsFiniteMeasure P] {Z : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable Z P) {M : ℝ} (hupper : ∀ᵐ ω ∂P, Z ω ≤ M • (1 : Matrix n n 𝕜)) :
    Integrable (fun ω ↦ RCLike.re (NormedSpace.exp (Z ω)).trace) P := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  have hcont := TauCeti.continuous_re_trace.comp (NormedSpace.exp_continuous (𝔸 := Matrix n n 𝕜))
  refine Integrable.of_bound (hcont.measurable.comp_aemeasurable hmeas).aestronglyMeasurable
    ((Fintype.card n : ℝ) * Real.exp M) (hupper.mono fun ω hU ↦ ?_)
  have hH := TauCeti.isHermitian_of_le_smul_one hU
  rw [Real.norm_eq_abs, abs_of_nonneg hH.re_trace_exp_nonneg]
  exact TauCeti.re_trace_exp_le_card_mul_exp hU

/-- Integrability of `ω ↦ Re Tr (exp (Z ω))` for an a.e. operator-norm bounded Hermitian random
matrix. -/
theorem integrable_re_trace_exp [IsFiniteMeasure P] {Z : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable Z P) (hherm : ∀ᵐ ω ∂P, (Z ω).IsHermitian)
    {M : ℝ} (hbdd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ M) :
    Integrable (fun ω ↦ RCLike.re (NormedSpace.exp (Z ω)).trace) P :=
  hmeas.integrable_re_trace_exp_of_ae_le_smul_one
    ((hherm.and hbdd).mono fun _ ⟨h1, h2⟩ ↦ h1.le_smul_one_of_l2_opNorm_le h2)

/-- Under a nonzero finite measure, the entrywise expectation of `exp X` for a random matrix
satisfying an a.e. scalar Loewner upper bound `X ≤ M • 1` is positive definite. -/
theorem posDef_integral_exp [IsFiniteMeasure P] [NeZero P] {X : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable X P) {M : ℝ} (hupper : ∀ᵐ ω ∂P, X ω ≤ M • (1 : Matrix n n 𝕜)) :
    (Matrix.of fun i j ↦ ∫ ω, (NormedSpace.exp (X ω)) i j ∂P).PosDef :=
  TauCeti.posDef_integral
    (hupper.mono fun _ hU ↦ (TauCeti.isHermitian_of_le_smul_one hU).posDef_exp)
    (hmeas.integrable_exp_apply_of_ae_le_smul_one hupper)

/-- Shared matrix CGF step: if `Z` satisfies an a.e. scalar Loewner upper bound `Z ≤ M • 1`, `B`
is Hermitian, and `E[exp Z] ≤ 1 + B`, then `log E[exp Z] ≤ B`. -/
theorem cfc_log_integral_exp_le_of_le_one_add [IsFiniteMeasure P] [NeZero P] {Z : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable Z P) {M : ℝ} (hupper : ∀ᵐ ω ∂P, Z ω ≤ M • (1 : Matrix n n 𝕜))
    {B : Matrix n n 𝕜} (hB : B.IsHermitian)
    (hEB : Matrix.of (fun i j ↦ ∫ ω, (NormedSpace.exp (Z ω)) i j ∂P) ≤ (1 : Matrix n n 𝕜) + B) :
    cfc Real.log (Matrix.of fun i j ↦ ∫ ω, (NormedSpace.exp (Z ω)) i j ∂P) ≤ B :=
  ((hmeas.posDef_integral_exp hupper).cfc_log_le_cfc_log (hEB.trans hB.one_add_le_exp)).trans_eq
    hB.cfc_log_exp

end

end AEMeasurable

namespace TauCeti

/-- Shared trace-CGF summing step: given `log E[exp (X k)] ≤ B k` for `k ∈ s` and
`∑ k ∈ s, B k ≤ b • 1`, we have `Re Tr exp (∑ k ∈ s, log E[exp (X k)]) ≤ card n * exp b`. -/
theorem re_trace_exp_sum_cfc_log_le_of_sum_le {Ω 𝕜 n ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [RCLike 𝕜] [Fintype n] [DecidableEq n] (s : Finset ι)
    {X : ι → Ω → Matrix n n 𝕜} {B : ι → Matrix n n 𝕜}
    (hcgf : ∀ k ∈ s,
      cfc Real.log (Matrix.of fun i j ↦ ∫ ω, (NormedSpace.exp (X k ω)) i j ∂P) ≤ B k)
    {b : ℝ} (hb : ∑ k ∈ s, B k ≤ b • (1 : Matrix n n 𝕜)) :
    RCLike.re (NormedSpace.exp (∑ k ∈ s, cfc Real.log
      (Matrix.of fun i j ↦ ∫ ω, (NormedSpace.exp (X k ω)) i j ∂P))).trace ≤
      (Fintype.card n : ℝ) * Real.exp b :=
  re_trace_exp_le_card_mul_exp ((Finset.sum_le_sum hcgf).trans hb)

end TauCeti

namespace Matrix

variable {Ω 𝕜 n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [RCLike 𝕜]
  [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype n] [DecidableEq n]

/-- **Single-step Lieb–Jensen inequality** (Tropp 2012, Corollary 3.3). For a fixed Hermitian
matrix `H` and a random matrix `X` satisfying an a.e. scalar Loewner upper bound `X ≤ M • 1`,
`E[Re Tr exp (H + X)] ≤ Re Tr exp (H + log E[exp X])`. -/
theorem IsHermitian.integral_re_trace_exp_add_le [IsProbabilityMeasure P]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) {X : Ω → Matrix n n 𝕜}
    (hmeas : AEMeasurable X P) {M : ℝ} (hupper : ∀ᵐ ω ∂P, X ω ≤ M • (1 : Matrix n n 𝕜)) :
    ∫ ω, RCLike.re (NormedSpace.exp (H + X ω)).trace ∂P ≤
      RCLike.re (NormedSpace.exp (H + cfc Real.log
        (Matrix.of fun i j ↦ ∫ ω, (NormedSpace.exp (X ω)) i j ∂P))).trace := by
  classical
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕜) := TauCeti.normedAlgebraRatOfReal
  let g : Matrix n n 𝕜 → ℝ := fun A ↦ RCLike.re (NormedSpace.exp (H + cfc Real.log A)).trace
  let Y : Ω → Matrix n n 𝕜 := fun ω ↦ NormedSpace.exp (X ω)
  have hY_meas : AEMeasurable Y P :=
    (NormedSpace.exp_continuous (𝔸 := Matrix n n 𝕜)).measurable.comp_aemeasurable hmeas
  have hY_int : Integrable Y P := hmeas.integrable_exp_of_ae_le_smul_one hupper
  have hY_bounds : ∀ᵐ ω ∂P, (Y ω).PosDef ∧ Y ω ≤ Real.exp M • (1 : Matrix n n 𝕜) :=
    hupper.mono fun _ hU ↦ ⟨(TauCeti.isHermitian_of_le_smul_one hU).posDef_exp,
      TauCeti.exp_le_exp_smul_one hU⟩
  have hg_cont : ContinuousOn g {A : Matrix n n 𝕜 | A.PosDef} :=
    TauCeti.continuous_re_trace.comp_continuousOn <|
      (NormedSpace.exp_continuous (𝔸 := Matrix n n 𝕜)).comp_continuousOn <|
        continuousOn_const.add (Matrix.contDiffOn_cfc_log (𝕜 := 𝕜) (n := n) (k := 0)).continuousOn
  have hg_aesm (ε : ℝ) (hε0 : 0 < ε) :
      AEStronglyMeasurable (fun ω ↦ g (Y ω + ε • (1 : Matrix n n 𝕜))) P := by
    let S : Set (Matrix n n 𝕜) := Set.Ici (ε • (1 : Matrix n n 𝕜))
    have hS_sub : S ⊆ {A : Matrix n n 𝕜 | A.PosDef} :=
      fun _ hA ↦ (PosDef.one.smul hε0).of_le hA
    have hp_meas : Measurable (S.piecewise g 0) :=
      (hg_cont.mono hS_sub).measurable_piecewise continuousOn_const isClosed_Ici.measurableSet
    have hYε_meas : AEMeasurable (fun ω ↦ Y ω + ε • (1 : Matrix n n 𝕜)) P :=
      (continuous_id.add continuous_const).measurable.comp_aemeasurable hY_meas
    refine (hp_meas.comp_aemeasurable hYε_meas).aestronglyMeasurable.congr ?_
    refine hY_bounds.mono fun ω ⟨hP, _⟩ ↦ Set.piecewise_eq_of_mem S g 0 ?_
    simpa [S] using add_le_add_right hP.posSemidef.nonneg (ε • (1 : Matrix n n 𝕜))
  have hg_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      ∀ᵐ ω ∂P, ‖g (Y ω + ε • (1 : Matrix n n 𝕜))‖ ≤
        (Fintype.card n : ℝ) * Real.exp (‖H‖ + Real.log (Real.exp M + 1)) := by
    refine hY_bounds.mono fun ω ⟨hP, hU⟩ ↦ ?_
    have hYε_pos : (Y ω + ε • (1 : Matrix n n 𝕜)).PosDef :=
      hP.add_posSemidef (PosDef.one.smul hε0).posSemidef
    have h1 : H ≤ ‖H‖ • (1 : Matrix n n 𝕜) := hH.le_smul_one_of_l2_opNorm_le le_rfl
    have hYε_le : Y ω + ε • (1 : Matrix n n 𝕜) ≤ (Real.exp M + 1) • (1 : Matrix n n 𝕜) := by
      have hε_le : ε • (1 : Matrix n n 𝕜) ≤ (1 : ℝ) • (1 : Matrix n n 𝕜) :=
        smul_le_smul_of_nonneg_right hε1.le zero_le_one
      exact (add_le_add hU hε_le).trans_eq (add_smul _ _ _).symm
    have hexp_pos : 0 < Real.exp M + 1 := by positivity
    have hherm_c : (Real.log (Real.exp M + 1) • (1 : Matrix n n 𝕜)).IsHermitian :=
      Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
    have hexp_c : NormedSpace.exp (Real.log (Real.exp M + 1) • (1 : Matrix n n 𝕜)) =
        (Real.exp M + 1) • (1 : Matrix n n 𝕜) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Real.exp_log hexp_pos]
    have hlog_U : cfc Real.log (Y ω + ε • (1 : Matrix n n 𝕜)) ≤
        Real.log (Real.exp M + 1) • (1 : Matrix n n 𝕜) := by
      have hcmp := hYε_pos.cfc_log_le_cfc_log
        (B := NormedSpace.exp (Real.log (Real.exp M + 1) • (1 : Matrix n n 𝕜)))
        (hexp_c.symm ▸ hYε_le)
      rwa [hherm_c.cfc_log_exp] at hcmp
    have hlog_le : H + cfc Real.log (Y ω + ε • (1 : Matrix n n 𝕜)) ≤
        (‖H‖ + Real.log (Real.exp M + 1)) • (1 : Matrix n n 𝕜) :=
      (add_le_add h1 hlog_U).trans_eq (add_smul _ _ _).symm
    have h_nn : 0 ≤ g (Y ω + ε • (1 : Matrix n n 𝕜)) :=
      (hH.add (cfc_predicate Real.log
        (Y ω + ε • (1 : Matrix n n 𝕜))).isHermitian).re_trace_exp_nonneg
    rw [Real.norm_of_nonneg h_nn]
    exact TauCeti.re_trace_exp_le_card_mul_exp hlog_le
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      ∫ ω, g (Y ω + ε • (1 : Matrix n n 𝕜)) ∂P ≤
        g ((Matrix.of fun i j ↦ ∫ ω, Y ω i j ∂P) + ε • (1 : Matrix n n 𝕜)) := by
    let S : Set (Matrix n n 𝕜) := Set.Ici (ε • (1 : Matrix n n 𝕜))
    have hS_sub : S ⊆ {A : Matrix n n 𝕜 | A.PosDef} :=
      fun _ hA ↦ (PosDef.one.smul hε0).of_le hA
    have hS_conv : Convex ℝ S := fun _ h₁ _ h₂ _ _ ha hb hab ↦ by
      simpa [S, ← add_smul, hab] using add_le_add
        (smul_le_smul_of_nonneg_left (Set.mem_Ici.1 h₁) ha)
        (smul_le_smul_of_nonneg_left (Set.mem_Ici.1 h₂) hb)
    have hYε_mem : ∀ᵐ ω ∂P, Y ω + ε • (1 : Matrix n n 𝕜) ∈ S :=
      hY_bounds.mono fun _ ⟨hP, _⟩ ↦
        by simpa [S] using add_le_add_right hP.posSemidef.nonneg (ε • (1 : Matrix n n 𝕜))
    have hYε_int : Integrable (fun ω ↦ Y ω + ε • (1 : Matrix n n 𝕜)) P :=
      hY_int.add (integrable_const _)
    have hjensen := (hH.concaveOn_re_trace_exp_add_cfc_log.subset hS_sub hS_conv).le_map_integral
      (hg_cont.mono hS_sub) isClosed_Ici hYε_mem hYε_int
      (Integrable.of_bound (hg_aesm ε hε0) _ (hg_bound ε hε0 hε1))
    have hYε_int_eq : ∫ ω, Y ω + ε • (1 : Matrix n n 𝕜) ∂P =
        (Matrix.of fun i j ↦ ∫ ω, Y ω i j ∂P) + ε • (1 : Matrix n n 𝕜) := by
      rw [hYε_int.integral_l2Op_matrix_eq_of,
        TauCeti.matrix_of_integral_add (TauCeti.integrable_l2Op_matrix_iff.1 hY_int)
          (fun i j ↦ integrable_const ((ε • (1 : Matrix n n 𝕜)) i j)),
        Matrix.of_integral_const]
    rwa [hYε_int_eq] at hjensen
  have htend_g {A : Matrix n n 𝕜} (hA : A.PosDef) :
      Tendsto (fun ε : ℝ ↦ g (A + ε • (1 : Matrix n n 𝕜))) (𝓝[>] 0) (𝓝 (g A)) := by
    have hmap : Tendsto (fun ε : ℝ ↦ A + ε • (1 : Matrix n n 𝕜))
        (𝓝[>] 0) (𝓝[{B : Matrix n n 𝕜 | B.PosDef}] A) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add (continuous_id.smul continuous_const) :
          Continuous fun ε : ℝ ↦ A + ε • (1 : Matrix n n 𝕜)).tendsto' 0 A (by simp)).mono_left
          nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun ε hε ↦
          hA.add_posSemidef (PosDef.one.smul hε).posSemidef⟩
    exact (hg_cont A hA).tendsto.comp hmap
  have hRHS := htend_g (hmeas.posDef_integral_exp hupper)
  have hLHS : Tendsto (fun ε : ℝ ↦ ∫ ω, g (Y ω + ε • (1 : Matrix n n 𝕜)) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, RCLike.re (NormedSpace.exp (H + X ω)).trace ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (Fintype.card n : ℝ) * Real.exp (‖H‖ + Real.log (Real.exp M + 1))) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, _⟩ using hg_aesm ε hε0
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩ using hg_bound ε hε0 hε1
    · filter_upwards [hupper] with ω hU
      have hX_herm := TauCeti.isHermitian_of_le_smul_one hU
      have hg_eq : g (Y ω) = RCLike.re (NormedSpace.exp (H + X ω)).trace := by
        simp only [g, Y, hX_herm.cfc_log_exp]
      rw [← hg_eq]
      exact htend_g hX_herm.posDef_exp
  exact le_of_tendsto_of_tendsto hLHS hRHS <|
    eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε ⟨hε0, hε1⟩ ↦ hstep ε hε0 hε1

end Matrix
