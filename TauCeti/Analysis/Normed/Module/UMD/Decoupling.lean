/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Tangent
public import TauCeti.Probability.Martingale.Difference.OperatorField
public import TauCeti.Probability.IdentDistrib.Independent
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.SimpleFunc.OperatorField
import TauCeti.Probability.IdentDistrib.OperatorField

/-!
# Decoupling with predictable operator coefficients

Finite conditionally exchangeable martingale differences remain exchangeable after
applying the same predictable operator field to both increments. A real-sign UMD bound
in the output space therefore compares the two transformed sums with exactly that constant.
There is no UMD assumption on the input space. The coefficients need only have a.e. strongly
measurable fixed-vector evaluations and orbitwise essential bounds.

For conditionally independent differences with equal conditional laws, conditional
exchangeability follows from the joint-law theorem. This gives decoupling in both directions
by interchanging the sequences. Independent copies on a product space are a particular
case of this conditional-independence statement. The exchangeable-pair version also allows
infinite ambient measures on sigma-finite filtrations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 4.4.1 and 4.4.12, pp. 319–328.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}
  {d e : Fin n → Ω → E} {A : Fin n → Ω → E →L[ℝ] Y}

private theorem CubeBound.eLpNorm_sum_simpleFunc_apply_le_of_exchangeable
    (hC : CubeBound ℝ Y p C) (hd : LpDifferences μ F p d) (he : LpDifferences μ F p e)
    (hswap : ∀ i, CondIdentDistrib (F i.val)
      (fun ω ↦ (d i ω, e i ω)) (fun ω ↦ (e i ω, d i ω)) μ)
    (A : ∀ i : Fin n, @SimpleFunc Ω (F i.val) (E →L[ℝ] Y))
    (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω)) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω)) p μ := by
  borelize Y
  have hA (i : Fin n) (x : E) : StronglyMeasurable[F i.val] (fun ω ↦ A i ω x) := by
    let := F i.val
    exact StronglyMeasurable.apply_continuousLinearMap (A i).stronglyMeasurable x
  have hK (i : Fin n) : ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖A i ω x‖ ≤ K * ‖x‖ := by
    obtain ⟨K, hK⟩ := by
      let := F i.val
      exact (A i).exists_forall_norm_le
    exact ⟨K, fun x ↦ .of_forall fun ω ↦ (A i ω).le_of_opNorm_le (hK ω) x⟩
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, -, -, hdf, hfsum⟩ :=
    (hd.clm_apply_of_forall hA hK).exists_martingaleOnCover hp
  obtain ⟨g, hg, hg0, -, -, heg, hgsum⟩ :=
    (he.clm_apply_of_forall hA hK).exists_martingaleOnCover hp
  have hsw (j : ℕ) (hj : j < n) : CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ := by
    let i : Fin n := ⟨j, hj⟩
    have h := (hswap i).swap_clm_apply_of_forall (F.le j)
      (lpDifferences_iff.mp hd i).2.1.aestronglyMeasurable
      (hA i)
    exact h.congr ((hdf i).prodMk (heg i)).symm ((heg i).prodMk (hdf i)).symm
  have h := hC.eLpNorm_le_of_exchangeable_martingaleOnCover hf hg n hsw
    (by rw [hf0, hg0]) hp hptop
  simpa only [eLpNorm_congr_ae hfsum, eLpNorm_congr_ae hgsum] using h

/-- A UMD bound in the output space compares predictable operator transforms of
conditionally exchangeable Lᵖ difference sequences. The input space need not be UMD.
The operator fields may have vector-dependent exceptional sets in both hypotheses.
Interchanging the two sequences gives the reverse inequality with the same constant. -/
theorem CubeBound.eLpNorm_sum_clm_apply_le_of_exchangeable
    (hC : CubeBound ℝ Y p C) (hd : LpDifferences μ F p d) (he : LpDifferences μ F p e)
    (hswap : ∀ i, CondIdentDistrib (F i.val)
      (fun ω ↦ (d i ω, e i ω)) (fun ω ↦ (e i ω, d i ω)) μ)
    (hA : ∀ i x, AEStronglyMeasurable[F i.val] (fun ω ↦ A i ω x) μ)
    (hK : ∀ i, ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖A i ω x‖ ≤ K * ‖x‖)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω)) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω)) p μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨V, -, hV, hmem⟩ := exists_isClosed_isSeparable_submodule_ae_mem (R := ℝ)
    (f := Sum.elim d e) (μ := μ) (by
      rintro (i | i)
      · exact (lpDifferences_iff.mp hd i).2.1.aestronglyMeasurable
      · exact (lpDifferences_iff.mp he i).2.1.aestronglyMeasurable)
  choose K hK using hK
  choose B hB hlim using fun i ↦ V.exists_simpleFunc_tendsto_clm_apply hV
    (A := A i) (fun x _ ↦ hA i x) (fun x _ ↦ hK i x)
  have hBm (i : Fin n) (k : ℕ) (x : E) : AEStronglyMeasurable (fun ω ↦ B i k ω x) μ := by
    have hBk : StronglyMeasurable[F i.val] (B i k) := by
      let := F i.val
      exact (B i k).stronglyMeasurable
    exact (StronglyMeasurable.apply_continuousLinearMap (hBk.mono (F.le i)) x).aestronglyMeasurable
  have hBae := fun i k ↦ Filter.Eventually.of_forall (f := MeasureTheory.ae μ) (hB i k)
  have hdlim := tendsto_eLpNorm_sum_clm_apply_sub hptop
    (fun i ↦ .of_forall (hBm i)) (fun i ↦ .of_forall (hBae i)) hlim
    (fun i ↦ (lpDifferences_iff.mp hd i).2.1) (fun i ↦ hmem (.inl i))
  have helim := tendsto_eLpNorm_sum_clm_apply_sub hptop
    (fun i ↦ .of_forall (hBm i)) (fun i ↦ .of_forall (hBae i)) hlim
    (fun i ↦ (lpDifferences_iff.mp he i).2.1) (fun i ↦ hmem (.inr i))
  have hdt := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
    (hdlim.congr fun k ↦ eLpNorm_sub_comm _ _ _ _)
  have het := tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := 0)
    (helim.congr fun k ↦ eLpNorm_sub_comm _ _ _ _)
  simp only [sub_zero] at hdt het
  exact le_of_tendsto_of_tendsto het (ENNReal.Tendsto.const_mul hdt (.inr ENNReal.coe_ne_top))
    (.of_forall fun k ↦ hC.eLpNorm_sum_simpleFunc_apply_le_of_exchangeable hd he hswap
      (fun i ↦ B i k) hp hptop)

/-- Decoupling of conditionally independent, conditionally identically distributed
martingale differences with predictable operator coefficients. Only the output space
needs a UMD bound. The finite-measure and standard Borel source assumptions are those of
Mathlib's conditional-independence predicate. -/
theorem CubeBound.eLpNorm_sum_clm_apply_le_of_condIndep
    [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    (hC : CubeBound ℝ Y p C) (hd : LpDifferences μ F p d) (he : LpDifferences μ F p e)
    (hind : ∀ i, CondIndepFun (F i.val) (F.le i.val) (d i) (e i) μ)
    (htan : ∀ i, CondIdentDistrib (F i.val) (d i) (e i) μ)
    (hA : ∀ i x, AEStronglyMeasurable[F i.val] (fun ω ↦ A i ω x) μ)
    (hK : ∀ i, ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖A i ω x‖ ≤ K * ‖x‖)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω)) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω)) p μ :=
  hC.eLpNorm_sum_clm_apply_le_of_exchangeable hd he
    (fun i ↦ (hind i).condIdentDistrib_swap (htan i)) hA hK hp hptop

end TauCeti.UMD
