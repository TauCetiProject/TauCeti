/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Tangent
public import TauCeti.Probability.Martingale.Difference.OperatorField
public import TauCeti.Probability.IdentDistrib.Independent
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.DominatedConvergence
import TauCeti.MeasureTheory.Function.SimpleFunc.OperatorField
import TauCeti.Probability.IdentDistrib.OperatorField

/-!
# Decoupling with predictable operator coefficients

Finite conditionally exchangeable martingale differences remain exchangeable after
applying the same predictable operator field to both increments. A real-sign UMD bound
in the output space therefore compares the two transformed sums with exactly that constant.
There is no UMD assumption on the input space. The coefficients need only have a.e. strongly
measurable fixed-vector evaluations and orbitwise essential bounds.

We first prove the estimate for simple fields. On a common separable subspace carrying all
increments almost surely, approximate the coefficients simultaneously on every vector and
pass to the limit by dominated convergence.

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

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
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

-- The approximants have a uniform bound only on the subspace carrying the increments.
omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem tendsto_eLpNorm_sum_simpleFunc_apply
    (hptop : p ≠ ∞) {V : Submodule ℝ E} {K : Fin n → ℝ}
    {B : ∀ i : Fin n, ℕ → @SimpleFunc Ω (F i.val) (E →L[ℝ] Y)}
    (hB : ∀ i k ω, ‖(B i k ω).comp V.subtypeL‖ ≤ |K i|)
    (hlim : ∀ i, ∀ᵐ ω ∂μ, ∀ x ∈ V, Tendsto (fun k ↦ B i k ω x) atTop (𝓝 (A i ω x)))
    (hd : ∀ i, MemLp (d i) p μ) (hV : ∀ i, ∀ᵐ ω ∂μ, d i ω ∈ V) :
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ ∑ i, B i k ω (d i ω)) p μ) atTop
      (𝓝 (eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω)) p μ)) := by
  let f (k : ℕ) (ω : Ω) := ∑ i, B i k ω (d i ω)
  let g (ω : Ω) := ∑ i, A i ω (d i ω)
  let G (ω : Ω) := ∑ i, |K i| * ‖d i ω‖
  have hG : MemLp G p μ := memLp_finsetSum _ fun i _ ↦ (hd i).norm.const_mul _
  have hf (k : ℕ) : AEStronglyMeasurable (f k) μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hBk : StronglyMeasurable[F i.val] (B i k) := by
      let := F i.val
      exact (B i k).stronglyMeasurable
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (hBk.mono (F.le i)).aestronglyMeasurable (hd i).aestronglyMeasurable
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_all_iff.mpr hlim, ae_all_iff.mpr hV] with ω hω hωV
    exact tendsto_finsetSum _ fun i _ ↦ hω i _ (hωV i)
  have hg := aestronglyMeasurable_of_tendsto_ae atTop hf ht
  have hle (k : ℕ) : ∀ᵐ ω ∂μ, ‖f k ω‖ₑ ≤ ‖G ω‖ₑ := by
    filter_upwards [ae_all_iff.mpr hV] with ω hω
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self (G ω)))
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      ((B i k ω).comp V.subtypeL).le_of_opNorm_le (hB i k ω) ⟨_, hω i⟩
  have h := tendsto_eLpNorm_of_ae_tendsto (l := atTop) (e := fun k ω ↦ ‖f k ω‖ₑ)
    (g := fun ω ↦ ‖g ω‖ₑ) (G := fun ω ↦ ‖G ω‖ₑ) hptop
    (fun k ↦ (hf k).eNorm) hG.eNorm.eLpNorm_lt_top hle
    (ht.mono fun _ hω ↦ hω.eNorm)
  rw [eLpNorm_eNorm _ hg] at h
  exact h.congr fun k ↦ eLpNorm_eNorm _ (hf k)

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
  have hdt := tendsto_eLpNorm_sum_simpleFunc_apply hptop hB hlim
    (fun i ↦ (lpDifferences_iff.mp hd i).2.1) (fun i ↦ hmem (.inl i))
  have het := tendsto_eLpNorm_sum_simpleFunc_apply hptop hB hlim
    (fun i ↦ (lpDifferences_iff.mp he i).2.1) (fun i ↦ hmem (.inr i))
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
