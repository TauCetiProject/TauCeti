/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Tangent
public import TauCeti.Probability.Martingale.Difference.OperatorField
public import TauCeti.Probability.IdentDistrib.Independent
import TauCeti.Probability.IdentDistrib.OperatorField

/-!
# Decoupling with predictable operator coefficients

Finite conditionally exchangeable martingale differences remain exchangeable after
applying the same predictable operator field to both increments. A real-sign UMD bound
in the output space therefore compares the two transformed sums with exactly that constant.
There is no UMD assumption on the input space. The coefficients need only have strongly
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
  [MeasurableSpace Y] [BorelSpace Y]
  {F : Filtration ℕ m} {p : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}
  {d e : Fin n → Ω → E} {A : Fin n → Ω → E →L[ℝ] Y}

/-- A UMD bound in the output space compares predictable operator transforms of
conditionally exchangeable Lᵖ difference sequences. The input space need not be UMD.
The operator fields may have vector-dependent exceptional sets in their essential bounds.
Interchanging the two sequences gives the reverse inequality with the same constant. -/
theorem CubeBound.eLpNorm_sum_clm_apply_le_of_exchangeable
    (hC : CubeBound ℝ Y p C) (hd : LpDifferences μ F p d) (he : LpDifferences μ F p e)
    (hswap : ∀ i, CondIdentDistrib (F i.val)
      (fun ω ↦ (d i ω, e i ω)) (fun ω ↦ (e i ω, d i ω)) μ)
    (hA : ∀ i x, StronglyMeasurable[F i.val] fun ω ↦ A i ω x)
    (hK : ∀ i, ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖A i ω x‖ ≤ K * ‖x‖)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω)) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω)) p μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  obtain ⟨f, hf, hf0, -, -, hdf⟩ :=
    (hd.clm_apply_of_forall hA hK).exists_martingaleOnCover hp
  obtain ⟨g, hg, hg0, -, -, heg⟩ :=
    (he.clm_apply_of_forall hA hK).exists_martingaleOnCover hp
  have hsw (j : ℕ) (hj : j < n) : CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ := by
    let i : Fin n := ⟨j, hj⟩
    have h := (hswap i).swap_clm_apply_of_forall (F.le j)
      (lpDifferences_iff.mp hd i).2.1.aestronglyMeasurable
      (hA i)
    exact h.congr ((hdf i).prodMk (heg i)).symm ((heg i).prodMk (hdf i)).symm
  have hsum {u : ℕ → Ω → Y} {a : Fin n → Ω → Y} (hu : u 0 = 0)
      (ha : ∀ i : Fin n, u (i + 1) - u i =ᵐ[μ] a i) :
      u n =ᵐ[μ] fun ω ↦ ∑ i, a i ω := by
    have h := eventuallyEq_sum (s := Finset.univ) fun i _ ↦ ha i
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ u (j + 1) - u j),
      Finset.sum_range_sub, hu, sub_zero] at h
    simpa only [Finset.sum_fn] using h
  have h := hC.eLpNorm_le_of_exchangeable_martingaleOnCover hf hg n hsw
    (by rw [hf0, hg0]) hp hptop
  simpa only [eLpNorm_congr_ae (hsum hf0 hdf), eLpNorm_congr_ae (hsum hg0 heg)] using h

/-- Decoupling of conditionally independent, conditionally identically distributed
martingale differences with predictable operator coefficients. Only the output space
needs a UMD bound. The finite-measure and standard Borel source assumptions are those of
Mathlib's conditional-independence predicate. -/
theorem CubeBound.eLpNorm_sum_clm_apply_le_of_condIndep
    [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    (hC : CubeBound ℝ Y p C) (hd : LpDifferences μ F p d) (he : LpDifferences μ F p e)
    (hind : ∀ i, CondIndepFun (F i.val) (F.le i.val) (d i) (e i) μ)
    (htan : ∀ i, CondIdentDistrib (F i.val) (d i) (e i) μ)
    (hA : ∀ i x, StronglyMeasurable[F i.val] fun ω ↦ A i ω x)
    (hK : ∀ i, ∃ K : ℝ, ∀ x, ∀ᵐ ω ∂μ, ‖A i ω x‖ ≤ K * ‖x‖)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun ω ↦ ∑ i, A i ω (e i ω)) p μ ≤
      C * eLpNorm (fun ω ↦ ∑ i, A i ω (d i ω)) p μ :=
  hC.eLpNorm_sum_clm_apply_le_of_exchangeable hd he
    (fun i ↦ (hind i).condIdentDistrib_swap (htan i)) hA hK hp hptop

end TauCeti.UMD
