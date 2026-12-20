/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.InfiniteSum.Subseries
public import TauCeti.Analysis.Normed.Module.BoundedCoefficients

/-!
# Unconditional convergence and ordered signed series

A series in a complete real normed space is unconditionally summable exactly when every
choice of real signs gives convergent partial sums in the original order. This also
applies to complex spaces by restriction of scalars. At the Cauchy level completeness is
unnecessary.

Bounded multiplication preserves the unconditional Cauchy criterion. Conversely a
subseries is the average of the original series and the series with sign positive on
its selected indices and negative elsewhere. Thus the ordered subseries criterion
recovers unconditional convergence from signed tests.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.1, pp. 269–272.
-/

public section

open Filter Finset Set Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → E}

/-- A series is unconditionally Cauchy exactly when each signed series has Cauchy
partial sums in the original order. The space need not be complete. -/
theorem cauchySeq_finset_iff_forall_cauchySeq_sum_signs :
    (CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, f i) ↔
      ∀ a : ℕ → ℝ, (∀ i, |a i| = 1) →
        CauchySeq fun n ↦ ∑ i ∈ Finset.range n, a i • f i := by
  classical
  constructor
  · intro hf a ha
    exact (hf.finset_sum_smul_of_norm_bounded (M := 1)
      (fun i ↦ by simp only [Real.norm_eq_abs, ha i, le_refl])).comp_tendsto
      tendsto_finset_range
  · intro h
    apply cauchySeq_finset_iff_forall_cauchySeq_sum_indicator.mpr
    intro A
    have horiginal : CauchySeq fun n ↦ ∑ i ∈ Finset.range n, f i := by
      simpa only [one_smul] using h (fun _ ↦ 1) (by simp)
    let a : ℕ → ℝ := fun i ↦ if i ∈ A then 1 else -1
    have ha (i : ℕ) : |a i| = 1 := by simp only [a]; split_ifs <;> norm_num
    have hsum := (uniformContinuous_const_smul (1 / 2 : ℝ)).comp_cauchySeq
      (horiginal.add (h a ha))
    have heq (n : ℕ) :
        (1 / 2 : ℝ) • ((∑ i ∈ Finset.range n, f i) +
          ∑ i ∈ Finset.range n, a i • f i) =
        ∑ i ∈ Finset.range n, A.indicator f i := by
      rw [← sum_add_distrib, smul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [a, hi, ← add_smul]
      norm_num
    simpa only [Function.comp_def, Pi.add_apply, heq] using hsum

/-- In a complete real normed space, unconditional summability is equivalent to
convergence in the original order of every real signed series. The same statement
applies to a complex space with its underlying real scalar action. -/
theorem summable_iff_forall_exists_tendsto_sum_signs [CompleteSpace E] :
    Summable f ↔ ∀ a : ℕ → ℝ, (∀ i, |a i| = 1) → ∃ x : E,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i • f i) atTop (𝓝 x) := by
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_forall_cauchySeq_sum_signs]
  exact forall_congr' fun a ↦ forall_congr' fun _ ↦ cauchy_map_iff_exists_tendsto

end TauCeti
