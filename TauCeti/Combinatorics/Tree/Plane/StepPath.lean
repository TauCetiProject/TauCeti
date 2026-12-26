/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Vervaat
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Vervaat

/-!
# The Vervaat transform of the step path of a Łukasiewicz path

Let `W_0, …, W_n` be the Łukasiewicz path of a word `w` of length `n`. Its step path `t ↦ W_⌊n t⌋`,
divided by a scale `B ≥ 0`, is a càdlàg path on `[0, 1]`. If the letters of `w` add up to less than
`n`, the Vervaat transform `TauCeti.CadlagUnit.vervaat` of this path is exactly the step path of the
word given by the discrete Vervaat transform, the rotation of `w` at `List.vervaatIndex w`, with the
same scale. If `w.sum + 1 = w.length`, the rotated word codes a plane tree
(`List.isForestCode_one_rotate_vervaatIndex`).

Hence, if the step paths of such random words converge in law to `Z` for the J1 topology, and the
Vervaat transform is continuous at almost every path of `Z`, then the step paths of the rotated
words converge in law to the Vervaat transform of `Z`. The paths of `Z` can have jumps, unlike the
interpolated paths of `TauCeti.Combinatorics.Tree.Plane.Interpolated.Path`; and here the identity
between the two transforms has no additional linear term.

## Main results

* `TauCeti.CadlagUnit.vervaat_unitStepPath_lukasiewiczPath`: the identity between the two
  transforms.
* `MeasureTheory.TendstoInDistribution.unitStepPath_lukasiewiczPath_rotate_vervaatIndex`: the
  passage to the limit.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149.
* I. Kortchemski, *Invariance principles for Galton–Watson trees conditioned on the number of
  leaves*, arXiv:1110.2163v4, Corollary 6.7, p. 36, for the identity in law.
-/

public section

open Filter TauCeti TauCeti.CadlagUnit

/-- **The discrete and the càdlàg Vervaat transforms.** Let `w` be a word whose letters add up to
less than its length, for instance `w.sum + 1 = w.length`, and let `B ≥ 0`. The Vervaat transform of
the step path of the Łukasiewicz path of `w`, divided by `B`, is the step path of the Łukasiewicz
path of `w` rotated at its Vervaat index, divided by `B`. For `B = 0` both sides are the zero
path. -/
theorem TauCeti.CadlagUnit.vervaat_unitStepPath_lukasiewiczPath {w : List ℕ}
    (hw : w.sum < w.length) {B : ℝ} (hB : 0 ≤ B) :
    vervaat (unitStepPath w.length fun j ↦ (w.lukasiewiczPath j : ℝ) / B) =
      unitStepPath w.length fun j ↦ ((w.rotate w.vervaatIndex).lukasiewiczPath j : ℝ) / B := by
  obtain ⟨-, -, -, hle⟩ :=
    (List.vervaatIndex_eq_iff (List.length_pos_iff.1 (Nat.zero_lt_of_lt hw))).1 rfl
  have h := vervaat_unitStepPath_sum_take (x := w.map fun a : ℕ ↦ (a : ℝ) - 1)
    (i := w.vervaatIndex) hB (fun j hj ↦ ?_) fun j hij hj ↦ ?_
  · simpa only [← List.map_rotate, ← List.intCast_lukasiewiczPath, List.length_map] using h
  · simpa only [← List.intCast_lukasiewiczPath, Int.cast_lt] using
      List.lukasiewiczPath_vervaatIndex_lt hw hj
  · simpa only [← List.intCast_lukasiewiczPath, Int.cast_le] using hle j hij (by simpa using hj)

/-- **Łukasiewicz step paths of rotated words in the limit.** Let `w i` be random words whose
letters almost surely add up to less than their length, and let `B i ≥ 0` be scales. If the step
paths of the Łukasiewicz paths of the `w i`, divided by `B i`, converge in law to `Z` for the J1
topology, and the Vervaat transform is continuous at almost every path of `Z`, then the step paths
of the words rotated at their Vervaat indices, with the same scales, converge in law to the Vervaat
transform of `Z`. The words `w i` need not be measurable functions, and the `B i` need not tend to
infinity. -/
theorem MeasureTheory.TendstoInDistribution.unitStepPath_lukasiewiczPath_rotate_vervaatIndex
    {ι Ω' : Type*} {Ω : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {_ : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} {w : ∀ i, Ω i → List ℕ} {B : ι → ℝ}
    {Z : Ω' → CadlagUnit ℝ}
    (h : TendstoInDistribution
      (fun i ω ↦ unitStepPath (w i ω).length fun j ↦ ((w i ω).lukasiewiczPath j : ℝ) / B i)
      l Z μ μ')
    (hw : ∀ i, ∀ᵐ ω ∂μ i, (w i ω).sum < (w i ω).length) (hB : ∀ i, 0 ≤ B i)
    (hZ : ∀ᵐ ω ∂μ', ContinuousAt vervaat (Z ω)) :
    TendstoInDistribution
      (fun i ω ↦ unitStepPath (w i ω).length fun j ↦
        (((w i ω).rotate (w i ω).vervaatIndex).lukasiewiczPath j : ℝ) / B i)
      l (fun ω ↦ vervaat (Z ω)) μ μ' :=
  (h.cadlagUnit_vervaat hZ).congr
    (fun i ↦ (hw i).mono fun _ hω ↦ vervaat_unitStepPath_lukasiewiczPath hω (hB i)) .rfl
