/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.PackingCompactness
public import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Compact metric ball limits from volume bounds

Uniform upper masses on thickened balls and positive lower masses on small balls give a common
subsequence of compact Gromov–Hausdorff limits at countably many radii.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §5.3.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Metric Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.GromovHausdorff

/-- A uniform finite upper mass bound on each thickening and a uniform positive lower mass
bound on ambient closed balls centered at every point of the original compact closed balls
give a common Gromov–Hausdorff convergent subsequence at countably many radii. -/
theorem exists_subseq_tendsto_closedBall_toGHSpace_of_uniform_ball_mass
    {ι : Type*} [Countable ι] (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (p : ∀ i, X i) (R : ι → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hcompact : ∀ i j, IsCompact (closedBall (p i) (R j)))
    (hmass : ∀ j, ∀ r : ℝ≥0, 0 < r → ∃ m M : ℝ≥0∞, m ≠ 0 ∧ M ≠ ⊤ ∧
      ∀ i, μ i (cthickening (r / 2) (closedBall (p i) (R j))) ≤ M ∧
        ∀ x ∈ closedBall (p i) (R j), m ≤ μ i (closedBall x (r / 2))) :
    let _ : ∀ i j, Nonempty (closedBall (p i) (R j)) :=
      fun i j ↦ ⟨⟨p i, mem_closedBall_self (hR j)⟩⟩
    let _ : ∀ i j, CompactSpace (closedBall (p i) (R j)) :=
      fun i j ↦ isCompact_iff_compactSpace.mp (hcompact i j)
    ∃ q : ι → _root_.GromovHausdorff.GHSpace, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, Tendsto (fun i ↦ _root_.GromovHausdorff.toGHSpace (closedBall (p (φ i)) (R j)))
        atTop (𝓝 (q j)) := by
  apply exists_subseq_tendsto_closedBall_toGHSpace_of_uniform_coveringNumber X p R hR hcompact
  intro j r hr
  obtain ⟨m, M, hm, hM, h⟩ := hmass j r hr
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hM hm)
  refine ⟨N, fun i ↦ ?_⟩
  refine (coveringNumber_le_packingNumber _ _).trans ?_
  rw [packingNumber_subtype_univ]
  have hpack := packingNumber_mul_le_measure_cthickening (h i).2
  have hbound := (ENNReal.le_div_iff_mul_le (.inl hm) (.inr hM)).2
    (hpack.trans (h i).1)
  exact ENat.toENNReal_le_natCast.mp (hbound.trans hN.le)

end TauCeti.GromovHausdorff
