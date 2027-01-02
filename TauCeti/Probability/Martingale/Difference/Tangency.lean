/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.Probability.IdentDistrib.Conditional

/-!
# Tangency of finite martingale differences

Given a finite Lᵖ difference sequence, an adapted sequence with the same conditional
increment laws inherits both the moment bound and local centering. This allows tangent
martingale comparisons to start with just one difference sequence and an adapted copy.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.4, pp. 321–328.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- An adapted sequence tangent to a finite Lᵖ difference sequence is itself an Lᵖ
difference sequence. This holds at every exponent, since tangency preserves integrability
on each finite-measure event of the preceding level separately. -/
theorem LpDifferences.of_condIdentDistrib {Ω E : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {F : Filtration ℕ m} {p : ℝ≥0∞}
    {n : ℕ} {d e : Fin n → Ω → E} (hd : LpDifferences μ F p d)
    (he : ∀ i, AEStronglyMeasurable[F (i.val + 1)] (e i) μ)
    (htan : ∀ i, CondIdentDistrib (F i.val) (d i) (e i) μ) :
    LpDifferences μ F p e := by
  let := hd.sigmaFiniteFiltration
  rw [lpDifferences_iff] at hd ⊢
  intro i
  refine ⟨he i, (htan i).identDistrib.memLp_snd (hd i).2.1, fun s hs hμs ↦ ?_⟩
  obtain ⟨hint, hz⟩ := (hd i).2.2 s hs hμs
  have h := condIdentDistrib_iff.mp (htan i) s hs
  exact ⟨h.integrable_snd hint, h.integral_eq.symm.trans hz⟩

end TauCeti
