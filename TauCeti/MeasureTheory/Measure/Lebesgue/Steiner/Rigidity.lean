/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
import TauCeti.Analysis.BoundedVariation.Slicing.Equality
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Variational

/-!
# Noninterval excess and equality rigidity for Steiner perimeter

Let `E` be a finite-dimensional real inner product space, `e` a unit vector, and `s` a
null-measurable set of finite volume with Steiner symmetral `S_e s = steinerSymmetrization e he s`.

1. **Scaled perimeter bound and Pythagorean noninterval excess.** Combining the exact transverse
   variational formula for `P(S_e s)` (`TauCeti.perimeter_steinerSymmetrization_eq_slicingSup` in
   `TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Variational`) with the localized
   noninterval-excess slicing inequality of `TauCeti.Analysis.BoundedVariation.Slicing.Excess` at
   rescaled test fields `(1 - δ) • φ` for `δ ∈ [0, 1]` shows that every family `A ⊆ (ℝ ∙ e)ᗮ` of
   sections that, for almost every `y ∈ A`, do not agree almost everywhere with any interval
   (`OrdConnected` set) satisfies
   `(1 - δ) P(S_e s) + 2 √(2 δ - δ²) |A| ≤ P(s)`
   (`TauCeti.one_sub_mul_perimeter_steinerSymmetrization_add_two_mul_sqrt_mul_volume_le_perimeter`).
   Rewriting `MeasureTheory.NullMeasurableSet.slicingSup_sq_add_four_mul_volume_sq_le_perimeter_sq`
   via `TauCeti.perimeter_steinerSymmetrization_eq_slicingSup` gives the parameter-free Pythagorean
   excess inequality `P(S_e s)² + 4 |A|² ≤ P(s)²`
   (`TauCeti.perimeter_steinerSymmetrization_sq_add_four_mul_volume_sq_le`), which holds in
   particular for the full family of noninterval sections up to null sets
   (`TauCeti.perimeter_steinerSymmetrization_sq_add_four_mul_volume_noninterval_sq_le`).

2. **Steiner equality forces interval sections.** When `P(s) < ∞` and `P(S_e s) = P(s)`, almost
   every line section `{t | y + t • e ∈ s}` agrees almost everywhere with an order-connected set (an
   interval, possibly empty;
   `TauCeti.ae_lineSection_ordConnected_of_perimeter_steinerSymmetrization_eq`),
   following directly from
   `MeasureTheory.NullMeasurableSet.ae_lineSection_ordConnected_of_perimeter_le_slicingSup` and
   `TauCeti.perimeter_steinerSymmetrization_eq_slicingSup`. Finiteness of `P(s)` is essential: both
   `P(s)` and `P(S_e s)` can be `∞` even when noninterval sections have positive transverse measure.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Chapter 14.
* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), 1535–1593, §1.2 and Theorem 1.1.
* M. Chlebík, A. Cianchi, N. Fusco, *The perimeter inequality under Steiner symmetrization: cases
  of equality*, Ann. of Math. (2) **162** (2005), 525–555.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace TestFunction
open scoped Distributions ENNReal

namespace TauCeti

section SteinerEqualityRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Scaled Steiner perimeter and noninterval excess bound.** For any null-measurable set `s` of
finite volume, a unit vector `e`, any family `A ⊆ (ℝ ∙ e)ᗮ` of sections that, for almost every
`y ∈ A`, do not agree almost everywhere with any interval (`OrdConnected` set), and `δ ∈ [0, 1]`,
`(1 - δ) P(S_e s) + 2 √(2 δ - δ²) |A| ≤ P(s)`. -/
theorem one_sub_mul_perimeter_steinerSymmetrization_add_two_mul_sqrt_mul_volume_le_perimeter
    (e : E) (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (1 - δ) * perimeter volume ⊤ (steinerSymmetrization e he s) +
        2 * ENNReal.ofReal √(2 * δ - δ ^ 2) * volume A ≤
      perimeter volume ⊤ s := by
  rw [perimeter_steinerSymmetrization_eq_slicingSup e he hs hfin]
  exact hs.one_sub_mul_slicingSup_add_two_mul_sqrt_mul_volume_le_perimeter hfin e he hbad hδ0 hδ1

/-- **Pythagorean noninterval excess in Steiner's perimeter inequality.** For any null-measurable
set `s` of finite volume, a unit vector `e`, and any family `A ⊆ (ℝ ∙ e)ᗮ` of line sections of `s`
in direction `e` that, for almost every `y ∈ A`, do not agree almost everywhere with any interval
(`OrdConnected` set),
`P(S_e s)² + 4 |A|² ≤ P(s)²`. -/
theorem perimeter_steinerSymmetrization_sq_add_four_mul_volume_sq_le
    (e : E) (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    {A : Set (ℝ ∙ e)ᗮ}
    (hbad : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ A →
      ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I) :
    perimeter volume ⊤ (steinerSymmetrization e he s) ^ 2 + 4 * volume A ^ 2 ≤
      perimeter volume ⊤ s ^ 2 := by
  rw [perimeter_steinerSymmetrization_eq_slicingSup e he hs hfin]
  exact hs.slicingSup_sq_add_four_mul_volume_sq_le_perimeter_sq hfin e he hbad

/-- **Pythagorean noninterval excess for the full family of noninterval sections.** For any
null-measurable set `s` of finite volume and any unit vector `e`,
`P(S_e s)² + 4 |{y | s_y is not a.e. an interval}|² ≤ P(s)²`. -/
theorem perimeter_steinerSymmetrization_sq_add_four_mul_volume_noninterval_sq_le
    (e : E) (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤) :
    perimeter volume ⊤ (steinerSymmetrization e he s) ^ 2 +
        4 * volume {y : (ℝ ∙ e)ᗮ |
          ∀ I : Set ℝ, I.OrdConnected → ¬{t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I} ^ 2 ≤
      perimeter volume ⊤ s ^ 2 :=
  perimeter_steinerSymmetrization_sq_add_four_mul_volume_sq_le e he hs hfin (.of_forall fun _ => id)

/-- **Steiner perimeter equality forces interval sections.** If a null-measurable set `s` of finite
volume and finite perimeter satisfies `P(S_e s) = P(s)`, then for almost every `y ∈ (ℝ ∙ e)ᗮ` the
line section `{t | y + t • e ∈ s}` agrees almost everywhere with an order-connected set (an
interval, possibly empty). -/
theorem ae_lineSection_ordConnected_of_perimeter_steinerSymmetrization_eq
    (e : E) (he : ‖e‖ = 1) {s : Set E} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    (hPfin : perimeter volume ⊤ s ≠ ⊤)
    (heq : perimeter volume ⊤ (steinerSymmetrization e he s) = perimeter volume ⊤ s) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∃ I : Set ℝ, I.OrdConnected ∧
      {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume] I := by
  refine hs.ae_lineSection_ordConnected_of_perimeter_le_slicingSup hfin hPfin e he ?_
  rw [← perimeter_steinerSymmetrization_eq_slicingSup e he hs hfin, heq]

end SteinerEqualityRigidity

end TauCeti
