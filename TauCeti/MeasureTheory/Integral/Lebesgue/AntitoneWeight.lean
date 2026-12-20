/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Hardy's lemma: antitone weights preserve integral comparisons on initial intervals

Let `φ, ψ : ℝ → ℝ≥0∞` satisfy `∫_{(0, t]} φ ≤ ∫_{(0, t]} ψ` for every `t > 0`, and let `w` be
antitone on `(0, ∞)`. Then `∫_{(0, ∞)} w φ ≤ ∫_{(0, ∞)} w ψ`
(`TauCeti.setLIntegral_Ioi_mul_le_of_antitoneOn`). Neither `φ` nor `ψ` needs to be monotone.

This is how comparisons of integrated decreasing rearrangements `∫₀ᵗ f*` pass to weighted
integrals of `f*`. For instance, the subadditivity `∫₀ᵗ (f + g)* ≤ ∫₀ᵗ f* + ∫₀ᵗ g*` together with
the antitone weight `t ^ (1 / p - 1)`, `p ≥ 1`, gives the triangle inequality for the Lorentz
gauge `‖·‖_{p, 1}`.

The proof writes `w` as the integral of its superlevel sets (the layer-cake formula). Each
superlevel set of `w` in `(0, ∞)` is an initial segment of `(0, ∞)`, which agrees almost
everywhere with an interval `(0, t]` or is all of `(0, ∞)`.

## References

* C. Bennett and R. Sharpley, *Interpolation of Operators*, Academic Press, 1988, Chapter 2,
  Proposition 3.6.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The comparison `∫_{(0, t]} φ ≤ ∫_{(0, t]} ψ` for all `t > 0` passes to every initial segment
`I` of `(0, ∞)`. -/
private theorem setLIntegral_le_of_isInitialSegment {φ ψ : ℝ → ℝ≥0∞} {I : Set ℝ}
    (h : ∀ t, 0 < t → ∫⁻ s in Ioc 0 t, φ s ≤ ∫⁻ s in Ioc 0 t, ψ s) (hI0 : I ⊆ Ioi 0)
    (hI : ∀ x ∈ I, ∀ y, 0 < y → y ≤ x → y ∈ I) :
    ∫⁻ s in I, φ s ≤ ∫⁻ s in I, ψ s := by
  by_cases hb : BddAbove I
  · -- A bounded initial segment lies between `(0, T)` and `(0, T]`, where `T = sup I`.
    rcases I.eq_empty_or_nonempty with rfl | hne
    · simp
    set T := sSup I
    have hlo : Ioo 0 T ⊆ I := fun y hy ↦ by
      obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_csSup hne hy.2
      exact hI x hx y hy.1 hyx.le
    have hup : I ⊆ Ioc 0 T := fun x hx ↦ ⟨hI0 hx, le_csSup hb hx⟩
    have hae : I =ᵐ[volume] Ioc 0 T := ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 hup],
      measure_mono_null (fun x hx ↦ le_antisymm hx.1.2 <|
        not_lt.1 fun hxT ↦ hx.2 (hlo ⟨hx.1.1, hxT⟩)) (measure_singleton T)⟩
    rw [setLIntegral_congr hae, setLIntegral_congr hae]
    rcases le_or_gt T 0 with hT | hT
    · simp [Ioc_eq_empty hT.not_gt]
    · exact h T hT
  · -- An unbounded initial segment is all of `(0, ∞)`, the increasing union of `(0, n + 1]`.
    have hI_eq : I = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
      refine subset_antisymm (fun x hx ↦ ?_) fun y hy ↦ ?_
      · obtain ⟨n, hn⟩ := exists_nat_ge x
        exact mem_iUnion.2 ⟨n, hI0 hx, hn.trans (by linarith)⟩
      · obtain ⟨n, hy⟩ := mem_iUnion.1 hy
        obtain ⟨x, hx, hyx⟩ := not_bddAbove_iff.1 hb y
        exact hI x hx y hy.1 hyx.le
    have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1) :=
      Monotone.directed_le fun m n hmn ↦ Ioc_subset_Ioc_right (by gcongr)
    rw [hI_eq, setLIntegral_iUnion_of_directed _ hdir, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_mono fun n ↦ h _ (by positivity)

/-- **Hardy's lemma.** If `∫_{(0, t]} φ ≤ ∫_{(0, t]} ψ` for every `t > 0` and the weight `w` is
antitone on `(0, ∞)`, then `∫_{(0, ∞)} w φ ≤ ∫_{(0, ∞)} w ψ`. -/
theorem setLIntegral_Ioi_mul_le_of_antitoneOn {φ ψ w : ℝ → ℝ≥0∞}
    (hφ : AEMeasurable φ (volume.restrict (Ioi 0))) (hψ : AEMeasurable ψ (volume.restrict (Ioi 0)))
    (hw : AntitoneOn w (Ioi 0))
    (h : ∀ t, 0 < t → ∫⁻ s in Ioc 0 t, φ s ≤ ∫⁻ s in Ioc 0 t, ψ s) :
    ∫⁻ s in Ioi 0, w s * φ s ≤ ∫⁻ s in Ioi 0, w s * ψ s := by
  have hwμ : AEMeasurable w (volume.restrict (Ioi 0)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hw
  -- Integrate `w` against `χ ds` on `(0, ∞)` by the layer-cake formula: the inner integrals run
  -- over the superlevel sets of `w`, which are initial segments of `(0, ∞)`.
  have hlayer {χ : ℝ → ℝ≥0∞} (hχ : AEMeasurable χ (volume.restrict (Ioi 0))) :
      ∫⁻ s in Ioi 0, w s * χ s =
        ∫⁻ c in Ioi 0, ∫⁻ s in {s | ENNReal.ofReal c ≤ w s} ∩ Ioi 0, χ s := by
    calc ∫⁻ s in Ioi 0, w s * χ s = ∫⁻ s, w s ∂(volume.restrict (Ioi 0)).withDensity χ := by
          rw [lintegral_withDensity_eq_lintegral_mul₀ hχ hwμ]
          simp only [Pi.mul_apply, mul_comm (χ _)]
      _ = _ := by
          rw [lintegral_eq_lintegral_measure_ofReal_le _
            (hwμ.mono_ac (withDensity_absolutelyContinuous _ χ))]
          refine lintegral_congr fun c ↦ ?_
          rw [withDensity_apply', Measure.restrict_restrict' measurableSet_Ioi]
  rw [hlayer hφ, hlayer hψ]
  refine lintegral_mono fun c ↦ setLIntegral_le_of_isInitialSegment h inter_subset_right ?_
  exact fun x hx y hy hyx ↦ ⟨le_trans hx.1 (hw hy hx.2 hyx), hy⟩

end TauCeti
