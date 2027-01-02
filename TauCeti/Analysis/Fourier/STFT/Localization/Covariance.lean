/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Concentration
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.Analysis.Fourier.STFT.Covariance

/-!
# Covariance of localization operators

Let `S` be a volume-preserving map of phase space and `A` a bounded operator on `L²` that carries
the time-frequency shifts of two windows `g, h` to those of two windows `g', h'` along `S`, up to a
common phase:

    A π(z) g = c(z) π(S z) g',    A π(z) h = c(z) π(S z) h',    |c(z)| = 1.

Then `V_g' f(S z) = c(z) V_g (A* f)(z)`. The phases cancel in the weak pairing, so conjugation by
`A` carries localization with the mask `m` and the windows `g, h` to localization with the mask
`m ∘ S⁻¹` and the windows `g', h'`. For the indicator of a region this moves the region by `S`.

With `A = π(u)` and `S z = u + z` the windows stay the same, by the composition law of the shifts.
This is the translation covariance of localization. Daubechies uses it for Gaussian windows and
masks that are spherically symmetric about a point other than the origin.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.IsLocalization.conj_adjoint`: covariance of weak localization, for
  any mask function.
* `TauCeti.TimeFrequencyAnalysis.localization_compMeasurePreserving_symm` and
  `TauCeti.TimeFrequencyAnalysis.concentration_image`: covariance for bounded masks and for
  measurable regions.
* `TauCeti.TimeFrequencyAnalysis.IsLocalization.conj_adjoint_shift`,
  `TauCeti.TimeFrequencyAnalysis.localization_translateLp` and
  `TauCeti.TimeFrequencyAnalysis.concentration_vadd`: translation covariance, with unchanged
  windows.

## References

* Ingrid Daubechies, [*Time-frequency localization operators: a geometric phase space
  approach*](https://sites.math.duke.edu/~ingrid/publications/ieee34-1988.pdf), IEEE Trans. Inform.
  Theory 34 (1988), §V.A, p. 611.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate ENNReal Pointwise

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "M" => Lp ℂ ∞ (volume : Measure (E × E))

/-! ### Volume-preserving maps of phase space -/

variable {S : E × E ≃ᵐ E × E} {c : E × E → Circle}
  {A : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
  {g g' h h' : Lp ℂ 2 (volume : Measure E)}

/-- **Covariance of weak localization.** Let `S` preserve the volume of phase space, and let the
bounded operator `A` carry the shifts of `g` and `h` to the shifts of `g'` and `h'` along `S`, with
a common phase `c`. If `T` localizes with the mask `m` and the windows `g, h`, then `A T A*`
localizes with the mask `m ∘ S⁻¹` and the windows `g', h'`. -/
theorem IsLocalization.conj_adjoint {m : E × E → ℂ} {T : H →L[ℂ] H} (hT : IsLocalization g h m T)
    (hS : MeasurePreserving S volume volume)
    (hg : ∀ z, A (shift z g) = (c z : ℂ) • shift (S z) g')
    (hh : ∀ z, A (shift z h) = (c z : ℂ) • shift (S z) h') :
    IsLocalization g' h' (m ∘ S.symm) (A ∘L T ∘L A.adjoint) := by
  rw [isLocalization_iff]
  intro k f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, isLocalization_iff.mp hT]
  refine .trans (integral_congr_ae (.of_forall fun z ↦ ?_)) (hS.integral_comp S.measurableEmbedding
    fun w ↦ (m ∘ S.symm) w * stft g' f w * conj (stft h' k w))
  have hc : (c z : ℂ) * conj (c z : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply,
    stft_eq_mul_stft_adjoint (hg z) f, stft_eq_mul_stft_adjoint (hh z) k, map_mul]
  linear_combination
    -(m z * stft g (A.adjoint f) z * conj (stft h (A.adjoint k) z)) * hc

/-- **Covariance of localization with a bounded mask.** If `S` preserves the volume of phase space
and `A` carries the shifts of `g` and `h` to the shifts of `g'` and `h'` along `S`, with a common
phase, then conjugation by `A` carries the mask `m` to `m ∘ S⁻¹` and the windows `g, h` to
`g', h'`. -/
theorem localization_compMeasurePreserving_symm (hS : MeasurePreserving S volume volume)
    (hg : ∀ z, A (shift z g) = (c z : ℂ) • shift (S z) g')
    (hh : ∀ z, A (shift z h) = (c z : ℂ) • shift (S z) h') (m : M) :
    localization g' h' (Lp.compMeasurePreserving S.symm (hS.symm S) m) =
      A ∘L localization g h m ∘L A.adjoint :=
  (isLocalization_localization g' h' _).unique
    (((isLocalization_localization g h m).conj_adjoint hS hg hh).congr
      (Lp.coeFn_compMeasurePreserving m (hS.symm S)).symm)

/-- **Covariance of concentration.** If `S` preserves the volume of phase space and `A` carries the
shifts of `g` to the shifts of `g'` along `S` up to phases, then conjugation by `A` carries
concentration on `Ω` with the window `g` to concentration on `S '' Ω` with the window `g'`. -/
theorem concentration_image (hS : MeasurePreserving S volume volume)
    (hg : ∀ z, A (shift z g) = (c z : ℂ) • shift (S z) g') {Ω : Set (E × E)}
    (hΩ : MeasurableSet Ω) :
    concentration g' (S.measurableSet_image.2 hΩ) = A ∘L concentration g hΩ ∘L A.adjoint := by
  refine (isLocalization_concentration g' _).unique
    (((isLocalization_concentration g hΩ).conj_adjoint hS hg hg).congr (.of_eq ?_))
  rw [S.image_eq_preimage_symm]
  exact funext fun w ↦ (Set.indicator_comp_right S.symm (g := (1 : E × E → ℂ))).symm

/-! ### Translation -/

/-- **Translation covariance of weak localization.** If `T` localizes with the mask `m`, then
`π(u) T π(u)*` localizes with the translated mask `m(· - u)` and the same two windows. -/
theorem IsLocalization.conj_adjoint_shift {m : E × E → ℂ} {T : H →L[ℂ] H}
    (hT : IsLocalization g h m T) (u : E × E) :
    IsLocalization g h (fun w ↦ m (w - u)) ((shift u).toContinuousLinearMap ∘L T ∘L
      (shift u).toContinuousLinearMap.adjoint) := by
  have := hT.conj_adjoint (S := MeasurableEquiv.addLeft u) (A := (shift u).toContinuousLinearMap)
    (c := fun z ↦ Real.fourierChar (-⟪u.1, z.2⟫_ℝ)) (measurePreserving_add_left volume u)
    (shift_shift u · g) (shift_shift u · h)
  simpa [Function.comp_def, neg_add_eq_sub] using this

/-- **Translation covariance of localization.** Precomposing a bounded mask with addition of `z`
conjugates the localization operator by `shift (-z)` and keeps both windows. -/
theorem localization_translateLp (z : E × E) (g h : H) (m : M) :
    localization g h (Measure.translateLp volume ∞ z m) =
      (shift (-z)).toContinuousLinearMap ∘L localization g h m ∘L
        (shift (-z)).toContinuousLinearMap.adjoint :=
  (isLocalization_localization g h _).unique
    (((isLocalization_localization g h m).conj_adjoint_shift (-z)).congr <| by
      filter_upwards [Measure.coeFn_translateLp (mu := volume) z m] with w hw
      rw [hw, Function.comp_apply, sub_neg_eq_add])

/-- **Translation covariance of concentration.** Translating the region by `u` conjugates the
concentration operator by `shift u` and keeps the window. -/
theorem concentration_vadd (u : E × E) (g : H) {Ω : Set (E × E)} (hΩ : MeasurableSet Ω) :
    concentration g (hΩ.const_vadd u) = (shift u).toContinuousLinearMap ∘L concentration g hΩ ∘L
      (shift u).toContinuousLinearMap.adjoint := by
  refine (isLocalization_concentration g _).unique
    (((isLocalization_concentration g hΩ).conj_adjoint_shift u).congr (.of_eq ?_))
  classical
  funext w
  simp only [Set.indicator_apply, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    Pi.one_apply]

end TauCeti.TimeFrequencyAnalysis
