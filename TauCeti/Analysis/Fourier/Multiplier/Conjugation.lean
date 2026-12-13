/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.Fourier.ChangeOfVariables
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier multipliers preserving real inputs

A bounded Fourier multiplier commutes with conjugation when its symbol intertwines conjugation
with frequency reflection. This holds on complex Banach spaces with a norm-preserving
conjugate-linear involution, without a Hilbert-space assumption or smoothness of the symbol.
Consequently the multiplier preserves the fixed real subspaces of these involutions.

The operator is specified by its action on the full inverse Fourier core. Density extends
the symmetry to every input in `Lᵖ`, for `1 ≤ p < ∞`. The output exponent may differ and may
be infinite. For scalar symbols, the symmetry condition is the familiar
`m (-ξ) = conj (m ξ)`; complex-valued functions fixed by conjugation are precisely real inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

open MeasureTheory
open TauCeti.fourierInvLpDomain
open scoped ENNReal FourierTransform

namespace ContinuousLinearMap

variable {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [StarAddMonoid X] [NormedStarGroup X] [StarModule ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [StarAddMonoid Y] [NormedStarGroup Y] [StarModule ℂ Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A bounded Fourier multiplier whose symbol intertwines conjugation and reflection
commutes with conjugation on all of `Lᵖ`. Agreement on the full inverse Fourier core suffices;
no spatial integrability or reflexivity assumption is imposed. -/
theorem apply_star_of_fourier
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp Y q (volume : Measure V))
    (hp : p ≠ ∞) {m : V → X →L[ℂ] Y}
    (hT : ∀ (a : V → X) (_ha : Integrable a volume) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → Y) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ (a ξ)))
    (hm : ∀ᵐ ξ ∂volume, ∀ x, m ξ (star x) = star (m (-ξ) x))
    (f : Lp X p (volume : Measure V)) : T (star f) = star (T f) := by
  refine (TauCeti.fourierInvLpDomain.denseRange_toLp (V := V) (X := X) hp).induction_on f
    (isClosed_eq (T.continuous.comp continuous_star) (continuous_star.comp T.continuous)) ?_
  intro a
  let b : V → X := fun ξ ↦ star ((a : V → X) (-ξ))
  have hb : Integrable b volume := by
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr (integrable a)).comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure V))).star
  have hbinv : 𝓕⁻ b = star (𝓕⁻ (a : V → X)) := by
    ext x
    exact (Real.star_fourierInv_apply (a : V → X) x).symm
  have hbp : MemLp (𝓕⁻ b) p volume := hbinv.symm ▸ (memLp a).star
  have hclass : hbp.toLp (𝓕⁻ b) = star (TauCeti.fourierInvLpDomain.toLp a) := by
    apply Lp.ext
    filter_upwards [hbp.coeFn_toLp, Lp.coeFn_star (TauCeti.fourierInvLpDomain.toLp a),
      TauCeti.fourierInvLpDomain.toLp_ae a] with x hx hs ha
    rw [hx, hs, Pi.star_apply, ha]
    exact congrFun hbinv x
  rw [← hclass]
  have hTa : (T (TauCeti.fourierInvLpDomain.toLp a) : V → Y) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ ((a : V → X) ξ)) := by
    have heq : TauCeti.fourierInvLpDomain.toLp a = (memLp a).toLp (𝓕⁻ (a : V → X)) :=
      Lp.ext ((TauCeti.fourierInvLpDomain.toLp_ae a).trans (memLp a).coeFn_toLp.symm)
    rw [heq]
    exact hT a (integrable a) (memLp a)
  apply Lp.ext
  filter_upwards [hT b hb hbp, Lp.coeFn_star (T (TauCeti.fourierInvLpDomain.toLp a)),
    hTa] with x hx hs ha
  rw [hx, hs, Pi.star_apply, ha, Real.star_fourierInv_apply]
  exact Real.fourierInv_congr_ae (hm.mono fun ξ hξ ↦ hξ ((a : V → X) (-ξ))) x

/-- A conjugate-symmetric scalar Fourier symbol preserves the fixed real subspace of a
complex Banach space with a norm-preserving conjugate-linear involution. In particular,
on complex-valued functions this says that real inputs have real outputs. -/
theorem isSelfAdjoint_apply_of_fourier
    (T : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V))
    (hp : p ≠ ∞) {m : V → ℂ}
    (hT : ∀ (a : V → X) (_ha : Integrable a volume) (hap : MemLp (𝓕⁻ a) p volume),
      (T (hap.toLp (𝓕⁻ a)) : V → X) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ))
    (hm : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ))
    {f : Lp X p (volume : Measure V)} (hf : IsSelfAdjoint f) : IsSelfAdjoint (T f) := by
  have hcomm := T.apply_star_of_fourier hp
    (m := fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) hT ?_ f
  · rw [hf.star_eq] at hcomm
    exact hcomm.symm
  · filter_upwards [hm] with ξ hξ x
    simp [hξ, star_smul]

end ContinuousLinearMap
