/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Matrix.Countable
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient

/-!
# Nondegenerate Fourier coefficients as rational frame periods

For an integrated expansion indexed by rational frames, extract a matrix character and unfold
the resulting Gram fibre. Absolute summability in the original quotient supplies integrability
on the stabilizer quotient. The frequency need only distinguish the selected Gram fibre
from its complement.

For the prior formalization see `New.Space.Splitting.centreCoeff_eq_integral_ratStabilizer`
in lsernau/grh-lean, `grh/src/Lib/Weil/Periods/DescentVanishing.lean` at `72fead1`, also in
`src/Lib/Weil/Periods/DescentVanishing.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from grh-lean.
The unfolding follows Walls (2015), Proposition 2.1.1. The transformation law
of the theta terms is an input to the calculation.
-/

public section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι b : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  [Fintype b] [DecidableEq b]
  [MeasurableSpace (Matrix b b 𝔸[E] ⧸ principalMatrixSubgroup E b b)]
  [BorelSpace (Matrix b b 𝔸[E] ⧸ principalMatrixSubgroup E b b)]

/-- The Fourier coefficient at a nondegenerate frame is the period of its summand modulo its
rational stabilizer. Equivariance is needed only at the frame `X`. -/
theorem gramFourierCoeff_eq_integral_rationalFrameStabilizer
    {ν : Measure (Matrix b b 𝔸[E] ⧸ principalMatrixSubgroup E b b)}
    [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν]
    {μ : Measure (adelicUnitaryGroup E s)} [μ.IsHaarMeasure]
    (X : Matrix ι b E) (hX : IsUnit (Xᴴ * V.gram * X))
    {L : Matrix b b E → Matrix b b E}
    (hL : ∀ Z : Matrix ι b E, L (Zᴴ * V.gram * Z) = L (Xᴴ * V.gram * X) →
      Zᴴ * V.gram * Z = Xᴴ * V.gram * X)
    (k : Matrix ι b E → adelicUnitaryGroup E s → ℂ)
    (hk : Measurable (k X))
    (heq : ∀ (γ : unitaryGroupOf V.gram) h, k (γ • X) (V.rationalEmbedding γ * h) = k X h)
    (hi : ∀ Z, Integrable (k Z) (V.rationalPoints.cutoffMeasure μ))
    (hs : Summable fun Z ↦ ∫ h, ‖k Z h‖ ∂V.rationalPoints.cutoffMeasure μ) :
    Integrable (k X) ((V.rationalFrameStabilizer X).cutoffMeasure μ) ∧
    (∫ M, (adeleMatrixQuotientChar (L (Xᴴ * V.gram * X)) M : ℂ)⁻¹ *
      (∫ h, ∑' Z, (adeleMatrixQuotientChar (L (Zᴴ * V.gram * Z)) M : ℂ) * k Z h
        ∂V.rationalPoints.cutoffMeasure μ) ∂ν) =
      ∫ h, k X h ∂(V.rationalFrameStabilizer X).cutoffMeasure μ := by
  classical
  rw [integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul
    (fun Z : Matrix ι b E ↦ L (Zᴴ * V.gram * Z)) _ k hi hs]
  rw [show {Z : Matrix ι b E | L (Zᴴ * V.gram * Z) = L (Xᴴ * V.gram * X)} =
      {Z | Zᴴ * V.gram * Z = Xᴴ * V.gram * X} from Set.ext fun Z ↦ ⟨hL Z, congrArg L⟩]
  apply V.tsum_integral_gramFiber_eq_integral_rationalFrameStabilizer X hX k hk heq
  left
  let S := {Z : Matrix ι b E | Zᴴ * V.gram * Z = Xᴴ * V.gram * X}
  rw [lintegral_tsum (f := fun (Z : S) h ↦ ‖k Z h‖ₑ)
    (fun Z ↦ (hi Z).aestronglyMeasurable.eNorm)]
  simpa only [Function.comp_def, ofReal_integral_norm_eq_lintegral_eNorm (hi _)] using
    (hs.subtype (· ∈ S)).tsum_ofReal_lt_top

end TauCeti.FramedHermitianSpace
