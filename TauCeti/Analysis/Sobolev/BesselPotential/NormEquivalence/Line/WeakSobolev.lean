/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Line.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.EvenOrder
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Even-order Bessel and weak Sobolev spaces on the line

For every complex Banach space `X` and `1 ≤ p ≤ ∞`, the Bessel-potential space
`H^{2ℓ,p}(ℝ, X)` agrees with the space defined by iterated weak derivatives `TauCeti.MemWkp`.
The identification preserves the underlying tempered distribution and gives a continuous
real-linear equivalence with the iterated Sobolev graph, hence equivalence of the two norms.

The derivative estimates follow from the integrable resolvent kernel on the line. In
particular, no UMD assumption on the target is needed, and both endpoint exponents are included.
The weak-derivative characterization uses the equivalence between weak and tempered
derivatives for `Lᵖ` functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.6, pp. 452–457.
-/

public noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace LineDeriv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace MeasureTheory.Lp

/-- On the line, even-order Bessel membership of a Banach-valued `Lᵖ` function is
equivalent to existence of all its iterated weak derivatives up to that order in `Lᵖ`.
This includes `p = 1` and `p = ∞`. -/
theorem memWkp_two_mul_iff_memSobolev_line (f : Lp X p (volume : Measure ℝ)) (ℓ : ℕ) :
    TauCeti.MemWkp (2 * ℓ) p ⊤ f ↔ MemSobolev (2 * ℓ) p (f : 𝓢'(ℝ, X)) := by
  refine ⟨TauCeti.MemWkp.memSobolev_two_mul, fun hf ↦ ?_⟩
  refine TauCeti.memWkp_iff.mpr ⟨by simpa using Lp.memLp f, fun n hn v ↦ ?_⟩
  have hd : MemSobolev 0 p (∂^{v} (f : 𝓢'(ℝ, X))) := by
    simpa using hf.iteratedLineDerivOp_sub_two_mul hn v
  obtain ⟨g, hg⟩ := memSobolev_zero_iff.mp hd
  refine ⟨g, by simpa using Lp.memLp g, ?_⟩
  exact TauCeti.hasWeakIteratedLineDerivOn_of_iteratedLineDerivOp_toTemperedDistribution_eq hg

end MeasureTheory.Lp

namespace BesselPotentialSpace

/-- The `Lᵖ` representative of an even-order Bessel potential on the line has all weak
derivatives up to that order in `Lᵖ`, for every complex Banach target. -/
theorem memWkp_inclusionLp_two_mul_line (ℓ : ℕ) (u : H^{2 * ℓ, p}(ℝ, X)) :
    TauCeti.MemWkp (2 * ℓ) p ⊤ (inclusionLp (by positivity) u) := by
  rw [Lp.memWkp_two_mul_iff_memSobolev_line, toTemperedDistribution_inclusionLp]
  exact u.memSobolev_toDistr

end BesselPotentialSpace

namespace TauCeti

/-- Every even-order Bessel potential on the line is the image of an element of the
iterated weak Sobolev graph, including at the endpoint exponents. -/
theorem sobolevGraphToBesselPotentialSpaceL_surjective_line (ℓ : ℕ) :
    Function.Surjective (sobolevGraphToBesselPotentialSpaceL (E := ℝ) X p ℓ) := by
  intro u
  let f := BesselPotentialSpace.inclusionLp (by positivity) u
  let g : Lp X p ((volume : Measure ℝ).restrict (⊤ : TopologicalSpace.Opens ℝ)) :=
    castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume).symm f
  have hgf : (g : ℝ → X) =ᵐ[volume] f :=
    .of_forall fun x ↦ coeFn_castLpₗᵢ _ f x
  have hg : MemWkp (2 * ℓ) p ⊤ g :=
    (u.memWkp_inclusionLp_two_mul_line ℓ).congr_ae (by simpa using hgf.symm)
  obtain ⟨w, hw, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq g).mp hg
  refine ⟨w, sobolevGraphToBesselPotentialSpaceL_eq_iff.mpr ?_⟩
  rw [hw]
  exact hgf.symm

/-- On the line, the weak Sobolev graph of even order and the Bessel-potential space
are continuously real-linearly equivalent, with the same underlying function and
tempered distribution. No UMD assumption is needed, even at `p = 1` and `p = ∞`. -/
def evenLineSobolevBesselEquiv (ℓ : ℕ) :
    (sobolevGraph (volume : Measure ℝ) ⊤ p X (2 * ℓ)).Carrier ≃L[ℝ]
      H^{2 * ℓ, p}(ℝ, X) :=
  ContinuousLinearEquiv.ofBijective (sobolevGraphToBesselPotentialSpaceL X p ℓ)
    (LinearMap.ker_eq_bot.mpr (sobolevGraphToBesselPotentialSpaceL_injective ℓ))
    (LinearMap.range_eq_top.mpr (sobolevGraphToBesselPotentialSpaceL_surjective_line ℓ))

/-- The even-order equivalence is the canonical inclusion from the weak Sobolev graph. -/
@[simp]
theorem evenLineSobolevBesselEquiv_apply (ℓ : ℕ)
    (w : (sobolevGraph (volume : Measure ℝ) ⊤ p X (2 * ℓ)).Carrier) :
    evenLineSobolevBesselEquiv (X := X) (p := p) ℓ w =
      sobolevGraphToBesselPotentialSpaceL X p ℓ w := (rfl)

/-- The inverse equivalence recovers the weak Sobolev graph of the `Lᵖ` representative. -/
theorem coeFn_sobolevGraph_value_evenLineSobolevBesselEquiv_symm (ℓ : ℕ)
    (u : H^{2 * ℓ, p}(ℝ, X)) :
    (sobolevGraph (volume : Measure ℝ) ⊤ p X (2 * ℓ)).value
        ((evenLineSobolevBesselEquiv ℓ).symm u) =ᵐ[volume]
      BesselPotentialSpace.inclusionLp (by positivity) u := by
  have h := coeFn_inclusionLp_sobolevGraphToBesselPotentialSpaceL ℓ
    ((evenLineSobolevBesselEquiv (X := X) (p := p) ℓ).symm u)
  rw [← evenLineSobolevBesselEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

end TauCeti
