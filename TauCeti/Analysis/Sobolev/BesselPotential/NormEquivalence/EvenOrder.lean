/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Banach-valued `W^{2ℓ,p}` embeds in `H^{2ℓ,p}`

Let `E` be a finite-dimensional real inner product space, `X` a complex Banach space and
`1 ≤ p ≤ ∞`. A function on `E` whose iterated weak derivatives of order at most `2ℓ` all lie in
`Lᵖ(E; X)` defines a tempered distribution in Mathlib's Bessel-potential space `H^{2ℓ,p}(E, X)`
(`TauCeti.MemWkp.memSobolev_two_mul`). The map from the weak-derivative Sobolev space,
realized as the iterated weak-derivative graph `TauCeti.sobolevGraph`, is a continuous injective
real-linear map

`TauCeti.sobolevGraphToBesselPotentialSpaceL ℓ : W^{2ℓ,p}(E; X) →L[ℝ] H^{2ℓ,p}(E, X)`,

so `‖u‖_{H^{2ℓ,p}} ≤ C ‖u‖_{W^{2ℓ,p}}` with `C` depending only on `E`, `X`, `ℓ` and `p`.

No geometric assumption on `X` is needed, and the endpoints `p = 1` and `p = ∞` are included,
because the Bessel potential of even order `J^{2ℓ} = (1 - (2π)⁻² Δ)^ℓ` is a differential operator:
`J^{2ℓ} u` is a finite combination of the iterated weak derivatives of `u`
(`TemperedDistribution.memSobolev_add_two_mul_of_forall_iteratedLineDerivOp`), which are its
iterated tempered derivatives
(`TauCeti.HasWeakIteratedLineDerivOn.iteratedLineDerivOp_toTemperedDistribution_eq`). For odd orders
and `p ∈ {1, ∞}` the inclusion fails already for scalars on the line
(`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_one`). The reverse inclusion, and so the
equivalence of the two norms for `1 < p < ∞`, is a multiplier estimate; for scalar functions it is
Calderón's theorem (`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`).

Continuity comes from the closed graph theorem
(`BesselPotentialSpace.continuous_of_continuous_toDistr`): both spaces embed continuously in the
tempered distributions, and the map is compatible with these embeddings.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 5.6.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution TopologicalSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`W^{2ℓ,p} ⊆ H^{2ℓ,p}` for Banach-valued functions.** An `Lᵖ` function on the whole space
whose iterated weak derivatives of order at most `2ℓ` lie in `Lᵖ` is, as a tempered distribution,
in the Bessel-potential space `H^{2ℓ,p}`, for every complex Banach space `X` and `1 ≤ p ≤ ∞`. -/
theorem MemWkp.memSobolev_two_mul {ℓ : ℕ} {f : Lp X p (volume : Measure E)}
    (hf : MemWkp (2 * ℓ) p ⊤ f) : MemSobolev (2 * ℓ) p (f : 𝓢'(E, X)) := by
  rw [← zero_add (2 * (ℓ : ℝ))]
  refine memSobolev_add_two_mul_of_forall_iteratedLineDerivOp fun n hn v ↦ ?_
  obtain ⟨u', hu', hd⟩ := hf.exists_hasWeakIteratedLineDerivOn hn v
  rw [Measure.restrict_coe_opens_top] at hu'
  have hd' : HasWeakIteratedLineDerivOn volume ⊤ f (hu'.toLp u') v :=
    hd.congr_ae_deriv (by rw [Measure.restrict_coe_opens_top]; exact hu'.coeFn_toLp.symm)
  exact memSobolev_zero_iff.2 ⟨_, hd'.iteratedLineDerivOp_toTemperedDistribution_eq⟩

/-- The value of an element of the graph on the whole space, as an `Lᵖ` function for `volume`. -/
private def valueL (k : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier →L[ℝ] Lp X p (volume : Measure E) :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp (sobolevGraph (volume : Measure E) ⊤ p X k).value

private theorem valueL_apply (k : ℕ) (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier)
    (x : E) : valueL k u x = (sobolevGraph (volume : Measure E) ⊤ p X k).value u x := by
  simp only [valueL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact coeFn_castLpₗᵢ _ _ x

/-- The tempered distribution of the value of an element of the graph. -/
private def toDistrL (k : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier →L[ℝ] 𝓢'(E, X) :=
  ((Lp.toTemperedDistributionCLM X volume p).restrictScalars ℝ).comp (valueL k)

private theorem toDistrL_apply (k : ℕ) (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier) :
    toDistrL k u = valueL k u :=
  rfl

private theorem memSobolev_valueL (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) :
    MemSobolev (2 * ℓ) p (valueL (2 * ℓ) u : 𝓢'(E, X)) :=
  ((memWkp_sobolevGraph_value u).congr_ae (.of_forall fun x ↦ (valueL_apply _ u x).symm))
    |>.memSobolev_two_mul

variable (X p) in
/-- **The inclusion `W^{2ℓ,p}(E; X) ⊆ H^{2ℓ,p}(E, X)`.** For every complex Banach space `X` and
`1 ≤ p ≤ ∞`, the map sending an element of the iterated weak-derivative graph of order `2ℓ` on the
whole space to the tempered distribution of its value, as an element of Mathlib's Bessel-potential
space. It is continuous and injective
(`TauCeti.sobolevGraphToBesselPotentialSpaceL_injective`). -/
def sobolevGraphToBesselPotentialSpaceL (ℓ : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier →L[ℝ] H^{2 * ℓ, p}(E, X) :=
  let L : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier →ₗ[ℝ] H^{2 * ℓ, p}(E, X) :=
    { toFun u := (memSobolev_valueL ℓ u).toBesselPotentialSpace
      map_add' u v := BesselPotentialSpace.ext <| by
        simpa only [BesselPotentialSpace.toDistr_add, MemSobolev.toBesselPotentialSpace_toDistr,
          toDistrL_apply] using map_add (toDistrL (2 * ℓ)) u v
      map_smul' c u := BesselPotentialSpace.ext <| by
        simpa only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) c,
          BesselPotentialSpace.toDistr_smul, MemSobolev.toBesselPotentialSpace_toDistr,
          toDistrL_apply] using map_smul (toDistrL (2 * ℓ)) c u }
  { L with
    cont := BesselPotentialSpace.continuous_of_continuous_toDistr L <|
      (toDistrL (E := E) (X := X) (p := p) (2 * ℓ)).continuous.congr fun u ↦ by
        rw [toDistrL_apply]
        exact (MemSobolev.toBesselPotentialSpace_toDistr _).symm }

private theorem toDistr_sobolevGraphToBesselPotentialSpaceL (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) :
    (sobolevGraphToBesselPotentialSpaceL X p ℓ u).toDistr = valueL (2 * ℓ) u :=
  MemSobolev.toBesselPotentialSpace_toDistr _

/-- The tempered distribution of `sobolevGraphToBesselPotentialSpaceL X p ℓ u` pairs a Schwartz
function `φ` with the value of `u` by integration: it is `φ ↦ ∫ φ • u`. -/
@[simp]
theorem toDistr_sobolevGraphToBesselPotentialSpaceL_apply (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) (φ : 𝓢(E, ℂ)) :
    (sobolevGraphToBesselPotentialSpaceL X p ℓ u).toDistr φ =
      ∫ x, φ x • (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u x := by
  simp only [toDistr_sobolevGraphToBesselPotentialSpaceL, Lp.toTemperedDistribution_apply,
    valueL_apply]

/-- The tempered distribution of `sobolevGraphToBesselPotentialSpaceL X p ℓ u` is that of any
`L^q` function agreeing almost everywhere with the value of `u`, for any exponent `1 ≤ q ≤ ∞`. -/
theorem toDistr_sobolevGraphToBesselPotentialSpaceL_of_ae_eq {ℓ : ℕ}
    {u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g : Lp X q (volume : Measure E)}
    (hg : ((sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u : E → X) =ᵐ[volume] g) :
    (sobolevGraphToBesselPotentialSpaceL X p ℓ u).toDistr = g := by
  ext φ
  rw [toDistr_sobolevGraphToBesselPotentialSpaceL_apply, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

/-- The inclusion `W^{2ℓ,p}(E; X) → H^{2ℓ,p}(E, X)` is injective. -/
theorem sobolevGraphToBesselPotentialSpaceL_injective (ℓ : ℕ) :
    Function.Injective (sobolevGraphToBesselPotentialSpaceL (E := E) X p ℓ) := by
  intro u w huw
  have h := congrArg BesselPotentialSpace.toDistr huw
  rw [toDistr_sobolevGraphToBesselPotentialSpaceL,
    toDistr_sobolevGraphToBesselPotentialSpaceL] at h
  have hv := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).injective
    (Lp.toTemperedDistribution_injective h)
  exact sobolevGraph_value_injective _ hv

/-- Through the inclusion `H^{2ℓ,p} ⊆ Lᵖ`, `sobolevGraphToBesselPotentialSpaceL X p ℓ u` is any
`Lᵖ` function agreeing almost everywhere with the value of `u`. -/
theorem inclusionLp_sobolevGraphToBesselPotentialSpaceL_of_ae_eq {ℓ : ℕ}
    {u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier}
    {g : Lp X p (volume : Measure E)}
    (hg : ((sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u : E → X) =ᵐ[volume] g) :
    BesselPotentialSpace.inclusionLp (by positivity) (sobolevGraphToBesselPotentialSpaceL X p ℓ u) =
      g :=
  (BesselPotentialSpace.inclusionLp_eq_iff _).2
    (toDistr_sobolevGraphToBesselPotentialSpaceL_of_ae_eq hg).symm

end TauCeti
