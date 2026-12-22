/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Banach
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The Banach-valued Sobolev–Bessel isomorphism

For a complex Banach space on which the line Hilbert transform is bounded, the integer-order
weak Sobolev graph and the Bessel-potential space are continuously real-linearly equivalent.
The equivalence preserves the underlying function and tempered distribution. Its inverse
recovers the weak derivatives of the Bessel potential's `Lᵖ` representative.

The set-theoretic identification is `TauCeti.memWkp_iff_memSobolev_of_hilbert`. The closed graph
and open mapping theorems upgrade it to an equivalence of Banach spaces; no numerical norm
comparison is asserted. The graph uses real scalars, as in its definition.

The construction follows the existing even-order inclusion
`TauCeti.sobolevGraphToBesselPotentialSpaceL` and the line isomorphism
`TauCeti.evenLineSobolevBesselEquiv`, using the all-order membership theorem above.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.6, pp. 452–457.
-/

public noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

private def sobolevGraphBesselLinearMap (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (k : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier →ₗ[ℝ] H^{k, p}(E, X) :=
  let V := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E)))
    |>.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (sobolevGraph (volume : Measure E) ⊤ p X k).value
  let D := ((Lp.toTemperedDistributionCLM X volume p).restrictScalars ℝ).comp V
  { toFun u := ((memWkp_iff_memSobolev_of_hilbert hp hH).mp
      ((memWkp_sobolevGraph_value u).congr_ae
        (.of_forall fun x ↦ (coeFn_castLpₗᵢ _ _ x).symm))).toBesselPotentialSpace
    map_add' u v := BesselPotentialSpace.ext <| by
      simpa only [D, V, BesselPotentialSpace.toDistr_add, MemSobolev.toBesselPotentialSpace_toDistr,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        Lp.toTemperedDistributionCLM_apply] using map_add D u v
    map_smul' c u := BesselPotentialSpace.ext <| by
      simpa only [D, V, RingHom.id_apply, BesselPotentialSpace.toDistr_real_smul,
        MemSobolev.toBesselPotentialSpace_toDistr, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, Lp.toTemperedDistributionCLM_apply]
        using map_smul D c u }

/-- The canonical isomorphism from the integer-order weak Sobolev graph to the
Bessel-potential space, for a Banach target with bounded line Hilbert transform.
It preserves the underlying tempered distribution and has a continuous inverse. -/
def sobolevGraphBesselEquiv (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (k : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier ≃L[ℝ] H^{k, p}(E, X) := by
  let V := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E)))
    |>.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (sobolevGraph (volume : Measure E) ⊤ p X k).value
  have hD (u) : (sobolevGraphBesselLinearMap hp hH k u).toDistr =
      (V u : 𝓢'(E, X)) := MemSobolev.toBesselPotentialSpace_toDistr _
  let T : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier →L[ℝ] H^{k, p}(E, X) :=
    { sobolevGraphBesselLinearMap hp hH k with
      cont := BesselPotentialSpace.continuous_of_continuous_toDistr _ <|
        (((Lp.toTemperedDistributionCLM X volume p).restrictScalars ℝ).comp V).continuous.congr
          fun u ↦ (hD u).symm }
  refine ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr ?_)
    (LinearMap.range_eq_top.mpr ?_)
  · intro u v huv
    have hv := Lp.toTemperedDistribution_injective
      ((hD u).symm.trans ((congrArg BesselPotentialSpace.toDistr huv).trans (hD v)))
    exact sobolevGraph_value_injective k ((castLpₗᵢ (𝕜 := ℝ)
      (Measure.restrict_coe_opens_top (volume : Measure E))).injective hv)
  · intro u
    let f := BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) u
    let g := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).symm f
    have hg : MemWkp k p ⊤ g :=
      ((memWkp_iff_memSobolev_of_hilbert hp hH).mpr
        (BesselPotentialSpace.memSobolev_inclusionLp (Nat.cast_nonneg k) u)).congr_ae
          (.of_forall fun x ↦ by simp only [g, f, castLpₗᵢ_symm, coeFn_castLpₗᵢ])
    obtain ⟨w, hw, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq g).mp hg
    refine ⟨w, BesselPotentialSpace.ext ?_⟩
    rw [hD, ← BesselPotentialSpace.toTemperedDistribution_inclusionLp (Nat.cast_nonneg k) u]
    congr 1
    exact (congrArg (castLpₗᵢ (𝕜 := ℝ)
      (Measure.restrict_coe_opens_top (volume : Measure E))) hw).trans
        ((castLpₗᵢ (𝕜 := ℝ)
          (Measure.restrict_coe_opens_top (volume : Measure E))).apply_symm_apply f)

/-- The Sobolev–Bessel isomorphism sends the value of the graph to its tempered distribution. -/
@[simp]
theorem toDistr_sobolevGraphBesselEquiv (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (k : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier) :
    (sobolevGraphBesselEquiv hp hH k u).toDistr =
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))
        ((sobolevGraph (volume : Measure E) ⊤ p X k).value u) : 𝓢'(E, X)) :=
  MemSobolev.toBesselPotentialSpace_toDistr _

/-- In `Lᵖ`, the Sobolev–Bessel isomorphism keeps the value of the graph. -/
@[simp]
theorem inclusionLp_sobolevGraphBesselEquiv (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (k : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier) :
    BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) (sobolevGraphBesselEquiv hp hH k u) =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))
        ((sobolevGraph (volume : Measure E) ⊤ p X k).value u) :=
  (BesselPotentialSpace.inclusionLp_eq_iff _).mpr (toDistr_sobolevGraphBesselEquiv hp hH k u).symm

/-- The inverse Sobolev–Bessel isomorphism recovers the weak Sobolev graph of the
`Lᵖ` representative of a Bessel potential. -/
theorem sobolevGraph_value_sobolevGraphBesselEquiv_symm (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (k : ℕ)
    (u : H^{k, p}(E, X)) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).value ((sobolevGraphBesselEquiv hp hH k).symm u) =
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).symm
        (BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) u) := by
  apply (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← inclusionLp_sobolevGraphBesselEquiv hp hH,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The isomorphism is characterized by agreement of the underlying `Lᵖ` functions. -/
theorem sobolevGraphBesselEquiv_eq_iff (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) {k : ℕ}
    {u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier} {v : H^{k, p}(E, X)} :
    sobolevGraphBesselEquiv hp hH k u = v ↔
      BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) v =ᵐ[volume]
        (sobolevGraph (volume : Measure E) ⊤ p X k).value u := by
  constructor
  · rintro rfl
    rw [inclusionLp_sobolevGraphBesselEquiv]
    exact .of_forall fun x ↦ coeFn_castLpₗᵢ _ _ x
  · intro h
    apply BesselPotentialSpace.inclusionLp_injective (Nat.cast_nonneg k)
    rw [inclusionLp_sobolevGraphBesselEquiv]
    apply Lp.ext
    filter_upwards [h] with x hx
    rw [coeFn_castLpₗᵢ, hx]

end TauCeti
