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
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# The Banach-valued Sobolev–Bessel isomorphism

Whenever weak Sobolev membership and Bessel-potential membership agree, the integer-order
weak Sobolev graph and the Bessel-potential space are continuously real-linearly equivalent.
The equivalence preserves the underlying function and tempered distribution. Its inverse
recovers the weak derivatives of the Bessel potential's `Lᵖ` representative.

For a complex Banach target with bounded line Hilbert transform, use
`TauCeti.memWkp_iff_memSobolev_of_hilbert` as the membership hypothesis of
`TauCeti.sobolevGraphBesselEquiv`. The construction also applies to the even-order line
identification `MeasureTheory.Lp.memWkp_two_mul_iff_memSobolev_line`, including `p = ∞`.
The closed graph theorem upgrades equal ranges of the two inclusions in `Lᵖ` to an
equivalence of Banach spaces; no numerical norm comparison is asserted.
The graph uses real scalars, as in its definition.

The construction uses
`ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq`, as does
`TauCeti.sobolevGraphEquivWkp`. It extends the existing even-order inclusion
`TauCeti.sobolevGraphToBesselPotentialSpaceL` and line isomorphism
`TauCeti.evenLineSobolevBesselEquiv` to any order with a membership identification.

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
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem exists_sobolevGraphBesselEquiv (k : ℕ)
    (h : ∀ f : Lp X p (volume : Measure E),
      MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X))) :
    ∃ e : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier ≃L[ℝ] H^{k, p}(E, X),
      ((BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ).comp
        e.toContinuousLinearMap =
      ((castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E)))
        |>.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (sobolevGraph (volume : Measure E) ⊤ p X k).value) := by
  let I := castLpₗᵢ (𝕜 := ℝ) (E := X) (p := p)
    (Measure.restrict_coe_opens_top (volume : Measure E))
  let V := I.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (sobolevGraph (volume : Measure E) ⊤ p X k).value
  apply ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq V
    ((BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k)).restrictScalars ℝ)
    (I.injective.comp (sobolevGraph_value_injective k))
    (BesselPotentialSpace.inclusionLp_injective (Nat.cast_nonneg k))
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    have hf := (h (V u)).mp ((memWkp_sobolevGraph_value u).congr_ae
      (.of_forall fun x ↦ (coeFn_castLpₗᵢ _ _ x).symm))
    exact ⟨hf.toBesselPotentialSpace, (BesselPotentialSpace.inclusionLp_eq_iff _).mpr
      (MemSobolev.toBesselPotentialSpace_toDistr hf).symm⟩
  · rintro ⟨u, rfl⟩
    let f := BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) u
    have hg : MemWkp k p ⊤ (I.symm f) :=
      ((h f).mpr (BesselPotentialSpace.memSobolev_inclusionLp (Nat.cast_nonneg k) u)).congr_ae
        (.of_forall fun x ↦ by simp only [I, castLpₗᵢ_symm, coeFn_castLpₗᵢ])
    obtain ⟨w, hw, -⟩ := (memWkp_iff_existsUnique_sobolevGraph_value_eq (I.symm f)).mp hg
    exact ⟨w, (congrArg I hw).trans (I.apply_symm_apply f)⟩

/-- The canonical isomorphism from the integer-order weak Sobolev graph to the
Bessel-potential space, assuming the corresponding membership identification.
It preserves the underlying tempered distribution and has a continuous inverse.
For a target with bounded line Hilbert transform, the hypothesis is supplied by
`TauCeti.memWkp_iff_memSobolev_of_hilbert`. -/
def sobolevGraphBesselEquiv (k : ℕ)
    (h : ∀ f : Lp X p (volume : Measure E),
      MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X))) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier ≃L[ℝ] H^{k, p}(E, X) :=
  (exists_sobolevGraphBesselEquiv k h).choose

/-- In `Lᵖ`, the Sobolev–Bessel isomorphism keeps the value of the graph. -/
@[simp]
theorem inclusionLp_sobolevGraphBesselEquiv (k : ℕ)
    (h : ∀ f : Lp X p (volume : Measure E),
      MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X)))
    (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier) :
    BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) (sobolevGraphBesselEquiv k h u) =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))
        ((sobolevGraph (volume : Measure E) ⊤ p X k).value u) :=
  DFunLike.congr_fun (exists_sobolevGraphBesselEquiv k h).choose_spec u

/-- The Sobolev–Bessel isomorphism sends the value of the graph to its tempered distribution. -/
@[simp]
theorem toDistr_sobolevGraphBesselEquiv (k : ℕ)
    (h : ∀ f : Lp X p (volume : Measure E),
      MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X)))
    (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier) :
    (sobolevGraphBesselEquiv k h u).toDistr =
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))
        ((sobolevGraph (volume : Measure E) ⊤ p X k).value u) : 𝓢'(E, X)) := by
  rw [← BesselPotentialSpace.toTemperedDistribution_inclusionLp (Nat.cast_nonneg k),
    inclusionLp_sobolevGraphBesselEquiv]

/-- The inverse Sobolev–Bessel isomorphism recovers the weak Sobolev graph of the
`Lᵖ` representative of a Bessel potential. -/
theorem sobolevGraph_value_sobolevGraphBesselEquiv_symm (k : ℕ)
    (h : ∀ f : Lp X p (volume : Measure E),
      MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X)))
    (u : H^{k, p}(E, X)) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).value ((sobolevGraphBesselEquiv k h).symm u) =
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).symm
        (BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) u) := by
  apply (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← inclusionLp_sobolevGraphBesselEquiv k h,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The isomorphism is characterized by agreement of the underlying `Lᵖ` functions. -/
theorem sobolevGraphBesselEquiv_eq_iff (k : ℕ)
    (h : ∀ f : Lp X p (volume : Measure E),
      MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X)))
    {u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier} {v : H^{k, p}(E, X)} :
    sobolevGraphBesselEquiv k h u = v ↔
      BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) v =ᵐ[volume]
        (sobolevGraph (volume : Measure E) ⊤ p X k).value u := by
  have hu : BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) (sobolevGraphBesselEquiv k h u)
      =ᵐ[volume] (sobolevGraph (volume : Measure E) ⊤ p X k).value u := by
    rw [inclusionLp_sobolevGraphBesselEquiv]
    exact .of_forall fun x ↦ coeFn_castLpₗᵢ _ _ x
  exact ⟨fun huv ↦ huv ▸ hu,
    fun hv ↦ BesselPotentialSpace.ext_of_ae_eq_inclusionLp _ (hu.trans hv.symm)⟩

end TauCeti
