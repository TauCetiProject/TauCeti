/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RowCompact.PrModule
public import TauCeti.Analysis.Normed.Operator.RowCompact.RestrictedRadius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.WeightedSubst
import Mathlib.Topology.WithTopology
import TauCeti.Analysis.SpecificLimits.MonomialWeight
import TauCeti.RingTheory.MvPowerSeries.NormCoeff

/-!
# Row compactness of weighted substitution operators

Let `R` be a complete ultrametric normed commutative ring. Over finitely many variables `Y`, let
`g` and series `h₁, …, h_k` converge on a strictly larger polydisc of polyradii `c`, with
`cⱼ > 1` and `‖hᵢ‖_c ≤ 1`. Then the weighted substitution `f ↦ g · f(h)` on the unit-radius
coefficient model (`TauCeti.MvPowerSeries.weightedSubstCLM`) factors through series restricted
at `c`. Its row `e` is then bounded by `‖g‖_c ‖1‖ c⁻ᵉ`, so it is row compact
(`TauCeti.MvPowerSeries.isRowCompact_weightedSubstCLM`), and in particular completely
continuous; transported back along the coefficient isometries, so is the weighted substitution
between unit-radius restricted series
(`TauCeti.MvPowerSeries.isCompletelyContinuous_restrictedWeightedSubstCLM`). Without the larger
radius this fails: the identity is a weighted substitution.

Over ultrametric Tate scalars with `‖1‖ = 1`, it suffices that the coefficients of each
substituted series at `t` have norm at most `∏ⱼ sⱼ ^ tⱼ` for rates `0 ≤ sⱼ < 1`.
The weight can be any series restricted at unit radius. The resulting
operator is compact in the sense of modules with property (Pr)
(`TauCeti.MvPowerSeries.isPrCompact_restrictedWeightedSubstCLM_of_norm_coeff_le`).

## Main results

* `TauCeti.MvPowerSeries.norm_matrixCoeff_weightedSubstCLM_le`,
  `TauCeti.MvPowerSeries.isRowCompact_weightedSubstCLM`: the row bound and row compactness
  from convergence on a larger polydisc.
* `TauCeti.MvPowerSeries.isCompletelyContinuous_restrictedWeightedSubstCLM`: complete continuity
  of the weighted substitution between unit-radius restricted series.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §§2–3.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127**
  (1997), 417–479, Appendix A.
* B. Dwork, *On the zeta function of a hypersurface*, Publ. Math. IHÉS **12** (1962), 5–68.
-/

public section

open scoped ZeroAtInfty

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries

variable {k : ℕ} {τ R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

section RowCompact

variable {c : τ → ℝ} [∀ j, Fact (0 < c j)] (g : IsRestricted.subring (R := R) c)
  (h : Fin k → IsRestricted.subring (R := R) c) (hh : ∀ i, ‖h i‖ ≤ 1)

/-- The weighted substitution by the unit-radius restrictions of series restricted at polyradii
`c ≥ 1` reads off the coefficients of the weighted substitution at `c`. -/
private theorem weightedSubstCLM_restrictedRadiusHom_apply (hc : ∀ j, 1 ≤ c j)
    (x : C₀(WithDiscreteTopology (Fin k →₀ ℕ), R)) (e : τ →₀ ℕ) :
    weightedSubstCLM (restrictedRadiusHom (fun _ ↦ zero_le_one) hc g)
        (fun i ↦ restrictedRadiusHom (fun _ ↦ zero_le_one) hc (h i))
        (fun i ↦ (norm_restrictedRadiusHom_le _ hc (h i)).trans (hh i)) x (.toTopology ⊥ e) =
      coeff e (restrictedWeightedSubstCLM g h hh (restrictedCoeffLinearIsometryEquiv.symm x) :
        MvPowerSeries τ R) := by
  rw [weightedSubstCLM_apply_toTopology, restrictedWeightedSubstCLM_apply, Subring.coe_mul,
    coe_restrictedRadiusHom]
  -- Both substitutions have the same coefficient sums; only the radius of the target differs.
  congr 2
  ext e'
  simp only [coeff_restrictedAnalyticSubst, coe_restrictedRadiusHom]

/-- **Row bound from a larger polydisc.** Let `g` and the `hᵢ` be restricted at polyradii
`c ≥ 1`, with `‖hᵢ‖_c ≤ 1`. Then row `e` of the matrix of the weighted substitution by their
unit-radius restrictions is bounded by `‖g‖_c ‖1‖ c⁻ᵉ`. -/
theorem norm_matrixCoeff_weightedSubstCLM_le [DecidableEq (WithDiscreteTopology (Fin k →₀ ℕ))]
    (hc : ∀ j, 1 ≤ c j) (e : τ →₀ ℕ) (t : Fin k →₀ ℕ) :
    ‖(weightedSubstCLM (restrictedRadiusHom (fun _ ↦ zero_le_one) hc g)
        (fun i ↦ restrictedRadiusHom (fun _ ↦ zero_le_one) hc (h i))
        (fun i ↦ (norm_restrictedRadiusHom_le _ hc (h i)).trans (hh i))).matrixCoeff
        (.toTopology ⊥ e) (.toTopology ⊥ t)‖ ≤ ‖g‖ * ‖(1 : R)‖ * (e.prod (c · ^ ·))⁻¹ :=
  norm_matrixCoeff_le_of_apply_eq_coeff (C := ‖g‖)
    (fun x ↦ restrictedWeightedSubstCLM g h hh (restrictedCoeffLinearIsometryEquiv.symm x))
    (fun x ↦ weightedSubstCLM_restrictedRadiusHom_apply g h hh hc x e)
    (fun x ↦ (norm_restrictedWeightedSubstCLM_apply_le g h hh _).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])) (.toTopology ⊥ t)

/-- **Weighted substitutions converging on a larger polydisc are row compact.** Over finitely
many variables `Y`, let `g` and the `hᵢ` be restricted at polyradii `c` with every `cⱼ > 1`, and
`‖hᵢ‖_c ≤ 1`. Then the weighted substitution `f ↦ g · f(h)` by their unit-radius restrictions is
row compact on the coefficient model. -/
theorem isRowCompact_weightedSubstCLM [DecidableEq (WithDiscreteTopology (Fin k →₀ ℕ))]
    [Finite τ] (hc : ∀ j, 1 < c j) :
    (weightedSubstCLM (restrictedRadiusHom (fun _ ↦ zero_le_one) (fun j ↦ (hc j).le) g)
      (fun i ↦ restrictedRadiusHom (fun _ ↦ zero_le_one) (fun j ↦ (hc j).le) (h i))
      (fun i ↦ (norm_restrictedRadiusHom_le _ _ (h i)).trans (hh i))).IsRowCompact :=
  isRowCompact_of_apply_eq_coeff hc (C := ‖g‖)
    (fun x ↦ restrictedWeightedSubstCLM g h hh (restrictedCoeffLinearIsometryEquiv.symm x))
    (weightedSubstCLM_restrictedRadiusHom_apply g h hh fun j ↦ (hc j).le)
    (fun x ↦ (norm_restrictedWeightedSubstCLM_apply_le g h hh _).trans_eq
      (by rw [LinearIsometryEquiv.norm_map]))

/-- **Weighted substitutions converging on a larger polydisc are completely continuous.** Over
finitely many variables `Y`, let `g` and the `hᵢ` be restricted at polyradii `c` with every
`cⱼ > 1`, and `‖hᵢ‖_c ≤ 1`. Then `f ↦ g · f(h)`, for their unit-radius restrictions, is a
completely continuous operator between unit-radius restricted series. -/
theorem isCompletelyContinuous_restrictedWeightedSubstCLM [Finite τ] (hc : ∀ j, 1 < c j) :
    (restrictedWeightedSubstCLM
      (restrictedRadiusHom (fun _ ↦ zero_le_one) (fun j ↦ (hc j).le) g)
      (fun i ↦ restrictedRadiusHom (fun _ ↦ zero_le_one) (fun j ↦ (hc j).le) (h i))
      (fun i ↦ (norm_restrictedRadiusHom_le _ _ (h i)).trans (hh i))).IsCompletelyContinuous := by
  classical
  -- Transport row compactness of the coefficient model back along the coefficient isometries.
  have hu := ((isRowCompact_weightedSubstCLM g h hh hc).isCompletelyContinuous.comp_clm_of_bound
    restrictedCoeffLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap (C := 1)
      fun x ↦ by simp).clm_comp_of_bound
    restrictedCoeffLinearIsometryEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap (C := 1)
      fun x ↦ by simp
  convert hu using 1
  ext1 f
  simp [weightedSubstCLM_apply]

end RowCompact

section CoefficientBounds

variable [NormOneClass R] [Finite τ]
  (h : Fin k → IsRestricted.subring (R := R) fun _ : τ ↦ (1 : ℝ)) (hh : ∀ i, ‖h i‖ ≤ 1)
  {s : τ → ℝ}

/-- Substitution by series with geometric coefficient bounds is row compact on coefficient
families. The constant terms may have norm one, and a rate of zero is allowed. -/
theorem isRowCompact_weightedSubstCLM_one_of_norm_coeff_le
    [DecidableEq (WithDiscreteTopology (Fin k →₀ ℕ))]
    (hs : ∀ j, s j ∈ Set.Ico 0 1)
    (hb : ∀ i t, ‖coeff t (h i : MvPowerSeries τ R)‖ ≤ t.prod (s · ^ ·)) :
    (weightedSubstCLM 1 h hh).IsRowCompact := by
  have ht := Finsupp.tendsto_prod_pow_cofinite_nhds_zero
    (fun j ↦ (hs j).1) (fun j ↦ (hs j).2)
  refine ContinuousLinearMap.isRowCompact_of_norm_matrixCoeff_le
    (ht.comp (WithTopology.ofTopology_injective (t := ⊥)).tendsto_cofinite) ?_
  rintro ⟨e⟩ ⟨t⟩
  rw [matrixCoeff_weightedSubstCLM, Subring.coe_one, one_mul]
  exact norm_coeff_prod_le_prod_pow (fun j ↦ (hs j).1) Finset.univ
    (fun i _ ↦ norm_coeff_pow_le_prod_pow (hb i) (t i)) e

/-- Over ultrametric Tate scalars, a geometric coefficient bound on the substituted series
alone gives row compactness on the restricted series modules. Multiplication by any restricted
weight preserves compactness, even if the weight does not extend to a larger polydisc. -/
theorem isPrCompact_restrictedWeightedSubstCLM_of_norm_coeff_le [TauCeti.NormedRing.IsTate R]
    (g : IsRestricted.subring (R := R) fun _ : τ ↦ (1 : ℝ))
    (hs : ∀ j, s j ∈ Set.Ico 0 1)
    (hb : ∀ i t, ‖coeff t (h i : MvPowerSeries τ R)‖ ≤ t.prod (s · ^ ·)) :
    (restrictedWeightedSubstCLM g h hh).IsPrCompact := by
  classical
  let e := (restrictedCoeffLinearIsometryEquiv (σ := Fin k) (R := R)).toContinuousLinearEquiv
  let d := (restrictedCoeffLinearIsometryEquiv (σ := τ) (R := R)).toContinuousLinearEquiv
  have hu := ContinuousLinearMap.isPrCompact_iff_isRowCompact.mpr
    (isRowCompact_weightedSubstCLM_one_of_norm_coeff_le h hh hs hb)
  have hv := (hu.comp_clm e.toContinuousLinearMap (hu.hasPr_source.of_equiv e)).clm_comp
    (g • d.symm.toContinuousLinearMap) (hu.hasPr_target.of_equiv d)
  convert hv using 1
  ext1 f
  simp [weightedSubstCLM_apply, e, d]

end CoefficientBounds

end TauCeti.MvPowerSeries
