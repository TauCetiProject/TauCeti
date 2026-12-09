/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Compactness
public import TauCeti.Analysis.Distribution.Mass.FormCurrent
public import TauCeti.Analysis.Distribution.PositiveCurrent
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Taming
import TauCeti.Analysis.InnerProductSpace.Comass

/-!
# Mass absorption and positive closed weak limits of approximately positive currents

In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve `C`, the cutoff
curvature currents are dilated in the normal direction. In a chart of the normal disc bundle, the
dilated currents are the currents `[Θᵢ] ζ = ∫ Θᵢ ∧ ζ` of closed two-forms `Θᵢ`, and two estimates
control them:

* a **cone-defect estimate** for the normal linearization `J` of the almost complex structure
  along `C`: the integrated distance of the density two-vector `⋆ξ_(Θᵢ)` from the cone of complex
  lines of `J` (`TauCeti.AlmostComplexStructure.complexLineCone`) is at most a small error `εᵢ`
  plus a small multiple `δᵢ` of the mass `∫ ‖ξ_(Θᵢ)‖`;
* a **topological pairing**: a closed two-form `τ` taming `J` on the disc bundle, such as the
  coupling form `K π^*ω_C + dλ` (`TauCeti.normalCouplingForm`), pairs with the closed compactly
  supported `Θᵢ` to `K m area(C)`, for transverse flux `m`
  (`TauCeti.integral_wedge_smul_compContinuousLinearMap_fst_add_extDeriv`). Here this pairing is
  only assumed to be bounded by a constant `P`.

The mass control by a taming form
(`TauCeti.AlmostComplexStructure.`
`mul_integral_norm_le_mul_integral_wedge_add_mul_integral_infDist_hodgeStar`)
bounds the mass by the pairing and the cone defect. The cone-defect estimate contains the mass
itself, and absorbing it gives the bound

`∫ ‖ξ_(Θᵢ)‖ ≤ 2 (K P + (K B + c₀)) / c₀`

for all `i` far enough along the filter, where `τ` tames `J` with constant `c₀`, `‖J v‖ ≤ K ‖v‖`
and `‖ξ_τ‖ ≤ B`
(`TauCeti.AlmostComplexStructure.eventually_integral_norm_le_of_integral_infDist_hodgeStar_le`).
The bound depends on the family only through `P`, not through `εᵢ` or `δᵢ`.

**Positive closed weak limits.** With the mass bounded, the cone defect itself is eventually at
most `εᵢ + |δᵢ| M`, so it tends to zero when `εᵢ → 0` and `δᵢ → 0`. On an open set `Ω` of an
oriented four-dimensional inner product space this gives
(`Distribution.exists_forall_mapClusterPt_formCurrent`) a constant `C`, independent of the family
`Θᵢ` and of the bound `P`, such that every weak cluster point of the currents `[Θᵢ]` is

* a current of mass at most `C · 2 (K P + (K B + c₀)) / c₀`, by the weak compactness of currents
  of bounded mass (`Distribution.isCompact_image_coe_mass_le_comp_extDerivCLM_le_dsupport_subset`)
  and the mass of the current of a form (`Orientation.exists_mass_formCurrent_le`);
* closed, since each `[Θᵢ]` vanishes on exact test forms
  (`Orientation.formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero`);
* positive for `J`, since the cone defect tends to zero
  (`Distribution.isPositiveCurrent_of_mapClusterPt_formCurrent`).

Along a nontrivial filter such a cluster point exists
(`Distribution.exists_mapClusterPt_formCurrent`). The structures `J x` need not be orthogonal,
which matters for the normal linearization, in general not orthogonal for the rescaled metric of
the chart. The cone-defect estimate is an input here. Its comparison with the cone defect for the
normal dilations of the almost complex structure is
`TauCeti.exists_eventually_integral_infDist_complexLineCone_le`.

## Main results

* `Distribution.exists_forall_mapClusterPt_formCurrent`: every weak cluster point of the currents
  is a closed positive current of bounded mass.
* `Distribution.exists_mapClusterPt_formCurrent`: such a cluster point exists.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set Metric Module exteriorPower TestFunction
open scoped Distributions Topology ENNReal NNReal

namespace Distribution

open TauCeti TauCeti.AlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = 4)] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
  {J : E → AlmostComplexStructure E} {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {b : OrthonormalBasis (Fin 4) ℝ E} (hb : b.toBasis.orientation = o)
  {τ : E → E [⋀^Fin 2]→L[ℝ] ℝ} {c₀ K B P : ℝ} {ι : Type*} {l : Filter ι}
  {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} {ε δ : ι → ℝ}

include hkl hb in
/-- The absorbed mass bound
`TauCeti.AlmostComplexStructure.eventually_integral_norm_le_of_integral_infDist_hodgeStar_le` for
the restriction of the volume to `Ω`, with the pointwise hypotheses on `Ω`. -/
private theorem eventually_setIntegral_norm_le_of_setIntegral_infDist_le
    (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K) (hB₀ : 0 ≤ B)
    (hτ : ∀ x ∈ Ω, ∀ v, c₀ * ‖v‖ ^ 2 ≤ τ x ![v, J x v])
    (hK : ∀ x ∈ Ω, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ x ∈ Ω, ‖(alternatingFormEquiv E 2).symm (τ x)‖ ≤ B)
    (hΘ : ∀ᶠ i in l, IntegrableOn (fun x ↦ ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) Ω)
    (hP : ∀ᶠ i in l, IntegrableOn (fun x ↦ (Θ i x).wedge (τ x) b) Ω)
    (hPle : ∀ᶠ i in l, ∫ x in Ω, (Θ i x).wedge (τ x) b ≤ P)
    (hD : ∀ᶠ i in l, IntegrableOn (fun x ↦ infDist (o.hodgeStar hkl
      ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) Ω)
    (hDle : ∀ᶠ i in l, ∫ x in Ω, infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ i x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 E)) ≤
      ε i + δ i * ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖)
    (hε : Tendsto ε l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᶠ i in l, ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖ ≤
      2 * (K * P + (K * B + c₀)) / c₀ := by
  have hΩ : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have h₁ : ∀ᵐ x ∂(volume.restrict (Ω : Set E)), ∀ v, c₀ * ‖v‖ ^ 2 ≤ τ x ![v, J x v] :=
    (ae_restrict_iff' hΩ).2 (Eventually.of_forall hτ)
  have h₂ : ∀ᵐ x ∂(volume.restrict (Ω : Set E)), ∀ v, ‖J x v‖ ≤ K * ‖v‖ :=
    (ae_restrict_iff' hΩ).2 (Eventually.of_forall hK)
  have h₃ : ∀ᵐ x ∂(volume.restrict (Ω : Set E)), ‖(alternatingFormEquiv E 2).symm (τ x)‖ ≤ B :=
    (ae_restrict_iff' hΩ).2 (Eventually.of_forall hB)
  exact eventually_integral_norm_le_of_integral_infDist_hodgeStar_le (V := E) (X := E)
    (μ := volume.restrict (Ω : Set E)) (J := J) (Ω := τ) (T := Θ) (ε := ε) (δ := δ) (l := l)
    (P := P) hkl hb hc₀ hK₀ hB₀ h₁ h₂ h₃ hΘ hP hPle hD hDle hε hδ

omit [Fact (finrank ℝ E = 4)] in
/-- Currents of closed `C¹` forms with eventually bounded `∫_Ω ‖ξ_(Θᵢ)‖` eventually lie in the
weakly compact set of closed currents of bounded mass. -/
private theorem eventually_formCurrent_mem_image {C : ℝ≥0}
    (hC : ∀ ω : E → E [⋀^Fin 2]→L[ℝ] ℝ,
      mass (o.formCurrent (j := 2) (l := 2) Ω ω : 𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ) ≤
        C * ∫⁻ x in Ω, ‖ω x‖ₑ) {M : ℝ}
    (hΘc : ∀ᶠ i in l, ContDiffOn ℝ 1 (Θ i) Ω) (hΘd : ∀ᶠ i in l, EqOn (extDeriv (Θ i)) 0 Ω)
    (hΘ : ∀ᶠ i in l, IntegrableOn (fun x ↦ ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) Ω)
    (hM : ∀ᶠ i in l, ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖ ≤ M) :
    ∀ᶠ i in l, ⇑(o.formCurrent (j := 2) (l := 2) Ω (Θ i) :
      𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ) ∈
      (fun T : 𝓓(Ω, E [⋀^Fin (1 + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ ↦ (T : _ → ℝ)) ''
        {T | mass T ≤ C * M.toNNReal ∧ mass (T ∘L extDerivCLM) ≤ (0 : ℝ≥0) ∧
          dsupport T ⊆ univ} := by
  filter_upwards [hΘc, hΘd, hΘ, hM] with i hΘci hΘdi hΘi hMi
  refine ⟨_, ⟨?_, ?_, subset_univ _⟩, rfl⟩
  · -- `mass [Θᵢ] ≤ C ∫_Ω ‖Θᵢ‖ ≤ C ∫_Ω ‖ξ_(Θᵢ)‖ ≤ C M`.
    refine (hC (Θ i)).trans ?_
    have hle : ∫⁻ x in Ω, ‖Θ i x‖ₑ ≤ ENNReal.ofReal M := by
      calc ∫⁻ x in Ω, ‖Θ i x‖ₑ
          ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖(alternatingFormEquiv E 2).symm (Θ i x)‖ := by
            refine lintegral_mono fun x ↦ ?_
            rw [← ofReal_norm]
            -- The comass of `Θᵢ x` is at most the norm of the two-vector representing it.
            exact ENNReal.ofReal_le_ofReal (by
              simpa using norm_alternatingFormEquiv_le ((alternatingFormEquiv E 2).symm (Θ i x)))
        _ = ENNReal.ofReal (∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) :=
            (ofReal_integral_eq_lintegral_ofReal hΘi
              (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hMi
    calc (C : ℝ≥0∞) * ∫⁻ x in Ω, ‖Θ i x‖ₑ ≤ C * ENNReal.ofReal M := by gcongr
      _ = ((C * M.toNNReal : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.ofReal]
  · rw [o.formCurrent_comp_extDerivCLM_of_extDeriv_eq_zero (k := 1) Ω hΘci hΘdi]
    simp [mass_zero]

include hkl in
/-- Weak cluster points of the currents of forms with eventually bounded `∫_Ω ‖ξ_(Θᵢ)‖`, whose
cone defect is eventually at most `εᵢ + δᵢ ∫_Ω ‖ξ_(Θᵢ)‖` with `εᵢ, δᵢ → 0`, are positive. -/
private theorem isPositiveCurrent_of_mapClusterPt {M : ℝ}
    {S : 𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ} (hΘc : ∀ᶠ i in l, ContDiffOn ℝ 1 (Θ i) Ω)
    (hD : ∀ᶠ i in l, IntegrableOn (fun x ↦ infDist (o.hodgeStar hkl
      ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) Ω)
    (hDle : ∀ᶠ i in l, ∫ x in Ω, infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ i x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 E)) ≤
      ε i + δ i * ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖)
    (hM : ∀ᶠ i in l, ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖ ≤ M)
    (hε : Tendsto ε l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0))
    (hS : MapClusterPt S l (fun i ↦ ⇑(o.formCurrent (j := 2) (l := 2) Ω (Θ i) :
      𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ))) :
    IsPositiveCurrent J S := by
  -- The cone defect over `Ω` is eventually at most `εᵢ + |δᵢ| M`, so it tends to zero.
  set D : ι → ℝ := fun i ↦ ∫ x in Ω, infDist (o.hodgeStar hkl
    ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))
  have hD0 : Tendsto D l (𝓝 0) := by
    have hup : Tendsto (fun i ↦ ε i + |δ i| * M) l (𝓝 0) := by
      simpa using hε.add (((continuous_abs.tendsto 0).comp hδ).mul_const M)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun i ↦ integral_nonneg fun _ ↦ infDist_nonneg) ?_
    filter_upwards [hDle, hM] with i hDlei hMi
    have hM₀ : 0 ≤ ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    refine hDlei.trans (add_le_add le_rfl ?_)
    calc δ i * ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖
        ≤ |δ i| * ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hM₀
      _ ≤ |δ i| * M := mul_le_mul_of_nonneg_left hMi (abs_nonneg _)
  -- On each compact subset of `Ω` the cone defect is at most that over `Ω`.
  have hDK : ∀ Kc ⊆ (Ω : Set E), IsCompact Kc → Tendsto (fun i ↦ ∫⁻ x in Kc, ENNReal.ofReal
      (infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ i x)))
        ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) ∂volume) l (𝓝 0) := by
    intro Kc hKc _
    have hup : Tendsto (fun i ↦ ENNReal.ofReal (D i)) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hD0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hD] with i hDi
    calc ∫⁻ x in Kc, ENNReal.ofReal (infDist (o.hodgeStar hkl
          ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E)))
        ≤ ∫⁻ x in Ω, ENNReal.ofReal (infDist (o.hodgeStar hkl
          ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) :=
          lintegral_mono_set hKc
      _ = ENNReal.ofReal (D i) :=
          (ofReal_integral_eq_lintegral_ofReal hDi
            (Eventually.of_forall fun _ ↦ infDist_nonneg)).symm
  have hloc : ∀ᶠ i in l, LocallyIntegrableOn (Θ i) Ω volume := by
    filter_upwards [hΘc] with i hΘci
    exact hΘci.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  exact isPositiveCurrent_of_mapClusterPt_formCurrent hkl volume hloc hDK hS

include hkl hb in
/-- **Weak limits of approximately positive closed currents are positive, closed and of bounded
mass.** On an open set `Ω` of an oriented four-dimensional inner product space, let `τ` be a field
of two-forms taming `J x` with constant `c₀ > 0` at every `x ∈ Ω`, with `‖J x v‖ ≤ K ‖v‖`,
`K ≥ 0`, and the two-vector representing `τ x` of norm at most `B ≥ 0`. There is a constant `C`
with the following property, for every bound `P`. Let `Θᵢ` be two-forms, indexed along a filter,
which are eventually `C¹` and closed on `Ω`, with integrable norm on `Ω`,
whose wedge pairing with `τ` over `Ω` is eventually at most `P`, and whose cone defect over `Ω`
for `J`, the integrated distance from the density two-vector `⋆ξ_(Θᵢ)` to the cone of complex
lines of `J`, is eventually at most `εᵢ + δᵢ ∫_Ω ‖ξ_(Θᵢ)‖`, with `εᵢ → 0` and `δᵢ → 0`. Then every
weak cluster point of the currents `[Θᵢ] ζ = ∫_Ω Θᵢ ∧ ζ` is a closed current, positive for `J`, of
mass at most `C · 2 (K P + (K B + c₀)) / c₀`. -/
theorem exists_forall_mapClusterPt_formCurrent (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K) (hB₀ : 0 ≤ B)
    (hτ : ∀ x ∈ Ω, ∀ v, c₀ * ‖v‖ ^ 2 ≤ τ x ![v, J x v])
    (hK : ∀ x ∈ Ω, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ x ∈ Ω, ‖(alternatingFormEquiv E 2).symm (τ x)‖ ≤ B) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} {ε δ : ι → ℝ}
      {P : ℝ},
      (∀ᶠ i in l, ContDiffOn ℝ 1 (Θ i) Ω) → (∀ᶠ i in l, EqOn (extDeriv (Θ i)) 0 Ω) →
      (∀ᶠ i in l, IntegrableOn (fun x ↦ ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) Ω) →
      (∀ᶠ i in l, IntegrableOn (fun x ↦ (Θ i x).wedge (τ x) b) Ω) →
      (∀ᶠ i in l, ∫ x in Ω, (Θ i x).wedge (τ x) b ≤ P) →
      (∀ᶠ i in l, IntegrableOn (fun x ↦ infDist (o.hodgeStar hkl
        ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) Ω) →
      (∀ᶠ i in l, ∫ x in Ω, infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ i x)))
          ((J x).complexLineCone : Set (⋀[ℝ]^2 E)) ≤
        ε i + δ i * ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) →
      Tendsto ε l (𝓝 0) → Tendsto δ l (𝓝 0) →
      ∀ S : 𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ,
        MapClusterPt S l (fun i ↦ ⇑(o.formCurrent (j := 2) (l := 2) Ω (Θ i) :
          𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ)) →
        ∃ T : 𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ, ⇑T = S ∧
          mass T ≤ C * ENNReal.ofReal (2 * (K * P + (K * B + c₀)) / c₀) ∧
          T ∘L (extDerivCLM : 𝓓(Ω, E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] _) = 0 ∧
          IsPositiveCurrent J ⇑T := by
  obtain ⟨C, hC⟩ := o.exists_mass_formCurrent_le (j := 2) (l := 2) (n := ⊤) Ω volume
  refine ⟨C, fun {ι l Θ ε δ P} hΘc hΘd hΘ hP hPle hD hDle hε hδ S hS ↦ ?_⟩
  -- The masses `∫_Ω ‖ξ_(Θᵢ)‖` are eventually at most `2 (K P + (K B + c₀)) / c₀`.
  have hM := eventually_setIntegral_norm_le_of_setIntegral_infDist_le hkl hb hc₀
    hK₀ hB₀ hτ hK hB hΘ hP hPle hD hDle hε hδ
  -- The currents eventually lie in the weakly compact, hence closed, set of closed currents of
  -- mass at most `C M`, which therefore contains the cluster point.
  have hcpt := isCompact_image_coe_mass_le_comp_extDerivCLM_le_dsupport_subset (Ω := Ω)
    (F := ℝ) 1 (C * (2 * (K * P + (K * B + c₀)) / c₀).toNNReal) 0 isClosed_univ
  obtain ⟨T, ⟨hTM, hTd, -⟩, rfl⟩ := hcpt.isClosed.mem_of_mapClusterPt hS
    (eventually_formCurrent_mem_image hC hΘc hΘd hΘ hM)
  refine ⟨T, rfl, hTM.trans_eq (by simp [ENNReal.ofReal]), ?_,
    isPositiveCurrent_of_mapClusterPt hkl hΘc hD hDle hM hε hδ hS⟩
  have h0 : mass (T ∘L extDerivCLM : 𝓓(Ω, E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ) = 0 :=
    le_antisymm (by simpa using hTd) zero_le
  exact DFunLike.coe_injective ((mass_eq_zero_iff _).1 h0)

include hkl hb in
/-- **Existence of a positive closed weak limit.** Under the hypotheses of
`Distribution.exists_forall_mapClusterPt_formCurrent`, along a nontrivial filter the currents
`[Θᵢ] ζ = ∫_Ω Θᵢ ∧ ζ` have a weak cluster point, and it is a closed current, positive for `J`, of
mass at most `C · 2 (K P + (K B + c₀)) / c₀`, with `C` independent of the family and of `P`. -/
theorem exists_mapClusterPt_formCurrent (hc₀ : 0 < c₀) (hK₀ : 0 ≤ K) (hB₀ : 0 ≤ B)
    (hτ : ∀ x ∈ Ω, ∀ v, c₀ * ‖v‖ ^ 2 ≤ τ x ![v, J x v])
    (hK : ∀ x ∈ Ω, ∀ v, ‖J x v‖ ≤ K * ‖v‖)
    (hB : ∀ x ∈ Ω, ‖(alternatingFormEquiv E 2).symm (τ x)‖ ≤ B) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ}
      {ε δ : ι → ℝ} {P : ℝ},
      (∀ᶠ i in l, ContDiffOn ℝ 1 (Θ i) Ω) → (∀ᶠ i in l, EqOn (extDeriv (Θ i)) 0 Ω) →
      (∀ᶠ i in l, IntegrableOn (fun x ↦ ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) Ω) →
      (∀ᶠ i in l, IntegrableOn (fun x ↦ (Θ i x).wedge (τ x) b) Ω) →
      (∀ᶠ i in l, ∫ x in Ω, (Θ i x).wedge (τ x) b ≤ P) →
      (∀ᶠ i in l, IntegrableOn (fun x ↦ infDist (o.hodgeStar hkl
        ((alternatingFormEquiv E 2).symm (Θ i x))) ((J x).complexLineCone : Set (⋀[ℝ]^2 E))) Ω) →
      (∀ᶠ i in l, ∫ x in Ω, infDist (o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (Θ i x)))
          ((J x).complexLineCone : Set (⋀[ℝ]^2 E)) ≤
        ε i + δ i * ∫ x in Ω, ‖(alternatingFormEquiv E 2).symm (Θ i x)‖) →
      Tendsto ε l (𝓝 0) → Tendsto δ l (𝓝 0) →
      ∃ T : 𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ,
        MapClusterPt ⇑T l (fun i ↦ ⇑(o.formCurrent (j := 2) (l := 2) Ω (Θ i) :
          𝓓(Ω, E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ)) ∧
        mass T ≤ C * ENNReal.ofReal (2 * (K * P + (K * B + c₀)) / c₀) ∧
        T ∘L (extDerivCLM : 𝓓(Ω, E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] _) = 0 ∧
        IsPositiveCurrent J ⇑T := by
  obtain ⟨C, hC⟩ := exists_forall_mapClusterPt_formCurrent hkl hb hc₀ hK₀ hB₀ hτ hK hB
  obtain ⟨C', hC'⟩ := o.exists_mass_formCurrent_le (j := 2) (l := 2) (n := ⊤) Ω volume
  refine ⟨C, fun {ι l} _ {Θ ε δ P} hΘc hΘd hΘ hP hPle hD hDle hε hδ ↦ ?_⟩
  have hM := eventually_setIntegral_norm_le_of_setIntegral_infDist_le hkl hb hc₀
    hK₀ hB₀ hτ hK hB hΘ hP hPle hD hDle hε hδ
  -- A mass bound places the currents in a weakly compact set, so they have a cluster point.
  have hcpt := isCompact_image_coe_mass_le_comp_extDerivCLM_le_dsupport_subset (Ω := Ω)
    (F := ℝ) 1 (C' * (2 * (K * P + (K * B + c₀)) / c₀).toNNReal) 0 isClosed_univ
  obtain ⟨S, -, hS⟩ := hcpt.exists_mapClusterPt
    (tendsto_principal.2 (eventually_formCurrent_mem_image hC' hΘc hΘd hΘ hM))
  obtain ⟨T, rfl, hT⟩ := hC hΘc hΘd hΘ hP hPle hD hDle hε hδ S hS
  exact ⟨T, hS, hT⟩

end Distribution
