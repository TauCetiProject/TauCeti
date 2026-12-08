/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking

/-!
# Floer cylinders breaking off along the ends of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts
compare with continuation maps. The comparison runs along the input-exchange family capped at `0`:
the data `K_{L,c} = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, with neck length
`L > 2`, on the capped domain `S₁ = ℂ ∖ {1}`. This domain has two ends, the input end at `1` and
the output end recentred at `c`. Beyond the height `L` of the input end at `1`, every member of the
family is the cylindrical datum `H_1(t) dt`, whatever `L` and `c`
(`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`). Solutions of the family with
bounded energy converge off finitely many bubbling points to a solution with an asymptotic orbit at
each end (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit`).
Energy may also escape along an end, where a Floer cylinder breaks off. This file finds it along
both ends.

* **The input end at `1`.** Read the input end at `1` in its end chart `φ_1(s, t)`
  (`TauCeti.Floer.endChart`), in which `s → ∞` along the end. Its whole image lies in `S₁`, since
  the chart never takes the value `1` of the centre of the end
  (`TauCeti.Floer.equivRealProdCLM_symm_endChart_ne_endCenter`). So the reading `wₖ = uₖ ∘ φ_1` of a
  smooth solution `uₖ` on `S₁` is smooth on the whole cylinder, of period one in `t`. Beyond the
  height `max T₀ Λ`, where `Lₖ ≤ Λ` and the structures are end structures `J_1(t)` beyond `T₀`, the
  reading solves the Floer equation of the cylindrical datum `H_1(t) dt` for the structures
  `J_1(t)`, and its energy over the half-strip beyond that height is at most the energy of `uₖ`. On
  this end of sign `+1` the positive end chart `φ'_1` is `φ_1`
  (`TauCeti.Floer.positiveEndChart_of_endSign_eq_one`), so the breaking of Floer cylinders along an
  end where the data are cylindrical,
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking`, applies to the readings
  beyond `max T₀ Λ`, with a threshold `δ` that depends only on the end data, not on the neck lengths
  or the parameters.
* **The output end recentred at `c`.** Read the output end through its end chart moved by `c`,
  `(s, t) ↦ φ_∞(-s, t) + (c, 0)`, in which `s → ∞` along the end. This reading meets the puncture
  `1` for small `s`, but its part `s > 0` lies in `S₁`
  (`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one`). Beyond the height `2`,
  every member of the family with `L ≥ 2` is `H_∞(t) dt` there, whatever `L` and `c`
  (`TauCeti.Floer.cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`). In the
  positive end chart `ζ ↦ φ_∞(-ζ)` moved by `c`, in which the output end is a positive end, the
  reading of a solution `uₖ` with structures `J_∞(t)` beyond the height `T₀` is therefore a Floer
  half-cylinder of the reversed Hamiltonian `-H_∞(-t)` and the structures `J_∞(-t)` beyond the
  height `max T₀ 2`, with energy at most that of `uₖ`
  (`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). The breaking of Floer half-cylinders smooth on a
  half-cylinder, `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, applies to these
  readings, again with a threshold `δ` independent of the neck lengths and the parameters.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`:
  for smooth solutions of the left capping family with neck lengths `2 < Lₖ ≤ Λ`, parameters
  `0 ≤ cₖ ≤ 1` and energy at most `E₀`, and heights `Rₖ → ∞`, a subsequence of the translated
  readings `uₖ(φ_1(z + (Rₖ, 0)))` converges in `C¹`, off the translates `Z + (0, n)` of a finite set
  `Z` of the strip with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H_1(t) dt` and `J_1(t)` of
  energy at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange`:
  when moreover the one-periodic orbits of `H_1` are nondegenerate, the limit cylinder runs from an
  orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange`:
  for smooth solutions of the left capping family with neck lengths `Lₖ ≥ 2`, parameters
  `0 ≤ cₖ ≤ 1` and energy at most `E₀`, and heights `Rₖ → ∞`, a subsequence of the translated
  readings `uₖ(φ_∞(-(z + (Rₖ, 0))) + (cₖ, 0))` of the recentred output end converges in `C¹`, off
  the translates `Z + (0, n)` of a finite set `Z` of the strip with `#Z * δ ≤ E₀`, to a `C¹` Floer
  cylinder of `-H_∞(-t) dt` and `J_∞(-t)` of energy at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange`:
  when moreover the one-periodic orbits of `-H_∞(-t)` are nondegenerate, the limit cylinder runs
  from an orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.
* `contMDiffOn_and_periodic_and_isComplexLinearMap_endChart_inf_cappedExchange`: the reading
  `z ↦ u(φ_∞(-z) + (c, 0))` of the recentred output end of a solution, of any energy, is of period
  one in `t` and solves the Floer equation of `-H_∞(-t) dt` and `J_∞(-t)` beyond the height
  `max T₀ 2`.

Reflected back, `w ↦ v(-w)` is a Floer cylinder of `H_∞` and `J_∞(t)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`), and the orbits of
`-H_∞(-t)`, run backwards, are those of `H_∞`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

These are the first broken levels along the two ends. The selection of the heights of all levels
with no loss of energy and the bubbles at the points of `Z` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [TopologicalSpace M] [CompactSpace M] in
/-- Beyond the height `max T₀ Λ ≥ L` of the input end at `1`, every member `K_{L,c}`, `L > 2`,
`0 ≤ c ≤ 1`, of the left capping family is the cylindrical datum `H_1(t) dt`. -/
private theorem cappedExchangePerturbation_eq_smul_endAngularForm_one {Λ T₀ L c : ℝ} (hL : 2 < L)
    (hLΛ : L ≤ Λ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (w : ℂ) (x : M)
    (hw : max T₀ Λ ≤ one.endSign * (one.endCoord w).re) :
    cappedExchangePerturbation H L c w x = H one (one.endCoord w).im x • one.endAngularForm w := by
  rw [cappedExchangePerturbation_eq_smul_endAngularForm hL hc₀ hc₁ (by decide)
    ((hLΛ.trans (le_max_right T₀ Λ)).trans hw) x, update_of_ne (by decide)]

/-- The end chart of the end at `1` never takes the value `1`, so it maps into `S₁ = ℂ ∖ {1}`. -/
private theorem equivRealProdCLM_symm_endChart_one_ne_one (ζ : ℝ × ℝ) :
    equivRealProdCLM.symm (endChart one ζ) ≠ 1 := by
  simpa only [endCenter_one] using equivRealProdCLM_symm_endChart_ne_endCenter one ζ

/-- **The translated input ends of solutions of the left capping family in a closed manifold
converge in `C¹` to a Floer cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a
closed manifold `M`, let `H` be Hamiltonians with `H_1` of period one and `C³`, and let `K_{L,c}`
be the member `c` of the input-exchange family capped at `0`, with neck length `L`, on the capped
domain `S₁ = ℂ ∖ {1}`. Let `J_1(t)` be end structures on the tangent spaces of `M`, of period one,
tamed by `ω` and `C²` in the charts of `M`, and let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps on `S₁` solving the Floer equation of `K_{Lₖ,cₖ}` there for
structures `Jₖ`, with `2 < Lₖ ≤ Λ` and `0 ≤ cₖ ≤ 1`, where beyond the height `T₀` of the input end
at `1` the structures `Jₖ` are the end structures `J_1(t)`, and with energy over `S₁` at most
`E₀ ≥ 0`. Let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for the
translated ends `vₖ(z) = uₖ(φ_1(z + (Rₖ, 0)))` in the end chart and writing `G` for the complement
of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the datum
  `H_1(t) dt`;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_1(t, v) (∂ₜv - X_{H_1(t)}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃Λ T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 < L k) → (∀ k, L k ≤ Λ) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H one w.2)
          (fun w ↦ u (φ n) (endChart one (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart one (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart one (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart one (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y ≤
          E₀ := by
  -- Breaking along the end at `1`, of sign `+1`, whose positive end chart and Hamiltonian are
  -- `φ_1` and `H_1`.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_comp_positiveEndChart hω hH
      hHs hJq hJqt hJqp he he_inj
  rw [positiveEndChart_of_endSign_eq_one endSign_one,
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h1
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ Λ` the data are `H_1(t) dt` and the structures `J_1(t)`, and `φ_1` maps into
  -- `S₁`.
  exact h1 (fun k ↦ cappedExchangePerturbation_eq_smul_endAngularForm_one (hL2 k) (hLΛ k) (hc₀ k)
      (hc₁ k)) (fun k s t x hs ↦ hJe k s t x ((le_max_left T₀ Λ).trans hs))
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    equivRealProdCLM_symm_endChart_one_ne_one hR hu hfl hE0 hE

/-- **The translated input ends of solutions of the left capping family in a closed manifold
converge to a Floer cylinder between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`,
let moreover `H_1` be `C⁴`, the end structures `J_1(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of `H_1`
be nondegenerate. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
solutions on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of `K_{Lₖ,cₖ}` for structures
`Jₖ`, with `2 < Lₖ ≤ Λ` and `0 ≤ cₖ ≤ 1`, equal to `J_1(t)` beyond the height `T₀` of the input
end at `1`, and with energy over `S₁` at most `E₀ ≥ 0`, and let `Rₖ → ∞` be heights. Then there
are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map
`v` of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and solving there the Floer
equation of `H_1(t) dt` and `J_1(t)`, whose energy density is integrable over the strip with
integral at most `E₀`, such that the translated ends `u_{φ n}(φ_1(z + (R_{φ n}, 0)))` converge to
`v` off the translates of `Z`, locally uniformly after applying `e`, and the loops of `v` converge
uniformly after applying `e`, and pointwise in `M`, to a one-periodic orbit `x₋` of `H_1` as
`s → -∞` and to a one-periodic orbit `x₊` of `H_1` as `s → ∞`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃Λ T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 < L k) → (∀ k, L k ≤ Λ) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart one (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y ≤
          E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking along the end at `1`, of sign `+1`, whose positive end chart and Hamiltonian are
  -- `φ_1` and `H_1`.
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_comp_positiveEndChart hω hH
      hHs hJq hJqt hJqp he he_inj hde
      (by rwa [positiveEndHamiltonian_of_endSign_eq_one H endSign_one])
  rw [positiveEndChart_of_endSign_eq_one endSign_one,
    positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h1
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Beyond `max T₀ Λ` the data are `H_1(t) dt` and the structures `J_1(t)`, and `φ_1` maps into
  -- `S₁`.
  exact h1 (fun k ↦ cappedExchangePerturbation_eq_smul_endAngularForm_one (hL2 k) (hLΛ k) (hc₀ k)
      (hc₁ k)) (fun k s t x hs ↦ hJe k s t x ((le_max_left T₀ Λ).trans hs))
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    equivRealProdCLM_symm_endChart_one_ne_one hR hu hfl hE0 hE

end TauCeti.SmoothTwoForm.IsNondegenerate

/-! ### The output end recentred at the parameter

The readings of solutions through a moved end chart
(`contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart`) are stated for the
manifold structure `IsManifold I ⊤ M`, so the results along the recentred output end are stated
for it as well. -/

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- The positive end chart `ζ ↦ φ_∞(-ζ)` of `∞`, followed by the recentred chart `w ↦ c + 1 w`, is
`ζ ↦ φ_∞(-ζ) + (c, 0)`. -/
private theorem realChart_ofReal_add_one_mul_positiveEndChart_inf (c : ℝ) (z : ℝ × ℝ) :
    realChart (fun w ↦ (c : ℂ) + 1 * w) (positiveEndChart inf z) = endChart inf (-z) + (c, 0) := by
  rw [TauCeti.Complex.realChart_ofReal_add_one_mul, positiveEndChart_apply, endSign_inf,
    neg_one_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The recentred output end of a solution of the left capping family solves the Floer
equation of the reversed end data.** Let `L ≥ 2` and `0 ≤ c ≤ 1`, and let `u` be a `Cⁿ` solution,
`n ≥ 1`, of the Floer equation for `K_{L,c}` and `J(z, x)` on `S₁ = ℂ ∖ {1}`, where `J` is the
structure `J_∞(t, x)` beyond `T₀` on the output end read through `(s, t) ↦ φ_∞(-s, t) + (c, 0)`.
Then `v(z) = u(φ_∞(-z) + (c, 0))` is `Cⁿ` on `s > max T₀ 2` and of period one in `t`, and it solves
the Floer equation for the reversed Hamiltonian `-H_∞(-t)` and the structures `J_∞(-t)` there. No
bound on the energy of `u` is assumed. -/
theorem contMDiffOn_and_periodic_and_isComplexLinearMap_endChart_inf_cappedExchange
    (hH : Periodic (H inf) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H inf)))
    {L c T₀ : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x) {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u
          z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (endChart inf (-z) + (c, 0)))
        (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s t, u (endChart inf (-(s, t + 1)) + (c, 0)) = u (endChart inf (-(s, t)) + (c, 0))) ∧
      ∀ z, max T₀ 2 < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (-z.2) (u (endChart inf (-z) + (c, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
          (fun z ↦ u (endChart inf (-z) + (c, 0))) z).toLinearMap := by
  have hcomp : ((u ∘ realChart fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart inf) =
      fun z ↦ u (endChart inf (-z) + (c, 0)) :=
    funext fun z ↦ congrArg u (realChart_ofReal_add_one_mul_positiveEndChart_inf c z)
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H inf t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  obtain ⟨hucomp, hufl, -⟩ :=
    contMDiffOn_and_floer_and_setLIntegral_le_realChart_add_mul_positiveEndChart
      (K := cappedExchangePerturbation H L c) (q := inf) (c := c) (a := 1) one_ne_zero
      (T := max T₀ 2)
      (fun w x hw ↦ cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀ hc₁
        w x ((le_max_right T₀ 2).trans hw))
      hH hHd (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
      (fun ζ hζ ↦ by
        rw [TauCeti.Complex.realChart_ofReal_add_one_mul]
        exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
          (lt_of_lt_of_le two_pos ((le_max_right T₀ 2).trans hζ.le)))
      hn hu (Jq := fun t ↦ Jq (-t))
      (fun s t x hs ↦ by
        rw [realChart_ofReal_add_one_mul_positiveEndChart_inf, Prod.neg_mk]
        exact hJe s (-t) x ((le_max_left T₀ 2).trans hs)) hfl
  rw [hcomp, positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf] at hufl
  exact ⟨hcomp ▸ hucomp, fun s t ↦ by
    simp only [← realChart_ofReal_add_one_mul_positiveEndChart_inf, positiveEndChart_add_one],
    hufl⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The recentred output end of a solution of the left capping family is a Floer
half-cylinder.** Let `L ≥ 2` and `0 ≤ c ≤ 1`, and let `u` be a `Cⁿ` solution, `n ≥ 1`, of the
Floer equation for `K_{L,c}` and `J(z, x)` on `S₁ = ℂ ∖ {1}`, of energy at most `E₀ ≥ 0` there,
where `J` is the structure `J_∞(t, x)`, tamed by `ω`, beyond `T₀` on the output end read through
`(s, t) ↦ φ_∞(-s, t) + (c, 0)`. Then `v(z) = u(φ_∞(-z) + (c, 0))` is `Cⁿ` on `s > max T₀ 2` and of
period one in `t`, and it solves the Floer equation for the reversed Hamiltonian `-H_∞(-t)` and
the structures `J_∞(-t)` on `s ≥ max T₀ 2 + 1`, with integrable energy density over the half-strip
`[max T₀ 2 + 1, ∞) × [0, 1)` and energy at most `E₀` there. -/
private theorem floer_and_setIntegral_le_endChart_inf_cappedExchange (hω : ω.IsNondegenerate)
    (hH : Periodic (H inf) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry (H inf)))
    {L c T₀ : ℝ} (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart inf (-s, t) + (c, 0)) x = Jq t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u
          z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (endChart inf (-z) + (c, 0)))
        (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s t, u (endChart inf (-(s, t + 1)) + (c, 0)) = u (endChart inf (-(s, t)) + (c, 0))) ∧
      (∀ z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (-z.2) (u (endChart inf (-z) + (c, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
          (fun z ↦ u (endChart inf (-z) + (c, 0))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
        (fun z ↦ u (endChart inf (-z) + (c, 0)))) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -H inf (-w.2) x) (fun z ↦ u (endChart inf (-z) + (c, 0))) z ≤ E₀ := by
  -- The reading solves the Floer equation of the reversed end data beyond `max T₀ 2`.
  obtain ⟨hucomp, hper, hufl⟩ :=
    contMDiffOn_and_periodic_and_isComplexLinearMap_endChart_inf_cappedExchange hH
      (hHs.of_le one_le_two) hL hc₀ hc₁ hJe hn hu hfl
  -- Its energy over `[max T₀ 2 + 1, ∞) × [0, 1)` is integrable and at most `E₀`.
  have hcomp : ((u ∘ realChart fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart inf) =
      fun z ↦ u (endChart inf (-z) + (c, 0)) :=
    funext fun z ↦ congrArg u (realChart_ofReal_add_one_mul_positiveEndChart_inf c z)
  have hend := hω.contMDiffOn_and_floer_and_setIntegral_le_realChart_add_mul_positiveEndChart
    (K := cappedExchangePerturbation H L c) (q := inf) (c := c) (a := 1) one_ne_zero
    (T := max T₀ 2)
    (fun w x hw ↦ cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm hL hc₀ hc₁
      w x ((le_max_right T₀ 2).trans hw))
    hH hHs (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (fun ζ hζ ↦ by
      rw [TauCeti.Complex.realChart_ofReal_add_one_mul]
      exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
        (lt_of_lt_of_le two_pos ((le_max_right T₀ 2).trans hζ.le)))
    hn hu (Jq := fun t ↦ Jq (-t))
    (fun s t x hs ↦ by
      rw [realChart_ofReal_add_one_mul_positiveEndChart_inf, Prod.neg_mk]
      exact hJe s (-t) x ((le_max_left T₀ 2).trans hs)) (fun t x ↦ hJt (-t) x) hfl hE0 hE
    (b := max T₀ 2 + 1) (lt_add_one _)
  rw [hcomp, positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf] at hend
  exact ⟨hucomp, hper, fun z hz ↦ hufl z ((lt_add_one _).trans_le hz), hend.2.2.2⟩

/-- **The translated recentred output ends of solutions of the left capping family in a closed
manifold converge in `C¹` to a Floer cylinder of finite energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `H` be Hamiltonians with `H_∞` of period one and `C³`, and
let `K_{L,c}` be the member `c` of the input-exchange family capped at `0`, with neck length `L`,
on the capped domain `S₁ = ℂ ∖ {1}`. Let `J_∞(t)` be end structures on the tangent spaces of `M`,
of period one, tamed by `ω` and `C²` in the charts of `M`, and let `e : M → F` be an injective `C¹`
map into a normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the
following property. Let `uₖ` be smooth maps on `S₁` solving the Floer equation of `K_{Lₖ,cₖ}` there
for structures `Jₖ`, with `Lₖ ≥ 2` and `0 ≤ cₖ ≤ 1`, where beyond the height `T₀` of the output
end, read through `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, the structures `Jₖ` are the end structures
`J_∞(t)`, and with energy over `S₁` at most `E₀ ≥ 0`. Let `Rₖ → ∞` be heights. Read the output end
in the positive end chart `ζ ↦ φ_∞(-ζ)` moved by `cₖ`, through the translates
`vₖ(z) = uₖ(φ_∞(-(z + (Rₖ, 0))) + (cₖ, 0))`. Then there are a subsequence `φ`, a finite set `Z` in
the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`,
writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the reversed datum
  `-H_∞(-t) dt`;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for the reversed Hamiltonian `-H_∞(-t)` and the structures
  `J_∞(-t)` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`.

Reflected back, `w ↦ v(-w)` is a Floer cylinder of `H_∞` and `J_∞(t)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`). -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x)
          (fun w ↦ u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart inf (-(z + (R (φ n), 0))) + (c (φ n), 0))) atTop
            (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders of the reversed end data `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
    (hHs.comp ((contDiff_neg.contMDiff (n := 3)).prodMap contMDiff_id)).neg
    (hH.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
      (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt _ x) hJqp.comp_neg he he_inj
  refine ⟨δ, hδ, fun T₀ L c u J R E₀ hL hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Read in the positive end chart of `∞` moved by `cₖ`, every `uₖ` is a Floer half-cylinder of
  -- the reversed end data beyond `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (by simp) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

/-- **The translated recentred output ends of solutions of the left capping family in a closed
manifold converge to a Floer cylinder between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_inf_cappedExchange`,
let moreover `H_∞` be `C⁴`, the end structures `J_∞(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of the
reversed Hamiltonian `-H_∞(-t)` be nondegenerate. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth solutions on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of
`K_{Lₖ,cₖ}` for structures `Jₖ`, with `Lₖ ≥ 2` and `0 ≤ cₖ ≤ 1`, equal to `J_∞(t)` beyond the
height `T₀` of the output end read through `(s, t) ↦ φ_∞(-s, t) + (cₖ, 0)`, and with energy over
`S₁` at most `E₀ ≥ 0`, and let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set
`Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t`, `C¹` off the
translates `Z + (0, n)` of `Z` and solving there the Floer equation of `-H_∞(-t) dt` and `J_∞(-t)`,
whose energy density is integrable over the strip with integral at most `E₀`, such that the
translated ends `u_{φ n}(φ_∞(-(z + (R_{φ n}, 0))) + (c_{φ n}, 0))` converge to `v` off the
translates of `Z`, locally uniformly after applying `e`, and the loops of `v` converge uniformly
after applying `e`, and pointwise in `M`, to a one-periodic orbit `x₋` of `-H_∞(-t)` as `s → -∞`
and to a one-periodic orbit `x₊` of `-H_∞(-t)` as `s → ∞`. Run backwards, these are orbits of
`H_∞` (`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_inf_cappedExchange
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H inf) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H inf)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 ≤ L k) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart inf (-s, t) + (c k, 0)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart inf (-(w + (R (φ n), 0))) + (c (φ n), 0))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H inf (-w.2) x) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H inf (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders of the reversed end data `-H_∞(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    (H := fun t x ↦ -H inf (-t) x) (J := fun t ↦ Jq (-t))
    (hHs.comp ((contDiff_neg.contMDiff (n := 4)).prodMap contMDiff_id)).neg
    (hH.comp_neg.comp Neg.neg) (fun α ↦ contDiffOn_almostComplexInChartAt_comp
      (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt _ x) hJqp.comp_neg he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ L c u J R E₀ hL hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- Read in the positive end chart of `∞` moved by `cₖ`, every `uₖ` is a Floer half-cylinder of
  -- the reversed end data beyond `max T₀ 2`.
  have hend (k : ℕ) := floer_and_setIntegral_le_endChart_inf_cappedExchange hω hH
    (hHs.of_le (by norm_num)) (hL k) (hc₀ k) (hc₁ k) (hJe k) hJqt (by simp) (hu k)
    (fun z hz ↦ hfl k z hz) hE0 (hE k)
  exact h hR (lt_add_one (max T₀ 2)) (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1)
    (fun k ↦ (hend k).2.2.1) (fun k ↦ (hend k).2.2.2.1) fun k ↦ (hend k).2.2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
