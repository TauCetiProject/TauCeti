/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold

/-!
# Floer cylinders breaking off along the input end of the left capping family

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
the input end at `1`.

Read the input end at `1` in its end chart `φ_1(s, t)` (`TauCeti.Floer.endChart`), in which
`s → ∞` along the end. Its whole image lies in `S₁`, since the chart never takes the value `1` of
the centre of the end (`TauCeti.Floer.equivRealProdCLM_symm_endChart_ne_endCenter`). So the reading
`wₖ = uₖ ∘ φ_1` of a smooth solution `uₖ` on `S₁` is smooth on the whole cylinder, of period one
in `t`. Beyond the height `max T₀ Λ`, where `Lₖ ≤ Λ` and the structures are end structures `J_1(t)`
beyond `T₀`, the reading solves the Floer equation of the cylindrical datum `H_1(t) dt` for the
structures `J_1(t)`, and its energy over the half-strip beyond that height is at most the energy
of `uₖ`. On this end of sign `+1` the positive end chart `φ'_1` is `φ_1`
(`TauCeti.Floer.positiveEndChart_of_endSign_eq_one`), so this is the reading of the end of a
datum that is cylindrical along the end,
`contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`. These are the hypotheses of the breaking of Floer
half-cylinders, `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, which then applies to
the readings, with a threshold `δ` that depends only on the end data, not on the neck lengths or
the parameters.

## Main results

Both in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`:
  for smooth solutions of the left capping family with neck lengths `2 < Lₖ ≤ Λ`, parameters
  `0 ≤ cₖ ≤ 1` and energy at most `E₀`, and heights `Rₖ → ∞`, a subsequence of the translated
  readings `uₖ(φ_1(z + (Rₖ, 0)))` converges in `C¹`, off the translates `Z + (0, n)` of a finite set
  `Z` of the strip with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H_1(t) dt` and `J_1(t)` of
  energy at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange`:
  when moreover the one-periodic orbits of `H_1` are nondegenerate, the limit cylinder runs from an
  orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.

The output end recentred at `c` is not treated here: its reading in the end chart meets the
puncture `1` for small `s`, so it is smooth only on a half-cylinder.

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

omit [I.Boundaryless] [CompactSpace M] in
/-- **The input ends of a family of solutions of the left capping family are Floer
half-cylinders.** For smooth solutions `uₖ` on `S₁ = ℂ ∖ {1}` of the Floer equations of the data
`K_{Lₖ,cₖ}`, `2 < Lₖ ≤ Λ`, `0 ≤ cₖ ≤ 1`, for structures `Jₖ` which on the input end at `1` beyond
`T₀` are end structures `J_1(t)` tamed by `ω`, with energy at most `E₀ ≥ 0`, the readings
`uₖ ∘ φ_1` in the end chart are smooth, of period one in `t`, solve the Floer equation of
`H_1(t) dt` and `J_1(t)` beyond the height `max T₀ Λ`, and have integrable energy density over
the half-strip beyond that height, with integral at most `E₀`. These are the hypotheses of the
breaking of Floer half-cylinders. -/
private theorem halfCylinder_comp_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H one)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {Λ T₀ : ℝ} {L c : ℕ → ℝ}
    (hL2 : ∀ k, 2 < L k) (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x Complex.I)
      (u k) z) ≤ ENNReal.ofReal E₀) :
    (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k ∘ endChart one)) ∧
      (∀ k s t, (u k ∘ endChart one) (s, t + 1) = (u k ∘ endChart one) (s, t)) ∧
      (∀ k z, max T₀ Λ ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u k ∘ endChart one) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2)
          (u k ∘ endChart one) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
        (u k ∘ endChart one)) (Ici (max T₀ Λ) ×ˢ Ico 0 1)) ∧
      ∀ k, ∫ z in Ici (max T₀ Λ) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H one w.2) (u k ∘ endChart one) z ≤ E₀ := by
  -- The end at `1` has sign `+1`: its positive end chart and Hamiltonian are `φ_1` and `H_1`.
  have hφ := positiveEndChart_of_endSign_eq_one endSign_one
  -- The end chart of the end at `1` never takes the value `1`, so it maps into `S₁`.
  have hne (ζ : ℝ × ℝ) : equivRealProdCLM.symm (positiveEndChart one ζ) ≠ 1 := by
    simpa only [endCenter_one] using equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ
  have h (k : ℕ) := contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart hω
    (cappedExchangePerturbation_eq_smul_endAngularForm_one (hL2 k) (hLΛ k) (hc₀ k) (hc₁ k)) hH hHs
    (fun s t x hs ↦ hφ ▸ hJe k s t x ((le_max_left T₀ Λ).trans hs)) hJqt
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const) hne (hu k) (hfl k) hE0 (hE k)
  rw [hφ, positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h
  exact ⟨fun k ↦ (h k).1, fun k s t ↦ by simp only [comp_apply, endChart_add_one],
    fun k ↦ (h k).2.1, fun k ↦ (h k).2.2.1, fun k ↦ (h k).2.2.2⟩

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
  -- Breaking of Floer half-cylinders for the data `H_1(t) dt` and `J_1(t)` of the end at `1`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω hHs hH hJq hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ Λ + 1`.
  obtain ⟨hs, hp, hfl', hint, hle⟩ := halfCylinder_comp_endChart_one_cappedExchange hω hH
    (hHs.of_le (by norm_num)) hJqt hL2 hLΛ hc₀ hc₁ hJe hu hfl hE0 hE
  exact h1 hR hs hp hfl' hint hle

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
  -- Breaking of Floer half-cylinders for the data `H_1(t) dt` and `J_1(t)` of the end at `1`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω hHs hH hJq hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ Λ + 1`.
  obtain ⟨hs, hp, hfl', hint, hle⟩ := halfCylinder_comp_endChart_one_cappedExchange hω hH
    (hHs.of_le (by norm_num)) hJqt hL2 hLΛ hc₀ hc₁ hJe hu hfl hE0 hE
  exact h1 hR hs hp hfl' hint hle

end TauCeti.SmoothTwoForm.IsNondegenerate
