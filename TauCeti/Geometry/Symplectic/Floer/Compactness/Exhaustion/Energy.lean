/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The energy of the limit of Floer solutions on exhausting domains

Gromov–Floer compactness on a domain `Ω` that is not relatively compact, such as a punctured
Riemann surface or the pieces of a domain whose necks stretch, works with solutions `uₖ` defined on
open sets `Uₖ ⊆ Ω` which only eventually contain each compact subset of `Ω`
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`). On an open set `S ⊆ Ω` on which the solutions converge to a limit `v` in
`C¹`, as elliptic regularity gives off the bubbling points for smooth solutions, this file proves
that `v` has finite energy over `S`, bounded by the energies of the solutions.

* Where the maps converge in `C¹` their Floer energy densities converge locally uniformly
  (`tendstoLocallyUniformlyOn_floerEnergyDensity_of_eventually_subset`). Each point of an open
  set `S ⊆ Ω` of `C¹` convergence is the centre of a ball which eventually lies in the domains
  `Uₖ`, and on such a ball the convergence of the densities for maps defined on the whole ball
  (`tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo`) applies to the tail of the sequence.
* If the energy densities `ρ(uₖ)` are nonnegative on `Uₖ`, as they are for solutions of the Floer
  equation for structures tamed by `ω` (`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`), and
  `∫_{Uₖ} ρ(uₖ) ≤ E₀`, then the energy density of `v` is integrable over `S` and
  `∫_S ρ(v) ≤ E₀` (`integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset`).
  This is Fatou's lemma along the domains `Uₖ`
  (`TauCeti.MeasureTheory.integrableOn_and_setIntegral_le_of_tendsto`).

Finite energy of the limit is the hypothesis under which a Floer solution converges to periodic
orbits along its cylindrical ends and its punctures can be removed.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling on a noncompact domain, through an exhaustion by compact sets).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {e : M → F} {K : Set M}
  {Ω S : Set (ℝ × ℝ)} {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}

/-- **Energy densities converge with the maps, on exhausting domains.** Let `K ⊆ M` be compact and
let the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of `K`, be
continuous on `Ω × (extChartAt I α).target`. Let `e : M → F` be continuous and injective on `K`.
Let `uₖ` be differentiable maps on open sets `Uₖ` with values in `K`, the `Uₖ` eventually containing
every compact subset of `Ω`, and let `v` be `C¹` on an open `S ⊆ Ω` with values in `K`. If the
`uₖ` converge to `v` on `S` in `C¹`, locally uniformly after applying `e` and, in every chart at a
point of `K`, with their derivatives, then their Floer energy densities converge to that of `v`
locally uniformly on `S`. -/
theorem tendstoLocallyUniformlyOn_floerEnergyDensity_of_eventually_subset (hK : IsCompact K)
    (hXs : ∀ α ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K)
    (hUC : ∀ C, IsCompact C → C ⊆ Ω → ∀ᶠ k in atTop, C ⊆ U k)
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k)) (huK : ∀ k, MapsTo (u k) (U k) K)
    (hS : IsOpen S) (hSΩ : S ⊆ Ω) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity Ks Kt (u n))
      (ω.floerEnergyDensity Ks Kt v) atTop S := by
  -- Every point of `S` is the centre of a ball in `S` which eventually lies in the domains.
  have hB (y : ℝ × ℝ) (hy : y ∈ S) :
      ∃ r > 0, ball y r ⊆ S ∧ ∀ᶠ n in atTop, ball y r ⊆ U n := by
    obtain ⟨r, hr, hrS⟩ := nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hy)
    exact ⟨r, hr, ball_subset_closedBall.trans hrS,
      (hUC _ (isCompact_closedBall y r) (hrS.trans hSΩ)).mono fun _ h ↦
        ball_subset_closedBall.trans h⟩
  choose! r hr hrS hrU using hB
  refine (tendstoLocallyUniformlyOn_biUnion (s := S) (fun y _ ↦ isOpen_ball) fun y hy ↦ ?_).mono
    fun y hy ↦ mem_biUnion hy (mem_ball_self (hr y hy))
  -- On such a ball the tail of the sequence consists of maps on the whole ball.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrU y hy)
  have hsub (n : ℕ) : ball y (r y) ⊆ U (n + N) := hN _ (Nat.le_add_left N n)
  rw [← map_add_atTop_eq_nat N, tendstoLocallyUniformlyOn_map_iff]
  exact tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo (ω := ω) (U := Ω) hK hXs hXt he
    he_inj isOpen_ball ((hrS y hy).trans hSΩ) (fun n ↦ (hu (n + N)).mono (hsub n))
    (fun n ↦ (huK (n + N)).mono_left (hsub n)) (hv.mono (hrS y hy)) (hvK.mono_left (hrS y hy))
    ((hconv.mono (hrS y hy)).comp_tendsto (tendsto_add_atTop_nat N)) fun α hα ↦
      ((hdconv α hα).mono (inter_subset_inter_left _ (hrS y hy))).comp_tendsto
        (tendsto_add_atTop_nat N)

/-- **The energy of the limit of Floer solutions on exhausting domains.** Under the hypotheses of
`tendstoLocallyUniformlyOn_floerEnergyDensity_of_eventually_subset`, let moreover the domains `Uₖ`
be measurable and the energy densities `ρ(uₖ)` be nonnegative and integrable on `Uₖ`, with
`∫_{Uₖ} ρ(uₖ) ≤ E₀`; this holds for Floer solutions of energy at most `E₀` for structures tamed by
`ω` (`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`). Then the energy density of the limit `v`
is integrable over `S`, and `∫_S ρ(v) ≤ E₀`: no energy is created in the limit. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset (hK : IsCompact K)
    (hXs : ∀ α ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (Ω ×ˢ (extChartAt I α).target))
    (hXt : ∀ α ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (Ω ×ˢ (extChartAt I α).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) (hU : ∀ k, MeasurableSet (U k))
    (hUC : ∀ C, IsCompact C → C ⊆ Ω → ∀ᶠ k in atTop, C ⊆ U k)
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k)) (huK : ∀ k, MapsTo (u k) (U k) K)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (U k))
    (hf0 : ∀ k, ∀ y ∈ U k, 0 ≤ ω.floerEnergyDensity Ks Kt (u k) y) {E₀ : ℝ}
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity Ks Kt (u k) y ≤ E₀)
    (hS : IsOpen S) (hSΩ : S ⊆ Ω) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt v) S ∧
      ∫ y in S, ω.floerEnergyDensity Ks Kt v y ≤ E₀ :=
  TauCeti.MeasureTheory.integrableOn_and_setIntegral_le_of_tendsto
    hU hint hf0 hE hS.measurableSet
    (fun y hy ↦ (hUC {y} isCompact_singleton (singleton_subset_iff.2 (hSΩ hy))).mono
      fun _ h ↦ singleton_subset_iff.1 h)
    fun _ hy ↦ (tendstoLocallyUniformlyOn_floerEnergyDensity_of_eventually_subset hK hXs hXt he
      he_inj hUC hu huK hS hSΩ hv hvK hconv hdconv).tendsto_at hy

end TauCeti.SmoothTwoForm
