/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.MovingDomain
import TauCeti.MeasureTheory.Integral.Bochner.Fatou

/-!
# The energy of the limit of Floer solutions on exhausting domains

Gromov–Floer compactness on a domain that is not relatively compact, such as a punctured Riemann
surface or the pieces of a domain whose necks stretch, works with solutions `uₖ` defined on open
sets `Uₖ` which only eventually contain each compact subset of the domain
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`). On an open set `S` on which the solutions converge to a limit `v` in
`C¹`, as elliptic regularity gives off the bubbling points for smooth solutions, this file proves
that `v` has finite energy over `S`, bounded by the energies of the solutions. The Floer data may
depend on a converging parameter, as for the families of the pair-of-pants product.

* Each point of `S` has a neighbourhood which eventually lies in the domains `Uₖ`, so the Floer
  energy densities of the `uₖ`, extended by zero off `Uₖ`, converge to that of `v` locally
  uniformly on `S` (`tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`).
* If the energy densities `ρ(uₖ)` are nonnegative on `Uₖ`, as they are for solutions of the Floer
  equation for structures tamed by `ω` (`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`), and
  `∫_{Uₖ} ρ(uₖ) ≤ E₀`, then the energy density of `v` is integrable over `S` and
  `∫_S ρ(v) ≤ E₀` (`integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset`).
  This is Fatou's lemma along the domains `Uₖ`
  (`TauCeti.integrableOn_and_setIntegral_le_of_tendsto`).

Finite energy of the limit is the hypothesis under which a Floer solution converges to periodic
orbits along its cylindrical ends and its punctures can be removed.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling on a noncompact domain, through an exhaustion by compact sets).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {e : M → F} {K : Set M}
  {S : Set (ℝ × ℝ)} {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}

/-- **The energy of the limit of Floer solutions on exhausting domains.** Let the perturbations
`K_{s,p}`, `K_{t,p}`, the compact set `K ⊆ M`, the map `e : M → F`, the parameters `pₖ → p₀`, the
open set `S`, the maps `uₖ` on the domains `Uₖ` and their limit `v` on `S` be as in
`tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`, and let moreover the
domains `Uₖ` be measurable and the energy densities `ρ(uₖ)` for `K_{pₖ}` be nonnegative and
integrable on `Uₖ`, with `∫_{Uₖ} ρ(uₖ) ≤ E₀`; this holds for Floer solutions of energy at most
`E₀` for structures tamed by `ω` (`TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`). Then the
energy density of the limit `v` for `K_{p₀}` is integrable over `S`, and `∫_S ρ(v) ≤ E₀`: no
energy is created in the limit. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_le_of_eventually_subset {P : Type*}
    [UniformSpace P] {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hK : IsCompact K)
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) (hS : IsOpen S)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) (hSW : ∀ z ∈ S, W ∈ 𝓝 (p₀, z))
    (hU : ∀ k, MeasurableSet (U k)) (hUS : ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∀ᶠ k in atTop, N ⊆ U k)
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) (U k)) (huK : ∀ k, MapsTo (u k) (U k) K)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k)) (U k))
    (hf0 : ∀ k, ∀ y ∈ U k, 0 ≤ ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y) {E₀ : ℝ}
    (hE : ∀ k, ∫ y in U k, ω.floerEnergyDensity (Ks (p k)) (Kt (p k)) (u k) y ≤ E₀)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v S) (hvK : MapsTo v S K)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S)
    (hdconv : ∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop (S ∩ v ⁻¹' (extChartAt I α).source)) :
    IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) S ∧
      ∫ y in S, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y ≤ E₀ := by
  -- Every point of `S` eventually lies in the domains, where the extension by zero is the density.
  have hsU (y : ℝ × ℝ) (hy : y ∈ S) : ∀ᶠ k in atTop, y ∈ U k :=
    let ⟨_, hN, hNU⟩ := hUS y hy
    hNU.mono fun _ hk ↦ hk (mem_of_mem_nhds hN)
  exact TauCeti.integrableOn_and_setIntegral_le_of_tendsto (.of_forall hU) (.of_forall hint)
    (.of_forall fun k ↦ ae_restrict_of_forall_mem (hU k) (hf0 k)) (.of_forall hE)
    (ae_restrict_of_forall_mem hS.measurableSet fun y hy ↦ ⟨hsU y hy,
      ((tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset hK hXs hXt he
        he_inj hS hp hSW hUS hu huK hv hvK hconv hdconv).tendsto_at hy).congr'
          ((hsU y hy).mono fun _ hk ↦ indicator_of_mem hk _)⟩)

end TauCeti.SmoothTwoForm
