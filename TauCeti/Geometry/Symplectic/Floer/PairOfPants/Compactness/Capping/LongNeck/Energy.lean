/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Regularity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The energy of the limits at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane. In a closed manifold `M`, smooth solutions `uₖ` of bounded energy for
neck lengths `Lₖ` which grow with the windows have a subsequence which converges in `C¹` off
finitely many bubbling points on a compact window of the pair of pants and, read through the
plumbing charts `ψ_{Lₖ}`, on a compact window of the inserted plane, to Floer solutions of the two
pieces (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_longNeck`, of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Regularity`).

This file proves that no energy is created in these limits. Along a further subsequence, on each
window `Ω` of either piece,

* the energy density of the limit is integrable on `Ω \ Z`, off the bubbling points `Z`;
* every bubbling point `z ∈ Z` carries a mass `m z` at least the bubbling threshold `δ`: for every
  small `ε > 0` the energy over the disc `B_ε(z)` converges to `m z` plus the energy of the limit
  over the punctured disc;
* the energy of the limit over `Ω \ Z` and the masses together are at most the energy bound `E` of
  the solutions.

On each piece the solutions read on the window solve a Floer equation whose data do not depend on
`Lₖ`, and their energy over the window is at most `E`
(`integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le` and
`integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck`). So the energy
densities converge locally uniformly off the bubbling points, by the `C¹` convergence
(`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo`), and the general
accounting of masses for nonnegative densities applies
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`).
Finite energy of a limit off its bubbling points is what the removal of its punctures and the
convergence of its ends to periodic orbits require, and the masses bound the energy of the bubbles.

The bound is stated on each piece separately: the energies of the two limits and all the masses
together are not bounded here, and neither are the Floer cylinders that break off along the neck.
The bubbles at the bubbling points are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Bubble`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants`:
  on a compact window of the pair of pants, the limit has finite energy off its bubbling points,
  which carry masses at least `δ`, and its energy and the masses together are at most `E`.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`:
  the same on a compact window of the inserted plane.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_longNeck`:
  both along a single subsequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points, and the energy of the limit and of the bubbles).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **The energy of the pair-of-pants piece at the long-neck end of a capping family.** Under the
hypotheses of `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants`,
with a compact window `D` of the truncation `S_R` of the pair of pants and structures `J` which are
`C²` read in the chart at every point of `M` over `S = ℂ ∖ {0, 1}`, there is a threshold `δ > 0`
with the following property. Let `uₖ` be smooth maps on the capped cylinder solving the Floer
equation of the capping datum `K_{Lₖ}` there for structures `Jₖ`, with Floer energy at most `E` and
neck lengths `Lₖ ≥ R + 2`, and let `Ω ⊆ D` be open, with `Jₖ = J` there. Then there are a
subsequence, a finite set `Z ⊆ Ω` and masses `m` such that, along the subsequence,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the solutions converge on `Ω \ Z` to a map `v` which is `C¹` there, locally uniformly after
  applying `e`, pointwise in `M` and in `C¹` in every chart of `M`, and `v` solves the Floer
  equation of the pair-of-pants datum of `Hb` on `Ω \ Z` for `J`;
* the energy density of `v` for the pair-of-pants datum is integrable on `Ω \ Z`;
* every `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of the solutions over
  the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over `Ω \ Z` and the masses together are at most `E`. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R : ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, R + 2 ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants hq hHb
      hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  refine ⟨δ, hδ, fun Ω L u Jk E₀ hΩ hΩD hLR hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZΩ, -, hconc, -, v, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hΩ hΩD hLR hu hfl hJΩ hE
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    fun z hz ↦ truncation_subset R (hDT (hΩD hz))
  -- On the truncation `S_R` the capping datum is the pair-of-pants datum of `Hb`, so each `uₖ`
  -- solves the Floer equation of the pair-of-pants datum on `Ω`, with energy at most `E` there.
  have hflΩ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :=
    hJΩ k z hz ▸ ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation
      (Ha := Pi.single inf (Hb q)) (Hb := Hb) (q := q) hq (by simp) (hLR k) (u k)
      (hDT (hΩD hz)) ▸ hfl k z (Or.inr (hΩS hz))
  have hEk (k : ℕ) := integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hω
    hq hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hLR k) hD hDT hΩ.measurableSet hΩD
    ((hu k).of_le (by norm_num)) (hE k)
  -- On `S` the pair-of-pants datum is `C²` jointly in the domain and target points, so its
  -- Hamiltonian vector fields are continuous in every chart, and the energy densities converge
  -- off the bubbling points.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (fun z (hz : z ∈ thricePuncturedSphereReal) x ↦
      (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x w).of_le (by norm_num)) α
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo isCompact_univ
    (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (hΩ.sdiff Z.finite_toSet.isClosed) (sdiff_subset.trans hΩS)
    (fun n ↦ ((hu (φ n)).mono fun z (hz : z ∈ Ω \ ↑Z) ↦ Or.inr (hΩS hz.1)).mdifferentiableOn
      (by simp))
    (fun _ ↦ mapsTo_univ _ _) hv (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  -- The energy densities are nonnegative, since the structures are tamed, so the masses account
  -- for the energy.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      hΩ hZΩ (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hΩD hy) _) (hflΩ (φ n) y hy))
      (fun n ↦ (hEk (φ n)).1) (fun n ↦ (hEk (φ n)).2) hdens hconc
  exact ⟨φ ∘ ψ, hφ.comp hψ, Z, v, m, hZΩ, hconcψ, hv, hconv.comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

/-- **The energy of the plane piece at the long-neck end of a capping family.** Under the
hypotheses of `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane`,
with a compact window `D'` of the inserted plane inside the disc `‖w‖ ≤ 2 exp (2πρ)`, contained in
an open set `U'` on which structures `J'` are `C²` read in the chart at every point of `M`, there
is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps on the capped cylinder
solving the Floer equation of the capping datum `K_{Lₖ}` there for structures `Jₖ`, with Floer
energy at most `E` and neck lengths `Lₖ > 4` with `Lₖ ≥ 2ρ`, and let `Ω' ⊆ D'` be open, with
`Jₖ ∘ ψ_{Lₖ} = J'` there, for the plumbing charts `ψ_{Lₖ}` of the end `q`. Then there are a
subsequence, a finite set `Z' ⊆ Ω'` and masses `m'` such that, along the subsequence, the maps
`uₖ ∘ ψ_{Lₖ}` concentrate energy at least `δ` at every point of `Z'` and converge on `Ω' \ Z'` to
a map `v'` which is `C¹` there, locally uniformly after applying `e`, pointwise in `M` and in `C¹`
in every chart of `M`, and `v'` solves the Floer equation of the negative plane datum of `Hb q` on
`Ω' \ Z'` for `J'`. Moreover the energy density of `v'` for the negative plane datum is integrable
on `Ω' \ Z'`; every `z ∈ Z'` carries a mass `m' z ≥ δ`: for every small `ε > 0` the energies of
the `uₖ ∘ ψ_{Lₖ}` over the disc `B_ε(z)` converge to `m' z` plus the energy of `v'` over the
punctured disc; and the energy of `v'` over `Ω' \ Z'` and the masses together are at most `E`. The
window `D'` may contain the pole `0` of the plane. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {ρ : ℝ}
    {U' D' : Set (ℝ × ℝ)} (hU' : IsOpen U') (hD' : IsCompact D') (hD'U' : D' ⊆ U')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hBt : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω' → Ω' ⊆ D' → (∀ k, 4 < L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M) (m' : ℝ × ℝ → ℝ), ↑Z' ⊆ Ω' ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Ω' \ ↑Z',
          Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
            (𝓝 (v' z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        (∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y) + ∑ z ∈ Z', m' z ≤ E₀ := by
  obtain ⟨δ, hδ, h0⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane hq hHb
      hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hBs hBt
  refine ⟨δ, hδ, fun Ω' L u Jk E₀ hΩ' hΩ'D hL4 hLρ hu hfl hJΩ' hE ↦ ?_⟩
  obtain ⟨φ, hφ, Z', hZΩ', -, hconc, -, v', hv', hconv, hpt, hdconv, hvfl⟩ :=
    h0 hΩ' hΩ'D hL4 hLρ hu hfl hJΩ' hE
  have hPo := isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q
  -- The window `D'` lies outside the circle `s_∞ = -Lₖ/2`, and `ψₖ` carries it into the capped
  -- cylinder.
  have hwL (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ D') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L k / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw)
  have hψP (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith [hL4 k])
      (hwL k w hw)
  -- Each `uₖ ∘ ψₖ` solves the Floer equation of the plane datum on `Ω'`, with energy at most `E`
  -- there.
  have hflΩ' (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ Ω') :=
    ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) (hwL k w (hΩ'D hw))
      (((hu k).contMDiffAt (hPo.mem_nhds (hψP k (hΩ'D hw)))).mdifferentiableAt (by norm_num))
      (hJΩ' k w hw ▸ hfl k _ (hψP k (hΩ'D hw)))
  have hEk (k : ℕ) :=
    integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le hω hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) hD' hΩ'.measurableSet hΩ'D
    (hwL k) ((hu k).of_le (by norm_num)) (hE k)
  -- The plane datum is `C²` on the whole plane, including the pole, so its Hamiltonian vector
  -- fields are continuous in every chart, and the energy densities converge off the bubbling
  -- points.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1)
    (U := univ) (fun _ _ _ ↦ (contMDiff_negativePlanePerturbation_apply (hHb q)
      ((hHbs q).of_le (by norm_num)) w).contMDiffAt) α
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo isCompact_univ
    (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (hΩ'.sdiff Z'.finite_toSet.isClosed) (subset_univ _)
    (fun n ↦ ((hu (φ n)).comp (contDiff_realChart_plumbingMap q (L (φ n))).contMDiff.contMDiffOn
      fun w (hw : w ∈ Ω' \ ↑Z') ↦ hψP (φ n) (hΩ'D hw.1)).mdifferentiableOn (by simp))
    (fun _ ↦ mapsTo_univ _ _) hv' (mapsTo_univ _ _) hconv fun α _ ↦ hdconv α
  -- The energy densities are nonnegative, since the structures are tamed, so the masses account
  -- for the energy.
  obtain ⟨ψ, m', hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      hΩ' hZΩ' (fun n w hw ↦ floerEnergyDensity_nonneg hω (hJ't w (hΩ'D hw) _) (hflΩ' (φ n) w hw))
      (fun n ↦ (hEk (φ n)).1) (fun n ↦ (hEk (φ n)).2) hdens hconc
  exact ⟨φ ∘ ψ, hφ.comp hψ, Z', v', m', hZΩ', hconcψ, hv', hconv.comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

/-- **The energy of the limits at the long-neck end of a capping family.** Combine the settings of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants`, with a
compact window `D` of the truncation `S_R` of the pair of pants, and of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`, with a
compact window `D'` of the inserted plane. There is a threshold `δ > 0` with the following
property. Let `uₖ`, `Ω` and `Ω'` be as there. Then along a single subsequence

* `uₖ` converges on `Ω` off a finite set `Z` to a map `v`, which is `C¹` on `Ω \ Z`, solves the
  Floer equation of the pair-of-pants datum of `Hb` there for `J` and has integrable energy density
  there; every `z ∈ Z` carries a mass `m z ≥ δ`, and the energy of `v` over `Ω \ Z` and the masses
  together are at most `E`;
* `uₖ ∘ ψ_{Lₖ}` converges on `Ω'` off a finite set `Z'` to a map `v'`, which is `C¹` on
  `Ω' \ Z'`, solves the Floer equation of the negative plane datum of `Hb q` there for `J'` and has
  integrable energy density there; every `z ∈ Z'` carries a mass `m' z ≥ δ`, and the energy of
  `v'` over `Ω' \ Z'` and the masses together are at most `E`;

both locally uniformly after applying `e`, pointwise in `M` and in `C¹` in every chart of `M`, and
for every small `ε > 0` the energy over the disc `B_ε(z)` about a bubbling point converges to its
mass plus the energy of the limit over the punctured disc. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_longNeck
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R ρ : ℝ}
    {D U' D' : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hU' : IsOpen U') (hD' : IsCompact D')
    (hD'U' : D' ⊆ U') (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB's : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hB't : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → IsOpen Ω' → Ω' ⊆ D' →
      (∀ k, 4 < L k) → (∀ k, R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ), ↑Z ⊆ Ω ∧ ↑Z' ⊆ Ω' ∧
        -- The pair-of-pants piece.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        -- The plane piece.
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Ω' \ ↑Z',
          Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
            (𝓝 (v' z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        (∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y) + ∑ z ∈ Z', m' z ≤ E₀ := by
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants hq
      hHb hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane hq
      hHb hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hB's hB't
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Ω Ω' L u Jk E₀ hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ
    hJΩ' hE ↦ ?_⟩
  -- On the pair of pants.
  obtain ⟨φ, hφ, Z, v, m, hZΩ, -, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h₁ hΩ hΩD hLR hu hfl hJΩ hE
  -- On the inserted plane, along the same subsequence.
  obtain ⟨φ', hφ', Z', v', m', hZΩ', -, hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm',
    hmE'⟩ := h₂ hΩ' hΩ'D (fun n ↦ hL4 (φ n)) (fun n ↦ hLρ (φ n)) (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (fun n ↦ hJΩ' (φ n)) fun n ↦ hE (φ n)
  exact ⟨φ ∘ φ', hφ.comp hφ', Z, Z', v, v', m, m', hZΩ, hZΩ', hv,
    hlim.comp_tendsto hφ'.tendsto_atTop, fun z hz ↦ (hpt z hz).comp hφ'.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hφ'.tendsto_atTop, hvfl, hint,
    fun z hz ↦ (min_le_left δ₁ δ₂).trans (hδm z hz),
    fun z hz ↦ (hm z hz).mono fun _ hε ↦ hε.comp hφ'.tendsto_atTop, hmE, hv', hlim', hpt',
    hdconv', hvfl', hint', fun z hz ↦ (min_le_right δ₁ δ₂).trans (hδm' z hz), hm', hmE'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
