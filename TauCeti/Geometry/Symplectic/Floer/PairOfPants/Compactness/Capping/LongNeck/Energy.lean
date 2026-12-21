/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Regularity
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.MeasureTheory.Integral.Bochner.Basic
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
(`tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), and the general accounting of masses for nonnegative
densities applies
(`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`).
Finite energy of a limit off its bubbling points is what the removal of its punctures and the
convergence of its ends to periodic orbits require, and the masses bound the energy of the bubbles.

Along a single subsequence for both pieces, no energy is created by the two pieces together: the
energies of the two limits off their bubbling points and all the masses together are at most `E`.
For `R + ρ < Lₖ`, the truncation `S_R` of the pair of pants and the image under `ψ_{Lₖ}` of the
disc `‖w‖ ≤ 2 exp (2πρ)` of the plane are disjoint in the capped cylinder
(`TauCeti.ThricePuncturedSphere.Puncture.disjoint_truncation_image_plumbingMap_closedBall`), so the
energies of a solution over the two windows are together at most `E`
(`setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_single_inf_le`, in the
namespace `TauCeti.SmoothTwoForm`), and the energy accounting for finitely many sequences of
densities with a joint bound applies
(`TauCeti.exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le`). This
is the energy bookkeeping of the broken configuration at the long-neck end.

The bubbles at the bubbling points are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Bubble`. The Floer
cylinders that break off along the neck are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_single_inf_le`:
  the energy of a solution over a window of the pair of pants and its energy read through `ψ_L`
  over a window of the inserted plane are together at most its energy over the capped cylinder.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_capping_pants`:
  on an open window of the pair of pants, given the concentration of energy at the bubbling points
  and the `C¹` convergence off them, the masses at the bubbling points and the energy bound.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants`:
  on a compact window of the pair of pants, the limit has finite energy off its bubbling points,
  which carry masses at least `δ`, and its energy and the masses together are at most `E`.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`:
  the same on a compact window of the inserted plane.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_longNeck`:
  both along a single subsequence, with the energies of the two limits and all the masses together
  at most `E`.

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

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The two pieces of a capping datum together carry at most the energy.** Let `u` be `C¹` on
the capped cylinder with Floer energy at most `E` for the capping datum `K_L`, with `L > 4`,
`L ≥ R + 2`, `L ≥ 2ρ` and `R + ρ < L`. Let `Ω` be a measurable subset of the truncation `S_R` of
the pair of pants, and `Ω'` a measurable subset of the disc `‖w‖ ≤ 2 exp (2πρ)` of the inserted
plane. Then the energy of `u` over `Ω` for the pair-of-pants datum and the energy of `u ∘ ψ_L`
over `Ω'` for the negative plane datum are together at most `E`. On `Ω` the first energy density
is that of `u` for `K_L`, the second energy is that of `u` over `ψ_L(Ω')` for `K_L`
(`integral_floerEnergyDensity_image_plumbingMap_single_inf`), and the windows `Ω` and `ψ_L(Ω')`
are disjoint
(`TauCeti.ThricePuncturedSphere.Puncture.disjoint_truncation_image_plumbingMap_closedBall`). -/
theorem setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_single_inf_le
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {R ρ L : ℝ}
    (hL : 4 < L) (hLR : R + 2 ≤ L) (hLρ : 2 * ρ ≤ L) (hRρL : R + ρ < L) {Ω Ω' : Set (ℝ × ℝ)}
    (hΩ : MeasurableSet Ω) (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    (hΩ' : MeasurableSet Ω')
    (hΩ'ρ : ∀ w ∈ Ω', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    {E₀ : ℝ≥0} (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    (∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u z) +
      ∫ w in Ω', ω.floerEnergyDensity
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.plumbingMap L)) w ≤ E₀ := by
  have hwL (w : ℝ × ℝ) (hw : w ∈ Ω') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith) hLρ (hΩ'ρ w hw)
  -- On `Ω` the energy density is that of the capping datum, and the energy of `u ∘ ψ_L` over `Ω'`
  -- is the energy of `u` over `ψ_L(Ω')`.
  have hpants : ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
          (equivRealProdCLM.symm z) x Complex.I) u z :=
    setIntegral_congr_fun hΩ fun z hz ↦ by
      rw [floerEnergyDensity_def, floerEnergyDensity_def,
        ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation (Ha := Pi.single inf (Hb q))
          (Hb := Hb) (q := q) hq (by simp) hLR u (hΩT hz)]
  rw [hpants, ← ω.integral_floerEnergyDensity_image_plumbingMap_single_inf hq hHb hHbs hL hΩ' hwL
      fun w hw ↦ (hu.contMDiffAt ((isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one q).mem_nhds
        (equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith)
          (hwL w hw)))).mdifferentiableAt one_ne_zero]
  -- The windows `Ω` and `ψ_L(Ω')` are disjoint, since `S_R` and the image of the disc are.
  refine TauCeti.MeasureTheory.setIntegral_add_setIntegral_le_of_lintegral_ofReal_le hE
    (hΩ'.image_of_continuousOn_injOn
      (contDiff_realChart_plumbingMap q L (n := 0)).continuous.continuousOn
      (TauCeti.Complex.realChart_injective (q.plumbingMap_injective L)).injOn) ?_
  refine Set.disjoint_left.2 fun z hz ⟨w, hw, hwz⟩ ↦ Set.disjoint_left.1
    (disjoint_truncation_image_plumbingMap_closedBall hq hRρL) (hΩT hz)
    ⟨equivRealProdCLM.symm w, mem_closedBall_zero_iff.2 (hΩ'ρ w hw), ?_⟩
  rw [← hwz, TauCeti.Complex.equivRealProdCLM_symm_realChart]

namespace IsNondegenerate

omit [I.Boundaryless] [CompactSpace M] in
/-- On a measurable subset `Ω` of a compact window `D` of the truncation `S_R`, with `L ≥ R + 2`,
a solution of the capping datum `K_L` for structures equal to `J` on `Ω` and tamed there solves
the Floer equation of the pair-of-pants datum, so its energy density for that datum is nonnegative
on `Ω`; it is integrable over `Ω`, with integral at most the energy `E` of the solution. -/
theorem nonneg_and_integrableOn_and_setIntegral_le_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {R L : ℝ}
    (hLR : R + 2 ≤ L) {D Ω : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ D)
    {J Jk : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hJΩ : ∀ z ∈ Ω, Jk z = J z) {E₀ : ℝ≥0} (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    (∀ z ∈ Ω, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u z) ∧
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u) Ω ∧
    ∫ z in Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀ := by
  refine ⟨fun z hz ↦ floerEnergyDensity_nonneg hω (hJt z (hΩD hz) _) ?_,
    integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hω hq hHb hHbs hLR
      hD hDT hΩ hΩD hu hE⟩
  -- On the truncation `S_R` the capping datum is the pair-of-pants datum of `Hb`.
  exact hJΩ z hz ▸ ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation
    (Ha := Pi.single inf (Hb q)) (Hb := Hb) (q := q) hq (by simp) hLR u (hDT (hΩD hz)) ▸
      hfl z (Or.inr (truncation_subset R (hDT (hΩD hz))))

/-- **The masses at the bubbling points of a window of the pair of pants.** Let `uₖ` solve the
Floer equation of the capping datum `K_{Lₖ}` for structures `Jₖ`, with Floer energy at most `E` and
neck lengths `Lₖ ≥ R + 2`, and let `Ω` be an open subset of a compact window `D` of the truncation
`S_R`, with `Jₖ = J` on `Ω` for structures `J` tamed on `D`. Suppose that energy at least `δ` of the
pair-of-pants datum concentrates at the points of a finite set `Z ⊆ Ω`, and that the `uₖ` converge
on `Ω \ Z` to a `C¹` map `v`, locally uniformly after applying `e` and in `C¹` in every chart of
`M`. Then along a subsequence the concentration persists, the energy density of `v` for the
pair-of-pants datum is integrable on `Ω \ Z`, every `z ∈ Z` carries a mass `m z ≥ δ`, the limit of
the energies over the discs `B_ε(z)` minus the energy of `v` over the punctured disc, and the
energy of `v` over `Ω \ Z` and the masses together are at most `E`. -/
theorem exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R : ℝ}
    {D Ω : Set (ℝ × ℝ)} (hD : IsCompact D) (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {L : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {E₀ : ℝ≥0} (hLR : ∀ k, R + 2 ≤ L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ Ω, Jk k z = J z)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀)
    {δ : ℝ} {Z : Finset (ℝ × ℝ)} (hZΩ : ↑Z ⊆ Ω)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) (u n) y)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (Ω \ ↑Z))
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    ∃ (ψ : ℕ → ℕ) (m : ℝ × ℝ → ℝ), StrictMono ψ ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
        (Ω \ ↑Z) ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
        (u (ψ n)) y) ∧
      (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (ψ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
      (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ z ∈ Z, m z ≤ E₀ := by
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    fun z hz ↦ truncation_subset R (hDT (hΩD hz))
  -- On `Ω` each `uₖ` solves the Floer equation of the pair-of-pants datum, with energy at most
  -- `E` there.
  have hEk (k : ℕ) := nonneg_and_integrableOn_and_setIntegral_le_capping_pants hω hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hLR k) hD hDT hΩ.measurableSet hΩD hJt (hu k) (hfl k)
    (hJΩ k) (hE k)
  -- The energy densities converge off the bubbling points.
  have hdens := hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt
    (fun z hz x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x 1).of_le (by simp))
    (fun z hz x ↦
      (contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs hz x Complex.I).of_le (by simp))
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
    (hΩ.sdiff Z.finite_toSet.isClosed) (sdiff_subset.trans hΩS)
    (fun n ↦ ((hu n).mono fun z (hz : z ∈ Ω \ ↑Z) ↦ Or.inr (hΩS hz.1)).mdifferentiableOn
      one_ne_zero) hv hconv hdconv
  -- The energy densities are nonnegative, since the structures are tamed, so the masses account
  -- for the energy.
  exact exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
    hΩ hZΩ (fun n ↦ (hEk n).1) (fun n ↦ (hEk n).2.1) (fun n ↦ (hEk n).2.2) hdens hconc

omit [I.Boundaryless] [CompactSpace M] in
/-- On a measurable subset `Ω'` of a compact window `D'` of the inserted plane inside the disc
`‖w‖ ≤ 2 exp (2πρ)`, with `L > 4` and `L ≥ 2ρ`, a solution `u` of the capping datum `K_L` for
structures equal to `J'` on `ψ_L(Ω')` and tamed there gives a solution `u ∘ ψ_L` of the Floer
equation of the negative plane datum, so its energy density for that datum is nonnegative on `Ω'`;
it is integrable over `Ω'`, with integral at most the energy `E` of `u`. -/
private theorem nonneg_and_integrableOn_and_setIntegral_le_capping_plane
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r))) {ρ L : ℝ} (hL : 4 < L)
    (hLρ : 2 * ρ ≤ L) {D' Ω' : Set (ℝ × ℝ)} (hD' : IsCompact D')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    (hΩ' : MeasurableSet Ω') (hΩ'D : Ω' ⊆ D')
    {J' Jk : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x)) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z = q.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
            (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (hJΩ' : ∀ w ∈ Ω', Jk (realChart (q.plumbingMap L) w) = J' w) {E₀ : ℝ≥0}
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ E₀) :
    (∀ w ∈ Ω', 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u ∘ realChart (q.plumbingMap L)) w) ∧
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u ∘ realChart (q.plumbingMap L))) Ω' ∧
    ∫ w in Ω', ω.floerEnergyDensity
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u ∘ realChart (q.plumbingMap L)) w ≤ E₀ := by
  -- The window `D'` lies outside the circle `s_∞ = -L/2`, and `ψ_L` carries it into the capped
  -- cylinder.
  have hwL (w : ℝ × ℝ) (hw : w ∈ D') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith) hLρ (hD'ρ w hw)
  refine ⟨fun w hw ↦ floerEnergyDensity_nonneg hω (hJ't w (hΩ'D hw) _) ?_,
    integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le hω hq hHb hHbs hL
      hD' hΩ' hΩ'D hwL hu hE⟩
  have hψP := equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith)
    (hwL w (hΩ'D hw))
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap_single_inf hq hHb hHbs hL
    (hwL w (hΩ'D hw)) ((hu.contMDiffAt ((isOpen_setOf_eq_endCenter_or_ne_zero_and_ne_one
      q).mem_nhds hψP)).mdifferentiableAt one_ne_zero) (hJΩ' w hw ▸ hfl _ hψP)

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
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_capping_pants hω hq hHb
      hHbs hD hDT hΩ hΩD hJt he he_inj (fun n ↦ hLR (φ n))
      (fun n ↦ (hu (φ n)).of_le (by norm_num)) (fun n ↦ hfl (φ n)) (fun n ↦ hJΩ (φ n))
      (fun n ↦ hE (φ n)) hZΩ hconc hv hconv hdconv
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
  -- `ψₖ` carries the window `D'` into the capped cylinder.
  have hψP (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith [hL4 k])
      (endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw))
  -- Each `uₖ ∘ ψₖ` solves the Floer equation of the plane datum on `Ω'`, with energy at most `E`
  -- there.
  have hEk (k : ℕ) := nonneg_and_integrableOn_and_setIntegral_le_capping_plane hω hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) (hLρ k) hD' hD'ρ hΩ'.measurableSet hΩ'D hJ't
    ((hu k).of_le (by norm_num)) (hfl k) (hJΩ' k) (hE k)
  -- The plane datum is smooth on the whole plane, including the pole, so the energy densities
  -- converge off the bubbling points.
  have hdens := hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt (U := univ)
    (fun _ _ _ ↦ (contMDiff_negativePlanePerturbation_apply (hHb q) (hHbs q) 1).contMDiffAt.of_le
      (by simp))
    (fun _ _ _ ↦ (contMDiff_negativePlanePerturbation_apply (hHb q) (hHbs q)
      Complex.I).contMDiffAt.of_le (by simp))
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
    (hΩ'.sdiff Z'.finite_toSet.isClosed) (subset_univ _)
    (fun n ↦ ((hu (φ n)).comp (contDiff_realChart_plumbingMap q (L (φ n))).contMDiff.contMDiffOn
      fun w (hw : w ∈ Ω' \ ↑Z') ↦ hψP (φ n) (hΩ'D hw.1)).mdifferentiableOn (by simp))
    hv' hconv hdconv
  -- The energy densities are nonnegative, since the structures are tamed, so the masses account
  -- for the energy.
  obtain ⟨ψ, m', hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      hΩ' hZΩ' (fun n ↦ (hEk (φ n)).1) (fun n ↦ (hEk (φ n)).2.1) (fun n ↦ (hEk (φ n)).2.2) hdens
      hconc
  exact ⟨φ ∘ ψ, hφ.comp hψ, Z', v', m', hZΩ', hconcψ, hv', hconv.comp_tendsto hψ.tendsto_atTop,
    fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

/-- **No energy is created at the long-neck end of a capping family.** Combine the settings of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants`, with a
compact window `D` of the truncation `S_R` of the pair of pants, and of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`, with a
compact window `D'` of the inserted plane inside the disc `‖w‖ ≤ 2 exp (2πρ)`. There is a threshold
`δ > 0` with the following property. Let `uₖ`, `Ω` and `Ω'` be as there, with moreover
`R + ρ < Lₖ`. Then along a single subsequence

* `uₖ` converges on `Ω` off a finite set `Z` to a map `v`, which is `C¹` on `Ω \ Z`, solves the
  Floer equation of the pair-of-pants datum of `Hb` there for `J` and has integrable energy density
  there, and every `z ∈ Z` carries a mass `m z ≥ δ`;
* `uₖ ∘ ψ_{Lₖ}` converges on `Ω'` off a finite set `Z'` to a map `v'`, which is `C¹` on
  `Ω' \ Z'`, solves the Floer equation of the negative plane datum of `Hb q` there for `J'` and has
  integrable energy density there, and every `z ∈ Z'` carries a mass `m' z ≥ δ`;
* the energies of `v` off `Z` and of `v'` off `Z'`, together with all the masses, are at most `E`:
  `∫_{Ω \ Z} f + ∑_{z ∈ Z} m z + ∫_{Ω' \ Z'} f' + ∑_{z ∈ Z'} m' z ≤ E`, where `f` is the energy
  density of `v` for the pair-of-pants datum and `f'` that of `v'` for the negative plane datum.

The convergence is locally uniform after applying `e`, pointwise in `M` and in `C¹` in every chart
of `M`, and for every small `ε > 0` the energy over the disc `B_ε(z)` about a bubbling point
converges to its mass plus the energy of the limit over the punctured disc. For `R + ρ < Lₖ` the
window `Ω` and the image `ψ_{Lₖ}(Ω')` are disjoint in the capped cylinder, so the energies of a
solution over the two windows are together at most `E`
(`setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_single_inf_le`), and
the energy accounting for finitely many sequences of densities with a joint bound applies
(`TauCeti.exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le`), in
its `_of_concentration` form. In particular `#Z * δ + #Z' * δ ≤ E`. -/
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
      (∀ k, 4 < L k) → (∀ k, R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) → (∀ k, R + ρ < L k) →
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
        -- The two pieces together.
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ((∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y) + ∑ z ∈ Z', m' z) ≤ E₀ := by
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_pants hq hHb
      hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_capping_plane hq hHb
      hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hB's hB't
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Ω Ω' L u Jk E₀ hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hRρL hu hfl
    hJΩ hJΩ' hE ↦ ?_⟩
  -- `C¹` convergence on the pair of pants, then on the inserted plane along a further
  -- subsequence `φ'`, with energy concentrating at the bubbling points.
  obtain ⟨φ, hφ, Z, hZΩ, -, hconc, -, v, hv, hlim, hpt, hdconv, hvfl⟩ :=
    h₁ hΩ hΩD hLR hu hfl hJΩ hE
  obtain ⟨φ', hφ', Z', hZΩ', -, hconc', -, v', hv', hlim', hpt', hdconv', hvfl'⟩ :=
    h₂ hΩ' hΩ'D (fun n ↦ hL4 (φ n)) (fun n ↦ hLρ (φ n)) (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n))
      (fun n ↦ hJΩ' (φ n)) fun n ↦ hE (φ n)
  have hφ't := hφ'.tendsto_atTop
  have hΩS : Ω ⊆ thricePuncturedSphereReal := fun z hz ↦ truncation_subset R (hDT (hΩD hz))
  have hHbs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb r)) :=
    (hHbs r).of_le (by norm_num)
  have he_cont : Continuous e := continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt
  -- `ψₖ` carries the window `D'` into the capped cylinder.
  have hψP (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') :=
    equivRealProdCLM_symm_realChart_plumbingMap_eq_endCenter_or hq (by linarith [hL4 k])
      (endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw))
  -- On each piece the solutions solve a Floer equation with nonnegative energy density, of
  -- integral at most `E`.
  have hEk (k : ℕ) := nonneg_and_integrableOn_and_setIntegral_le_capping_pants hω hq hHb hHbs1
    (hLR k) hD hDT hΩ.measurableSet hΩD hJt ((hu k).of_le (by norm_num)) (hfl k) (hJΩ k) (hE k)
  have hE'k (k : ℕ) := nonneg_and_integrableOn_and_setIntegral_le_capping_plane hω hq hHb hHbs1
    (hL4 k) (hLρ k) hD' hD'ρ hΩ'.measurableSet hΩ'D hJ't ((hu k).of_le (by norm_num)) (hfl k)
    (hJΩ' k) (hE k)
  -- The energy densities of the solutions and of the limits on the two pieces, indexed by `Bool`:
  -- `true` for the pair of pants and `false` for the inserted plane, read through the plumbing
  -- chart `ψ_{Lₖ}`.
  let P (w : ℝ × ℝ → M) := ω.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) w
  let C (w : ℝ × ℝ → M) := ω.floerEnergyDensity
    (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) w
  -- The energy accounting for the two pieces together. Its hypotheses are checked piece by piece:
  -- nonnegativity from the Floer equations, integrability from the energy of the solutions, the
  -- joint bound from the disjointness of the two windows, and convergence of the densities from
  -- the `C¹` convergence.
  obtain ⟨ψ, m, hψ, hint, -, hδm, hm, hsum⟩ := (
  exists_strictMono_forall_tendsto_setIntegral_ball_and_sum_setIntegral_add_sum_le_of_concentration
      (μ := volume) (E := (E₀ : ℝ)) (δ := min δ₁ δ₂) (W := fun b : Bool ↦ bif b then Ω else Ω')
      (Z := fun b : Bool ↦ bif b then Z else Z')
      (e := fun (b : Bool) n ↦ bif b then P (u (φ (φ' n)))
        else C (u (φ (φ' n)) ∘ realChart (q.plumbingMap (L (φ (φ' n))))))
      (f := fun b : Bool ↦ bif b then P v else C v')
      (by rintro (_ | _); exacts [hΩ', hΩ]) (by rintro (_ | _); exacts [hZΩ', hZΩ])
      (by rintro (_ | _) n; exacts [(hE'k _).1, (hEk _).1])
      (by rintro (_ | _) n; exacts [(hE'k _).2.1, (hEk _).2.1])
      (fun n ↦ by
        rw [Fintype.sum_bool]
        exact
          ω.setIntegral_floerEnergyDensity_add_setIntegral_comp_realChart_plumbingMap_single_inf_le
            hq hHb hHbs1 (hL4 _) (hLR _) (hLρ _) (hRρL _) hΩ.measurableSet (hΩD.trans hDT)
            hΩ'.measurableSet (fun w hw ↦ hD'ρ w (hΩ'D hw)) ((hu _).of_le (by norm_num)) (hE _))
      (by
        rintro (_ | _)
        · exact hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt (U := univ)
            (fun _ _ _ ↦
              (contMDiff_negativePlanePerturbation_apply (hHb q) (hHbs1 q) 1).contMDiffAt)
            (fun _ _ _ ↦ (contMDiff_negativePlanePerturbation_apply (hHb q) (hHbs1 q)
              Complex.I).contMDiffAt) he_cont he_inj (hΩ'.sdiff Z'.finite_toSet.isClosed)
            (subset_univ _)
            (fun n ↦ ((hu _).comp (contDiff_realChart_plumbingMap q _).contMDiff.contMDiffOn
              fun w (hw : w ∈ Ω' \ ↑Z') ↦ hψP _ (hΩ'D hw.1)).mdifferentiableOn (by simp))
            hv' hlim' hdconv'
        · exact hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt
            (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs1 hz x 1)
            (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hHb hHbs1 hz x Complex.I)
            he_cont he_inj (hΩ.sdiff Z.finite_toSet.isClosed) (sdiff_subset.trans hΩS)
            (fun n ↦ ((hu _).mono fun z (hz : z ∈ Ω \ ↑Z) ↦ Or.inr (hΩS hz.1)).mdifferentiableOn
              (by simp)) hv (hlim.comp_tendsto hφ't) fun α ↦ (hdconv α).comp_tendsto hφ't)
      (by
        rintro (_ | _) z hz ε hε
        · exact (hconc' z hz ε hε).mono fun n h ↦ (min_le_right δ₁ δ₂).trans h
        · exact (hφ't.eventually (hconc z hz ε hε)).mono fun n h ↦ (min_le_left δ₁ δ₂).trans h))
  rw [Fintype.sum_bool] at hsum
  have hψt := hψ.tendsto_atTop
  have hσt := (hφ'.comp hψ).tendsto_atTop
  exact ⟨φ ∘ φ' ∘ ψ, hφ.comp (hφ'.comp hψ), Z, Z', v, v', m true, m false, hZΩ, hZΩ', hv,
    hlim.comp_tendsto hσt, fun z hz ↦ (hpt z hz).comp hσt,
    fun α ↦ (hdconv α).comp_tendsto hσt, hvfl, hint true, hδm true, hm true, hv',
    hlim'.comp_tendsto hψt, fun z hz ↦ (hpt' z hz).comp hψt,
    fun α ↦ (hdconv' α).comp_tendsto hψt, hvfl', hint false, hδm false, hm false, hsum⟩

end IsNondegenerate

end TauCeti.SmoothTwoForm
