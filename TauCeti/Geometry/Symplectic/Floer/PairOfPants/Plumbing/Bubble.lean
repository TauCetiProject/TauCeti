/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A bubble at every bubbling point of plumbed four-punctured spheres as the neck stretches

Plumb the output end at `∞` of a pair of pants, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants with Hamiltonians `Hb`, `Hb q = Ha ∞`, along a neck of length `L`, as
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness`. As `L → ∞` these
four-punctured spheres break into the two pairs of pants: this is the broken-product end of the
families of four-punctured spheres behind the associativity of the pair-of-pants product. Let `ω`
be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold, and
fix a truncation `S_R` of the pair of pants. Smooth solutions `uₖ` of the Floer equation of the
plumbed perturbation on `Σ_{Lₖ}`, of bounded energy, have a subsequence such that `uₖ` converges
in `C¹` on an open `Ω ⊆ S_R` of the receiving pair of pants off a finite set `Z`, and
`uₖ ∘ ψ_{Lₖ}` on an open `Ω' ⊆ S_R` of the inserted one off a finite set `Z'`, to Floer solutions
`v` and `v'` of the two pairs of pants; every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost
there, with `∫_{Ω \ Z} ρ(v) + ∑ m z ≤ E`, and likewise every `z ∈ Z'` a mass `m' z` (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation`).

This file proves that, when the frozen structures `J(z, ·)` and `J'(z, ·)` of the two pieces are
smooth almost complex structures over `S_R`, each bubbling point of either piece carries a bubble,
whose area is at most the energy lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation`, in
the same namespace): along a further subsequence, the solutions on the receiving piece, rescaled at
points `cₙ → z` by factors `εₙ → 0`, converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for
`J(z, ·)`, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between a quantum `κ z > 0`, fixed with the data before
the sequence, and the mass `m z`; on the inserted piece the same holds for the maps
`uₖ ∘ ψ_{Lₖ}`, the structure `J'(z, ·)`, a quantum `κ' z` and the mass `m' z`.

On each piece the data do not depend on the neck length: on `S_R` the plumbed perturbation is the
perturbation of the receiving pair of pants, and the plumbing map `ψ_L`, which is holomorphic,
pulls it back to the perturbation of the inserted one. So the bubble at an energy concentration
point for fixed data
(`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`, in the
same namespace) applies on each piece, on the compact truncation `S_R`, where the structures are
uniformly tame and the Hamiltonian vector fields bounded; the upper bound by the mass is
`TauCeti.le_ofReal_of_tendsto_setIntegral_ball`.

The bubbles are planes. Extending them to spheres of `M`, iterating to sphere trees, and the
Floer cylinders breaking off along the neck are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)
open scoped Manifold NNReal ENNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ} {q : Puncture}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The receiving piece.** Let `L > 4` and `2R + 2 ≤ L`. A smooth solution `u` of the Floer
equation of the plumbed perturbation on `Σ_L`, for structures `Jk` equal to `J` on an open
`Ω ⊆ S_R`, is on `Ω` a smooth solution of the Floer equation of the receiving pair of pants for
`J`. -/
private theorem contMDiffOn_and_isComplexLinearMap_receiving (hq : q ≠ inf) (hab : Hb q = Ha inf)
    {R L : ℝ} (hL : 4 < L) (hLR : 2 * R + 2 ≤ L) {Ω : Set (ℝ × ℝ)}
    (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R) {u : ℝ × ℝ → M}
    {Jk J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJΩ : ∀ z ∈ Ω, Jk z = J z) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u Ω ∧
      ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          u y).toLinearMap := by
  -- The truncation `S_R` lies in `Σ_L`, and there the plumbed datum is the receiving datum.
  have hP (y : ℝ × ℝ) (hy : y ∈ Ω) := mem_plumbedSphere_of_mem_truncation hq hL
    (truncation_mono (by linarith) (hΩT hy))
  have hRL : R + 2 ≤ L := by rcases le_total R 0 with _ | _ <;> linarith
  refine ⟨hu.mono hP, fun y hy ↦ ?_⟩
  rw [← hJΩ y hy, ← ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation hq hab hRL u
    (hΩT hy)]
  exact hfl y (hP y hy)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The inserted piece.** Let `L > 4` and `2R + 2 ≤ L`. If `u` is a smooth solution of the Floer
equation of the plumbed perturbation on `Σ_L`, for structures `Jk` with `Jk ∘ ψ_L = J'` on an open
`Ω' ⊆ S_R`, then `u ∘ ψ_L` is on `Ω'` a smooth solution of the Floer equation of the inserted pair
of pants for `J'`, since the plumbing map `ψ_L` is holomorphic. -/
private theorem contMDiffOn_and_isComplexLinearMap_inserted (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {R L : ℝ} (hL : 4 < L) (hLR : 2 * R + 2 ≤ L) {Ω' : Set (ℝ × ℝ)}
    (hΩ'T : Ω' ⊆ equivRealProdCLM.symm ⁻¹' truncation R) {u : ℝ × ℝ → M}
    {Jk J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u {z | (equivRealProdCLM.symm z ≠ 0 ∧
      equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk z (u z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hJΩ' : ∀ w ∈ Ω', Jk (realChart (q.plumbingMap L) w) = J' w) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ realChart (q.plumbingMap L)) Ω' ∧
      ∀ w ∈ Ω', IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' w ((u ∘ realChart (q.plumbingMap L)) w)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          (u ∘ realChart (q.plumbingMap L)) w).toLinearMap := by
  -- The plumbing chart carries the truncation `S_R` into `Σ_L`.
  have hP (w : ℝ × ℝ) (hw : w ∈ Ω') :
      realChart (q.plumbingMap L) w ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
    simp only [mem_ofPred_eq, equivRealProdCLM_symm_realChart]
    exact plumbingMap_mem_plumbedSphere_of_mem_truncation hq hL
      (truncation_mono (by linarith) (hΩ'T hw))
  refine ⟨hu.comp (contDiff_realChart_plumbingMap q L).contMDiff.contMDiffOn hP, fun w hw ↦ ?_⟩
  rw [← hJΩ' w hw]
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_plumbingMap hq hHa hHb
    (fun r ↦ (hHas r).of_le (by norm_num)) (fun r ↦ (hHbs r).of_le (by norm_num)) hab hL
    (mem_thricePuncturedSphereReal_iff.1
      (preimage_truncation_subset_thricePuncturedSphereReal R (hΩ'T hw)))
    (by rcases le_total R 0 with _ | _ <;> linarith [(mem_truncation.1 (hΩ'T hw)).2.2 inf])
    ((hu.contMDiffAt ((isOpen_plumbedSphere q L).mem_nhds (hP w hw))).mdifferentiableAt
      (by simp)) (hfl _ (hP w hw))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The area found at a bubbling point is at most the mass lost there. Let `uₙ` be Floer solutions
on an open `Ω` for structures tamed by `ω`, with continuous energy densities, let `z ∈ Ω`, and let
`v` have integrable energy density on `Ω` off a finite set `Z`. If the
energies of `uₙ` over small discs about `z` converge to `m` plus the energy of `v` over the
punctured disc, then every `a` bounded by the lower limits of the energies of the discs about `z`
is at most `m`. On a closed disc about `z` inside `Ω` the energy densities are integrable, so this
is `TauCeti.le_ofReal_of_tendsto_setIntegral_ball` there. -/
private theorem le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball (hω : ω.IsNondegenerate)
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {Z : Finset (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ Ω)
    {v : ℝ × ℝ → M} (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z))
    (hJt : ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J y x)) {u : ℕ → ℝ × ℝ → M}
    (hcont : ∀ n, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n)) Ω)
    (hfl : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) {m : ℝ}
    (hm : ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u n) y)
      atTop (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) {a : ℝ≥0∞}
    (ha : ∀ ρ > 0, a ≤ liminf (fun n ↦ ∫⁻ y in ball z ρ,
      ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) y)) atTop) :
    a ≤ ENNReal.ofReal m := by
  obtain ⟨r, hr, hrΩ, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  have hcl : closedBall z (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
  exact le_ofReal_of_tendsto_setIntegral_ball isOpen_ball (mem_ball_self (half_pos hr)) hr
    (hint.mono_set hrZ) (fun n ↦ (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      ((hcont n).mono hcl)).mono_set ball_subset_closedBall)
    (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hcl (ball_subset_closedBall hy)) _)
      (hfl n y (hcl (ball_subset_closedBall hy)))) hm ha

/-- **Bubbles of Floer pairs of pants on a truncation.** Let `J` be structures over the pair of
pants, `C¹` read in the chart at every point of the closed manifold `M`, which over the truncation
`S_R` are tamed by `ω`, uniformly tame with respect to an injective differentiable map
`e : M → F`, with frozen structures `J(z, ·)` that are smooth almost complex structures, and for
which the pushforwards through `e` of the Hamiltonian vector fields of the pair-of-pants
perturbation of `H` are bounded. There are quanta `κ z > 0` with the following property. Let `uₙ`
be smooth solutions of the Floer equation of that pair of pants on an open `Ω ⊆ S_R`, at a point
`z ∈ Ω` of which energy at least `δ > 0` concentrates, and suppose that the energies of `uₙ` over
small discs about `z` converge to `m` plus the energy over the punctured disc of a map `v` whose
energy density is integrable on `Ω \ Z` for a finite set `Z`. Then `z` carries a bubble: there are
a subsequence `ψ`, centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane `w`,
holomorphic for `J(z, ·)`, such that the rescaled maps `y ↦ u_{ψ n}(cₙ + εₙ y)` converge to `w`
locally uniformly through `e`, and the area of `w` lies between `κ z` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation
    (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ} (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r))) (R : ℝ)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄
        ⦃δ m : ℝ⦄, IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R → z ∈ Ω → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u n) y).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
        (Ω \ ↑Z) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u n) y) atTop
        (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- On the truncation the structures and the Hamiltonian vector fields are `C¹` in the charts.
  have hX (w : ℂ) (α : M) :=
    ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs w α).of_le
      one_le_two).mono
      (prod_mono (preimage_truncation_subset_thricePuncturedSphereReal R) subset_rfl)
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration
      (K := univ) isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun α _ ↦ (hJ α).mono
        (prod_mono (preimage_truncation_subset_thricePuncturedSphereReal R) subset_rfl))
      (fun α _ ↦ hX 1 α) (fun α _ ↦ hX Complex.I α) hJt hc (fun z hz x _ v ↦ hJc z hz x v)
      (fun z hz x _ ↦ (hB z hz x).1) (fun z hz x _ ↦ (hB z hz x).2) hJ₀
  refine ⟨κ, hκ, fun Ω u Z v z δ m hΩ hΩT hz hδ hu hfl hconc hint hm ↦ ?_⟩
  -- The energy densities of the solutions are continuous on `Ω`.
  have hcont (n : ℕ) := ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
    ((hu n).of_le (by simp)) (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono hΩT subset_rfl))
    (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono hΩT subset_rfl))
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩT hz hδ hu (fun _ ↦ mapsTo_univ _ _) hcont hfl hconc
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw,
    le_ofReal_of_tendsto_setIntegral_floerEnergyDensity_ball hω hΩ hz hint
      (fun y hy ↦ hJt y (hΩT hy)) (fun n ↦ hcont (ψ n)) (fun n ↦ hfl (ψ n))
      (hm.mono fun r hr ↦ hr.comp hψ.tendsto_atTop) hwle⟩

/-- **Gromov–Floer compactness at the long-neck end of plumbed four-punctured spheres in a closed
manifold, with a bubble at every bubbling point.** Under the hypotheses of the energy theorem for
the limits (`exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation`),
let moreover every frozen structure `J(z, ·)` and `J'(z, ·)`, `z ∈ S_R`, be a smooth almost complex
structure. There are a threshold `δ > 0` and quanta `κ z > 0` and `κ' z > 0` with the following
property. Let `uₖ` be smooth solutions of the Floer equation of the plumbed perturbation on the
four-punctured spheres `Σ_{Lₖ}`, with neck lengths `Lₖ > 4` and `Lₖ ≥ 2R + 2`, for structures
`Jₖ(z, u)`, and with Floer energy at most `E`, and let `Ω` and `Ω'` be open subsets of the
truncation `S_R`, on which `Jₖ = J` and `Jₖ ∘ ψ_{Lₖ} = J'` respectively. Then the subsequence `σ`,
the bubbling points `Z ⊆ Ω` and `Z' ⊆ Ω'`, the `C¹` limits `v` and `v'` and the masses `m` and `m'`
of that theorem can be chosen so that, besides its conclusions:

* every `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales
  `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the frozen structure `J(z, ·)`,
  such that the rescaled maps `y ↦ u_{σ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly
  through `e`, and the area `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass `m z`;
* every `z ∈ Z'` carries a bubble in the same way for the maps `uₖ ∘ ψ_{Lₖ}` on the inserted pair
  of pants, holomorphic for `J'(z, ·)`, with area between `κ' z` and the mass `m' z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (R : ℝ) {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      (hω.symplecticFormAt x).Tames (J' z x))
    (hJ₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ'₀ : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' z x v = J₀ x v)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v))
    (hBb : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hBa : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B) :
    ∃ δ > (0 : ℝ), ∃ κ κ' : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ (∀ z, 0 < κ' z) ∧
      ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R →
      IsOpen Ω' → Ω' ⊆ equivRealProdCLM.symm ⁻¹' truncation R →
      (∀ k, 4 < L k) → (∀ k, 2 * R + 2 ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ),
        StrictMono σ ∧ ↑Z ⊆ Ω ∧ ↑Z' ⊆ Ω' ∧
        -- The receiving pair of pants.
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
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
            (u (σ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ E ∧
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (σ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z)) ∧
        -- The inserted pair of pants.
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))))
          (e ∘ v') atTop (Ω' \ ↑Z') ∧
        (∀ y ∈ Ω' \ ↑Z', Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
          (𝓝 (v' y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        (∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
          v' y) + ∑ z ∈ Z', m' z ≤ E ∧
        ∀ z ∈ Z', ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly
            (fun n y ↦ e (u (σ (ψ n)) (realChart (q.plumbingMap (L (σ (ψ n)))) (c' n + ε n • y))))
            (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J' z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ' z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m' z) := by
  -- The energy theorem for the limits on the two pieces.
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_and_setIntegral_add_sum_le_plumbedPerturbation hq
      hHa hHb hHas hHbs hab R hJ hJ' hJt hJ't he he_inj hc hJc hJ'c hBb hBa
  -- The quanta of the two pieces, whose data do not depend on the neck length.
  obtain ⟨κ, hκ, hbub⟩ := exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation
    hω hHb hHbs R (fun α ↦ (hJ α).of_le one_le_two) hJt hJ₀ he he_inj hc hJc hBb
  obtain ⟨κ', hκ', hbub'⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_of_subset_truncation hω hHa hHas R
      (fun α ↦ (hJ' α).of_le one_le_two) hJ't hJ'₀ he he_inj hc hJ'c hBa
  refine ⟨δ, hδ, κ, κ', hκ, hκ', fun Ω Ω' L u Jk E hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  obtain ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm,
    hmE, hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm', hmE'⟩ :=
    hacc hΩ hΩT hΩ' hΩ'T hL4 hLR hu hfl hJΩ hJΩ' hE
  -- On each piece the solutions are smooth solutions of the Floer equation of that pair of pants,
  -- so each bubbling point carries a bubble whose area is at most the mass lost there.
  choose hub hflb using fun k ↦ contMDiffOn_and_isComplexLinearMap_receiving hq hab (hL4 k)
    (hLR k) hΩT (hu k) (hfl k) (hJΩ k)
  choose hua hfla using fun k ↦ contMDiffOn_and_isComplexLinearMap_inserted hq hHa hHb hHas hHbs
    hab (hL4 k) (hLR k) hΩ'T (hu k) (hfl k) (hJΩ' k)
  exact ⟨σ, Z, Z', v, v', m, m', hσ, hZΩ, hZΩ', hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm,
    hmE, fun z hz ↦ hbub hΩ hΩT (hZΩ hz) hδ (fun n ↦ hub (σ n)) (fun n ↦ hflb (σ n))
      (hconc z hz) hint (hm z hz), hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm',
    hmE', fun z hz ↦ hbub' hΩ' hΩ'T (hZΩ' hz) hδ (fun n ↦ hua (σ n)) (fun n ↦ hfla (σ n))
      (hconc' z hz) hint' (hm' z hz)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
