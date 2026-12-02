/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Bubbles at the long-neck end of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants and three PSS planes. In a closed manifold `M`, solutions of bounded symplectic area
have a subsequence converging in `C¹` off finite sets of bubbling points: on a window `Ω` of the
truncation `S_T` of the pair of pants to a Floer solution `v` of the pair-of-pants data off `Z`,
and, read through the translations `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q
(Rₖ - 1)` by the neck lengths, on a window `Ω'_q` of the cap of each PSS plane to a Floer solution
`v'_q` of the data with no neck off `Z'_q`. Every bubbling point carries a mass, the energy lost
there, and the four limits and all the masses together carry at most the energy bound of the
solutions (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`).

This file proves that every bubbling point of each of the four pieces carries a bubble, whose area
is at most the mass lost there
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`, in the same
namespace): along a further subsequence, the solutions on the pair of pants, rescaled at points
`cₙ → z ∈ Z` by factors `εₙ → 0`, converge to a smooth plane `w : ℝ × ℝ → M`, holomorphic for the
structure `J_T(z, ·)` of the pair of pants frozen at `z`, whose area `∫ ω(∂ₛw, ∂ₜw)` lies between
a quantum `κ z > 0`, fixed with the data before the sequence, and the mass `m z`; on the cap of
the PSS plane at `q` the same holds for the translated maps `uₖ ∘ χ_{q,k}`, the structure with no
neck frozen at `z ∈ Z'_q`, a quantum `κ'_q z` and the mass `m'_q z`.

On each piece the data do not depend on the neck length: on `S_T` the comparison data are the
pair-of-pants data with the capped structure of neck length `T` (in the namespace
`TauCeti.SmoothTwoForm`,
`isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation`), and the
translations `χ_{q,k}`, which are holomorphic, pull them back on the caps to the data with no neck
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift`).
The frozen structures are the smooth almost complex structures of the capped family. So the bubble
at an energy concentration point for fixed data, with its area bounded by the mass
(`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration`, in the same
namespace), applies on each piece, over its compact window, where the structures are uniformly
tame and the Hamiltonian vector fields bounded.

The bubbles are planes. Extending them to spheres of `M`, iterating to sphere trees, the
cylindrical ends of the PSS planes below their caps and the Floer cylinders that break off along
the three necks are not treated here.

## Main results

* `exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`: Gromov–Floer compactness at the long-neck
  end of the capped comparison family in a closed manifold, with a bubble at every bubbling point
  of each of the four pieces.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates), Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure) and Section 12.1 (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- **Bubbles on the pair-of-pants piece.** Over a compact window `D₀` of the truncation `S_T`,
on which the capped structure with neck length `T` is uniformly tame and the Hamiltonian vector
fields of the pair-of-pants perturbation are bounded, there are quanta `κ z > 0` with the
following property. Let `uₙ` be smooth solutions of the Floer equation of the comparison family
at parameters `Rₙ ≥ 2` with `T < Rₙ + 1`, let energy at least `δ > 0` of the pair-of-pants data
concentrate at a point `z` of an open set `Ω ⊆ D₀`, and let the energies of the discs about `z`
converge to a mass `m` plus the energy over the punctured disc of a map `v` whose energy density is
integrable on `Ω \ Z` for a finite set `Z`. Then `z` carries a bubble, holomorphic for the capped
structure with neck length `T` frozen at `z`, whose area lies between `κ z` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_truncation
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (T : ℝ)
    {D₀ : Set (ℝ × ℝ)} (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃δ : ℝ⦄
        ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → z ∈ Ω → 0 < δ →
      (∀ k, 2 ≤ R k) → (∀ k, T < R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
        (Ω \ ↑Z) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y)
        atTop (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt
            (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  have hD₀S : D₀ ⊆ thricePuncturedSphereReal :=
    hD₀T.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- Over the pair of pants the Hamiltonian vector fields of the perturbation are `C²` in every
  -- chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (fun z hz x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w).of_le
      (by norm_num)) α
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration (U := D₀)
      isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun α _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T α).mono
        (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hX 1 α).mono (prod_mono hD₀S subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hX Complex.I α).mono (prod_mono hD₀S subset_rfl)).of_le one_le_two)
      (fun _ _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x) hc
      (fun z hz x _ v ↦ hJcT z hz x v) (fun z hz x _ ↦ hLsT z hz x) (fun z hz x _ ↦ hLtT z hz x)
      fun z _ ↦ ⟨h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z),
        (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩
  refine ⟨κ, hκ, fun Ω R u z δ Z v m hΩ hΩD hz hδ hR2 hRT hu hfl hconc hint hm ↦ ?_⟩
  obtain ⟨r, hr, -, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  -- On `Ω ⊆ S_T` the solutions are smooth solutions of the Floer equation of the pair of pants.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩD hz hδ (fun n ↦ (hu n).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hu n).contMDiffOn.of_le (by simp))
        (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono (hΩD.trans hD₀S) subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono (hΩD.trans hD₀S) subset_rfl)))
      (fun n y hy ↦
        ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation h₀
          (hR2 n) (hRT n).le (hD₀T (hΩD hy)) (hfl n y))
      hconc hr (hint.mono_set hrZ) hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩

/-- **Bubbles on the cap of a PSS plane.** For an end `q`, over a compact window `D` of the plane,
on which the capped structure with no neck is uniformly tame and the Hamiltonian vector fields of
the datum `TauCeti.Floer.cappedPerturbation 1 0 H` with no neck are bounded, there are quanta
`κ z > 0` with the following property. Let `uₙ` be smooth solutions of the Floer equation of the
comparison family at parameters `Rₙ ≥ 2`, read beyond the necks through the translations
`χₙ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₙ - 1)`, let `Ω ⊆ D` be open, made of
points that are the center `c_q` of the end `q`, its pole for an input end, or have signed
longitudinal coordinate at least `2` on it, let energy at least `δ > 0` of the maps `uₙ ∘ χₙ`
concentrate at `z ∈ Ω`, and let the energies of the discs about `z` converge to a mass `m` plus the
energy over the punctured disc of a map `v` whose energy density is integrable on `Ω \ Z` for a
finite set `Z`. Then `z` carries a bubble of the maps `uₙ ∘ χₙ`, holomorphic for the capped
structure with no neck frozen at `z`, whose area lies between `κ z` and `m`. -/
private theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_comp_endShift
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (q : Puncture)
    {D : Set (ℝ × ℝ)} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃δ : ℝ⦄
        ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ⦄, IsOpen Ω → Ω ⊆ D → z ∈ Ω → 0 < δ →
      (∀ w ∈ Ω, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u n ∘ realChart (q.endShift (R n - 1))) y) →
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) v)
        (Ω \ ↑Z) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (u n ∘ realChart (q.endShift (R n - 1))) y) atTop
        (𝓝 (m + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e ((u (ψ n) ∘
          realChart (q.endShift (R (ψ n) - 1))) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt
            (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have : T2Space M :=
    .of_injective_continuous he_inj (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  -- The datum with no neck is smooth on the whole plane, so its Hamiltonian vector fields are
  -- `C²` in every chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (U := (univ : Set (ℝ × ℝ)))
    (fun _ _ _ ↦ (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt) α
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration (U := D)
      isCompact_univ (fun x _ ↦ he x) he_inj.injOn
      (fun α _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 0 α).mono
        (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hX 1 α).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun α _ ↦ ((hX Complex.I α).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
      (fun _ _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x) hc
      (fun z hz x _ v ↦ hJc z hz x v) (fun z hz x _ ↦ hLs z hz x) (fun z hz x _ ↦ hLt z hz x)
      fun z _ ↦ ⟨h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z),
        (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩
  refine ⟨κ, hκ, fun Ω R u z δ Z v m hΩ hΩD hz hδ hΩq hR2 hu hfl hconc hint hm ↦ ?_⟩
  obtain ⟨r, hr, -, hrZ⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet hz
  -- On `Ω` the translated solutions are smooth solutions of the Floer equation of the cap.
  have hsm (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (u n ∘ realChart (q.endShift (R n - 1))) Ω :=
    ((hu n).comp (q.contDiff_realChart_endShift (R n - 1)).contMDiff).contMDiffOn
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, -, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩD hz hδ hsm (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hΩ
        ((hsm n).of_le (by simp))
        (fun α ↦ (hX 1 α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
        (fun α ↦ (hX Complex.I α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl)))
      (fun n w hw ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH
        (fun r ↦ (hHs r).of_le (by norm_num)) (hR2 n) (hΩq w hw)
        ((hu n).mdifferentiable (by simp) _) (hfl n _))
      hconc hr (hint.mono_set hrZ) hm
  exact ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩

/-- **Gromov–Floer compactness at the long-neck end of the capped comparison family in a closed
manifold, with a bubble at every bubbling point.** Under the hypotheses of the energy theorem for
the limits at the long-neck end
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`), there are a
threshold `δ > 0`, quanta `κ z > 0` for the pair of pants and quanta `κ'_q z > 0` for the cap of
the PSS plane at each end `q`, with the following property. Let `uₖ` be smooth solutions of the
Floer equation of the comparison family at parameters `Rₖ ≥ 2` with `T < Rₖ + 1`, with integrable
energy density and curvature term and symplectic area at most `A`, and let `Ω ⊆ D₀` and
`Ω'_q ⊆ D_q` be open windows as in that theorem. Then the subsequence `φ`, the bubbling points
`Z ⊆ Ω` and `Z'_q ⊆ Ω'_q`, the `C¹` limits `v` and `v'_q` and the masses `m` and `m'_q` of that
theorem can be chosen so that, besides its conclusions:

* every `z ∈ Z` carries a bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales
  `εₙ > 0` with `εₙ → 0` and a smooth plane `w`, holomorphic for the structure of the pair of
  pants with neck length `T` frozen at `z`, such that the rescaled maps
  `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
  `∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass `m z`;
* every `z ∈ Z'_q` carries a bubble in the same way for the translated maps
  `u_{φ (ψ n)} ∘ χ_{q, φ (ψ n)}` on the cap of the PSS plane at `q`, holomorphic for the structure
  with no neck frozen at `z`, with area between `κ'_q z` and the mass `m'_q z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    (hJc : ∀ q, ∀ z ∈ D q, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∃ (κ : ℝ × ℝ → ℝ) (κ' : Puncture → ℝ × ℝ → ℝ), (∀ z, 0 < κ z) ∧ (∀ q z, 0 < κ' q z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) →
      (∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, T < R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (m' : Puncture → ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm y)).almostComplexStructureAt
            (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ q, ↑(Z' q) ⊆ Ω' q ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω' q \ ↑(Z' q), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v' q y))
            (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) (v' q))
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Z' q, δ ≤ m' q z) ∧
          ∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + 2 * ∑ q, B q ∧
        -- The bubbles on the pair of pants.
        (∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt
              (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z)) ∧
        -- The bubbles on the caps of the three PSS planes.
        ∀ q, ∀ z ∈ Z' q, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M),
          StrictMono ψ ∧ (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e ((u (φ (ψ n)) ∘
            realChart (q.endShift (R (φ (ψ n)) - 1))) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt
              (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ' q z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m' q z) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck hω h₀ hJ hJp
      hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  -- The quanta of the pair of pants and of the caps of the three PSS planes, whose data do not
  -- depend on the neck length.
  obtain ⟨κ, hκ, hbub⟩ := exists_pos_forall_exists_rescale_lintegral_eval₂_le_truncation hω h₀ hJ
    hJp hJs hH hHs T hD₀T he he_inj hc hJcT hLsT hLtT
  choose κ' hκ' hbub' using fun q ↦
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_comp_endShift hω h₀ hJ hJp hJs hH hHs q
      he he_inj hc (hJc q) (hLs q) (hLt q)
  refine ⟨δ, hδ, κ, κ', hκ, hκ', fun Ω Ω' R u A hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hint hcurv
    harea ↦ ?_⟩
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hintv, hδm, hm,
    hcap, hE⟩ := hacc hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hint hcurv harea
  -- Every bubbling point of each piece carries a bubble, along the subsequence `φ`.
  refine ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hv, hconv, hpt, hdconv, hvfl, hintv, hδm, hm,
    hcap, hE, fun z hz ↦ ?_, fun q z hz ↦ ?_⟩
  · exact hbub hΩ hΩD (hZ hz) hδ (fun n ↦ hR2 (φ n)) (fun n ↦ hRT (φ n)) (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (hconc z hz) hintv (hm z hz)
  · obtain ⟨hZ'q, hconc', -, -, -, -, -, hintv', -, hm'⟩ := hcap q
    exact hbub' q (hΩ' q) (hΩ'D q) (hZ'q hz) hδ (hΩ'q q) (fun n ↦ hR2 (φ n)) (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (hconc' z hz) hintv' (hm' z hz)

end TauCeti.SmoothTwoForm.IsNondegenerate
