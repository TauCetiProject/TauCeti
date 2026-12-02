/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold

/-!
# The pair of pants at the long-neck end of the capped comparison family, on the whole domain

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants and three PSS planes. In a closed manifold `M`, compactness at this end is known on
one compact window of a truncation `S_T` of the pair of pants at a time
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`). This file proves
it on the whole pair of pants.

On the truncation `S_T` with `T ≤ R + 1` the datum `K_R` is the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation H`
(`TauCeti.Floer.cappedComparisonPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation`), and
the structure `J_R` is the pair-of-pants structure
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`
(`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex_eq_pairOfPantsAlmostComplex`).
Neither depends on `R`. So, as `Rₖ → ∞`, a solution `uₖ` of the family at `Rₖ` is a Floer pair of
pants on the interior `Uₖ` of the truncation `S_{Rₖ + 1}`, and the sets `Uₖ` exhaust `S`: they
eventually contain every compact subset of `S`
(`TauCeti.ThricePuncturedSphere.exists_subset_interior_truncation`). The energy identity of the
family bounds the Floer energy of `uₖ` over `Uₖ` by `A + 2 (B₀ + B₁ + B_∞)` for solutions of
symplectic area at most `A` and Hamiltonians with `|H_q| ≤ B_q`
(`IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm`).
The compactness theorem for solutions on exhausting domains in a closed manifold
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`)
then applies with the pair-of-pants data on `S`. The structures read in the charts of `M` are `C²`
on `S` (`Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex` in the namespace
`TauCeti.SmoothTwoForm`), and so are the Hamiltonian vector fields of the perturbation
(`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation` in the
namespace `TauCeti.SmoothTwoForm`).

For smooth solutions the limit is a Floer pair of pants on `S` off the bubbling points, and the
convergence holds in `C¹` there, by the `C¹` form of the compactness theorem on exhausting domains
(`IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete` in the namespace
`TauCeti.SmoothTwoForm`). Once its energy is shown to be finite, such a limit is the input of the
theorems on the convergence of the ends of a Floer pair of pants to periodic orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_cappedComparison_longNeck`: as the
  neck lengths tend to infinity, a subsequence of the solutions converges on the whole pair of
  pants off a set of bubbling points meeting every compact subset of `S` in finitely many points.
* `exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_cappedComparison_longNeck`: for
  smooth solutions, the limit is moreover `C¹` and solves the Floer equation of the pair-of-pants
  data off the bubbling points, and the convergence holds in `C¹`.

The energy threshold of the window theorems depends on the window, so the set of bubbling points
is not shown to be finite here, and the energy of the limit is not computed. The three PSS planes,
the bubbles at the bubbling points and the Floer cylinders that break off along the three necks are
not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain, through an exhaustion by compact
  sets) and Section 12.1 (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The pair-of-pants structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex`,
extended to the plane chart: on each truncation `S_T` it is the capped structure with neck length
`T`, it is `C²` on `S` in the charts of `M`
(`TauCeti.SmoothTwoForm.Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`),
and it is tamed by `ω` on `S`. -/
private theorem exists_eq_pairOfPantsAlmostComplex (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ T z, equivRealProdCLM.symm z ∈ truncation T → J' z =
        (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      ∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (h₀.isNondegenerate.symplecticFormAt x).Tames (J' z x) := by
  classical
  set J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) := fun z ↦
    if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt
    else J₀.almostComplexStructureAt
  have hJ' (z) (hz : z ∈ thricePuncturedSphereReal) : J' z = (h₀.pairOfPantsAlmostComplex J hJ
      ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt := by
    simp only [J', hz, ↓reduceDIte]
  have hJ'T (T : ℝ) (z : ℝ × ℝ) (hz : equivRealProdCLM.symm z ∈ truncation T) :
      J' z =
        (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt := by
    rw [hJ' z (preimage_truncation_subset_thricePuncturedSphereReal T hz),
      h₀.pairOfPantsAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ hz]
  refine ⟨J', hJ', hJ'T,
    h₀.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex hJ hJp hJs hJ', fun z hz x ↦ ?_⟩
  rw [hJ' z hz]
  exact h₀.isNondegenerate.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J hJ _) x

omit [I.Boundaryless] [CompactSpace M] in
/-- **A solution of the comparison family is a Floer pair of pants on the interior of the
truncation `S_{R + 1}`.** For `R ≥ 2`, a `C¹` solution `u` of the comparison family at `R`, with
integrable energy density and curvature term and symplectic area at most `A`, solves on the interior
`U` of `S_{R + 1}` the Floer equation of the pair-of-pants perturbation for any structure `J'`
agreeing on each truncation `S_T` with the capped structure of neck length `T`; its energy density
for the pair-of-pants data is integrable on `U`, with integral at most `A + 2 (B₀ + B₁ + B_∞)`. -/
private theorem floer_pairOfPants_interior_truncation (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) {hJ : ∀ q t, ω.Tames (J q t)}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ'T : ∀ T z, equivRealProdCLM.symm z ∈ truncation T → J' z =
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A : ℝ} (hR : 2 ≤ R)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hint : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u))
    (hcurv : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      z (u z))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (R + 1)),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u)
      (equivRealProdCLM.symm ⁻¹' interior (truncation (R + 1))) ∧
    ∫ z in equivRealProdCLM.symm ⁻¹' interior (truncation (R + 1)),
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z ≤
          A + 2 * ∑ q, B q := by
  have hU : MeasurableSet (equivRealProdCLM.symm ⁻¹' interior (truncation (R + 1))) :=
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).measurableSet
  have hρ {z : ℝ × ℝ} (hz : z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (R + 1))) :=
    ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (H := H) hR le_rfl
      (interior_subset hz) u
  refine ⟨fun z hz ↦ ?_, hint.integrableOn.congr_fun (fun z hz ↦ hρ hz) hU, ?_⟩
  · rw [hJ'T _ z (interior_subset hz)]
    exact ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation h₀ hR
      le_rfl (interior_subset hz) (hfl z)
  · -- The energy identity of the family bounds the energy over the interior of `S_{R + 1}`.
    rw [setIntegral_congr_fun hU fun z hz ↦ (hρ hz).symm]
    exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs hB
      (by linarith) hu
      (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
      hfl hint hcurv harea _

omit [I.Boundaryless] [CompactSpace M] in
/-- **The exhaustion data on the pair of pants.** Let `uₖ` be `C¹` solutions of the comparison
family at `Rₖ ≥ 2`, with `Rₖ → ∞`, integrable energy densities and curvature terms and symplectic
areas at most `A`. There is a structure `J'` on the plane chart, agreeing on `S` with the
pair-of-pants structure, `C²` on `S` in the charts of `M`, tamed by `ω` on `S`, and uniformly tame
over each compact subset of `S` with respect to `e` when the pair-of-pants structure is. The
interiors `Uₖ` of the truncations `S_{Rₖ + 1}` are open subsets of `S` which eventually contain
every compact subset of `S`, and on `Uₖ` the solutions solve the Floer equation of the
pair-of-pants data for `J'`, with integrable energy densities of integral at most
`A + 2 (B₀ + B₁ + B_∞)`. These are the inputs of the compactness theorems on exhausting domains. -/
private theorem exists_exhaustion_pairOfPants (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {A : ℝ} (hR2 : ∀ k, 2 ≤ R k)
    (hR : Tendsto R atTop atTop) (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hint : ∀ k, Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      (u k)))
    (hcurv : ∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      z (u k z))
    (harea : ∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x)) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
        c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v)) ∧
      (∀ k, IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1)))) ∧
      (∀ k, equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1)) ⊆
        thricePuncturedSphereReal) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop,
        C ⊆ equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1))) ∧
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k))
        (equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1)))) ∧
      ∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1)),
        ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
            A + 2 * ∑ q, B q := by
  obtain ⟨J', hJ', hJ'T, hJ'C, hJ't⟩ := exists_eq_pairOfPantsAlmostComplex h₀ hJ hJp hJs
  -- The interiors `Uₖ` of the truncations `S_{Rₖ + 1}` exhaust `S`, and on `Uₖ` the solutions
  -- are Floer pairs of pants.
  have hsol (k : ℕ) := floer_pairOfPants_interior_truncation hω h₀ hJ'T hH hHs hB (hR2 k) (hu k)
    (hfl k) (hint k) (hcurv k) (harea k)
  refine ⟨J', hJ', hJ'C, hJ't,
    fun C hC hCS ↦ (hJc C hC hCS).imp fun c ⟨hc, hc'⟩ ↦ ⟨hc, fun z hz x w ↦ by
      rw [hJ' z (hCS hz)]
      exact hc' z hz x w⟩,
    fun k ↦ isOpen_interior.preimage equivRealProdCLM.symm.continuous,
    fun k ↦ (preimage_mono interior_subset).trans
      (preimage_truncation_subset_thricePuncturedSphereReal _),
    fun _ hC hCS ↦ (eventually_subset_interior_truncation (tendsto_atTop_add_const_right _ 1 hR)
      (hC.image equivRealProdCLM.symm.continuous) (image_subset_iff.2 hCS)).mono
        fun _ ↦ image_subset_iff.1,
    fun k ↦ (hsol k).1, fun k ↦ (hsol k).2.1, fun k ↦ (hsol k).2.2⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **From the pair-of-pants data on the truncations to the comparison data.** Let `uₖ` be
solutions of the comparison family at `Rₖ ≥ 2` with integrable energy densities, `φ` a subsequence
and `Z ⊆ S`. Energy concentration at the points of `Z` over the interiors of the truncations
`S_{R_{φ n} + 1}`, and eventual bounds on compact subsets of `S \ Z`, for the energy densities of
the pair-of-pants data give the same statements for the energy densities of the comparison data, on
the whole discs. -/
private theorem concentration_and_bound_cappedComparison (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) {hJ : ∀ q t, ω.Tames (J q t)} {R : ℕ → ℝ} (hR2 : ∀ k, 2 ≤ R k)
    (hR : Tendsto R atTop atTop) {u : ℕ → ℝ × ℝ → M}
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hint : ∀ k, Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      (u k)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Z : Set (ℝ × ℝ)}
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
      ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' interior (truncation (R (φ n) + 1)),
        ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)
    (hbd : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤
          A') :
    (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
      (u (φ n)) y) ∧
    ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
      ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y ≤ A' := by
  set U : ℕ → Set (ℝ × ℝ) := fun k ↦ equivRealProdCLM.symm ⁻¹' interior (truncation (R k + 1))
  have hρ (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ U k) :=
    ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (H := H) (hR2 k) le_rfl
      (interior_subset hz) (u k)
  refine ⟨fun z hz ↦ ?_, fun C hC hCZ ↦ ?_⟩
  · -- The energy over `B_ε(z) ∩ Uₖ` for the pair-of-pants datum is the energy of the solution
    -- there, which is at most its energy over `B_ε(z)`, the energy density being nonnegative.
    obtain ⟨δ, hδ, h⟩ := hconc z hz
    refine ⟨δ, hδ, fun ε hε ↦ (h ε hε).mono fun n hn ↦ hn.trans ?_⟩
    rw [setIntegral_congr_fun (isOpen_ball.inter (isOpen_interior.preimage
      equivRealProdCLM.symm.continuous)).measurableSet fun y hy ↦ (hρ (φ n) hy.2).symm]
    exact setIntegral_mono_set (hint (φ n)).integrableOn
      (.of_forall fun y ↦ floerEnergyDensity_nonneg hω
        (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl _ y))
      (.of_forall fun y (hy : y ∈ ball z ε ∩ U (φ n)) ↦ hy.1)
  · -- Eventually `C ⊆ U_{φ n}`, where the two energy densities agree.
    obtain ⟨A', hA'⟩ := hbd C hC hCZ
    refine ⟨A', ?_⟩
    filter_upwards [hA', hφ.tendsto_atTop.eventually (eventually_subset_interior_truncation
      (tendsto_atTop_add_const_right _ 1 hR) (hC.image equivRealProdCLM.symm.continuous)
      (image_subset_iff.2 (hCZ.trans sdiff_subset)))] with n hn hCU y hy
    rw [hρ (φ n) (image_subset_iff.1 hCU hy)]
    exact hn y hy

/-- **At the long-neck end of the capped comparison family, solutions converge on the whole pair
of pants.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one
`C³` Hamiltonians with `|H_q| ≤ B_q`, let `J₀` be `ω`-compatible, and let `J_q(t)` be period-one
`ω`-tame end structures which are `C²` on `ℝ × M`. Let `e : M → F` be injective and
differentiable, such as the Whitney embedding, and over each compact subset of the pair of pants
`S = ℂ ∖ {0, 1}` let the pair-of-pants structure
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ` be uniformly tame with respect
to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards through `e` of the Hamiltonian
vector fields of the two components of the pair-of-pants perturbation be bounded. Let `uₖ` be `C³`
maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)` of the comparison family, with
`Rₖ ≥ 2` and `Rₖ → ∞`, integrable energy density and curvature term, and symplectic area
`∫ uₖ^* ω ≤ A`. Then there are a subsequence `φ`, a set `Z ⊆ S` of bubbling points meeting every
compact subset of `S` in finitely many points, and a map `v`, continuous on `S \ Z`, such that
along `φ`

* every disc about a point of `Z` eventually carries Floer energy of the solutions at least some
  `δ > 0` depending on the point;
* the energy densities of the solutions are eventually uniformly bounded on every compact subset of
  `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

No condition is put on the images of the solutions. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_cappedComparison_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {A : ℝ} (hR2 : ∀ k, 2 ≤ R k)
    (hR : Tendsto R atTop atTop) (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hint : ∀ k, Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      (u k)))
    (hcurv : ∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      z (u k z))
    (harea : ∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
        ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
            Complex.I)
          (u (φ n)) y ≤ A') ∧
      ContinuousOn v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      ∀ z ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨J', -, hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hsint, hsE⟩ :=
    exists_exhaustion_pairOfPants hω h₀ hJ hJp hJs hH (fun q ↦ (hHs q).of_le (by norm_num)) hB hJc
      hR2 hR (fun k ↦ (hu k).of_le (by norm_num)) hfl hint hcurv harea
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvc, hlim, hpt⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs Complex.I)
      hJ't hJ'c hL hU hUS hUC (fun k ↦ (hu k).contMDiffOn) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ :=
    concentration_and_bound_cappedComparison hω h₀ hR2 hR hfl hint hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvc, hlim, hpt⟩

/-- **At the long-neck end of the capped comparison family, the limit on the whole pair of pants is
a `C¹` Floer pair of pants.** Under the hypotheses of
`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_cappedComparison_longNeck`, for smooth
solutions `uₖ`, the subsequence, the set `Z ⊆ S` of bubbling points and the limit `v` can be chosen
with all the conclusions of that theorem and moreover:

* `v` is `C¹` on `S \ Z`;
* the convergence holds in `C¹`: in the chart at every `α ∈ M`, the derivatives of the coordinate
  expressions of the solutions converge to that of `v` locally uniformly where `v` lies in the
  source of the chart;
* `v` solves on `S \ Z` the Floer equation of the pair-of-pants perturbation
  `TauCeti.Floer.pairOfPantsPerturbation H` for the pair-of-pants structure
  `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_cappedComparison_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {A : ℝ} (hR2 : ∀ k, 2 ≤ R k)
    (hR : Tendsto R atTop atTop) (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hint : ∀ k, Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      (u k)))
    (hcurv : ∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      z (u k z))
    (harea : ∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
        ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
            Complex.I)
          (u (φ n)) y ≤ A') ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ z ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap := by
  obtain ⟨J', hJ', hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hsint, hsE⟩ :=
    exists_exhaustion_pairOfPants hω h₀ hJ hJp hJs hH (fun q ↦ (hHs q).of_le (by norm_num)) hB hJc
      hR2 hR (fun k ↦ (hu k).of_le (by norm_cast)) hfl hint hcurv harea
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs Complex.I)
      hJ't hJ'c hL hU hUS hUC (fun k ↦ (hu k).contMDiffOn) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ :=
    concentration_and_bound_cappedComparison hω h₀ hR2 hR hfl hint hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvC1, hlim, hpt, hdconv,
    fun y hy ↦ hJ' y hy.1 ▸ hvfl y hy⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
