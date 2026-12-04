/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Truncation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Compact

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
`TauCeti.SmoothTwoForm`). Its energy for the pair-of-pants data is finite, at most
`A + 2 (B₀ + B₁ + B_∞)`, by the energy conclusion of that theorem. Finite energy, together with
the Floer equation off the bubbling points, are hypotheses of the theorems on the convergence of the
ends of a Floer pair of pants to periodic orbits; those theorems need a solution on the whole of
`S`, so they apply to the limit only once the bubbling points are removed.

The threshold of the window theorems depends on the window, so this exhaustion argument does not
show that the set of bubbling points is finite. A second argument does
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants`):
for parameters `Rₖ → ∞` and solutions of symplectic area at most `A`, there are a threshold
`δ > 0` depending only on the data, a subsequence and a finite set `Z ⊆ S` with
`#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` such that the solutions converge on `S \ Z`, energy at least `δ`
concentrates at every point of `Z`, and the energy densities of the pair of pants are eventually
bounded near every other point.

As for the pair of pants itself
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global`), `S` is covered by countably
many windows whose thresholds are bounded below, and the windows are glued by the diagonal
argument (`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`).

* **The core.** The points of `S` whose signed longitudinal coordinate on every end is below `4`
  lie in the truncation `S_4`, where compactness on a window applies once `4 ≤ Rₖ + 1`.
* **The ends.** On each end `q`, the images of the end windows `endWindow 2 b` under
  `y ↦ φ'_q(y + (m, 0))`, for `m ∈ ℕ`. Each lies in some truncation `S_T`. Once `T ≤ Rₖ + 1`, the
  solutions there solve the pair-of-pants equation for the capped structure, which on the end is
  the end structure `J_q(±t)`, so the translated ends `z ↦ uₖ(φ'_q(z + (m, 0)))` solve the
  cylindrical Floer equation of the end on the window. The threshold of compactness for that
  equation on a fixed window
  (`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian`)
  does not depend on `m`.

Each window needs `Rₖ` large, which `Rₖ → ∞` gives along every subsequence after discarding
finitely many terms. The energy measures of the diagonal argument are those of the comparison
family on `S`, whose total is at most `A + 2 (B₀ + B₁ + B_∞)` by the energy identity of the family.
Near every point of `S` the energy densities of the comparison family and of the pair of pants
agree once `Rₖ` is large, so the concentration of energy found on the windows for the pair of
pants is concentration for the comparison family.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_cappedComparison_longNeck`: as the
  neck lengths tend to infinity, a subsequence of the solutions converges on the whole pair of
  pants off a set of bubbling points meeting every compact subset of `S` in finitely many points.
* `exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_cappedComparison_longNeck`: for
  smooth solutions, the limit is moreover `C¹` and solves the Floer equation of the pair-of-pants
  data off the bubbling points, with energy at most `A + 2 (B₀ + B₁ + B_∞)`, and the convergence
  holds in `C¹`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants`:
  the same compactness off finitely many bubbling points, at most `(A + 2 (B₀ + B₁ + B_∞)) / δ` of
  them for a threshold `δ > 0` depending only on the data.

The three PSS planes, the bubbles at the bubbling points and the Floer cylinders that break off
along the three necks are not treated here.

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
open scoped Manifold ENNReal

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
  `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`;
* `v` has finite energy for the pair-of-pants data: its energy density is integrable on `S \ Z`,
  with energy there at most `A + 2 (B₀ + B₁ + B_∞)`, the bound on the energies of the solutions
  over the truncations on which they are Floer pairs of pants. -/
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
      (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
        (thricePuncturedSphereReal \ Z) ∧
      ∫ y in thricePuncturedSphereReal \ Z, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y ≤
          A + 2 * ∑ q, B q := by
  obtain ⟨J', hJ', hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hsint, hsE⟩ :=
    exists_exhaustion_pairOfPants hω h₀ hJ hJp hJs hH (fun q ↦ (hHs q).of_le (by norm_num)) hB hJc
      hR2 hR (fun k ↦ (hu k).of_le (by norm_cast)) hfl hint hcurv harea
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hen⟩ :=
    hω.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs Complex.I)
      hJ't hJ'c hL hU hUS hUC (fun k ↦ (hu k).contMDiffOn) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ :=
    concentration_and_bound_cappedComparison hω h₀ hR2 hR hfl hint hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvC1, hlim, hpt, hdconv,
    fun y hy ↦ hJ' y hy.1 ▸ hvfl y hy, hen⟩

/-! ### The windows of the pair of pants -/

/-- The windows covering the pair of pants `S`: the core, the points of `S` whose signed
longitudinal coordinate on every end is below `4`, and on each end `q` the images of the end
windows `endWindow 2 b` under `y ↦ φ'_q(y + (m, 0))`, for `m ∈ ℕ`. -/
private noncomputable def window : Option (Puncture × ℕ × Bool) → Set (ℝ × ℝ)
  | none => {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < 4}
  | some (q, m, b) => (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' endWindow 2 b

private theorem isOpen_window (i : Option (Puncture × ℕ × Bool)) : IsOpen (window i) := by
  rcases i with _ | ⟨q, m, b⟩
  · refine isOpen_iff_mem_nhds.2 fun z ⟨hzS, hz⟩ ↦ ?_
    exact (isOpen_thricePuncturedSphereReal.eventually_mem hzS).and
      (eventually_all.2 fun q ↦ (continuousAt_fst_positiveEndCoord q (Puncture.ne_endCenter
        (mem_thricePuncturedSphereReal_iff.1 hzS) q)).eventually_lt continuousAt_const (hz q))
  · exact ((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight ((m : ℝ), (0 : ℝ))).isOpenMap)
      _ (isOpen_endWindow 2 b)

/-- The translated end windows lie beyond `2` in a band of angular width one. -/
private theorem endWindow_add_mem (m : ℕ) {b : Bool} {y : ℝ × ℝ} (hy : y ∈ endWindow 2 b) :
    y + ((m : ℝ), 0) ∈ Ioi (max 2 0) ×ˢ
      Ioo ((bif b then 1 / 2 else 0) - 1 / 2) ((bif b then 1 / 2 else 0) - 1 / 2 + 1) :=
  endWindow_add_mem_Ioi_prod_Ioo (max_le le_rfl zero_le_two) (Nat.cast_nonneg m) hy

/-- The windows cover `S`. -/
private theorem iUnion_window : ⋃ i, window i = thricePuncturedSphereReal := by
  refine subset_antisymm (iUnion_subset fun i ↦ ?_) fun z hz ↦ ?_
  · rcases i with _ | ⟨q, m, b⟩
    · exact fun z hz ↦ hz.1
    · rintro _ ⟨y, hy, rfl⟩
      exact positiveEndChart_mem_thricePuncturedSphereReal
        (zero_lt_two.trans_le (le_max_left _ _) |>.trans (endWindow_add_mem m hy).1)
  by_cases hc : ∀ q, (positiveEndCoord q z).1 < 4
  · exact mem_iUnion.2 ⟨none, hz, hc⟩
  push Not at hc
  obtain ⟨q, hq⟩ := hc
  obtain ⟨m, b, hm⟩ := exists_mem_image_positiveEndChart_add (T := 2)
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) (by norm_num [hq])
  exact mem_iUnion.2 ⟨some (q, m, b), hm⟩

/-- Each window lies in a compact part of `S`. -/
private theorem exists_isCompact_window_subset (i : Option (Puncture × ℕ × Bool)) :
    ∃ D, IsCompact D ∧ D ⊆ thricePuncturedSphereReal ∧ window i ⊆ D := by
  rcases i with _ | ⟨q, m, b⟩
  · exact ⟨_, isCompact_preimage_truncation 4,
      preimage_truncation_subset_thricePuncturedSphereReal 4,
      subset_preimage_truncation_of_isOpen (isOpen_window none) fun z hz q ↦ (hz.2 q).le⟩
  · set D' : Set (ℝ × ℝ) := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
      ((bif b then 1 / 2 else 0) + 2 / 5)
    refine ⟨(fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' D',
      (isCompact_Icc.prod isCompact_Icc).image ((contDiff_positiveEndChart q 0).continuous.comp
        (continuous_id.add continuous_const)), ?_, image_mono (endWindow_subset_Icc_prod_Icc 2 b)⟩
    rintro _ ⟨y, hy, rfl⟩
    refine positiveEndChart_mem_thricePuncturedSphereReal ?_
    have h := (endWindow_closed_subset_Ioi_prod_Ioo (T' := 0) zero_le_two b hy).1
    simp only [mem_Ioi] at h
    simp only [Prod.fst_add]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Along a subsequence of parameters `Rₖ → ∞`, discarding finitely many terms gives
`T ≤ R + 1` for every remaining parameter. -/
private theorem exists_forall_le_comp_add_add_one {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (T : ℝ) : ∃ N₀, ∀ k, T ≤ R (ψ (k + N₀)) + 1 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hR.comp hψ.tendsto_atTop).eventually_ge_atTop (T - 1))
  exact ⟨N₀, fun k ↦ by linarith [show T - 1 ≤ R (ψ (k + N₀)) from hN₀ _ (Nat.le_add_left _ _)]⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- On the part `2 ≤ ±s ≤ T + 2` of the end `q`, read in its positive end chart, the capped
structure with neck length `T` is the end structure `J_q(±t)`. -/
private theorem cappedAlmostComplex_positiveEndChart (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) {q : Puncture} (hJp : Periodic (J q) 1) {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : ζ.1 ∈ Icc 2 (T + 2)) :
    h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm (positiveEndChart q ζ)) =
      J q (q.endSign * ζ.2) := by
  obtain ⟨s, t⟩ := ζ
  rw [positiveEndChart_mk, equivRealProdCLM_symm_endChart]
  -- In complex coordinates the point is `±s + (±t) i`, so its signed real part is `s` and its
  -- imaginary part is `±t`; the remaining goals are `s ∈ [2, T + 2]` and `J_q(±t) = J_q(±t)`.
  refine (h₀.cappedAlmostComplex_cylindricalEndLift_of_mem_Icc J hJ hJp le_rfl ?_).trans ?_
  · simpa [Complex.equivRealProdCLM_symm_apply, ← mul_assoc] using hζ
  · simp [Complex.equivRealProdCLM_symm_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Concentration for the pair-of-pants data is concentration for the comparison family.**
Along parameters `Rₖ → ∞`, the energy densities of the comparison family and of the pair of pants
agree near every point of `S` once `Rₖ` is large, so energy concentrating at a point of `S` for
the pair-of-pants data concentrates there for the comparison family. -/
private theorem eventually_le_withDensity_cappedComparison {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hR : Tendsto R atTop atTop) (hR2 : ∀ k, 2 ≤ R k) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) {c : ℝ≥0∞}
    (h : ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y)) N) :
    ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y)) N := by
  -- `z` is an interior point of a truncation `S_T`, where the two densities agree once
  -- `T ≤ R + 1`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation
    (isCompact_singleton (x := equivRealProdCLM.symm z))
    (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 hz))
  have hW : equivRealProdCLM.symm ⁻¹' interior (truncation T) ∈ 𝓝 z :=
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hT rfl)
  intro N hN
  have hB : interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T)) ∈ 𝓝 z :=
    interior_mem_nhds.2 (inter_mem hN hW)
  filter_upwards [h _ hB, (hR.comp hφ).eventually_ge_atTop (T - 1)] with n hn hRn
  refine hn.trans (Eq.trans_le ?_ (measure_mono (interior_subset.trans inter_subset_left :
    interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T)) ⊆ N)))
  rw [withDensity_apply _ isOpen_interior.measurableSet,
    withDensity_apply _ isOpen_interior.measurableSet]
  refine setLIntegral_congr_fun isOpen_interior.measurableSet fun y hy ↦ ?_
  rw [ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 _)
    (by simp only [comp_apply] at hRn; linarith)
    (interior_subset (interior_subset hy).2) (u (φ n))]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
variable (H) in
/-- A solution of the comparison family at the parameter `R` of symplectic area at most `A`: a `C³`
map `u` of the plane chart solving the Floer equation of `K_R`, `J_R`, with integrable energy
density and curvature term and with `∫ u^* ω ≤ A`. -/
private structure IsCappedComparisonSolution (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (R A : ℝ) (u : ℝ × ℝ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    ((h₀.cappedComparisonAlmostComplex J hJ R
      (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
    (ω.perturbedMFDeriv
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      u z).toLinearMap
  integrable : Integrable (ω.floerEnergyDensity
    (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u)
  integrable_hamiltonianCurvature : Integrable fun z ↦ ω.hamiltonianCurvature
    (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) z (u z)
  integral_le : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
variable (ω H e) in
/-- Compactness on a window `Ω` with threshold `δ`, for maps `uₖ` at parameters `Rₖ` along a
subsequence `ψ`: there is a further subsequence `φ` along which the maps read through `e` converge
locally uniformly on `Ω` off a set `Z`, the energy measure of the comparison family of every
neighbourhood of a point of `Z` is eventually at least `δ`, and the energy densities of the pair
of pants are eventually bounded near every point of `Ω \ Z`. -/
private abbrev ConvergesOnWindow (δ : ℝ) (R : ℕ → ℝ) (u : ℕ → ℝ × ℝ → M) (ψ : ℕ → ℕ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
    (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
      (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
        (ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x
            Complex.I) (u (ψ (φ n))) y)) N) ∧
    (∀ y ∈ Ω \ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ x ∈ N,
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (u (ψ (φ n))) x ≤ A') ∧
    ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop (Ω \ Z)

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of a member of the comparison family.** A solution of symplectic area at most `A`
has nonnegative energy density and energy at most `A + 2 (B₀ + B₁ + B_∞)` over every part of the
plane. -/
private theorem floerEnergyDensity_nonneg_and_setLIntegral_le (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A : ℝ} (hR : 0 ≤ R)
    {u : ℝ × ℝ → M} (hs : IsCappedComparisonSolution H h₀ hJ R A u) :
    (∀ z, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z) ∧
      0 ≤ A + 2 * ∑ q, B q ∧ ∀ s, ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal (A + 2 * ∑ q, B q) := by
  have h0 (z : ℝ × ℝ) := floerEnergyDensity_nonneg hω
    (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
    (hs.isComplexLinearMap z)
  have hle := hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB hR (hs.contMDiff.of_le (by norm_num))
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
    hs.isComplexLinearMap hs.integrable hs.integrable_hamiltonianCurvature hs.integral_le univ
  rw [Measure.restrict_univ] at hle
  refine ⟨h0, (integral_nonneg h0).trans hle, fun s ↦ (setLIntegral_le_lintegral s _).trans ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hs.integrable (ae_of_all _ h0)]
  exact ENNReal.ofReal_le_ofReal hle

omit [I.Boundaryless] [CompactSpace M] in
/-- **The translated ends solve the equation of the end.** At a point `φ'_q(z + (m, 0))` of the end
`q` beyond `2` and inside a truncation `S_T` with `T ≤ R + 1`, a solution `u` of the comparison
family at the parameter `R ≥ 2` solves the pair-of-pants equation for the capped structure, which
is the end structure `J_q(±t)` there. So the translated end `z ↦ u(φ'_q(z + (m, 0)))` solves the
cylindrical Floer equation of the end at `z`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) {q : Puncture} (hJp : Periodic (J q) 1)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {R T m : ℝ} (hR : 2 ≤ R)
    (hRT : T ≤ R + 1) {z : ℝ × ℝ} (h2 : 2 ≤ z.1 + m)
    (hzT : equivRealProdCLM.symm (positiveEndChart q (z + (m, 0))) ∈ truncation T)
    {u : ℝ × ℝ → M} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (m, 0))))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm
        (positiveEndChart q (z + (m, 0))))).almostComplexStructureAt
          (u (positiveEndChart q (z + (m, 0)))))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q (z + (m, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (m, 0)))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (m, 0)))) z).toLinearMap := by
  have hle : z.1 + m ≤ T := by simpa using fst_le_of_positiveEndChart_mem_truncation hzT
  have h := ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation h₀ hR
    hRT hzT hfl
  rw [cappedAlmostComplex_positiveEndChart h₀ hJ hJp ⟨by simpa using h2,
    by simp only [Prod.fst_add]; linarith⟩, Prod.snd_add, add_zero] at h
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH hHd m h2 hu h

omit [I.Boundaryless] [CompactSpace M] in
/-- **The translated ends of a member of the comparison family.** Let `u` be a solution for the
parameter `R ≥ 2` of symplectic area at most `A`, and let the window `φ'_q(endWindow 2 b + (m, 0))`
of the end `q` lie in a truncation `S_T` with `T ≤ R + 1`. Then the translated end
`z ↦ u(φ'_q(z + (m, 0)))` is a `C³` solution on `endWindow 2 b` of the cylindrical Floer equation
of the end `q` for the structures `J_q(±t)`, with integrable energy density and energy at most
`A + 2 (B₀ + B₁ + B_∞)`. -/
private theorem contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A T : ℝ} (hR : 2 ≤ R) (hRT : T ≤ R + 1)
    {q : Puncture} {m : ℕ} {b : Bool}
    (hT : window (some (q, m, b)) ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {u : ℝ × ℝ → M} (hs : IsCappedComparisonSolution H h₀ hJ R A u) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
        (endWindow 2 b) ∧
      (∀ z ∈ endWindow 2 b, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J q (q.endSign * z.2)).almostComplexStructureAt
          (u (positiveEndChart q (z + ((m : ℝ), 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))) (endWindow 2 b) ∧
      ∫ z in endWindow 2 b, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z ≤ A + 2 * ∑ q, B q := by
  have hg : ContDiff ℝ 3 fun y : ℝ × ℝ ↦ positiveEndChart q (y + ((m : ℝ), 0)) :=
    (contDiff_positiveEndChart q 3).comp (contDiff_id.add contDiff_const)
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs q).curry_right.mdifferentiable (by norm_num)
  have hud : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u := hs.contMDiff.mdifferentiable (by norm_num)
  have hwC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
      (endWindow 2 b) := (hs.contMDiff.comp hg.contMDiff).contMDiffOn
  have hfl' (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :=
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison h₀ hJ (hJp q)
      (hH q) hHd hR hRT (by simpa using (le_max_left (2 : ℝ) 0).trans (endWindow_add_mem m hz).1.le)
      (hT ⟨z, hz, rfl⟩) (hud _) (hs.isComplexLinearMap _)
  -- The energy of the translated end is the energy of the solution over the window.
  have hE := floerEnergyDensity_nonneg_and_setLIntegral_le hω h₀ hJ hH hHs hB (by linarith) hs
  have hlin : ∫⁻ z in endWindow 2 b, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z) ≤
        ENNReal.ofReal (A + 2 * ∑ q, B q) := by
    rw [SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq
      (K := pairOfPantsPerturbation H) (T₀ := 2) q
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q) hHd
      hud.mdifferentiableOn (m : ℝ) (isOpen_endWindow 2 b).measurableSet
      fun z hz ↦ endWindow_add_mem m hz]
    refine (setLIntegral_congr_fun (isOpen_window (some (q, m, b))).measurableSet
      fun y hy ↦ ?_).trans_le (hE.2.2 _)
    rw [ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation hR hRT (hT hy) u]
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry K)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M))
        (endWindow 2 b ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hK).continuous.continuousOn
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun (w : ℝ × ℝ) x ↦ positiveEndHamiltonian H q w.2 x) :=
    ((contMDiff_uncurry_positiveEndHamiltonian (hHs q)).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).of_le (by norm_num)
  obtain ⟨hint', hE'⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le
    (isOpen_endWindow 2 b) subset_rfl
    (hwC.of_le (by norm_num)) (hX contMDiff_const) (hX hH')
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJ q _) _) (hfl' z hz)) hE.2.1 hlin
  exact ⟨hwC, hfl', hint', hE'⟩

omit [I.Boundaryless] in
/-- **The data of an end.** The end structures `J_q(t)` are `C²` in the charts of `M` and tame; by
compactness of `M` and periodicity in `t` they are uniformly tame with respect to `e`, and the
pushforwards through `e` of the Hamiltonian vector fields of the end Hamiltonian `H'_q` are
bounded. -/
private theorem exists_pos_endData (hω : ω.IsNondegenerate) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (q : Puncture) :
    (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun t ↦ (J q t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames ((J q t).almostComplexStructureAt x)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v ((J q t).almostComplexStructureAt x v)) ∧
      ∃ L, ∀ t x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L := by
  have hJq (α : M) : ContDiffOn ℝ 2
      (almostComplexInChartAt I α fun t ↦ (J q t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ (hJs q).contMDiffAt) α
  have hJt (t : ℝ) (x : M) := hω.tames_iff.1 (hJ q t) x
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun z : ℝ × ℝ ↦ (J q z.2).almostComplexStructureAt) (K := univ)
    ((isCompact_singleton (x := (0 : ℝ))).prod isCompact_Icc) isCompact_univ
    (fun α _ ↦ (((hJq α).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (s := ({0} ×ˢ Icc 0 1) ×ˢ (extChartAt I α).target) fun _ hp ↦ ⟨mem_univ _, hp.2⟩).congr
        fun p _ ↦ almostComplexInChartAt_comp _ p).continuousOn)
    (fun z _ x _ ↦ hJt z.2 x) he
  have hJc (t : ℝ) (x : M) (v : TangentSpace I x) : c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((J q t).almostComplexStructureAt x v) := by
    obtain ⟨t', ht', heq⟩ := (hJp q).exists_mem_Ico₀ one_pos t
    rw [heq]
    exact hc' (0, t') ⟨rfl, Ico_subset_Icc_self ht'⟩ x (mem_univ x) v
  obtain ⟨L, hL⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
    (contMDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
    (periodic_positiveEndHamiltonian (hH q)) he
  exact ⟨hJq, hJt, ⟨c, hc, hJc⟩, L, hL⟩

/-- **The windows of an end, with one threshold.** For each end `q` and each `b`, there is a
threshold `δ > 0` such that, for solutions of the comparison family at parameters `Rₖ → ∞` of
symplectic area at most `A`, every subsequence has, on each window `φ'_q(endWindow 2 b + (m, 0))`
of the end, a further subsequence along which the solutions read through `e` converge off a set at
each point of which the energy measure of every neighbourhood is eventually at least `δ`, with the
energy densities of the pair of pants eventually bounded near every other point of the window. The
threshold does not depend on `m`: the translated ends eventually solve the equation of the end
there. -/
private theorem exists_pos_forall_subseq_window_some (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (q : Puncture) (b : Bool) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, IsCappedComparisonSolution H h₀ hJ (R k) A (u k)) →
      ∀ (m : ℕ) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow ω H e δ R u ψ (window (some (q, m, b))) := by
  obtain ⟨hJq, hJt, ⟨c, hc, hJc⟩, L, hL⟩ := exists_pos_endData hω hJ hJp hJs hH hHs he q
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian hω
      (hHs q) hJq hJt (he.mdifferentiable one_ne_zero) he_inj hc hJc hL
      (D := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨δ, hδ, fun R u A hR hR2 hs m ψ hψ ↦ ?_⟩
  -- The window lies in a truncation `S_T`; once `T ≤ Rₖ + 1`, the translated ends solve the
  -- equation of the end on the window.
  obtain ⟨D', hD', hD'S, hwD'⟩ := exists_isCompact_window_subset (some (q, m, b))
  obtain ⟨T, hT⟩ := exists_subset_preimage_truncation hD' hD'S
  obtain ⟨N₀, hN₀⟩ := exists_forall_le_comp_add_add_one hR hψ T
  have hk (k : ℕ) := contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some hω h₀ hJ hJp
    hH hHs hB (hR2 (ψ (k + N₀))) (hN₀ k) (hwD'.trans hT) (hs _)
  obtain ⟨φ₀, hφ₀, Z, hZΩ, -, hconc, hbd, v, -, hv, -⟩ := hconv (Ω := endWindow 2 b)
    (v := fun k z ↦ u (ψ (k + N₀)) (positiveEndChart q (z + ((m : ℝ), 0))))
    (isOpen_endWindow 2 b) (endWindow_subset_Icc_prod_Icc 2 b) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2)
  -- Read the conclusions back on `S` through the translated end chart.
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs q).curry_right.mdifferentiable (by norm_num)
  have hud (k : ℕ) : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u (ψ (k + N₀))) thricePuncturedSphereReal :=
    ((hs _).contMDiff.mdifferentiable (by norm_num)).mdifferentiableOn
  have hUq (k : ℕ) (ζ : ℝ × ℝ) (hζ : max 2 0 < ζ.1) :
      positiveEndChart q ζ ∈ (fun _ : ℕ ↦ thricePuncturedSphereReal) k :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  have hKH (_ : ℕ) (w : ℂ) (x : M) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :=
    pairOfPantsPerturbation_eq_smul_endAngularForm (H := H) hw x
  obtain ⟨v', hv'⟩ := exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add
    (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_add_mem m hz) hZΩ
    (f := fun n ↦ e ∘ u (ψ (φ₀ n + N₀))) hv
  have hφ : StrictMono fun n ↦ φ₀ n + N₀ := fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀
  refine ⟨fun n ↦ φ₀ n + N₀, hφ, _, fun z hz ↦ ?_,
    SmoothTwoForm.exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation H) (T₀ := 2) hKH (hH q) hHd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hud (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_add_mem m hz) (φ := φ₀) hbd, v', hv'⟩
  -- Concentration for the pair-of-pants data is concentration for the comparison family.
  have hzS : z ∈ thricePuncturedSphereReal := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact hD'S (hwD' ⟨y, hZΩ hy, rfl⟩)
  exact eventually_le_withDensity_cappedComparison hR hR2
    (hψ.tendsto_atTop.comp hφ.tendsto_atTop) hzS
    (SmoothTwoForm.eventually_ofReal_le_withDensity_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation H) (T₀ := 2) hKH (hH q) hHd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hud (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_add_mem m hz) (φ := φ₀) hconc z hz)

/-- **The core window, with one threshold.** There is a threshold `δ > 0` such that, for solutions
of the comparison family at parameters `Rₖ → ∞` of symplectic area at most `A`, every subsequence
has, on the core window of `S`, a further subsequence along which the solutions read through `e`
converge off a set at each point of which the energy measure of every neighbourhood is eventually
at least `δ`, with the energy densities of the pair of pants eventually bounded near every other
point of the core. -/
private theorem exists_pos_forall_subseq_window_none (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, IsCappedComparisonSolution H h₀ hJ (R k) A (u k)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ConvergesOnWindow ω H e δ R u ψ (window none) := by
  -- By compactness of `S_4`, the structure there is uniformly tame and the vector fields bounded.
  have hD₀ := isCompact_preimage_truncation 4
  have hD₀S := preimage_truncation_subset_thricePuncturedSphereReal 4
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun z ↦ (h₀.cappedAlmostComplex J hJ 1 4
      (equivRealProdCLM.symm z)).almostComplexStructureAt) hD₀ isCompact_univ
    (fun α _ ↦ (h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 4
      α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun z _ x _ ↦ hω.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 4 _) x) he
  obtain ⟨Ls, hLs⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he hD₀ hD₀S 1
  obtain ⟨Lt, hLt⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he hD₀ hD₀S Complex.I
  obtain ⟨δ, hδ, hcore⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation
      hω h₀ hJ hJp hJs hH hHs hB 4 hD₀ subset_rfl (he.mdifferentiable one_ne_zero) he_inj hc
      (fun z hz x v ↦ hc' z hz x (mem_univ x) v)
      (fun z hz x ↦ (hLs z hz x).trans (le_max_left Ls Lt))
      (fun z hz x ↦ (hLt z hz x).trans (le_max_right Ls Lt))
  refine ⟨δ, hδ, fun R u A hR hR2 hs ψ hψ ↦ ?_⟩
  -- Pass to the indices with `4 ≤ Rₖ + 1`, where the solutions solve the pair-of-pants equation on
  -- the core.
  obtain ⟨N₀, hRk⟩ := exists_forall_le_comp_add_add_one hR hψ 4
  have hΩ : window none ⊆ equivRealProdCLM.symm ⁻¹' truncation 4 :=
    subset_preimage_truncation_of_isOpen (isOpen_window none) fun z hz q ↦ (hz.2 q).le
  obtain ⟨φ₀, hφ₀, Z, -, -, hconc, hbd, v, -, hv, -⟩ := hcore (Ω := window none)
    (R := fun k ↦ R (ψ (k + N₀))) (u := fun k ↦ u (ψ (k + N₀))) (A := A) (isOpen_window none) hΩ
    (fun k ↦ hR2 _) hRk (fun k ↦ (hs _).contMDiff) (fun k ↦ (hs _).isComplexLinearMap)
    (fun k ↦ (hs _).integrable) (fun k ↦ (hs _).integrable_hamiltonianCurvature)
    (fun k ↦ (hs _).integral_le)
  refine ⟨fun n ↦ φ₀ n + N₀, fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀, ↑Z,
    fun z hz N hN ↦ ?_, fun y hy ↦ ?_, e ∘ v, hv⟩
  · -- On the core the energy densities of the pair of pants and the comparison family agree.
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    have hmeas : MeasurableSet (ball z ε ∩ window none) :=
      measurableSet_ball.inter (isOpen_window none).measurableSet
    filter_upwards [hconc z hz ε hε] with n hn
    rw [setIntegral_congr_fun hmeas fun y hy ↦
      (ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 _) (hRk _)
        (hΩ hy.2) _).symm] at hn
    exact TauCeti.MeasureTheory.ofReal_le_withDensity_of_le_setIntegral hmeas
      (inter_subset_right.trans (hΩ.trans (preimage_truncation_subset_thricePuncturedSphereReal 4)))
      (inter_subset_left.trans hεN) hn
  · -- Bounds on compact sets give bounds near every point of the core off `Z`.
    exact forall_exists_mem_nhds_eventually_forall_le_of_isCompact
      ((isOpen_window none).sdiff Z.finite_toSet.isClosed)
      (fun K hK hKO ↦ (hbd K hK hKO).imp fun _ hA ↦ .of_forall hA) y hy

/-- **All the windows, with one threshold.** There is a threshold `δ > 0` such that, for solutions
of the comparison family at parameters `Rₖ → ∞` of symplectic area at most `A`, every subsequence
has, on each window of `S`, a further subsequence along which the solutions read through `e`
converge off a set at each point of which the energy measure of every neighbourhood is eventually
at least `δ`, with the energy densities of the pair of pants eventually bounded near every other
point of the window. -/
private theorem exists_pos_forall_subseq_window (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e)  :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, IsCappedComparisonSolution H h₀ hJ (R k) A (u k)) →
      ∀ (i : Option (Puncture × ℕ × Bool)) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow ω H e δ R u ψ (window i) := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_subseq_window_none hω h₀ hJ hJp hJs hH hHs hB he he_inj
  choose δe hδe hend using fun p : Puncture × Bool ↦
    exists_pos_forall_subseq_window_some hω h₀ hJ hJp hJs hH hHs hB he he_inj p.1 p.2
  refine ⟨min δc (Finset.univ.inf' ⟨(.zero, false), Finset.mem_univ _⟩ δe),
    lt_min hδc ((Finset.lt_inf'_iff _).2 fun p _ ↦ hδe p),
    fun R u A hR hR2 hs i ψ hψ ↦ ?_⟩
  rcases i with _ | ⟨q, m, b⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hcore hR hR2 hs hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn, hb, v, hv⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hend (q, b) hR hR2 hs m hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦ (ENNReal.ofReal_le_ofReal
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (q, b))))).trans hn, hb, v,
      hv⟩

/-- **Compactness at the long-neck end of the capped comparison family on the whole pair of
pants.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`, let `J₀` be `ω`-compatible, let `J_q(t)` be period-one `ω`-tame
end structures which are `C²` on `ℝ × M`, and let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `uₖ` be `C³` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M`
solving the Floer equation of the comparison family `K_{Rₖ}`, `J_{Rₖ}`, with integrable energy
density and curvature term and symplectic area `∫ uₖ^* ω ≤ A`, at parameters `Rₖ → ∞`. Then
there are a subsequence `φ`, a finite set `Z` of the pair of pants `S = ℂ ∖ {0, 1}` with
`#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v`, continuous on `S \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities of the pair-of-pants perturbation, which are those of the solutions on
  every truncation `S_T` once `T ≤ R_{φ n} + 1`, are eventually bounded near every point of
  `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

As the necks of length `Rₖ - 1` stretch, the solutions restricted to the pair of pants converge on
the whole of it, not only on one compact window at a time; the energy that escapes along the necks
is not seen by `v`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- One threshold serves the core and the windows of every end.
  obtain ⟨δ, hδ, hwin⟩ := exists_pos_forall_subseq_window hω h₀ hJ hJp hJs hH hHs hB he he_inj
  refine ⟨δ, hδ, fun R u A hR hu hfl hint hcurv harea ↦ ?_⟩
  -- Discard the finitely many solutions with `Rₖ < 2`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hR.eventually_ge_atTop 2)
  set R' : ℕ → ℝ := fun k ↦ R (k + N₁)
  set u' : ℕ → ℝ × ℝ → M := fun k ↦ u (k + N₁)
  have hR' : Tendsto R' atTop atTop := hR.comp (tendsto_add_atTop_nat N₁)
  have hR2 (k : ℕ) : 2 ≤ R' k := hN₁ _ (Nat.le_add_left _ _)
  have hs (k : ℕ) : IsCappedComparisonSolution H h₀ hJ (R' k) A (u' k) :=
    ⟨hu _, hfl _, hint _, hcurv _, harea _⟩
  have hE (k : ℕ) := floerEnergyDensity_nonneg_and_setLIntegral_le hω h₀ hJ hH hHs hB
    (by linarith [hR2 k]) (hs k)
  -- Assemble the windows by the diagonal argument, for the energy measures of the comparison
  -- family on `S`.
  obtain ⟨φ, Z, g, hφ, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le isOpen_window
      (F := fun k ↦ e ∘ u' k) (G := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u' k))
      (μ := fun k ↦ (volume.restrict thricePuncturedSphereReal).withDensity fun y ↦
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R' k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R' k) (equivRealProdCLM.symm z) x Complex.I)
          (u' k) y))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hE k).2.2 _))
      fun i ψ hψ ↦ hwin hR' hR2 hs i hψ
  rw [iUnion_window] at hZ hbd hconv
  -- The limit is continuous, and it is read back in `M` through the embedding `e`.
  obtain ⟨v, hv, hev, hpt⟩ := hconv.exists_tendsto_of_comp he.continuous he_inj
    (.of_forall fun n ↦ (he.continuous.comp_continuousOn (hu _).continuous.continuousOn).mono
      sdiff_subset)
  refine ⟨fun n ↦ φ n + N₁, Z, v, fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N₁, hZ,
    (ENNReal.natCast_mul_ofReal_le_ofReal_iff (hE 0).2.1).1 hcard, fun z hz ε hε ↦ ?_, hbd, hv,
    hev, hpt⟩
  -- The energy measure of a disc is the energy over its part in `S`.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
    isOpen_thricePuncturedSphereReal.measurableSet (hint _).integrableOn (fun y _ ↦ (hE _).1 y) hn

end TauCeti.SmoothTwoForm.IsNondegenerate
