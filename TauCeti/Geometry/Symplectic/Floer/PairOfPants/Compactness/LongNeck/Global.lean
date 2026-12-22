/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion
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

It is a case of the theorem for Floer pairs of pants on exhausting truncations
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation` in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion`): on the truncation
`S_{Rₖ + 1}` the solutions are Floer pairs of pants of energy at most `A + 2 (B₀ + B₁ + B_∞)`, and
beyond the height `2` of each end `q` the pair-of-pants structure is the end structure `J_q(±t)`
(`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex_positiveEndChart`). On `S_{Rₖ + 1}` the
energy densities of the comparison family and of the pair of pants agree, so the energy
concentrating at a bubbling point is energy of the solutions of the comparison family.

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
/-- **A solution of the comparison family is a Floer pair of pants on the truncation
`S_{R + 1}`.** For `R ≥ 2`, a `C¹` solution `u` of the comparison family at `R`, with
integrable symplectic area density and area at most `A`, solves on a measurable subset `Ω` of
`S_{R + 1}` the Floer equation of the pair-of-pants perturbation for any structure `J'` agreeing on
`S` with the pair-of-pants structure; its energy density for the pair-of-pants data is integrable on
`Ω`, with integral at most `A + 2 (B₀ + B₁ + B_∞)`. -/
private theorem floer_pairOfPants_of_subset_truncation (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) {hJ : ∀ q t, ω.Tames (J q t)}
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J hJ
      ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt)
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
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation (R + 1)) :
    (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u) Ω ∧
    ∫ z in Ω,
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z ≤
          A + 2 * ∑ q, B q := by
  have hρ {z : ℝ × ℝ} (hz : z ∈ Ω) :=
    ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (H := H) hR le_rfl
      (hΩT hz) u
  -- A solution of finite area has finite energy.
  have hint := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu).2 hA
  refine ⟨fun z hz ↦ ?_, hint.integrableOn.congr_fun (fun z hz ↦ hρ hz) hΩ, ?_⟩
  · -- On `S_{R + 1}` the pair-of-pants structure is the capped structure of neck length `R + 1`.
    rw [hJ' z (preimage_truncation_subset_thricePuncturedSphereReal _ (hΩT hz)),
      h₀.pairOfPantsAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ
        (mem_preimage.1 (hΩT hz))]
    exact ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation h₀ hR
      le_rfl (hΩT hz) (hfl z)
  · -- The energy identity of the family bounds the energy over `Ω`.
    rw [setIntegral_congr_fun hΩ fun z hz ↦ (hρ hz).symm]
    exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs hB
      (by linarith) hu
      (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
      hfl hA harea _

omit [I.Boundaryless] [CompactSpace M] in
/-- **The exhaustion data on the pair of pants.** Let `uₖ` be `C¹` solutions of the comparison
family at `Rₖ ≥ 2`, with `Rₖ → ∞`, integrable symplectic area densities and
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
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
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
  obtain ⟨J', hJ', hJ'C, hJ't⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ hJp hJs
  -- The interiors `Uₖ` of the truncations `S_{Rₖ + 1}` exhaust `S`, and on `Uₖ` the solutions
  -- are Floer pairs of pants.
  have hsol (k : ℕ) := floer_pairOfPants_of_subset_truncation hω h₀ hJ' hH hHs hB (hR2 k) (hu k)
    (hfl k) (hA k) (harea k)
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).measurableSet
    (preimage_mono interior_subset)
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
`Rₖ ≥ 2` and `Rₖ → ∞`, integrable symplectic area density and area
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
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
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
      hR2 hR (fun k ↦ (hu k).of_le (by norm_num)) hfl hA harea
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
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
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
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
      hR2 hR (fun k ↦ (hu k).of_le (by norm_cast)) hfl hA harea
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_cast))).2 (hA k)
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

/-- **Compactness at the long-neck end of the capped comparison family on the whole pair of
pants.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`, let `J₀` be `ω`-compatible, let `J_q(t)` be period-one `ω`-tame
end structures which are `C²` on `ℝ × M`, and let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `uₖ` be `C³` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M`
solving the Floer equation of the comparison family `K_{Rₖ}`, `J_{Rₖ}`, with integrable symplectic
area density and area `∫ uₖ^* ω ≤ A`, at parameters `Rₖ → ∞`. Then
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
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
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
  -- The pair-of-pants structure, extended to the plane chart, is the end structure `J_q(±t)`
  -- beyond the height `2` of each end.
  obtain ⟨J', hJ', hJ'C, hJ't⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ hJp hJs
  have hJend (q : Puncture) (ζ : ℝ × ℝ) (hζ : 2 ≤ ζ.1) :
      J' (positiveEndChart q ζ) = (J q (q.endSign * ζ.2)).almostComplexStructureAt := by
    have hζS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (two_pos.trans_le hζ)
    rw [hJ' _ hζS, h₀.pairOfPantsAlmostComplex_positiveEndChart J hJ (hJp q) hζ hζS]
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation
      hH hHs hJ'C hJ't hJ hJp hJs hJend he he_inj
  refine ⟨δ, hδ, fun R u A hR hu hfl hA harea ↦ ?_⟩
  -- Discard the finitely many solutions with `Rₖ < 2`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hR.eventually_ge_atTop 2)
  have hR2 (k : ℕ) : 2 ≤ R (k + N₁) := hN₁ _ (Nat.le_add_left _ _)
  -- On the truncation `S_{Rₖ + 1}` the solutions are Floer pairs of pants, of energy at most
  -- `A + 2 (B₀ + B₁ + B_∞)` there.
  have hTm (k : ℕ) := (isCompact_preimage_truncation (R (k + N₁) + 1)).isClosed.measurableSet
  have hk (k : ℕ) := floer_pairOfPants_of_subset_truncation hω h₀ hJ' hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hR2 k) ((hu _).of_le (by norm_num)) (hfl _) (hA _)
    (harea _) (hTm k) subset_rfl
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ :=
    hconv (T := fun k ↦ R (k + N₁) + 1) (u := fun k ↦ u (k + N₁))
      (tendsto_atTop_add_const_right _ 1 (hR.comp (tendsto_add_atTop_nat N₁)))
      (fun k ↦ (hu _).contMDiffOn) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2)
  refine ⟨fun n ↦ φ n + N₁, Z, v, fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N₁, hZ, hcard,
    fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- The energy of the pair of pants over the part of a disc in the truncation is energy of the
  -- comparison family over its part in `S`, where the energy density of the family is integrable
  -- and nonnegative.
  filter_upwards [hconc z hz ε hε] with n hn
  refine hn.trans (Eq.trans_le (setIntegral_congr_fun (measurableSet_ball.inter (hTm _))
    fun y hy ↦ ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 _) le_rfl
      hy.2 _).symm (setIntegral_mono_set ?_ (.of_forall fun y ↦ floerEnergyDensity_nonneg hω
        (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl _ y))
        (inter_subset_inter_right _
          (preimage_truncation_subset_thricePuncturedSphereReal _)).eventuallySubset))
  exact ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) _ ((hu _).of_le (by norm_num))).2 (hA _)).integrableOn

end TauCeti.SmoothTwoForm.IsNondegenerate
