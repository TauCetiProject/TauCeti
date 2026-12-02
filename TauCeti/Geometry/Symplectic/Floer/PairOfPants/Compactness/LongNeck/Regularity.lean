/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limits at the long-neck end of the capped comparison family are Floer solutions

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants and three PSS planes. In a closed manifold `M`, solutions of bounded symplectic area
for parameters `Rₖ ≥ 2` have a subsequence converging off finitely many bubbling points on a
compact window of the pair of pants, and, read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` by the neck lengths, on a
compact window of the cap of each PSS plane
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_longNeck`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`).

This file proves that for smooth solutions these limits are Floer solutions of the limit data and
that the convergence holds in `C¹`: the derivatives of the coordinate expressions in every chart of
`M` converge locally uniformly off the bubbling points.

* **The pair of pants.** On the truncation `S_T`, once `T ≤ Rₖ + 1`, the solutions solve the Floer
  equation of the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation H`, for the
  capped structure of neck length `T`, which is the pair-of-pants structure there (in the namespace
  `TauCeti.SmoothTwoForm`,
  `isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation`). These data do
  not depend on `Rₖ`, so the limit `v` is a `C¹` Floer pair of pants for them off the bubbling
  points: this is
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_truncation`
* **The caps of the PSS planes.** Beyond the neck at `q`, the translated solutions `uₖ ∘ χ_{q,k}`
  solve the Floer equation of the datum `TauCeti.Floer.cappedPerturbation 1 0 H` with no neck and
  the capped structure with no neck (in the namespace `TauCeti.SmoothTwoForm`,
  `isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift`), again independent of `Rₖ`, so the
  limit is a `C¹` solution of these data off the bubbling points:
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endShift_subseq_off_finset_cappedComparison`.
* **The long-neck end.** Along a single subsequence, both hold on the pair of pants and on the caps
  of all three PSS planes:
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_longNeck`.

These three are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. In each case the
compactness theorem supplies uniform bounds on the energy densities on compact sets off the
bubbling points, and the elliptic `C¹` convergence theorem for fixed data applies (in the namespace
`TauCeti.SmoothTwoForm`,
`IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn`), with the
Hamiltonian vector fields and the structures `C²` in every chart of `M` (in the same namespace,
`Compatible.contDiffOn_almostComplexInChartAt_cappedAlmostComplex`).

The cylindrical ends of the PSS planes below their caps, the bubbles at the bubbling points, the
Floer cylinders that break off along the three necks and the pole `∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points), Section 12.1 (the PSS isomorphism) and Appendix B (elliptic
  regularity).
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

/-- **Solutions of the comparison family in a closed manifold converge in `C¹` on the pair of
pants, uniformly along the long necks.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation`,
on a compact window `D` of the truncation `S_T` of the pair of pants, there is a threshold
`δ > 0` with the following property. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of
the three-pole sphere into `M` solving the Floer equation of the comparison family at parameters
`Rₖ ≥ 2` with `T ≤ Rₖ + 1`, with integrable energy density and curvature term, and symplectic
area `∫ uₖ^* ω ≤ A`, and let `Ω ⊆ D` be open. Then there are a subsequence `φ`, a finite set
`Z ⊆ Ω` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the pair-of-pants
  perturbation;
* the energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* `v` is `C¹` on `Ω \ Z`, and the solutions converge to `v` on `Ω \ Z`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `Ω \ Z` at which `v` lies in the source of the chart at `α`;
* `v` solves on `Ω \ Z` the Floer equation of the pair-of-pants perturbation
  `TauCeti.Floer.pairOfPantsPerturbation H` for the capped structure with neck length `T`, which
  is the pair-of-pants structure on `S_T`.

The parameters `Rₖ` need not be bounded. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_truncation
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I)
        x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω →
      Ω ⊆ D → (∀ k, 2 ≤ R k) → (∀ k, T ≤ R k + 1) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          ∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v y))
            (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation
      hω h₀ hJ hJp hJs hH hHs hB T hD hDT he he_inj hc hJc hLs hLt
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩD hR2 hRT hu hfl hint hcurv harea ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h0 hΩ hΩD hR2 hRT (fun k ↦ (hu k).of_le (by norm_cast)) hfl hint hcurv harea
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    hΩD.trans (hDT.trans (preimage_truncation_subset_thricePuncturedSphereReal T))
  -- On `S` the components of the pair-of-pants perturbation are `C³` jointly in the domain and
  -- target points, so their Hamiltonian vector fields are `C²` in every chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (fun z hz x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w).of_le
      (by norm_num)) α
  -- Off the bubbling points the energy densities are bounded on compact sets, and on `S_T` the
  -- solutions solve the Floer equation of the pair-of-pants data, which do not depend on `Rₖ`.
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (hΩ.sdiff Z.finite_toSet.isClosed) isCompact_univ
    (fun α _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T α).mono
      (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
    (fun α _ ↦ ((hX 1 α).mono (prod_mono (sdiff_subset.trans hΩS) subset_rfl)).of_le one_le_two)
    (fun α _ ↦ ((hX Complex.I α).mono (prod_mono (sdiff_subset.trans hΩS) subset_rfl)).of_le
      one_le_two)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x)
    (fun n ↦ (hu (φ n)).contMDiffOn) (fun _ ↦ mapsTo_univ _ _)
    (fun n z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation
      h₀ (hR2 (φ n)) (hRT (φ n)) (hDT (hΩD hz.1)) (hfl (φ n) z))
    hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The translated solutions in a closed manifold converge in `C¹` on the caps of the PSS
planes, uniformly along the long necks.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_cappedComparison`, for
an end `q` and a compact window `D` of the plane, there is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M`
solving the Floer equation of the comparison family at parameters `Rₖ ≥ 2`, with integrable energy
density and curvature term, and symplectic area `∫ uₖ^* ω ≤ A`, and read them beyond the necks
through the translations `χₖ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)`. Let
`Ω ⊆ D` be open, made of points that are the center `c_q` of the end `q`, its pole for an input
end, or have signed longitudinal coordinate at least `2` on it. Then there are a subsequence `φ`, a
finite set `Z ⊆ Ω` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy of `u_{φ n} ∘ χ_{φ n}` at least `δ`
  for the datum with no neck;
* these energy densities are uniformly bounded on every compact subset of `Ω \ Z`;
* `v` is `C¹` on `Ω \ Z`, and the maps `u_{φ n} ∘ χ_{φ n}` converge to `v` on `Ω \ Z`, locally
  uniformly after applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n} ∘ χ_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally
  uniformly on the open set of points of `Ω \ Z` at which `v` lies in the source of the chart at
  `α`;
* `v` solves on `Ω \ Z` the Floer equation of the datum `TauCeti.Floer.cappedPerturbation 1 0 H`
  with no neck, for the capped structure with no neck.

The parameters `Rₖ` need not be bounded. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endShift_subseq_off_finset_cappedComparison
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (q : Puncture) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v) atTop
            (Ω \ ↑Z) ∧
          (∀ z ∈ Ω \ ↑Z,
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          ∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v y))
            (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_cappedComparison
      hω h₀ hJ hJp hJs hH hHs hB q hD he he_inj hc hJc hLs hLt
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩD hΩq hR2 hu hfl hint hcurv harea ↦ ?_⟩
  obtain ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hv, hconv, hpt⟩ :=
    h0 hΩ hΩD hΩq hR2 (fun k ↦ (hu k).of_le (by norm_cast)) hfl hint hcurv harea
  -- The datum with no neck is smooth on the whole plane, so its Hamiltonian vector fields are
  -- `C²` in every chart.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (U := (univ : Set (ℝ × ℝ)))
    (fun _ _ _ ↦ (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt) α
  -- Off the bubbling points the energy densities are bounded on compact sets, and the translated
  -- solutions solve the Floer equation of the data with no neck, which do not depend on `Rₖ`.
  obtain ⟨hvC1, hdconv, hvfl⟩ := hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (hΩ.sdiff Z.finite_toSet.isClosed) isCompact_univ
    (fun α _ ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 0 α).mono
      (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
    (fun α _ ↦ ((hX 1 α).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
    (fun α _ ↦ ((hX Complex.I α).mono (prod_mono (subset_univ _) subset_rfl)).of_le one_le_two)
    (fun x _ ↦ (he x).continuousAt.continuousWithinAt) he_inj.injOn
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x)
    (fun n ↦ ((hu (φ n)).comp (q.contDiff_realChart_endShift (R (φ n) - 1)).contMDiff).contMDiffOn)
    (fun _ ↦ mapsTo_univ _ _)
    (fun n w hw ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH
      (fun r ↦ (hHs r).of_le (by norm_num)) (hR2 (φ n)) (hΩq w hw.1)
      ((hu (φ n)).mdifferentiable (by simp) _) (hfl (φ n) _))
    hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, Z, hZ, hcard, hconc, hbd, v, hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **The limits at the long-neck end of the capped comparison family in a closed manifold are
Floer solutions.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_longNeck`,
with a compact window `D₀` of the truncation `S_T` of the pair of pants and compact windows `D_q`
of the plane for the three PSS planes, there is a threshold `δ > 0` with the following property.
Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving
the Floer equation of the comparison family at parameters `Rₖ ≥ 2` with `T ≤ Rₖ + 1`, with
integrable energy density and curvature term, and symplectic area `∫ uₖ^* ω ≤ A`. Let `Ω ⊆ D₀`
be open, and for each end `q` let `Ω'_q ⊆ D_q` be open, made of points that are the center `c_q`
of the end `q`, its pole for an input end, or have signed longitudinal coordinate at least `2` on
it. Then along a single subsequence `φ`:

* the maps `u_{φ n}` converge in `C¹` on `Ω` off a finite set `Z` to a map `v`, which solves there
  the Floer equation of the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation H`
  for the capped structure with neck length `T`, the pair-of-pants structure on `S_T`, and every
  disc about a point of `Z` eventually carries energy at least `δ` for these data;
* for each end `q`, the translated maps `u_{φ n} ∘ χ_{q, φ n}`, for the translations
  `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)`, converge in `C¹` on
  `Ω'_q` off a finite set `Z'_q` to a map `v'_q`, which solves there the Floer equation of the
  datum `TauCeti.Floer.cappedPerturbation 1 0 H` with no neck, for the capped structure with no
  neck, and every disc about a point of `Z'_q` eventually carries energy of the translated maps at
  least `δ` for these data.

Here `#Z * δ` and every `#Z'_q * δ` are at most `A + 2 (B₀ + B₁ + B_∞)`, the limits are `C¹` off
the bubbling points, and convergence in `C¹` means: locally uniformly after applying `e`, pointwise
in `M`, and with the derivatives of the coordinate expressions in the chart at every `α ∈ M`
converging locally uniformly where the limit lies in the source of the chart. For `Rₖ → ∞` the
capped sphere breaks into the pair of pants and the three PSS planes, and the limits are Floer
solutions on each piece off finitely many bubbling points; on each plane this covers only the cap,
not the cylindrical end below it. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_longNeck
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
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) →
      (∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, T ≤ R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
        (v' : Puncture → ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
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
        ∀ q, ↑(Z' q) ⊆ Ω' q ∧ (Z' q).card * δ ≤ A + 2 * ∑ q, B q ∧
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
          ∀ y ∈ Ω' q \ ↑(Z' q), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v' q y))
            (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y).toLinearMap := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_cappedComparison_truncation
      hω h₀ hJ hJp hJs hH hHs hB T hD₀ hD₀T he he_inj hc hJcT hLsT hLtT
  choose δp hδp hplane using fun q ↦
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_endShift_subseq_off_finset_cappedComparison
      hω h₀ hJ hJp hJs hH hHs hB q (hD q) he he_inj hc (hJc q) (hLs q) (hLt q)
  set δ := min δc (min (δp .zero) (min (δp .one) (δp .inf)))
  refine ⟨δ, lt_min hδc (lt_min (hδp _) (lt_min (hδp _) (hδp _))),
    fun Ω Ω' R u A hΩ hΩT hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hint hcurv harea ↦ ?_⟩
  have hcard {δ' : ℝ} (hδ' : δ ≤ δ') {Z₀ : Finset (ℝ × ℝ)} (h : Z₀.card * δ' ≤ A + 2 * ∑ q, B q) :
      Z₀.card * δ ≤ A + 2 * ∑ q, B q :=
    (mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg _)).trans h
  -- `C¹` convergence on the pair of pants, then on the caps of the three PSS planes along further
  -- subsequences.
  obtain ⟨φ₀, hφ₀, Z, hZ, hZE, hconc, -, v, hvC, hv, hvp, hvd, hvfl⟩ :=
    hcore hΩ hΩT hR2 hRT hu hfl hint hcurv harea
  obtain ⟨φ₁, hφ₁, Z₀, hZ₀, hZ₀E, hconc₀, -, v₀, hv₀C, hv₀, hv₀p, hv₀d, hv₀fl⟩ :=
    hplane .zero (hΩ' .zero) (hΩ'D .zero) (hΩ'q .zero) (fun k ↦ hR2 (φ₀ k))
      (fun k ↦ hu (φ₀ k)) (fun k ↦ hfl (φ₀ k)) (fun k ↦ hint (φ₀ k)) (fun k ↦ hcurv (φ₀ k))
      (fun k ↦ harea (φ₀ k))
  obtain ⟨φ₂, hφ₂, Z₁, hZ₁, hZ₁E, hconc₁, -, v₁, hv₁C, hv₁, hv₁p, hv₁d, hv₁fl⟩ :=
    hplane .one (hΩ' .one) (hΩ'D .one) (hΩ'q .one) (fun k ↦ hR2 (φ₀ (φ₁ k)))
      (fun k ↦ hu (φ₀ (φ₁ k))) (fun k ↦ hfl (φ₀ (φ₁ k))) (fun k ↦ hint (φ₀ (φ₁ k)))
      (fun k ↦ hcurv (φ₀ (φ₁ k))) (fun k ↦ harea (φ₀ (φ₁ k)))
  obtain ⟨φ₃, hφ₃, Z₂, hZ₂, hZ₂E, hconc₂, -, v₂, hv₂C, hv₂, hv₂p, hv₂d, hv₂fl⟩ :=
    hplane .inf (hΩ' .inf) (hΩ'D .inf) (hΩ'q .inf) (fun k ↦ hR2 (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ hu (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ hfl (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ hint (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ hcurv (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ harea (φ₀ (φ₁ (φ₂ k))))
  have h₁₂₃ := (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop
  have h₂₃ := (hφ₂.comp hφ₃).tendsto_atTop
  have hδ₀ : δ ≤ δp .zero := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁ : δ ≤ δp .one := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂ : δ ≤ δp .inf := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃, Z, fun q ↦ match q with | .zero => Z₀ | .one => Z₁ | .inf => Z₂, v,
    fun q ↦ match q with | .zero => v₀ | .one => v₁ | .inf => v₂,
    hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃)), hZ, hcard (min_le_left _ _) hZE,
    fun z hz ε hε ↦ (h₁₂₃.eventually (hconc z hz ε hε)).mono fun _ hn ↦ (min_le_left _ _).trans hn,
    hvC, (hv.comp_tendsto h₁₂₃ :), fun z hz ↦ (hvp z hz).comp h₁₂₃,
    fun α ↦ ((hvd α).comp_tendsto h₁₂₃ :), hvfl, ?_⟩
  rintro (_ | _ | _)
  · exact ⟨hZ₀, hcard hδ₀ hZ₀E,
      fun z hz ε hε ↦ (h₂₃.eventually (hconc₀ z hz ε hε)).mono fun _ hn ↦ hδ₀.trans hn, hv₀C,
      (hv₀.comp_tendsto h₂₃ :), fun z hz ↦ (hv₀p z hz).comp h₂₃,
      fun α ↦ ((hv₀d α).comp_tendsto h₂₃ :), hv₀fl⟩
  · exact ⟨hZ₁, hcard hδ₁ hZ₁E,
      fun z hz ε hε ↦ (hφ₃.tendsto_atTop.eventually (hconc₁ z hz ε hε)).mono fun _ hn ↦
        hδ₁.trans hn,
      hv₁C, (hv₁.comp_tendsto hφ₃.tendsto_atTop :),
      fun z hz ↦ (hv₁p z hz).comp hφ₃.tendsto_atTop,
      fun α ↦ ((hv₁d α).comp_tendsto hφ₃.tendsto_atTop :), hv₁fl⟩
  · exact ⟨hZ₂, hcard hδ₂ hZ₂E, fun z hz ε hε ↦ (hconc₂ z hz ε hε).mono fun _ hn ↦ hδ₂.trans hn,
      hv₂C, hv₂, hv₂p, hv₂d, hv₂fl⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
