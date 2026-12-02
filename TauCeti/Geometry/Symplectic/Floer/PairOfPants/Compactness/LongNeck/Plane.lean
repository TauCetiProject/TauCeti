/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral

/-!
# Compactness on the PSS plane pieces at the long-neck end in a closed manifold

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`. Its one-parameter family of Floer data is
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` with the almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For `R ≥ 2`
there are necks of length `R - 1` along the three ends, and as `R → ∞` the sphere breaks into the
pair of pants and three PSS planes. In a closed manifold,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed` proves interior
compactness at this end on the truncations of the pair of pants and on the caps of the PSS planes,
read through the translations by the neck length. On the cylindrical end of each PSS plane below
its cap these translated data still depend on `R`, and that file does not cover it. This file
covers the PSS plane pieces including their cylindrical ends, in coordinates in which the limit
data do not depend on `R`.

Read the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), translated
by `R + 3`, the neck length `R - 1` plus `4`: `ψ_R(z) = φ'_q(z + (R + 3, 0))`. At the points
`z = (s, t)` with `s + R - 1 ≥ -2`, which for large `R` exhaust the plane of end coordinates:

* **The data.** The comparison datum `K_R` pulls back along `ψ_R` to the perturbation
  `β(-s - 1) H'_q(t) dt` of the negative PSS plane with Hamiltonian
  `H'_q = TauCeti.Floer.positiveEndHamiltonian H q` in its end coordinates
  (`TauCeti.Floer.PSSPlane.endComponent`), by
  `TauCeti.Floer.perturbationPullback_positiveEndChart_add_cappedPerturbation`. The structure
  `J_R` at `ψ_R(z)` is the negative plane structure
  `TauCeti.SmoothTwoForm.Compatible.negativePlaneAlmostComplex` of the end family
  `t ↦ J_q(±t)` at the point with coordinates `z` of the end at `∞`
  (`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex_positiveEndChart_add`). Neither
  depends on `R`.
* **The Floer equation.** Since `ψ_R` is holomorphic, `u ∘ ψ_R` solves the Floer equation of
  these plane data wherever `u` solves that of the comparison family
  (`isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison` in the
  namespace `TauCeti.SmoothTwoForm`).
* **The energy.** The energy density of `u ∘ ψ_R` is the Jacobian of `ψ_R` times that of `u`
  (`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart_add_cappedComparison`), so
  on a band `ℝ × [t₀, t₀ + 1)`, where `ψ_R` is injective, the energy of `u ∘ ψ_R` over a region is
  the energy of `u` over its image
  (`integral_floerEnergyDensity_image_positiveEndChart_add_cappedComparison` in the namespace
  `TauCeti.SmoothTwoForm`). The energy identity of the family bounds it by `A + 2 (B₀ + B₁ + B_∞)`
  for solutions of symplectic area at most `A` and `|H_q| ≤ B_q`, uniformly in `R`.

Compactness in a closed manifold
(`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in the
namespace `TauCeti.SmoothTwoForm`) applies to the fixed plane data on every compact window `D` of
the end coordinates, since the plane datum and the plane structure are smooth on the whole plane
of end coordinates
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_negative_endComponent` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). With the three facts above it applies to the
translated solutions, with a threshold depending only on `D` and the data
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_plane` in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The parameters `Rₖ` need not tend to
infinity, but every point of a window must satisfy `s + Rₖ - 1 ≥ -2`; as `Rₖ → ∞` this holds on
any fixed window after discarding finitely many terms. This is the closed-manifold counterpart of
`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedPerturbation_plane` in the
namespace `TauCeti.SymplecticForm`, for a vector space target. The pole of each plane is not a
point of its end coordinates. The poles of the planes at the input ends `0` and `1` lie in the caps
treated in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`. The pole
`∞` of the output plane, the assembly of the windows into a limit on the whole of each plane, the
bubbles at the bubbling points and the Floer cylinders breaking off along the necks are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 12.1 (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {H : Puncture → ℝ → M → ℝ} {q : Puncture} {R : ℝ}

/-- **The comparison structures on the PSS plane pieces.** For `R ≥ 2` and an end `q` whose end
structures have period one, at the image of `z = (s, t)` under the positive end chart translated by
`R + 3`, with `s + R - 1 ≥ -2`, the comparison structure `J_R` is the negative plane structure of
the end family `t ↦ J_q(±t)` at the point with coordinates `z` of the end at `∞`. It does not
depend on `R`. -/
theorem Compatible.cappedComparisonAlmostComplex_positiveEndChart_add {ω : SmoothTwoForm I M}
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : Periodic (J q) 1) (hR : 2 ≤ R) {z : ℝ × ℝ} (hz : -2 ≤ z.1 + (R - 1)) :
    h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm (positiveEndChart q (z + (R + 3, 0)))) =
      h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
        (inf.cylindricalEndLift (equivRealProdCLM.symm z)) := by
  have hc : equivRealProdCLM.symm (z + (R + 3, 0)) = equivRealProdCLM.symm z + ↑(R - 1 + 4) := by
    apply Complex.ext
    · simp only [map_add, Complex.add_re, Complex.equivRealProdCLM_symm_apply_re, Complex.ofReal_re]
      ring
    · simp
  rw [h₀.cappedComparisonAlmostComplex_of_two_le J hJ hR, positiveEndChart_eq_realChart,
    TauCeti.Complex.equivRealProdCLM_symm_realChart, hc]
  exact h₀.cappedAlmostComplex_cylindricalEndLift_endSign_mul_add J hJ hJp le_rfl
    (by simpa using hz)

omit [FiniteDimensional ℝ E] in
/-- On the PSS plane piece of the end `q`, the perturbed derivative of a map `v` for the pullback
of the comparison datum `K_R` along the positive end chart translated by `R + 3` is its perturbed
derivative for the datum of the negative PSS plane with Hamiltonian `H'_q` in its end coordinates
(`TauCeti.Floer.perturbationPullback_positiveEndChart_add_cappedPerturbation`). -/
private theorem perturbedMFDeriv_perturbationPullback_positiveEndChart_add (ω : SmoothTwoForm I M)
    (hH : Periodic (H q) 1) (hR : 2 ≤ R) {z : ℝ × ℝ} (hz : -2 ≤ z.1 + (R - 1))
    (v : ℝ × ℝ → M) :
    ω.perturbedMFDeriv
        (perturbationPullback (fun z ↦ positiveEndChart q (z + (R + 3, 0)))
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineReal)
        (perturbationPullback (fun z ↦ positiveEndChart q (z + (R + 3, 0)))
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineImag) v z =
      ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
        (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v z := by
  have hL : R + 3 = R - 1 + 4 := by ring
  rw [cappedComparisonPerturbation_of_two_le H hR, hL]
  exact ω.perturbedMFDeriv_congr_perturbation v
    (funext fun x ↦ by rw [perturbationPullback_positiveEndChart_add_cappedPerturbation hH hz,
      equivRealProdCLM_symm_stdComplexLineReal, one_mul])
    (funext fun x ↦ by rw [perturbationPullback_positiveEndChart_add_cappedPerturbation hH hz,
      equivRealProdCLM_symm_stdComplexLineImag, one_mul])

/-- **The Floer equation on the PSS plane pieces.** For `R ≥ 2`, let `ψ_R` be the positive end
chart of `q` translated by `R + 3`. At a point `z = (s, t)` with `s + R - 1 ≥ -2`, if
`u : ℝ × ℝ → M` solves the Floer equation of the comparison family at `ψ_R(z)`, then `u ∘ ψ_R`
solves at `z` the Floer equation of the negative PSS plane with Hamiltonian
`H'_q = positiveEndHamiltonian H q`, read in its end coordinates, for the negative plane structure
of the end family `t ↦ J_q(±t)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison
    (ω : SmoothTwoForm I M) {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
    (hJp : Periodic (J q) 1) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hR : 2 ≤ R)
    {z : ℝ × ℝ} (hz : -2 ≤ z.1 + (R - 1)) {u : ℝ × ℝ → M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (R + 3, 0))))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm (positiveEndChart q (z + (R + 3, 0))))).almostComplexStructureAt
          (u (positiveEndChart q (z + (R + 3, 0)))))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q (z + (R + 3, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt
          (u (positiveEndChart q (z + (R + 3, 0)))))
      (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
        (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
        (fun z ↦ u (positiveEndChart q (z + (R + 3, 0)))) z).toLinearMap := by
  rw [h₀.cappedComparisonAlmostComplex_positiveEndChart_add hJ hJp hR hz] at h
  have hψ := hasFDerivAt_positiveEndChart_add q (R + 3, 0) z
  have hK := mdifferentiable_cappedComparisonPerturbation_target hH hHs R
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback hψ.differentiableAt hu
    ((hK _ 1).mdifferentiableAt) ((hK _ Complex.I).mdifferentiableAt)
    (by rw [hψ.fderiv]; exact isComplexLinearMap_fderiv_positiveEndChart q _) h
  rwa [ω.perturbedMFDeriv_perturbationPullback_positiveEndChart_add (hH q) hR hz] at h'

omit [FiniteDimensional ℝ E] in
/-- **The energy density on the PSS plane pieces.** For `R ≥ 2`, let `ψ_R` be the positive end
chart of `q` translated by `R + 3`. At a point `z = (s, t)` with `s + R - 1 ≥ -2`, the energy
density of `u ∘ ψ_R` for the datum of the negative PSS plane with Hamiltonian `H'_q` in its end
coordinates is the Jacobian determinant of `ψ_R` at `z` times the energy density of
`u : ℝ × ℝ → M` for the comparison datum `K_R` at `ψ_R(z)`. -/
theorem floerEnergyDensity_comp_positiveEndChart_add_cappedComparison (ω : SmoothTwoForm I M)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hR : 2 ≤ R)
    {z : ℝ × ℝ} (hz : -2 ≤ z.1 + (R - 1)) {u : ℝ × ℝ → M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (R + 3, 0)))) :
    ω.floerEnergyDensity (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
        (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
        (fun z ↦ u (positiveEndChart q (z + (R + 3, 0)))) z =
      (fderiv ℝ (positiveEndChart q) (z + (R + 3, 0))).det * ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q (z + (R + 3, 0))) := by
  have hψ := hasFDerivAt_positiveEndChart_add q (R + 3, 0) z
  have hK := mdifferentiable_cappedComparisonPerturbation_target hH hHs R
  have h := ω.floerEnergyDensity_perturbationPullback
    (Ks := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
    hψ.differentiableAt hu ((hK _ 1).mdifferentiableAt) ((hK _ Complex.I).mdifferentiableAt)
  rwa [floerEnergyDensity_def,
    ω.perturbedMFDeriv_perturbationPullback_positiveEndChart_add (hH q) hR hz,
    ← floerEnergyDensity_def, hψ.fderiv] at h

omit [FiniteDimensional ℝ E] in
/-- **The energy on the PSS plane pieces.** For `R ≥ 2`, let `ψ_R` be the positive end chart of `q`
translated by `R + 3`. On a measurable subset `Ω` of a band `ℝ × [t₀, t₀ + 1)` of angular width
one, with `s + R - 1 ≥ -2` at its points `(s, t)`, the energy of a map `u : ℝ × ℝ → M` for the
comparison datum `K_R` over `ψ_R(Ω)` is the energy of `u ∘ ψ_R` over `Ω` for the datum of the
negative PSS plane with Hamiltonian `H'_q` in its end coordinates. -/
theorem integral_floerEnergyDensity_image_positiveEndChart_add_cappedComparison
    (ω : SmoothTwoForm I M) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hR : 2 ≤ R)
    {Ω : Set (ℝ × ℝ)} {t₀ : ℝ} (hΩm : MeasurableSet Ω) (hΩb : Ω ⊆ univ ×ˢ Ico t₀ (t₀ + 1))
    (hΩR : ∀ z ∈ Ω, -2 ≤ z.1 + (R - 1)) {u : ℝ × ℝ → M}
    (hu : ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (R + 3, 0)))) :
    ∫ y in (fun z ↦ positiveEndChart q (z + (R + 3, 0))) '' Ω, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u y =
      ∫ z in Ω, ω.floerEnergyDensity
        (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
        (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
        (fun z ↦ u (positiveEndChart q (z + (R + 3, 0)))) z :=
  integral_image_eq_integral_of_eq_abs_det_smul hΩm
    ((injOn_positiveEndChart_add q (R + 3) t₀).mono hΩb)
    (fun z _ ↦ (hasFDerivAt_positiveEndChart_add q _ z).differentiableAt)
    fun z hz ↦ by
      rw [(hasFDerivAt_positiveEndChart_add q _ z).fderiv,
        abs_of_pos (det_fderiv_positiveEndChart_pos q _), smul_eq_mul]
      exact ω.floerEnergyDensity_comp_positiveEndChart_add_cappedComparison hH hHs hR (hΩR z hz)
        (hu z hz)

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The Hamiltonian vector fields of the components of the negative PSS plane datum of a period-one
`C³` Hamiltonian `Hq`, in its end coordinates, are `C²` in the charts of `M` over the whole plane
of end coordinates. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_negative_endComponent
    (hω : ω.IsNondegenerate) {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hq)) (v : ℂ) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (PSSPlane.negative.endComponent Hq v))
      (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt
    (fun _ _ _ ↦ (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHqs v).contMDiffAt) α

/-- **Compactness for the negative PSS plane in its end coordinates, in a closed manifold.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `Hq` be a
period-one `C³` Hamiltonian and let `Jq(t)` be period-one `ω`-tame structures which are `C²` on
`ℝ × M`. Fix a compact window `D ⊆ ℝ × ℝ` of the end coordinates `z` of the end at `∞` and an
injective differentiable `e : M → F`. On `D` let the negative plane structure of `Jq` be uniformly
tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and let the pushforward through
`e` of the Hamiltonian vector field of the `dt` component `β(-s - 1) Hq(t)` of the negative PSS
plane datum be at most `L`. There is a threshold `δ > 0` with the following property. Let `wₖ` be
`C³` solutions, on an open set `Ω ⊆ D`, of the Floer equation of the negative PSS plane datum of
`Hq` in its end coordinates for the negative plane structure of `Jq`, with integrable energy
densities and energy at most `E₀` over `Ω`. Then there are a subsequence `φ` and a finite set
`Z ⊆ Ω` with `#Z * δ ≤ E₀` such that, along `φ`, every disc about a point of `Z` eventually carries
energy at least `δ`, the energy densities are uniformly bounded on every compact subset of
`Ω \ Z`, and the `w_{φ n}` converge on `Ω \ Z` to a continuous map `v`, locally uniformly after
applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_negative_endComponent
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJq : ∀ t, ω.Tames (Jq t)) (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hq)) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt x v))
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (PSSPlane.negative.endComponent Hq Complex.I z) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃w : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (w k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.negativePlaneAlmostComplex Jq hJq
          (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt (w k z))
        (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) (w k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
        (PSSPlane.negative.endComponent Hq Complex.I) (w k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
        (PSSPlane.negative.endComponent Hq Complex.I) (w k) z ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
          (w (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
          (w (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) z) atTop (𝓝 (v z)) := by
  -- The plane structure is smooth on the whole plane of end coordinates.
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ) 2
      (fun p : (ℝ × ℝ) × M ↦ inf.cylindricalEndLift (equivRealProdCLM.symm p.1)) :=
    ((((inf.contDiff_cylindricalEndLift 2).restrict_scalars ℝ).comp
      equivRealProdCLM.symm.contDiff).contMDiff).comp contMDiff_fst
  -- The `ds` component of the plane datum vanishes, so its Hamiltonian vector field does.
  have hLs (z : ℝ × ℝ) (hz : z ∈ D) (x : M) : ‖mvfderiv I e x
      (ω.hamiltonianVectorField (PSSPlane.negative.endComponent Hq 1 z) x)‖ ≤ L := by
    rw [PSSPlane.endComponent_one, hamiltonianVectorField_const, Pi.zero_apply, map_zero,
      norm_zero]
    exact (norm_nonneg _).trans (hLt z hz x)
  exact hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := PSSPlane.negative.endComponent Hq 1) (Kt := PSSPlane.negative.endComponent Hq Complex.I)
    (J := fun z ↦ (h₀.negativePlaneAlmostComplex Jq hJq
      (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt)
    he he_inj isOpen_univ hD (subset_univ D)
    (contDiffOn_almostComplexInChartAt_almostComplexStructureAt fun z _ x ↦
      h₀.contMDiff_negativePlaneAlmostComplex Jq hJq hJqp hJqs hf contMDiff_snd (z, x))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negative_endComponent hHq hHqs 1)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negative_endComponent hHq hHqs Complex.I)
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_negativePlaneAlmostComplex Jq hJq _) x)
    hc hJc hLs hLt

/-- **The translated solutions in a closed manifold converge on compact windows of the PSS plane
pieces, including their cylindrical ends, with a threshold independent of the neck length.**
Let `ω` be a nondegenerate two-form on a
closed manifold `M`, let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, let `J₀` be
`ω`-compatible, and let `J_q(t)` be `ω`-tame end structures. Fix an end `q`, whose end structures
`J_q(t)` have period one and are `C²` on `ℝ × M`, a compact window `D ⊆ ℝ × ℝ` of end coordinates
and an injective differentiable `e : M → F`. On `D` let the negative plane structure of the end
family `t ↦ J_q(±t)` be uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`,
and let the pushforward through `e` of the Hamiltonian vector field of the `dt` component
`β(-s - 1) H'_q(t)` of the negative PSS plane datum with Hamiltonian
`H'_q = positiveEndHamiltonian H q` be at most `L`. There is a threshold `δ > 0` with the following
property. Let `uₖ` be `C³` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M`
solving the Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)` of the
comparison family, with `Rₖ ≥ 2`, integrable energy density and curvature term, and symplectic
area `∫ u^* ω ≤ A`. Read them on the end `q` through the positive end chart translated by
`Rₖ + 3`, `wₖ(z) = uₖ(φ'_q(z + (Rₖ + 3, 0)))`. Let `Ω ⊆ D` be an open subset of a band
`ℝ × [t₀, t₀ + 1)`, with `s + Rₖ - 1 ≥ -2` at every point `(s, t)` of `Ω` for every `k`. Then
there are a subsequence `φ` and a finite set `Z ⊆ Ω` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` such
that, along `φ`, every disc about a point of `Z` eventually carries Floer energy of `w_{φ n}` at
least `δ` for the plane datum, these energy densities are uniformly bounded on every compact
subset of `Ω \ Z`, and the `w_{φ n}` converge on `Ω \ Z` to a continuous map `v`, locally
uniformly after applying `e` and pointwise in `M`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (q : Puncture) (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt x v))
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I z) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃t₀ : ℝ⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω →
      Ω ⊆ D → Ω ⊆ univ ×ˢ Ico t₀ (t₀ + 1) → (∀ k, 2 ≤ R k) →
      (∀ k, ∀ z ∈ Ω, -2 ≤ z.1 + (R k - 1)) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) (e ∘ v)
            atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z,
            Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) atTop
              (𝓝 (v z)) := by
  -- Compactness for the fixed plane data, with the end family `t ↦ J_q(±t)` and `H'_q`.
  have hHq := periodic_positiveEndHamiltonian (hH q)
  have hHqs := contMDiff_uncurry_positiveEndHamiltonian (hHs q)
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_negative_endComponent hω h₀
      (fun _ ↦ hJ q _) (periodic_comp_endSign_mul (q := q) hJp)
      (hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) hHq hHqs hD he he_inj hc hJc hLt
  refine ⟨δ, hδ, fun Ω t₀ R u A hΩ hΩD hΩb hR2 hΩR hu hfl hint hcurv harea ↦ ?_⟩
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  have hud (k : ℕ) (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u k) z :=
    ((hu k).mdifferentiable (by norm_num)) z
  have hw (k : ℕ) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 fun z ↦ u k (positiveEndChart q (z + (R k + 3, 0))) :=
    (hu k).comp ((contDiff_positiveEndChart q 3).comp (contDiff_id.add contDiff_const)).contMDiff
  -- The energy of the translated map over `Ω` is the energy of the solution over its image.
  have hE (k : ℕ) : ∫ z in Ω, ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
      (fun z ↦ u k (positiveEndChart q (z + (R k + 3, 0)))) z ≤ A + 2 * ∑ q, B q := by
    rw [← ω.integral_floerEnergyDensity_image_positiveEndChart_add_cappedComparison hH hHs1
      (hR2 k) hΩ.measurableSet hΩb (hΩR k) fun z _ ↦ hud k _]
    exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs1 hB
      (by linarith [hR2 k]) ((hu k).of_le (by norm_num))
      (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
      (hfl k) (hint k) (hcurv k) (harea k) _
  -- The energy density of the translated map is continuous, so integrable on the compact `D`.
  have hint0 (k : ℕ) : IntegrableOn (ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
      (fun z ↦ u k (positiveEndChart q (z + (R k + 3, 0))))) Ω :=
    (((ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_univ
      ((hw k).of_le (by norm_num)).contMDiffOn
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negative_endComponent hHq hHqs 1
        α).continuousOn)
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_negative_endComponent hHq hHqs
        Complex.I α).continuousOn)).mono
        (subset_univ D)).integrableOn_compact hD).mono_set hΩD
  exact hconv hΩ hΩD (fun k ↦ (hw k).contMDiffOn)
    (fun k z hz ↦
      ω.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison h₀ hJp
        hH hHs1 (hR2 k) (hΩR k z hz) (hud k _) (hfl k _))
    hint0 hE

end TauCeti.SmoothTwoForm.IsNondegenerate
