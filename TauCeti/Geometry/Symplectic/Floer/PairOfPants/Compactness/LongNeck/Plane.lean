/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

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
namespace `TauCeti.SymplecticForm`, for a vector space target.

**The whole cylinder of end coordinates.** In end coordinates the plane datum is `H'_q(t) dt` with
the end structures `J_q(±t)` for `s ≤ -2`, and zero with the base structure `J₀` for `s ≥ -1`, where
`‖φ_∞(z)‖ = 2 exp (-2π s) ≤ 2 exp (2π)` lies in the pole disc. So it is of period one in `t` and
independent of `s` near both ends of the cylinder, and compactness on the cylinder for such data
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) gives a single threshold for all the unit discs
of the cylinder. The translated solutions solve the plane equation on the half-cylinders
`s ≥ -1 - Rₖ`, which exhaust the cylinder as `Rₖ → ∞`, and their energy over the half-strips
`[-1 - Rₖ, ∞) × [0, 1)` is at most `A + 2 (B₀ + B₁ + B_∞)`. Hence, as the necks stretch, a
subsequence of the translated solutions converges on the whole cylinder of end coordinates off the
translates `Z + (0, n)` of a finite set `Z` in the strip, with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)`
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_cappedComparison_plane`
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, from the statement for the fixed plane
data, `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_negative_endComponent`
in the same namespace).

**Regularity and energy of the limit.** For smooth solutions the limit `v` on the whole cylinder of
end coordinates is `C¹` off the translates of `Z`, the translated solutions converge to it in `C¹`
there, and it solves there the Floer equation of the plane data, which do not depend on `R`. Its
energy density is integrable over the strip `ℝ × [0, 1)`, every point of `Z` carries a mass at
least `δ`, and the energy of `v` and the masses together are at most `A + 2 (B₀ + B₁ + B_∞)`
(`exists_pos_forall_tendsto_setIntegral_ball_off_translates_cappedComparison_plane` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, from the statement for the fixed plane data,
`exists_pos_forall_tendsto_setIntegral_ball_off_translates_negative_endComponent` in the same
namespace, an application of the theorem on half-cylinders
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici`).
So the limit on the whole PSS plane piece is a solution of finite energy off finitely many bubbling
points up to the period.

**The orbit at the end of the limit.** Towards the neck, `s → -∞`, the plane data are the
cylindrical datum `Hq(t) dt` with the end structures `Jq(t)`, and the bubbling points lie in a
bounded part of the strip. A finite-energy limit of this kind converges along its whole end to a
`1`-periodic orbit when the orbits of the end Hamiltonian are nondegenerate
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). So, for a `C⁴` Hamiltonian `Hq` with
nondegenerate orbits and structures `C³` on `ℝ × M`, the limit for the fixed plane data converges
to an orbit of `Hq` as `s → -∞`, uniformly in `t`
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_negative_endComponent` in the same
namespace). Along the subsequence of the comparison family, the limit on the PSS plane piece of
the end `q` therefore converges to an orbit of `H'_q`: this orbit is the asymptotic orbit of the
PSS plane of the broken configuration at the end `q`.

**The bubble trees at the bubbling points.** The plane datum and the plane structure are of
period one in `t` and smooth on the whole plane of end coordinates, every frozen plane structure is
a smooth almost complex structure, and the translated solutions solve the plane equation on the
half-cylinders `s ≥ -1 - Rₖ`, which exhaust the cylinder. So a further subsequence carries at every
bubbling point `z ∈ Z` a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) of the mass `m z` lost
there, for the plane structure frozen at `z`
(`exists_strictMono_forall_isBubbleTree_comp_of_tendsto_atBot` in the same namespace, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree`). The orbit at the end and the
trees come along one subsequence
(`exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane` in the same
namespace).

The pole of each plane is not a point of its end coordinates. The poles of the planes at the input
ends `0` and `1` lie in the caps treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`. The pole `∞` of the
output plane and the Floer cylinders breaking off along the necks between the end orbits of the
pair-of-pants limit and those of the plane limits are not treated here; the Floer cylinders on the
necks are in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck`.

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

/-- **The negative PSS plane data on its end.** The negative PSS plane datum of a period-one
Hamiltonian `Hq` and the negative plane structure of period-one end structures `Jq(t)`, in the end
coordinates `z = (s, t)` of the end at `∞`, are the cylindrical datum `Hq(t) dt` and the end
structure `Jq(t)` for `s ≤ -2`. -/
theorem Compatible.negativePlane_data_eq_cylindrical_of_le_neg_two {ω : SmoothTwoForm I M}
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1) {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1) {z : ℝ × ℝ} (hz : z.1 ≤ -2) :
    PSSPlane.negative.endComponent Hq 1 z = 0 ∧
      PSSPlane.negative.endComponent Hq Complex.I z = Hq z.2 ∧
      (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt =
        (Jq z.2).almostComplexStructureAt := by
  obtain ⟨s, t⟩ := z
  dsimp only at hz
  have hKt : PSSPlane.negative.endComponent Hq Complex.I (s, t) =
      fun x ↦ Real.smoothTransition (-s - 1) * Hq t x := by
    simp [PSSPlane.endComponent_I hHq]
  have hJend : h₀.negativePlaneAlmostComplex Jq hJq
      (inf.cylindricalEndLift (equivRealProdCLM.symm (s, t))) = Jq t := by
    simpa using h₀.negativePlaneAlmostComplex_cylindricalEndLift Jq hJq hJqp
      (z := equivRealProdCLM.symm (s, t)) (by simpa using hz)
  refine ⟨funext fun x ↦ by simp, ?_, by rw [hJend]⟩
  rw [hKt]
  funext x
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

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
comparison family, with `Rₖ ≥ 2`, integrable symplectic area density and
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
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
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
  refine ⟨δ, hδ, fun Ω t₀ R u A hΩ hΩD hΩb hR2 hΩR hu hfl hA harea ↦ ?_⟩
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
      (hfl k) (hA k) (harea k) _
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

omit [I.Boundaryless] [CompactSpace M] in
/-- The data of the negative PSS plane in the end coordinates `z = (s, t)` of the end at `∞`, for a
period-one Hamiltonian `Hq` and period-one `ω`-tame structures `Jq(t)` which are `C²` on `ℝ × M`:
the negative plane structure is `C²` in the charts of `M` and tamed by `ω`, the datum and the
structure are of period one in `t`, and they are `Hq(t) dt` and `Jq(t)` for `s ≤ -2` and `0` and
`J₀` for `s ≥ -1`. These are the hypotheses on the data of the theorems on the cylinder for data
independent of `s` near the ends, with `a = -2` and `b = -1`. -/
private theorem negativePlane_data_of_ends (h₀ : ω.Compatible J₀)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1) :
    (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z ↦ (h₀.negativePlaneAlmostComplex
      Jq hJq (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target)) ∧
    (∀ z x, (h₀.isNondegenerate.symplecticFormAt x).Tames ((h₀.negativePlaneAlmostComplex Jq hJq
      (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt x)) ∧
    (∀ s t, PSSPlane.negative.endComponent Hq 1 (s, t + 1) =
      PSSPlane.negative.endComponent Hq 1 (s, t)) ∧
    (∀ s t, PSSPlane.negative.endComponent Hq Complex.I (s, t + 1) =
      PSSPlane.negative.endComponent Hq Complex.I (s, t)) ∧
    (∀ s t, (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm (s, t + 1)))).almostComplexStructureAt =
      (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm (s, t)))).almostComplexStructureAt) ∧
    (∀ s t, s ≤ -2 → PSSPlane.negative.endComponent Hq 1 (s, t) =
      PSSPlane.negative.endComponent Hq 1 (-2, t)) ∧
    (∀ s t, s ≤ -2 → PSSPlane.negative.endComponent Hq Complex.I (s, t) =
      PSSPlane.negative.endComponent Hq Complex.I (-2, t)) ∧
    (∀ s t, s ≤ -2 → (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm (s, t)))).almostComplexStructureAt =
      (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm (-2, t)))).almostComplexStructureAt) ∧
    (∀ s t, -1 ≤ s → PSSPlane.negative.endComponent Hq 1 (s, t) =
      PSSPlane.negative.endComponent Hq 1 (-1, t)) ∧
    (∀ s t, -1 ≤ s → PSSPlane.negative.endComponent Hq Complex.I (s, t) =
      PSSPlane.negative.endComponent Hq Complex.I (-1, t)) ∧
    (∀ s t, -1 ≤ s → (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm (s, t)))).almostComplexStructureAt =
      (h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm (-1, t)))).almostComplexStructureAt) := by
  -- The plane structure is smooth on the whole plane of end coordinates.
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ) 2
      (fun p : (ℝ × ℝ) × M ↦ inf.cylindricalEndLift (equivRealProdCLM.symm p.1)) :=
    ((((inf.contDiff_cylindricalEndLift 2).restrict_scalars ℝ).comp
      equivRealProdCLM.symm.contDiff).contMDiff).comp contMDiff_fst
  -- The end lift has period one in `t`.
  have hlift (s t : ℝ) : inf.cylindricalEndLift (equivRealProdCLM.symm (s, t + 1)) =
      inf.cylindricalEndLift (equivRealProdCLM.symm (s, t)) := by
    have h := congrArg equivRealProdCLM.symm (endChart_add_one inf s t)
    simpa only [endChart_apply, ContinuousLinearEquiv.symm_apply_apply] using h
  -- The datum and the structure are `Hq t` and `Jq t` for `s ≤ -2`, and `0` and `J₀` for `s ≥ -1`.
  have hend (s t : ℝ) (hs : s ≤ -2) :=
    h₀.negativePlane_data_eq_cylindrical_of_le_neg_two hJq hJqp hHq (z := (s, t)) hs
  have hJpole (s t : ℝ) (hs : -1 ≤ s) : h₀.negativePlaneAlmostComplex Jq hJq
      (inf.cylindricalEndLift (equivRealProdCLM.symm (s, t))) = J₀ := by
    refine h₀.negativePlaneAlmostComplex_eq_of_norm_le Jq hJq ?_
    -- The end lift is `2 exp (-2π z)`, of norm `2 exp (-2π s) ≤ 2 exp (2π)`.
    have hre : (-(2 * (Real.pi : ℂ)) * equivRealProdCLM.symm (s, t)).re = -(2 * Real.pi * s) := by
      simp
    rw [cylindricalEndLift_inf, norm_mul, Complex.norm_exp, hre, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) zero_le_two
  -- The `dt` component of the plane datum is `β(-s - 1) Hq(t)`, which vanishes for `s ≥ -1`.
  have hKt (s t : ℝ) : PSSPlane.negative.endComponent Hq Complex.I (s, t) =
      fun x ↦ Real.smoothTransition (-s - 1) * Hq t x := by
    simp [PSSPlane.endComponent_I hHq]
  exact ⟨contDiffOn_almostComplexInChartAt_almostComplexStructureAt fun z _ x ↦
      h₀.contMDiff_negativePlaneAlmostComplex Jq hJq hJqp hJqs hf contMDiff_snd (z, x),
    fun z x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_negativePlaneAlmostComplex Jq hJq _) x,
    fun s t ↦ by simp, fun s t ↦ by simp only [hKt, hHq t], fun s t ↦ by simp only [hlift],
    fun s t _ ↦ by simp,
    fun s t hs ↦ (hend s t hs).2.1.trans (hend (-2) t le_rfl).2.1.symm,
    fun s t hs ↦ (hend s t hs).2.2.trans (hend (-2) t le_rfl).2.2.symm, fun s t _ ↦ by simp,
    fun s t hs ↦ by
      simp only [hKt, Real.smoothTransition.zero_of_nonpos (by linarith : -s - 1 ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by norm_num : -(-1 : ℝ) - 1 ≤ 0)],
    fun s t hs ↦ by simp only [hJpole s t hs, hJpole (-1) t le_rfl]⟩

/-- **Compactness for the negative PSS plane on half-cylinders of its end coordinates, in a closed
manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `J₀` be
`ω`-compatible, let `Hq` be a period-one `C³` Hamiltonian and let `Jq(t)` be period-one `ω`-tame
structures which are `C²` on `ℝ × M`, and let `e : M → F` be an injective `C¹` map into a normed
space. In the end coordinates `z = (s, t)` of the end at `∞`, the negative PSS plane datum
`β(-s - 1) Hq(t) dt` and the negative plane structure are `Hq(t) dt` and `Jq(t)` for `s ≤ -2`, and
`0` and `J₀` for `s ≥ -1`. So there is a threshold `δ > 0` with the following property. Let
`σₖ → -∞`, and let `wₖ` be `C³` maps of period one in `t` which solve the Floer equation of these
plane data on the half-cylinders `s ≥ σₖ`, with integrable energy densities over the half-strips
`[σₖ, ∞) × [0, 1)` and energy at most `E₀` there. Then there are a subsequence `φ`, a finite set
`Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v` of period one in `t`, continuous off
the translates `Z + (0, n)`, such that along `φ` every disc about a point of `Z` eventually carries
energy at least `δ`, the energy densities are uniformly bounded on every compact set disjoint from
the translates of `Z`, and the `w_{φ n}` converge to `v` off the translates of `Z`, locally
uniformly after applying `e` and pointwise in `M`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_negative_endComponent
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJq : ∀ t, ω.Tames (Jq t)) (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hq)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ : ℕ → ℝ⦄ ⦃w : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w k)) →
      (∀ k s t, w k (s, t + 1) = w k (s, t)) →
      (∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.negativePlaneAlmostComplex Jq hJq
          (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt (w k z))
        (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) (w k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
        (PSSPlane.negative.endComponent Hq Complex.I) (w k)) (Ici (σ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity
        (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
        (w k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
          (w (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
            (PSSPlane.negative.endComponent Hq Complex.I) (w (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ w (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨hJs', hJt, hKsper, hKtper, hJper, hKsa, hKta, hJa, hKsb, hKtb, hJb⟩ :=
    negativePlane_data_of_ends h₀ hJq hJqp hJqs hHq
  exact hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends_Ici
    (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHqs 1)
    (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHqs Complex.I) hJs' hJt hKsper hKtper
    hJper hKsa hKta hJa hKsb hKtb hJb he he_inj

/-- **Regularity and energy for the negative PSS plane on half-cylinders of its end coordinates, in
a closed manifold.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_negative_endComponent`,
there is a threshold `δ > 0` with the following property. Let `σₖ → -∞`, and let `wₖ` be smooth
maps of period one in `t` which solve the Floer equation of the negative PSS plane datum of `Hq`, in
the end coordinates of the end at `∞`, for the negative plane structure of `Jq` on the
half-cylinders `s ≥ σₖ`, with integrable energy densities over the half-strips `[σₖ, ∞) × [0, 1)`
and energy at most `E₀` there. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀`, a map `v` of period one in `t` and masses `m` such that, along `φ`,
writing `G` for the complement of the translates `Z + (0, n)` of `Z`, the conclusions of the
compactness theorem hold, and

* `v` is `C¹` on `G`, the `w_{φ n}` converge to it in `C¹` in the charts of `M`, and it solves the
  Floer equation of the plane datum for the plane structure on the whole of `G`;
* the energy density of `v` is integrable over the whole strip `ℝ × [0, 1)`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `w_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `E₀`.

So `v` is a solution of finite energy of the plane equation on the whole cylinder of end
coordinates off the translates of the bubbling points, the pole of the plane excluded. -/
theorem exists_pos_forall_tendsto_setIntegral_ball_off_translates_negative_endComponent
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJq : ∀ t, ω.Tames (Jq t)) (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hq)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ : ℕ → ℝ⦄ ⦃w : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k)) →
      (∀ k s t, w k (s, t + 1) = w k (s, t)) →
      (∀ k z, σ k ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.negativePlaneAlmostComplex Jq hJq
          (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt (w k z))
        (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) (w k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
        (PSSPlane.negative.endComponent Hq Complex.I) (w k)) (Ici (σ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici (σ k) ×ˢ Ico 0 1, ω.floerEnergyDensity
        (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
        (w k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
          (w (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
            (PSSPlane.negative.endComponent Hq Complex.I) (w (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ w (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex Jq hJq
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
              (PSSPlane.negative.endComponent Hq Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
            (w (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent Hq 1) (PSSPlane.negative.endComponent Hq Complex.I)
            v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) v y) + ∑ z ∈ Z, m z ≤ E₀ := by
  obtain ⟨hJs', hJt, hKsper, hKtper, hJper, hKsa, hKta, hJa, hKsb, hKtb, hJb⟩ :=
    negativePlane_data_of_ends h₀ hJq hJqp hJqs hHq
  exact
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici
      hω (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHqs 1)
      (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHqs Complex.I) hJs' hJt hKsper
      hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj

omit [I.Boundaryless] [CompactSpace M] in
/-- **The end of a solution of the comparison family as a half-cylinder of plane data.** For a
solution `u` of the comparison family with `2 ≤ R`, of integrable area density and area at most
`A`, and Hamiltonians with `|H_r| ≤ B_r`, the map `w(z) = u(φ'_q(z + (R + 3, 0)))` read on the end
`q` solves on the half-cylinder `s ≥ -1 - R` the Floer equation of the negative PSS plane datum of
`H'_q = positiveEndHamiltonian H q` for the negative plane structure of `t ↦ J_q(±t)`, and has
integrable energy density over the half-strip `[-1 - R, ∞) × [0, 1)` with energy at most
`A + 2 (B₀ + B₁ + B_∞)` there. With the periodicity of `w` in `t`, these are the hypotheses of the
theorems for the fixed plane data on half-cylinders. -/
theorem
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_cappedComparison
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} {u : ℝ × ℝ → M} {A : ℝ}
    (hR2 : 2 ≤ R) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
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
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z : ℝ × ℝ, -1 - R ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt
          (u (positiveEndChart q (z + (R + 3, 0)))))
      (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
        (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
        (fun z ↦ u (positiveEndChart q (z + (R + 3, 0)))) z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
      (fun z ↦ u (positiveEndChart q (z + (R + 3, 0))))) (Ici (-1 - R) ×ˢ Ico 0 1) ∧
    ∫ z in Ici (-1 - R) ×ˢ Ico 0 1, ω.floerEnergyDensity
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
      (fun z ↦ u (positiveEndChart q (z + (R + 3, 0)))) z ≤ A + 2 * ∑ q, B q := by
  have hud (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z :=
    (hu.mdifferentiable one_ne_zero) z
  -- A solution of finite area has finite energy.
  have hint :=
    (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu).2 hA
  -- The translated map solves the plane equation on the half-cylinder `s ≥ -1 - R`.
  have hσ (z : ℝ × ℝ) (hz : -1 - R ≤ z.1) : -2 ≤ z.1 + (R - 1) := by linarith
  -- The half-strip `[-1 - R, ∞) × [0, 1)` carries the energy of the solution over its image.
  set Ω : Set (ℝ × ℝ) := Ici (-1 - R) ×ˢ Ico 0 1
  have hΩm : MeasurableSet Ω := measurableSet_Ici.prod measurableSet_Ico
  have hΩb : Ω ⊆ univ ×ˢ Ico 0 (0 + 1) := by
    rw [zero_add]
    exact prod_mono (subset_univ _) subset_rfl
  have hden (z : ℝ × ℝ) (hz : z ∈ Ω) :=
    ω.floerEnergyDensity_comp_positiveEndChart_add_cappedComparison (q := q) hH hHs hR2
      (hσ z hz.1) (hud _)
  refine ⟨fun z hz ↦
    ω.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison h₀ hJp
      hH hHs hR2 (hσ z hz) (hud _) (hfl _),
    (integrableOn_image_iff_of_eq_abs_det_smul hΩm
      ((injOn_positiveEndChart_add q (R + 3) 0).mono hΩb)
      (fun z _ ↦ (hasFDerivAt_positiveEndChart_add q _ z).differentiableAt) fun z hz ↦ by
        rw [hden z hz, (hasFDerivAt_positiveEndChart_add q _ z).fderiv,
          abs_of_pos (det_fderiv_positiveEndChart_pos q _), smul_eq_mul]).1 hint.integrableOn,
    ?_⟩
  -- The energy over the half-strip is the energy of the solution over its image.
  rw [← ω.integral_floerEnergyDensity_image_positiveEndChart_add_cappedComparison hH hHs
    hR2 hΩm hΩb (fun z hz ↦ hσ z hz.1) fun z _ ↦ hud _]
  exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs hB
    (by linarith) hu
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
    hfl hA harea _

/-- **Compactness on the whole PSS plane pieces at the long-neck end of the comparison family, in a
closed manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be
period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, let `J₀` be `ω`-compatible, and let `J_q(t)` be
`ω`-tame end structures. Fix an end `q`, whose end structures `J_q(t)` have period one and are `C²`
on `ℝ × M`, and an injective `C¹` map `e : M → F` into a normed space. There is a threshold
`δ > 0` with the following property. Let `uₖ` be `C³` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the
three-pole sphere into `M` solving the Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the
structures `J_{Rₖ}(z, u)` of the comparison family, with `2 ≤ Rₖ → ∞`, integrable symplectic area
density and area `∫ u^* ω ≤ A`. Read them on the end `q` through the
positive end chart translated by `Rₖ + 3`, `wₖ(z) = uₖ(φ'_q(z + (Rₖ + 3, 0)))`. Then there are a
subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)`
and a map `v` of period one in `t`, continuous off the translates `Z + (0, n)` of `Z`, such that
along `φ`

* every disc about a point of `Z` eventually carries energy of `w_{φ n}` at least `δ` for the
  negative PSS plane datum of `H'_q = positiveEndHamiltonian H q` in its end coordinates;
* these energy densities are uniformly bounded on every compact set disjoint from the translates of
  `Z`;
* the `w_{φ n}` converge to `v` on the whole cylinder off the translates of `Z`, locally uniformly
  after applying `e` and pointwise in `M`.

The whole PSS plane piece, its cylindrical end included and its pole excluded, has finitely many
bubbling points up to the period in `t`, and its threshold depends only on the data. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (q : Puncture) (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, 2 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y ≤ A') ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) (e ∘ v)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) atTop
            (𝓝 (v z)) := by
  -- Compactness for the fixed plane data, with the end family `t ↦ J_q(±t)` and `H'_q`.
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_negative_endComponent
      hω h₀ (fun _ ↦ hJ q _) (periodic_comp_endSign_mul (q := q) hJp)
      (hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) (periodic_positiveEndHamiltonian (hH q))
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) he he_inj
  refine ⟨δ, hδ, fun R u A hR hR2 hu hfl hA harea ↦ ?_⟩
  -- The translated solutions solve the plane equation on half-cylinders exhausting the cylinder.
  have hw (k : ℕ) :=
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_cappedComparison
      hω h₀ hJ q hJp hH (fun r ↦ (hHs r).of_le (by norm_num)) hB (hR2 k)
      ((hu k).of_le (by norm_num)) (hfl k) (hA k) (harea k)
  exact hconv (σ := fun k ↦ -1 - R k) (w := fun k z ↦ u k (positiveEndChart q (z + (R k + 3, 0))))
    (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hR)) (fun k ↦ (hu k).comp
      ((contDiff_positiveEndChart q 3).comp (contDiff_id.add contDiff_const)).contMDiff)
    (fun k s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one])
    (fun k ↦ (hw k).1) (fun k ↦ (hw k).2.1) (fun k ↦ (hw k).2.2)

/-- **Regularity and energy of the limits on the whole PSS plane pieces at the long-neck end of the
comparison family, in a closed manifold.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_translates_cappedComparison_plane`,
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of the plane
chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)` of the comparison family, with
`2 ≤ Rₖ → ∞`, integrable symplectic area density and area `∫ u^* ω ≤ A`, and read them on the end
`q` through the positive end chart translated by `Rₖ + 3`,
`wₖ(z) = uₖ(φ'_q(z + (Rₖ + 3, 0)))`. Then there are a subsequence `φ`, a finite set `Z` in the
strip `ℝ × [0, 1)` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)`, a map `v` of period one in `t` and masses
`m` such that, along `φ`, writing `G` for the complement of the translates `Z + (0, n)` of `Z`, the
conclusions of the compactness theorem hold, and

* `v` is `C¹` on `G`, the `w_{φ n}` converge to it in `C¹` in the charts of `M`, and it solves on
  the whole of `G` the Floer equation of the negative PSS plane datum of
  `H'_q = positiveEndHamiltonian H q`, in its end coordinates, for the negative plane structure of
  the end family `t ↦ J_q(±t)`;
* the energy density of `v` for these data is integrable over the whole strip `ℝ × [0, 1)`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `w_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` over the strip and the masses together are at most `A + 2 (B₀ + B₁ + B_∞)`.

So the limit on the whole PSS plane piece, its cylindrical end included and its pole excluded, is a
`C¹` solution of the plane equation of finite energy off finitely many bubbling points up to the
period in `t`, and no energy is created on it. -/
theorem exists_pos_forall_tendsto_setIntegral_ball_off_translates_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (q : Puncture) (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, 2 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) (e ∘ v)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) atTop
            (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ
            (extChartAt I α ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
              (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q := by
  -- Regularity and energy for the fixed plane data, with the end family `t ↦ J_q(±t)` and `H'_q`.
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_off_translates_negative_endComponent hω h₀
      (fun _ ↦ hJ q _) (periodic_comp_endSign_mul (q := q) hJp)
      (hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) (periodic_positiveEndHamiltonian (hH q))
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) he he_inj
  refine ⟨δ, hδ, fun R u A hR hR2 hu hfl hA harea ↦ ?_⟩
  -- The translated solutions solve the plane equation on half-cylinders exhausting the cylinder.
  have hw (k : ℕ) :=
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_cappedComparison
      hω h₀ hJ q hJp hH (fun r ↦ (hHs r).of_le (by norm_num)) hB (hR2 k)
      ((hu k).of_le (by norm_num)) (hfl k) (hA k) (harea k)
  exact hconv (σ := fun k ↦ -1 - R k) (w := fun k z ↦ u k (positiveEndChart q (z + (R k + 3, 0))))
    (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp hR)) (fun k ↦ (hu k).comp
      ((contDiff_positiveEndChart q (⊤ : ℕ∞)).comp (contDiff_id.add contDiff_const)).contMDiff)
    (fun k s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one])
    (fun k ↦ (hw k).1) (fun k ↦ (hw k).2.1) (fun k ↦ (hw k).2.2)

/-- **The limit on the negative PSS plane converges to an orbit along its end.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `Hq` be a
period-one `C⁴` Hamiltonian all of whose `1`-periodic orbits are nondegenerate, and let `Jq(t)` be
period-one `ω`-tame structures which are `C³` on `ℝ × M`. Let `e : M → F` be a `C¹` injective map
with injective differential into a finite-dimensional normed space, such as a Whitney embedding.

Let `Z` be a finite set and let `v` be `C¹` off the translates `Z + (0, n)` of `Z`, of period one
in `t`, solving there the Floer equation of the negative PSS plane datum of `Hq`, in the end
coordinates `z = (s, t)` of the end at `∞`, for the negative plane structure of `Jq`, with
integrable energy density over the strip `ℝ × [0, 1)`. This is the form of the limit given by
`exists_pos_forall_tendsto_setIntegral_ball_off_translates_negative_endComponent`. Then there is a
`1`-periodic orbit `x` of `Hq` such that the loops `t ↦ v(s, t)` converge to `x` as `s → -∞`,
pointwise in `M` and uniformly after applying `e`: the end of the plane, where its datum is
`Hq(t) dt` and its structure is `Jq(t)`, is asymptotic to `x`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_negative_endComponent
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    {Jq : ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ t, ω.Tames (Jq t))
    (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hq)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hq t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hq t)) 0 1)
        (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.negativePlaneAlmostComplex Jq hJq
          (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (v y))
        (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
      (PSSPlane.negative.endComponent Hq Complex.I) v) (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hq t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) := by
  -- The end structures read in the charts of `M`, as functions of `z = (s, t)`.
  have hJz (α : M) : ContDiffOn ℝ 3
      (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ (Jq z.2).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (J := fun z : ℝ × ℝ ↦ Jq z.2)
      (fun _ _ _ ↦ (hJqs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffAt) α
  -- Uniform tameness on the period window `[0, 1]`, which periodicity spreads to every `t`.
  obtain ⟨c, hc, hJc⟩ :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt_of_periodic hJqs one_pos
      hJqp hJq isCompact_univ he
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends
    hHqs hHq hJz he he_inj hde hc (fun t x ↦ hJc t x (mem_univ x)) hnd (a := -2)
    (fun _ hz ↦ (h₀.negativePlane_data_eq_cylindrical_of_le_neg_two hJq hJqp hHq hz).1)
    (fun _ hz ↦ (h₀.negativePlane_data_eq_cylindrical_of_le_neg_two hJq hJqp hHq hz).2.1)
    (fun _ hz ↦ (h₀.negativePlane_data_eq_cylindrical_of_le_neg_two hJq hJqp hHq hz).2.2) hv hvper
    hvfl hint

/-- **The limits on the whole PSS plane pieces at the long-neck end of the comparison family
converge to orbits along their ends, with a bubble tree at every bubbling point, in a closed
manifold.** Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_ball_off_translates_cappedComparison_plane`, let moreover
`H_q` be `C⁴` and the end structures `J_q(t)` be `C³` on `ℝ × M`, let all `1`-periodic orbits of
`H'_q = positiveEndHamiltonian H q` be nondegenerate, and let `e` be a `C¹` injective map with
injective differential into a finite-dimensional normed space. There is a threshold `δ > 0` with
the following property. Let `uₖ` be smooth solutions of the comparison family with `2 ≤ Rₖ → ∞`,
integrable symplectic area density and area `∫ u^* ω ≤ A`, and read them on the end `q` through the
positive end chart translated by `Rₖ + 3`, `wₖ(z) = uₖ(φ'_q(z + (Rₖ + 3, 0)))`. Then there are a
subsequence `φ`, a finite set `Z`, a map `v` and masses `m` with all the conclusions of that
theorem along `φ`, and moreover:

* every point `z ∈ Z` carries a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) of mass `m z`
  along the `w_{φ n}`, for the negative PSS plane datum of `H'_q` and the negative plane structure
  of `t ↦ J_q(±t)` frozen at `z`, with a mass gap `η > 0`;
* there is a `1`-periodic orbit `x` of `H'_q` such that the loops `t ↦ v(s, t)` converge to `x` as
  `s → -∞`, pointwise in `M` and uniformly after applying `e`.

So the limit on each PSS plane piece is asymptotic, at the end facing the neck, to an orbit of
the end Hamiltonian `H'_q` of the pair of pants read in its positive end chart, and each of its
bubbling points carries a bubble tree of the mass lost there. -/
theorem exists_pos_forall_tendstoUniformly_atBot_and_isBubbleTree_cappedComparison_plane
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture) (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, 2 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) (e ∘ v)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) atTop
            (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ
            (extChartAt I α ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
              (inf.cylindricalEndLift (equivRealProdCLM.symm y))).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
              (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
            (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
          (fun _ ↦ PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
          (fun _ ↦ PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I)
          (h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
            (inf.cylindricalEndLift (equivRealProdCLM.symm z))) e η
          (fun n z ↦ u (φ n) (positiveEndChart q (z + (R (φ n) + 3, 0)))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z)) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_off_translates_cappedComparison_plane hω h₀ hJ q
      hJp (hJs.of_le (by norm_num)) hH hHs hB he he_inj
  refine ⟨δ, hδ, fun R u A hR hR2 hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, hconc, hbdd, hv, hvper, hloc, hpt, hder, hvfl, hint, hm,
    hmass, hE⟩ := hconv hR hR2 hu hfl hA harea
  -- The plane data: the end Hamiltonian `H'_q` and the end family `t ↦ J_q(±t)`.
  have hHq := periodic_positiveEndHamiltonian (hH q)
  have hHq' := contMDiff_uncurry_positiveEndHamiltonian (hHs q)
  obtain ⟨hJz, hJt, hKsper, hKtper, -⟩ := negativePlane_data_of_ends h₀ (fun _ ↦ hJ q _)
    (periodic_comp_endSign_mul (q := q) hJp)
    ((hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).of_le (by norm_num)) hHq
  -- The translated solutions solve the plane equation on half-cylinders exhausting the cylinder,
  -- so a further subsequence `χ` carries a bubble tree at every bubbling point.
  have hw (k : ℕ) :=
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_cappedComparison
      hω h₀ hJ q hJp hH (fun r ↦ (hHs r).of_le (by norm_num)) hB (hR2 (φ k))
      ((hu (φ k)).of_le (by norm_num)) (hfl (φ k)) (hA (φ k)) (harea (φ k))
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_isBubbleTree_comp_of_tendsto_atBot
    (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHq' 1)
    (PSSPlane.negative.contMDiff_uncurry_endComponent hHq hHq' Complex.I) hJz hJt
    (fun z _ ↦ ⟨_, (h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
      (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt_apply⟩)
    hKsper hKtper he he_inj hZ hvper hint (fun z hz ↦ hδ.trans_le (hm z hz)) hmass
    (σ := fun k ↦ -1 - R (φ k))
    (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (hR.comp hφ.tendsto_atTop)))
    (fun k ↦ ((hu (φ k)).comp ((contDiff_positiveEndChart q (⊤ : ℕ∞)).comp
      (contDiff_id.add contDiff_const)).contMDiff).contMDiffOn)
    (fun k s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one])
    (fun k ↦ (hw k).1) (fun k ↦ (hw k).2.1)
  have hχt := hχ.tendsto_atTop
  refine ⟨φ ∘ χ, Z, v, m, hφ.comp hχ, hZ, hcard, fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε),
    fun C hC hCZ ↦ (hbdd C hC hCZ).imp fun _ h n ↦ h (χ n), hv, hvper, hloc.comp_tendsto hχt,
    fun z hz ↦ (hpt z hz).comp hχt, fun α ↦ (hder α).comp_tendsto hχt, hvfl, hint, hm,
    fun z hz ↦ (hmass z hz).mono fun _ h ↦ h.comp hχt, hE, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨J₀', hJ₀', η, hη, hT⟩ := htree z hz
    -- The structure frozen at `z` is the negative plane structure at `z`.
    obtain rfl : h₀.negativePlaneAlmostComplex (fun t ↦ J q (q.endSign * t)) (fun _ ↦ hJ q _)
        (inf.cylindricalEndLift (equivRealProdCLM.symm z)) = J₀' :=
      SmoothAlmostComplexStructure.ext fun x v ↦
        (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v).symm.trans (hJ₀' x v)
    exact ⟨η, hη, hT⟩
  -- The limit solves the plane equation of `H'_q` and `t ↦ J_q(±t)` off the translates of `Z`.
  exact exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_negative_endComponent hω h₀
    (fun _ ↦ hJ q _) (periodic_comp_endSign_mul (q := q) hJp)
    (hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)) hHq (contMDiff_uncurry_positiveEndHamiltonian hHqs) he he_inj hde hnd hv hvper
    hvfl hint

end TauCeti.SmoothTwoForm.IsNondegenerate
