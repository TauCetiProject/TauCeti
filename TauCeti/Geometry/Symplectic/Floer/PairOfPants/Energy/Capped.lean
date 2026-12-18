/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Capped
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral

/-!
# The energy identity on the capped three-pole sphere

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the Hamiltonian perturbation
`K = TauCeti.Floer.cappedPerturbation a L H`, and the one-parameter comparison family
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R`. The datum vanishes near the three poles
(`TauCeti.Floer.cappedPerturbation_eq_zero_of_notMem_truncation`), so for a map `u` of the sphere,
written as a map of the plane chart `ℂ ≅ ℝ × ℝ` of the complement of `∞`, the pulled-back one-form
`K(u)` has compact support in the plane. Its exterior derivative therefore integrates to zero, and
the Floer energy of `u` for `K` is

`E(u) = ∫ u^* ω + ∫ R_K(u)`

(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedPerturbation`), for a map into
a manifold with a nondegenerate two-form. Here `∫ u^* ω` is the symplectic area of the map `u`,
and `R_K` is the curvature of the perturbation. When `ω` is closed and `u` extends to the sphere,
the area is the topological energy `ω(A)` of the class `A` of the extension; the results below
assume neither.
Unlike the energy identity on the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Action`), no end actions appear: the domain is
closed. The identity holds along the whole comparison family
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation`); at
`R = 0` the datum vanishes and the energy density is the symplectic area density, as for the
unperturbed problem on the three-pole sphere
(`SmoothTwoForm.floerEnergyDensity_cappedComparisonPerturbation_zero`).

The identity is local: the datum vanishes outside the compact truncation `S_{L + 3}` of the pair
of pants, so it suffices that `u` be `C¹` near `S_{L + 3}`, for instance a map defined on the pair
of pants itself, and the energy over every measurable region `D ⊇ S_{L + 3}` is
`∫_D u^* ω + ∫_D R_K(u)`
(`SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_cappedPerturbation`, and
`SymplecticForm.setIntegral_floerEnergyDensity_cappedPerturbation` for a vector space target).

For a solution of the Floer equation `(du - X_K)^{0,1} = 0` with tame almost complex structures
the energy is nonnegative, so `-∫ R_K(u) ≤ ∫ u^* ω`
(`SmoothTwoForm.IsNondegenerate.neg_integral_hamiltonianCurvature_cappedPerturbation_le`): a map
whose area is below minus its integrated curvature is not a solution. For closed `ω` and a
solution extending to the sphere in the class `A`, the bound reads `-∫ R_K(u) ≤ ω(A)`.

For a manifold target the integrated curvature of `K_R`, `R ≥ 0`, is at most
`2 (B₀ + B₁ + B_∞)` for bounds `|H_q| ≤ B_q` of the end Hamiltonians
(`SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_cappedComparisonPerturbation_le`).
So the energy differs from the symplectic area by at
most `2 (B₀ + B₁ + B_∞)`, uniformly over the family; see
`SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le`.
The same estimate holds over any measurable region containing the support of the datum, with
regularity required only near that support. For a finite-energy solution with tame almost complex
structures it gives the lower area bound `-2 (B₀ + B₁ + B_∞) ≤ ∫ u^* ω`
(`SmoothTwoForm.IsNondegenerate.neg_two_mul_sum_le_integral_eval₂_of_cappedComparisonPerturbation`).
These statements retain explicit integrability hypotheses on the energy and curvature, which a
`C¹` map of the plane satisfies as soon as its symplectic area density is integrable. The datum
vanishes outside the compact truncation, so its curvature is integrable along every continuous map
(`SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_cappedComparisonPerturbation`,
from `SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_of_isCompact`), and the energy
density, which is the area density there, is integrable exactly when the area density is
(`SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff`,
and `SymplecticForm.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff` for a vector
space target).
Hence, for a solution of the Floer equation of the comparison family with integrable area density
and area at most `A`, the energy over every region is at most `A + 2 (B₀ + B₁ + B_∞)`
(`SymplecticForm.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le`, and for a
manifold target
`SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le`).
This is the energy bound, uniform in `R` for a fixed area, from which compactness of the comparison
family over compact windows of `R` in the plane chart follows (in the namespace `SymplecticForm`,
`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison`), and
interior compactness at the long-neck end `R → ∞` on the pair of pants and the caps of the PSS
planes (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck`, and in a closed
manifold `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`).
Compactness near the pole `∞`, in the chart `y ↦ y⁻¹`, is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped`
(in the namespace `SymplecticForm`,
`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_inv`,
and in a closed manifold, in the namespace `SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_inv`).

## Main results

* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedPerturbation`: the energy
  identity on the capped three-pole sphere.
* `SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_cappedPerturbation`,
  `SymplecticForm.setIntegral_floerEnergyDensity_cappedPerturbation`: the energy identity over
  any region containing the truncation, for maps that are `C¹` near it.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation`: the
  energy identity along the comparison family.
* `SmoothTwoForm.IsNondegenerate.neg_integral_hamiltonianCurvature_cappedPerturbation_le`: the
  area of a solution bounds minus its integrated curvature.
* `SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff`,
  `SymplecticForm.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff`: finite energy
  is finite area along the comparison family.
* `SmoothTwoForm.IsNondegenerate.integrable_hamiltonianCurvature_cappedComparisonPerturbation`: the
  curvature along the comparison family is integrable along every continuous map.
* [`SmoothTwoForm.IsNondegenerate.abs_setIntegral_floerEnergyDensity_cappedComparisonPerturbation_sub_le`](https://taucetiproject.org/docs/TauCeti/Geometry/Symplectic/Floer/PairOfPants/Energy/Capped.html#TauCeti.SmoothTwoForm.IsNondegenerate.abs_setIntegral_floerEnergyDensity_cappedComparisonPerturbation_sub_le):
  the energy bound over a measurable region containing the support of the comparison datum.
* [`SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le`](https://taucetiproject.org/docs/TauCeti/Geometry/Symplectic/Floer/PairOfPants/Energy/Capped.html#TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le):
  the energy bound uniform over the comparison family on manifold targets.
* `SmoothTwoForm.IsNondegenerate.neg_two_mul_sum_le_integral_eval₂_of_cappedComparisonPerturbation`:
  the corresponding lower area bound for Floer solutions.
* `SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le`:
  the energy bound over any region for solutions of the comparison family with bounded area, on a
  manifold target.
* `SymplecticForm.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le`: the energy
  bound over any region for solutions of the comparison family with bounded area.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations, and Section 12.1, on the PSS isomorphism.
-/

public section

open Set Function MeasureTheory
open scoped Manifold
open TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ}

/-- Outside the truncation `S_{L + 3}`, in real coordinates, the capped perturbation vanishes on
every tangent vector. -/
private theorem cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation {a L : ℝ} {z : ℝ × ℝ}
    (hz : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (L + 3)) (v : ℂ) :
    (fun x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x v) = 0 :=
  funext fun x ↦ by simp [cappedPerturbation_eq_zero_of_notMem_truncation hz x]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M}

/-- **The energy identity on the capped three-pole sphere.** Let `K` be the capped perturbation
with scaling factor `a` and neck length `L`, built from period-one `C¹` Hamiltonians `H_q`, with
components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`.
For a `C¹` map `u` of the plane into a manifold with a nondegenerate two-form, whose energy density
and curvature term `R_K(u)` are integrable, the energy of `u` is its symplectic area plus the
integral of `R_K(u)`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cappedPerturbation [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (a L : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) :=
  hω.integral_floerEnergyDensity_of_hasCompactSupport hu
    (contMDiff_cappedPerturbation_apply hH hHs a L 1)
    (contMDiff_cappedPerturbation_apply hH hHs a L Complex.I)
    (hasCompactSupport_cappedPerturbation_apply a L u 1)
    (hasCompactSupport_cappedPerturbation_apply a L u Complex.I) hE hR

/-- **The energy identity on the capped three-pole sphere, localized near the truncation.** Let
`K` be the capped perturbation with scaling factor `a` and neck length `L`, built from period-one
`C¹` Hamiltonians `H_q` on a finite-dimensional manifold with a nondegenerate two-form, with
components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate `z = s + i t` of `ℂ`.
Let `u` be `C¹` over an open neighbourhood `U` of the truncation `S_{L + 3}`. Then for every
set `D ⊇ S_{L + 3}` over which the energy density and the curvature `R_K(u)` are
integrable,

`∫_D E = ∫_D u^* ω + ∫_D R_K(u)`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_cappedPerturbation [FiniteDimensional ℝ E]
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (a L : ℝ)
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' truncation (L + 3) ⊆ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hTD : Complex.equivRealProdCLM.symm ⁻¹' truncation (L + 3) ⊆ D)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u) D)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) D) :
    ∫ z in D, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in D, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∫ z in D, ω.hamiltonianCurvature
          (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) :=
  hω.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero hU hu
    (contMDiff_cappedPerturbation_apply hH hHs a L 1).contMDiffOn
    (contMDiff_cappedPerturbation_apply hH hHs a L Complex.I).contMDiffOn
    (isCompact_preimage_truncation _) hTU
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz 1)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz Complex.I)
    hTD hE hR

/-- **The energy identity along the comparison family.** For every `R`, the energy of a map of the
plane for the datum `K_R` of the comparison family is its symplectic area plus the integral of
`R_{K_R}(u)`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cappedComparisonPerturbation
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (R : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      (∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  simp only [cappedComparisonPerturbation_def] at hE hR ⊢
  exact hω.integral_floerEnergyDensity_cappedPerturbation hH hHs _ _ hu hE hR

/-- **Finite energy is finite area along the comparison family.** For period-one `C¹` Hamiltonians
on a finite-dimensional manifold with a nondegenerate two-form and every `R`, the Floer energy
density of a `C¹` map `u` of the plane for the datum `K_R` is integrable exactly when its symplectic
area density `ω(∂ₛu, ∂ₜu)` is, since the datum vanishes outside a compact truncation of the pair
of pants. -/
theorem IsNondegenerate.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (R : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) ↔
      Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) := by
  simp only [cappedComparisonPerturbation_def]
  exact hω.integrable_floerEnergyDensity_iff_of_isCompact
    (contMDiff_cappedPerturbation_apply hH hHs _ _ 1)
    (contMDiff_cappedPerturbation_apply hH hHs _ _ Complex.I) (isCompact_preimage_truncation _)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz 1)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz Complex.I) hu

/-- **The curvature along the comparison family is integrable.** For period-one `C¹` Hamiltonians on
a finite-dimensional manifold with a nondegenerate two-form and every `R`, the curvature term
`R_{K_R}(u)` of the datum `K_R` is integrable along every continuous map `u` of the plane, since the
datum vanishes outside a compact truncation of the pair of pants. -/
theorem IsNondegenerate.integrable_hamiltonianCurvature_cappedComparisonPerturbation
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (R : ℝ)
    (hu : Continuous u) :
    Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z) := by
  simp only [cappedComparisonPerturbation_def]
  exact hω.integrable_hamiltonianCurvature_of_isCompact
    (contMDiff_cappedPerturbation_apply hH hHs _ _ 1)
    (contMDiff_cappedPerturbation_apply hH hHs _ _ Complex.I) (isCompact_preimage_truncation _)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz 1)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz Complex.I)
    hu.continuousOn

/-- **The unperturbed end of the comparison family.** For `R = 0` the datum vanishes, and the
energy density of any map of the plane is its symplectic area density. -/
theorem floerEnergyDensity_cappedComparisonPerturbation_zero (ω : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H 0 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H 0 (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) := by
  simp

/-- **The area of a solution bounds minus its integrated curvature.** If `u` solves the Floer
equation `(du - X_K)^{0,1} = 0` for the capped perturbation, with almost complex structures `J z`
tamed by the two-form, then minus the integral of `R_K(u)` is at most the symplectic area of
`u`. -/
theorem IsNondegenerate.neg_integral_hamiltonianCurvature_cappedPerturbation_le
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (a L : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) :
    -∫ z, ω.hamiltonianCurvature
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z) ≤
      ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) := by
  have h := hω.integral_floerEnergyDensity_cappedPerturbation hH hHs a L hu hE hR
  have hE₀ := integral_nonneg (μ := volume) (f := ω.floerEnergyDensity
    (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
    fun z ↦ floerEnergyDensity_nonneg hω (hJ z) (hfloer z)
  linarith

/-- The energy differs from area by at most `2 ∑ q, B q`, uniformly over the capped comparison
family on a manifold target. The region `D` need only contain the support truncation, and `u`
need only be `C¹` on an open neighbourhood of that truncation. No regularity outside this
neighbourhood is required; integrability of energy and curvature over `D` is retained explicitly. -/
theorem IsNondegenerate.abs_setIntegral_floerEnergyDensity_cappedComparisonPerturbation_sub_le
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR₀ : 0 ≤ R)
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' truncation (comparisonNeckLength R + 3) ⊆ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hTD : Complex.equivRealProdCLM.symm ⁻¹' truncation (comparisonNeckLength R + 3) ⊆ D)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) D)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) D) :
    |(∫ z in D, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) -
      ∫ z in D, (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)| ≤ 2 * ∑ q, B q := by
  rw [cappedComparisonPerturbation_def] at hE hR
  have hid := hω.setIntegral_floerEnergyDensity_cappedPerturbation hH hHs
    (comparisonCutoff R) (comparisonNeckLength R) hU hTU hu hTD hE hR
  rw [← cappedComparisonPerturbation_def] at hid
  rw [hid, add_sub_cancel_left]
  exact ω.abs_setIntegral_hamiltonianCurvature_cappedComparisonPerturbation_le hH hHs hB hR₀ u D

/-- For a `C¹` map into a manifold, with integrable energy and curvature, the energy of every
member of the capped comparison family differs from its area by at most `2 ∑ q, B q`. The
constant is independent of the neck lengths and remains valid at the zero-Hamiltonian endpoint. -/
theorem IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) :
    |(∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) -
      ∫ z, (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)| ≤ 2 * ∑ q, B q := by
  simpa only [Measure.restrict_univ] using
    hω.abs_setIntegral_floerEnergyDensity_cappedComparisonPerturbation_sub_le hH hHs hB hR₀
      isOpen_univ (subset_univ _) hu.contMDiffOn (subset_univ _)
      hE.integrableOn hR.integrableOn

/-- A finite-energy Floer solution of the capped comparison family, with tame almost complex
structures, has area at least `-2 ∑ q, B q`, uniformly in the comparison parameter. In particular
maps below this area threshold cannot be solutions, even along arbitrarily long necks. -/
theorem IsNondegenerate.neg_two_mul_sum_le_integral_eval₂_of_cappedComparisonPerturbation
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)) :
    -(2 * ∑ q, B q) ≤ ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) := by
  have hbound := hω.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le
    hH hHs hB hR₀ hu hE hR
  have hnonneg := integral_nonneg (μ := volume) (f := ω.floerEnergyDensity
    (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I) u)
    fun z ↦ floerEnergyDensity_nonneg hω (hJ z) (hfloer z)
  linarith [(abs_le.mp hbound).2]

/-- **The energy of the comparison family on any region, for a manifold target.** For a
nondegenerate two-form on a finite-dimensional manifold, period-one `C¹` Hamiltonians with
`|H_q| ≤ B_q` and `R ≥ 0`, the Floer energy over any set of a `C¹` solution of the Floer equation of
the comparison family, for tame almost complex structures, with integrable symplectic area density
and symplectic area at most `A`, is at most `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A : ℝ} (hR₀ : 0 ≤ R)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) (S : Set (ℝ × ℝ)) :
    ∫ z in S, ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z ≤ A + 2 * ∑ q, B q := by
  have hE := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu).2 hA
  have hR := hω.integrable_hamiltonianCurvature_cappedComparisonPerturbation hH hHs R hu.continuous
  have hbound := hω.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le
    hH hHs hB hR₀ hu hE hR
  refine (setIntegral_le_integral hE (Filter.Eventually.of_forall fun z ↦
    floerEnergyDensity_nonneg hω (hJ z) (hfloer z))).trans ?_
  linarith [(abs_sub_le_iff.1 hbound).1]

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The energy identity on the capped three-pole sphere, localized near the truncation, for a
vector space target.** Let `K` be the capped perturbation with scaling factor `a` and neck length
`L`, built from period-one `C¹` Hamiltonians `H_q` on a symplectic vector space. Let `u` be `C¹`
over an open neighbourhood `U` of the truncation `S_{L + 3}`. Then for every measurable set
`D ⊇ S_{L + 3}` over which the energy density is integrable,

`∫_D E = ∫_D u^* ω + ∫_D R_K(u)`. -/
theorem setIntegral_floerEnergyDensity_cappedPerturbation (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (a L : ℝ)
    {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hTU : Complex.equivRealProdCLM.symm ⁻¹' truncation (L + 3) ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hD : MeasurableSet D)
    (hTD : Complex.equivRealProdCLM.symm ⁻¹' truncation (L + 3) ⊆ D)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u) D) :
    ∫ z in D, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z in D, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        ∫ z in D, ω.hamiltonianCurvature
          (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation a L H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) :=
  ω.setIntegral_floerEnergyDensity_of_forall_notMem_eq_zero hU hu
    (contDiff_cappedPerturbation_apply hH hHs a L 1).contDiffOn
    (contDiff_cappedPerturbation_apply hH hHs a L Complex.I).contDiffOn
    (isCompact_preimage_truncation _) hTU
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz 1)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz Complex.I)
    hD hTD hE

/-- **Finite energy is finite area along the comparison family, for a vector space target.** For
period-one `C¹` Hamiltonians on a symplectic vector space and every `R`, the Floer energy density of
a `C¹` map `u` of the plane for the datum `K_R` is integrable exactly when its symplectic area
density `ω(∂ₛu, ∂ₜu)` is. -/
theorem integrable_floerEnergyDensity_cappedComparisonPerturbation_iff (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (R : ℝ)
    (hu : ContDiff ℝ 1 u) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) ↔
      Integrable fun z ↦ ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) := by
  simp only [cappedComparisonPerturbation_def]
  exact ω.integrable_floerEnergyDensity_iff_of_isCompact
    (contDiff_cappedPerturbation_apply hH hHs _ _ 1)
    (contDiff_cappedPerturbation_apply hH hHs _ _ Complex.I) (isCompact_preimage_truncation _)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz 1)
    (fun _ hz ↦ cappedPerturbation_apply_eq_zero_of_notMem_preimage_truncation hz Complex.I) hu

/-- **The energy identity along the comparison family, for a vector space target.** For every
member `K_R` of the comparison family, built from period-one `C¹` Hamiltonians on a symplectic
vector space, and every `C¹` map `u` of finite energy, the energy over the whole plane is
`∫ u^* ω + ∫ R_{K_R}(u)`. The curvature term is integrable automatically. -/
theorem integral_floerEnergyDensity_cappedComparisonPerturbation (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (R : ℝ)
    (hu : ContDiff ℝ 1 u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x
        Complex.I) u)) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      (∫ z, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  rw [cappedComparisonPerturbation_def] at hE ⊢
  simpa only [Measure.restrict_univ] using
    ω.setIntegral_floerEnergyDensity_cappedPerturbation hH hHs _ _ isOpen_univ (subset_univ _)
      hu.contDiffOn MeasurableSet.univ (subset_univ _) hE.integrableOn

/-- **The energy bound is uniform over the comparison family.** For a symplectic vector space
target, period-one `C¹` Hamiltonians with `|H_q| ≤ B_q`, a `C¹` map `u` of the plane and `R ≥ 0`,
if the energy density of `u` for the datum `K_R` is integrable, then the energy of `u` differs
from its symplectic area by at most `2 (B₀ + B₁ + B_∞)`. -/
theorem abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {R : ℝ} (hR₀ : 0 ≤ R) (hu : ContDiff ℝ 1 u)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u)) :
    |(∫ z, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) -
      ∫ z, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)| ≤
        2 * ∑ q, B q := by
  have hHs' (q : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) 1 (uncurry (H q)) := by
    have h := (hHs q).contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hbound :=
    ω.constSmooth.abs_setIntegral_hamiltonianCurvature_cappedComparisonPerturbation_le hH hHs' hB
      hR₀ u univ
  simp only [Measure.restrict_univ, hamiltonianCurvature_constSmooth] at hbound
  rw [ω.integral_floerEnergyDensity_cappedComparisonPerturbation hH hHs R hu hE,
    add_sub_cancel_left]
  exact hbound

/-- **The energy of the comparison family on any region.** For a symplectic vector space target,
period-one `C¹` Hamiltonians with `|H_q| ≤ B_q`, an `ω`-compatible `J₀`, `ω`-tame end structures
`J_q` and `R ≥ 0`, the Floer energy over any set of a `C¹` solution of the Floer equation of the
comparison family with integrable symplectic area density and symplectic area at most `A` is at
most `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t x, ω.Tames (J q t x)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {R A : ℝ} (hR : 0 ≤ R) (hu : ContDiff ℝ 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (cappedComparisonAlmostComplex h₀ J hJ R (Complex.equivRealProdCLM.symm z) (u z))
      (ω.perturbedFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V))
    (hA : Integrable fun z ↦
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag))
    (harea : ∫ z, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) ≤ A)
    (S : Set (ℝ × ℝ)) :
    ∫ z in S, ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z ≤ A + 2 * ∑ q, B q := by
  have hint := (ω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R hu).2 hA
  have habs := ω.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le hH hHs hB hR
    hu hint
  refine (setIntegral_le_integral hint (Filter.Eventually.of_forall fun z ↦
    ω.floerEnergyDensity_nonneg ?_ (hfl z))).trans ?_
  · rw [cappedComparisonAlmostComplex_def]
    exact tames_cappedAlmostComplex h₀ _ _ _ _
  · linarith [(abs_sub_le_iff.1 habs).1]

end TauCeti.SymplecticForm
