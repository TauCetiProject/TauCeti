/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The energy identity on the pair of pants for a manifold target

Let `M` be a finite-dimensional manifold with a nondegenerate two-form `ω`, such as a closed
symplectic manifold, let `K` be a `C¹` Hamiltonian perturbation datum on `S × M` (where
`S = ℂ ∖ {0, 1}` is the pair of pants) which is `H_q(t) dt` beyond some height `T₀` on each of its
three ends, for period-one Hamiltonians `H_q`, and let `u` be a `C¹` map from `S` to `M`. As `ω`
need not be exact, the symplectic area `∫ u^*ω` stays a separate term: if on each end `q` the
integrals `∫₀¹ H_q(t, u(φ_q(s, t))) dt` tend to `h_q` as the signed longitudinal coordinate
`±s → ∞`, then

`E(u) = ∫ u^*ω + h₀ + h₁ - h_∞ - ∫_S R_K(u)`,

where `E(u)` is the integral of the Floer energy density and `R_K` is the curvature of `K`. It
holds when the energy density, the area density, and the curvature term are integrable, and also
when the energy density is merely nonnegative, as it is for a solution of the Floer equation with
tamed almost complex structures, and the area density and curvature term are integrable; then the
energy is finite and the energy density is integrable. Without assuming convergence of the end
integrals, uniform bounds `|∫₀¹ H_q(t, u(φ_q(s, t))) dt| ≤ C_q` beyond `max 2 T₀` still yield the
upper bound `E(u) ≤ ∫ ‖u^*ω‖ + ∑_q C_q + ∫ ‖R_K(u)‖`.

Below the height `T₀`, `K` is only required to be `C¹`; beyond `T₀` it must equal `H_q(t) dt`.
The identity therefore covers the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation`, the family obtained from it by inserting continuation
necks on the ends, and its sums with compactly supported variations of the Hamiltonian term in the
core of `S`, such as the variations used to achieve transversality.

The symplectic vector space counterpart, where `ω = dλ` is exact and the area combines with the
end Hamiltonian integrals into Hamiltonian actions, is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity`. Both files share the smooth
truncation cutoff `TauCeti.Floer.truncationCutoff` from
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff`.

## Main results

* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm`: the
  energy identity for a manifold target and an integrable energy density, in terms of the area
  and the limits of the end-loop integrals of the Hamiltonians.
* `SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm`,
  `SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_of_eq_smul_endAngularForm`: the
  energy identity for a manifold target and a nonnegative energy density, which is then
  integrable.
* `SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_of_isComplexLinearMap`: the
  energy density of a Floer solution for tamed structures is integrable over `S`.
* `SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_le_of_eq_smul_endAngularForm`:
  an upper bound on a nonnegative energy density from uniform bounds on the end-loop integrals,
  without asymptotic convergence.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimate for the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  energy identity for Hamiltonian perturbations on punctured surfaces.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8, on perturbation data on
  surfaces with strip-like ends and their energy.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M} {T₀ : ℝ}

section Parts

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- A datum which is `C¹` on `S × M`, evaluated along a map which is `C¹` on `S`, is `C¹` on
`S`. -/
private theorem contDiffOn_perturbation_comp
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (v : ℂ) :
    ContDiffOn ℝ 1 (fun z ↦ K (Complex.equivRealProdCLM.symm z) (u z) v)
      thricePuncturedSphereReal :=
  contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt hK v).comp
      (contMDiffOn_id.prodMk hu) fun _ hz ↦ ⟨hz, mem_univ _⟩

/-- On `S`, the energy density plus the curvature is the symplectic area density plus the
exterior derivative `∂_s(K_t(u)) - ∂_t(K_s(u))` of the one-form `K(u)`. -/
private theorem IsNondegenerate.floerEnergyDensity_add_hamiltonianCurvature_eq
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z +
      ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) =
      (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) +
        (fderiv ℝ (fun w ↦ K (Complex.equivRealProdCLM.symm w) (u w) Complex.I) z
            stdComplexLineReal -
          fderiv ℝ (fun w ↦ K (Complex.equivRealProdCLM.symm w) (u w) 1) z stdComplexLineImag) := by
  have hzS : (z, u z) ∈ thricePuncturedSphereReal ×ˢ (univ : Set M) := ⟨hz, mem_univ _⟩
  have hKz (v : ℂ) :=
    ((contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt hK v).contMDiffAt
      ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds hzS)).mdifferentiableAt
        one_ne_zero
  rw [hω.floerEnergyDensity_eq ((hu.contMDiffAt
    (isOpen_thricePuncturedSphereReal.mem_nhds hz)).mdifferentiableAt one_ne_zero) (hKz 1)
    (hKz Complex.I)]
  ring

/-- The two-form `dχ ∧ K(u)` for the cutoff `χ` at height `T` and the one-form `K(u)`, evaluated
on `(∂_s, ∂_t)`. -/
private noncomputable def boundaryForm (K : ℂ → M → ℂ →L[ℝ] ℝ) (u : ℝ × ℝ → M) (T : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ (truncationCutoff T) z stdComplexLineReal *
      K (Complex.equivRealProdCLM.symm z) (u z) Complex.I -
    fderiv ℝ (truncationCutoff T) z stdComplexLineImag *
      K (Complex.equivRealProdCLM.symm z) (u z) 1

omit [IsManifold I (⊤ : ℕ∞) M] in
private theorem integrable_boundaryForm
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (T : ℝ) :
    Integrable (boundaryForm K u T) :=
  (integrable_fderiv_truncationCutoff_mul_of_continuousOn T _
    (contDiffOn_perturbation_comp hK hu Complex.I).continuousOn).sub
    (integrable_fderiv_truncationCutoff_mul_of_continuousOn T _
      (contDiffOn_perturbation_comp hK hu 1).continuousOn)

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The exterior derivative of `K(u)`, weighted by the cutoff at height `T`, integrates to minus
the integral of `dχ ∧ K(u)`. -/
private theorem integral_truncationCutoff_mul_exteriorDeriv_eq
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) (T : ℝ) :
    ∫ z, (truncationCutoff T z * fderiv ℝ
      (fun w ↦ K (Complex.equivRealProdCLM.symm w) (u w) Complex.I) z stdComplexLineReal -
        truncationCutoff T z * fderiv ℝ
          (fun w ↦ K (Complex.equivRealProdCLM.symm w) (u w) 1) z stdComplexLineImag) =
      -∫ z, boundaryForm K u T z := by
  have hS := contDiffOn_perturbation_comp hK hu 1
  have hT := contDiffOn_perturbation_comp hK hu Complex.I
  rw [integral_sub (integrable_truncationCutoff_mul_fderiv T hT _)
    (integrable_truncationCutoff_mul_fderiv T hS _), integral_truncationCutoff_mul_fderiv T hT,
    integral_truncationCutoff_mul_fderiv T hS]
  unfold boundaryForm
  rw [integral_sub (integrable_fderiv_truncationCutoff_mul_of_continuousOn T _ hT.continuousOn)
    (integrable_fderiv_truncationCutoff_mul_of_continuousOn T _ hS.continuousOn)]
  ring

/-- **Integration by parts against the cutoff, for a manifold target.** The energy density,
weighted by the cutoff at height `T`, is integrable, and its integral is the weighted symplectic
area, minus the integral of `dχ ∧ K(u)`, minus the weighted curvature. -/
private theorem IsNondegenerate.integral_truncationCutoff_mul_floerEnergyDensity_eq
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) (T : ℝ) :
    Integrable (fun z ↦ truncationCutoff T z * ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ∧
      ∫ z, truncationCutoff T z * ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
        (∫ z, truncationCutoff T z *
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) -
          (∫ z, boundaryForm K u T z) -
          ∫ z, truncationCutoff T z * ω.hamiltonianCurvature
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hparts := integral_truncationCutoff_mul_exteriorDeriv_eq hK hu T
  set χ := truncationCutoff T
  set a : ℝ × ℝ → ℝ := fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)
  set r : ℝ × ℝ → ℝ := fun z ↦ ω.hamiltonianCurvature
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)
  set dT : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ
    (fun w ↦ K (Complex.equivRealProdCLM.symm w) (u w) Complex.I) z stdComplexLineReal
  set dS : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ
    (fun w ↦ K (Complex.equivRealProdCLM.symm w) (u w) 1) z stdComplexLineImag
  -- The area density of a map which is `C¹` on `S` is continuous on `S`.
  have ha := (ω.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv
    isOpen_thricePuncturedSphereReal hu stdComplexLineReal stdComplexLineImag
  simp only [← SmoothBundleForm.eval₂_apply] at ha
  have hχa : Integrable fun z ↦ χ z * a z :=
    integrable_truncationCutoff_mul_of_continuousOn T ha
  have hχd' : Integrable fun z ↦ χ z * dT z - χ z * dS z :=
    (integrable_truncationCutoff_mul_fderiv T (contDiffOn_perturbation_comp hK hu Complex.I) _).sub
      (integrable_truncationCutoff_mul_fderiv T (contDiffOn_perturbation_comp hK hu 1) _)
  have hχad : Integrable fun z ↦ χ z * a z + (χ z * dT z - χ z * dS z) := hχa.add hχd'
  have hχr : Integrable fun z ↦ χ z * r z :=
    hR.bdd_mul (c := 1) (contDiff_truncationCutoff T (n := 1)).continuous.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (truncationCutoff_mem_Icc T z).1]
        exact (truncationCutoff_mem_Icc T z).2)
  -- Pointwise, the weighted energy density is the weighted area, plus the weighted exterior
  -- derivative of `K(u)`, minus the weighted curvature; off `S` the cutoff vanishes.
  have hpt : (fun z ↦ χ z * ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) =
      fun z ↦ χ z * a z + (χ z * dT z - χ z * dS z) - χ z * r z := by
    funext z
    by_cases hz : z ∈ thricePuncturedSphereReal
    · linear_combination χ z * hω.floerEnergyDensity_add_hamiltonianCurvature_eq hK hu hz
    · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hz (mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff h)
      simp [h0]
  rw [hpt]
  refine ⟨hχad.sub hχr, ?_⟩
  rw [integral_sub hχad hχr, integral_add hχa hχd', hparts]
  ring

end Parts

section Ends

omit [TopologicalSpace M] in
/-- **The boundary term in end coordinates, for a manifold target.** On the end `q`, for `T ≥ 0`
with `K = H_q dt` beyond height `T₀ ≤ T`, the two-form `dχ ∧ K(u)`, transported to the
coordinates of the end with its Jacobian, is `-±β'(±s - T) H_q(t, u(φ_q(s, t)))`. -/
private theorem abs_det_mul_boundaryForm_endChart
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) {T : ℝ} (hT : 0 ≤ T) (hT₀ : T₀ ≤ T) {q : Puncture}
    {ζ : ℝ × ℝ} (hζ : 0 < q.endSign * ζ.1) :
    |(fderiv ℝ (endChart q) ζ).det| * boundaryForm K u T (endChart q ζ) =
      -(q.endSign * deriv smoothTransition (q.endSign * ζ.1 - T) * H q ζ.2 (u (endChart q ζ))) := by
  rw [boundaryForm, abs_det_mul_fderiv_truncationCutoff_wedge_endChart hT hζ.le]
  -- The value of `K(u)` on `dφ_q(∂_t)` is the pullback of `K` along the end chart on `∂_t`.
  have hα := perturbationPullback_apply (endChart q)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ
    (u (endChart q ζ))
  rw [← hα]
  -- Where `β'(±s - T) ≠ 0`, the end coordinate satisfies `±s ≥ T ≥ T₀`, so `K = H_q dt` there.
  by_cases hs : T₀ ≤ q.endSign * ζ.1
  · rw [perturbationPullback_endChart_stdComplexLineImag_of_le (hKH q) (hH q) hs]
  · rw [smoothTransition.deriv_of_nonpos (by linarith)]
    ring

omit [TopologicalSpace M] in
/-- On the end `q`, the integral of `H_q(t, u(φ_q(s, t)))` over `[-1/2, 1/2)` is its integral over
the period `[0, 1]`. -/
private theorem integral_Ico_eq_intervalIntegral (hH : ∀ q, Periodic (H q) 1) (q : Puncture)
    (s : ℝ) :
    ∫ t in Ico (-1 / 2 : ℝ) (1 / 2), H q t (u (endChart q (s, t))) =
      ∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t))) := by
  have hper : Periodic (fun t ↦ H q t (u (endChart q (s, t)))) 1 := fun t ↦ by
    simp only [endChart_add_one, hH q t]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    hper.intervalIntegral_neg_div_two_eq]

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- **The boundary term on one end, for a manifold target.** For `T ≥ 2` with `K = H_q dt` beyond
height `T₀ ≤ T`, the integral of `dχ ∧ K(u)` over the end `q` is `-±∫ β'(±s - T) h_q(s) ds`,
where `h_q(s) = ∫₀¹ H_q(t, u(φ_q(s, t))) dt`; the weighted integrals `h_q` are integrable. -/
private theorem integral_image_endChart_boundaryForm
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {T : ℝ} (hT : 2 ≤ T)
    (hT₀ : T₀ ≤ T) (q : Puncture) :
    ∫ z in endChart q '' endStrip q, boundaryForm K u T z =
        -(q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - T) *
          ∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t)))) ∧
      Integrable fun s ↦ deriv smoothTransition (q.endSign * s - T) *
        ∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t))) :=
  integral_image_endChart_eq_of_aeEq
    (fun ζ ↦ -(q.endSign * deriv smoothTransition (q.endSign * ζ.1 - T) *
      H q ζ.2 (u (endChart q ζ))))
    (integrable_boundaryForm hK hu T).integrableOn
    ((ae_restrict_iff' (measurableSet_endStrip q)).2 <| ae_of_all _ fun ζ hζ ↦ by
      dsimp only
      rw [smul_eq_mul]
      exact abs_det_mul_boundaryForm_endChart hKH hH (by linarith) hT₀
        (endSign_mul_pos_of_mem_endStrip hζ))
    (ae_of_all _ fun s ↦ by
      dsimp only
      rw [integral_neg, integral_const_mul, integral_Ico_eq_intervalIntegral hH q s]
      ring)
    <| ae_of_all _ fun s hs ↦ by
      have : q.endSign * s ≤ 1 / 2 := not_lt.1 hs
      simp [smoothTransition.deriv_of_nonpos (by linarith : q.endSign * s - T ≤ 0)]

/-- **The truncated energy identity, for a manifold target.** For `T ≥ 2` with `K = H_q dt`
beyond height `T₀ ≤ T`, the energy density weighted by the cutoff at height `T` integrates to the
weighted symplectic area, plus the signed sum over the three ends of the integrals
`h_q(s) = ∫₀¹ H_q(t, u(φ_q(s, t))) dt` averaged against `β'(±s - T)`, minus the weighted
curvature. -/
private theorem IsNondegenerate.integral_truncationCutoff_mul_floerEnergyDensity_eq_sum
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {T : ℝ} (hT : 2 ≤ T) (hT₀ : T₀ ≤ T) :
    ∫ z, truncationCutoff T z * ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z, truncationCutoff T z *
          (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∑ q, q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - T) *
          ∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t)))) -
        ∫ z, truncationCutoff T z * ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hzero (z : ℝ × ℝ) (hz : z ∉ ⋃ q, endChart q '' endStrip q) : boundaryForm K u T z = 0 := by
    simp [boundaryForm, fderiv_truncationCutoff_eq_zero (by linarith : 1 / 2 ≤ T) hz]
  rw [(hω.integral_truncationCutoff_mul_floerEnergyDensity_eq hK hu hR T).2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_iUnion_fintype measurableSet_image_endChart_endStrip pairwise_disjoint_image_endChart
      fun q ↦ (integrable_boundaryForm hK hu T).integrableOn]
  simp only [fun q ↦ (integral_image_endChart_boundaryForm hK hKH hH hu hT hT₀ q).1,
    Finset.sum_neg_distrib]
  ring

end Ends

section Limit

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

omit [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] in
/-- As the height tends to infinity, the integrals of the end Hamiltonians averaged against
`β'(±s - T)` tend to their limits along the ends. -/
private theorem tendsto_sum_integral_deriv_smoothTransition_mul
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {h : Puncture → ℝ}
    (hh : ∀ q, Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (h q))) :
    Tendsto (fun T ↦ ∑ q, q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - T) *
      ∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t)))) atTop (𝓝 (∑ q, q.endSign * h q)) :=
  tendsto_finsetSum _ fun q _ ↦ by
    have hlim := smoothTransition.tendsto_integral_deriv_mul_sub_mul
      (by simpa only [Puncture.inv_endSign] using hh q)
      (eventually_ge_atTop (max 2 T₀) |>.mono fun T hT ↦
        (integral_image_endChart_boundaryForm hK hKH hH hu (le_of_max_le_left hT)
          (le_of_max_le_right hT) q).2)
    rw [abs_endSign, inv_one, one_mul] at hlim
    exact hlim.const_mul _

/-- **The energy identity for perturbations that are cylindrical on the ends, for a manifold
target.** Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a
closed symplectic manifold. Let `K` be a perturbation datum on `S = ℂ ∖ {0, 1}` which is `C¹` on
`S × M`, with components `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)` in the global coordinate
`z = s + i t`, and which is `H_q(t) dt` beyond the height `T₀` on each end `q`, for period-one
Hamiltonians `H_q`. Let `u` be a map which is `C¹` on `S`, whose Floer energy density, symplectic
area density and curvature term `R_K(u)` are integrable. If on each end `q` the integrals
`∫₀¹ H_q(t, u(φ_q(s, t))) dt` tend to `h_q` as `±s → ∞`, then
`∫ E = ∫ u^*ω + h₀ + h₁ - h_∞ - ∫ R_K(u)`. Below the height `T₀` the datum is only required to be
`C¹`, as for the pair of pants with continuation necks or with compactly supported variations. -/
theorem IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hE : Integrable (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {h : Puncture → ℝ}
    (hh : ∀ q, Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (h q))) :
    ∫ z, ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      (∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * h q -
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- Both sides are the limits as `T → ∞` of the two sides of the truncated identity, the
  -- weighted integrals converging by dominated convergence.
  refine tendsto_nhds_unique (tendsto_integral_truncationCutoff_mul hE) ?_
  refine ((((tendsto_integral_truncationCutoff_mul hA).add
    (tendsto_sum_integral_deriv_smoothTransition_mul hK hKH hH hu hh)).sub
      (tendsto_integral_truncationCutoff_mul hR))).congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 T₀)] with T hT
  exact (hω.integral_truncationCutoff_mul_floerEnergyDensity_eq_sum hK hKH hH hu hR
    (le_of_max_le_left hT) (le_of_max_le_right hT)).symm

/-- **The energy identity for a nonnegative energy density, for a manifold target.** Under the
hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm`, suppose
that the Floer energy density of `u` is nonnegative on `S`, as it is for a solution of the Floer
equation with tamed almost complex structures. Then no integrability of the energy density is
needed: the energy of `u`, as a Lebesgue integral, is
`E = ∫ u^*ω + h₀ + h₁ - h_∞ - ∫ R_K(u)`, and in particular it is finite. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {h : Puncture → ℝ}
    (hh : ∀ q, Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (h q))) :
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) =
      ENNReal.ofReal ((∫ z, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * h q -
        ∫ z, ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) := by
  have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) + max 2 T₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique (tendsto_ofReal_integral_truncationCutoff_mul (max 2 T₀)
      (ae_mem_thricePuncturedSphereReal.mono he) fun n ↦
    (hω.integral_truncationCutoff_mul_floerEnergyDensity_eq hK hu hR (n + max 2 T₀)).1) ?_
  simp only [fun n : ℕ ↦
    hω.integral_truncationCutoff_mul_floerEnergyDensity_eq_sum (T := n + max 2 T₀)
      hK hKH hH hu hR (by linarith [n.cast_nonneg (α := ℝ), le_max_left 2 T₀])
      (by linarith [n.cast_nonneg (α := ℝ), le_max_right 2 T₀])]
  exact (ENNReal.continuous_ofReal.tendsto _).comp
    ((((tendsto_integral_truncationCutoff_mul hA).comp hT).add
      ((tendsto_sum_integral_deriv_smoothTransition_mul hK hKH hH hu hh).comp hT)).sub
      ((tendsto_integral_truncationCutoff_mul hR).comp hT))

/-- **A nonnegative energy density is integrable, for a manifold target.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm`, the
Floer energy density of `u` is integrable, so
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_of_eq_smul_endAngularForm` applies to
it. -/
theorem IsNondegenerate.integrable_floerEnergyDensity_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {h : Puncture → ℝ}
    (hh : ∀ q, Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (h q))) :
    Integrable (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  -- The energy density is a limit of the integrable weighted densities, hence measurable.
  have hm : AEStronglyMeasurable (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n : ℕ ↦ fun z ↦
      truncationCutoff n z * ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
      (fun n ↦ (hω.integral_truncationCutoff_mul_floerEnergyDensity_eq hK hu hR n).1.1) ?_
    filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz
    simpa using ((tendsto_truncationCutoff hz).comp tendsto_natCast_atTop_atTop).mul_const _
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (g := fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)) (by
        filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz
        exact Real.eNorm_eq_ofReal (he z hz)),
    hω.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm hK hKH hH hu he hA hR hh]
  exact ENNReal.ofReal_lt_top

/-- **The energy density of a Floer solution for tamed structures is integrable over `S`, for a
manifold target.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integrable_floerEnergyDensity_of_eq_smul_endAngularForm`, with the
area density and curvature term integrable over `S`, let `u` solve the Floer equation
`(du - X_K)^{0,1} = 0` on `S` for structures `J z` tamed by `ω`. Then its energy density, which is
nonnegative, is integrable over `S`. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_of_isComplexLinearMap
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal)
    {h : Puncture → ℝ}
    (hh : ∀ q, Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, H q t (u (endChart q (q.endSign * σ, t))))
      atTop (𝓝 (h q)))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal := by
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal] at hA hR
  exact (hω.integrable_floerEnergyDensity_of_eq_smul_endAngularForm hK hKH hH hu
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)) hA hR hh).integrableOn

/-- **An upper bound on a nonnegative energy density, without asymptotic convergence.** For `ω`
nondegenerate on a finite-dimensional manifold `M`, `K` of class `C¹` on `S × M` equal to
`H_q(t) dt` beyond `T₀` on each end `q` for `1`-periodic Hamiltonians `H_q`, and `u` of class `C¹`
on `S` with nonnegative Floer energy density and integrable area density and curvature, if
`|∫₀¹ H_q(t, u(φ_q(s, t))) dt| ≤ C q` for `±s ≥ max 2 T₀`, then the Lebesgue integral of the Floer
energy density is at most `∫ ‖u^*ω‖ + ∑_q C_q + ∫ ‖R_K(u)‖`. -/
theorem IsNondegenerate.lintegral_floerEnergyDensity_le_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (hR : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    {C : Puncture → ℝ}
    (hC : ∀ q s, max 2 T₀ ≤ q.endSign * s →
      |∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t)))| ≤ C q) :
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤
      ENNReal.ofReal ((∫ z, ‖(SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)‖) +
        ∑ q, C q +
        ∫ z, ‖ω.hamiltonianCurvature
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖) := by
  have hbnd_end (n : ℕ) (q : Puncture) :
      ‖q.endSign * ∫ s, deriv smoothTransition (q.endSign * s - (n + max 2 T₀)) *
          ∫ t in (0 : ℝ)..1, H q t (u (endChart q (s, t)))‖ ≤ C q := by
    rw [norm_mul, Real.norm_eq_abs q.endSign, abs_endSign, one_mul]
    refine (norm_integral_le_of_norm_le
      (((smoothTransition.integrable_deriv.comp_sub_right (n + max 2 T₀)).comp_mul_left'
        q.endSign_ne_zero).mul_const (C q)) (Eventually.of_forall fun s ↦ ?_)).trans_eq ?_
    · by_cases hs : q.endSign * s - (n + max 2 T₀) ≤ 0
      · simp [smoothTransition.deriv_of_nonpos hs]
      · rw [norm_mul, Real.norm_of_nonneg smoothTransition.monotone.deriv_nonneg]
        exact mul_le_mul_of_nonneg_left
          ((Real.norm_eq_abs _).trans_le (hC q s (by linarith [n.cast_nonneg (α := ℝ)])))
          smoothTransition.monotone.deriv_nonneg
    · rw [integral_mul_const, smoothTransition.integral_deriv_mul_sub, abs_endSign, inv_one,
        one_mul]
  refine le_of_tendsto' (tendsto_ofReal_integral_truncationCutoff_mul (max 2 T₀)
      (ae_mem_thricePuncturedSphereReal.mono he) fun n ↦
    (hω.integral_truncationCutoff_mul_floerEnergyDensity_eq hK hu hR (n + max 2 T₀)).1) fun n ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hω.integral_truncationCutoff_mul_floerEnergyDensity_eq_sum (T := n + max 2 T₀) hK hKH hH hu hR
    (by linarith [n.cast_nonneg (α := ℝ), le_max_left 2 T₀])
    (by linarith [n.cast_nonneg (α := ℝ), le_max_right 2 T₀])]
  refine (le_norm_self _).trans ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (norm_integral_truncationCutoff_mul_le hA (n + max 2 T₀))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ hbnd_end n q))))
    (norm_integral_truncationCutoff_mul_le hR (n + max 2 T₀))))

end Limit

end TauCeti.SmoothTwoForm
