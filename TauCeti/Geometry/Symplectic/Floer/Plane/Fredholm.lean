/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.SemiFredholm.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Analysis.Fredholm.SemiFredholm

import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.SemiFredholm
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint

/-!
# The linearized operator of a PSS plane is Fredholm

Let `u` be a map of the plane `ℂ ≅ ℝ × ℝ` into a finite-dimensional symplectic inner product
space `(V, ω)`, and let `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` be the realization
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.PSSPlane.cylindricalWeight`) of the linearized Floer operator of the perturbed
Cauchy–Riemann equation of a PSS plane. Its finite-dimensional kernel and closed range come from
the semi-Fredholm estimate of `D_u`
(`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_pssPlane`,
`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_pssPlane`). This file proves
that its cokernel is finite-dimensional, from the semi-Fredholm estimate of the formal adjoint
`D_u^*`
(`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_positive`),
so that `D_u` is Fredholm.

* **The `L²` norm of a cokernel element lives on a disc.** Let `η` be a square-integrable `C²`
  covector field with `D_u^* η = 0`. The adjoint estimate holds for covector fields of compact
  support. Applied to `χ_n η` for the radial cutoffs `χ_n` of the
  disc `‖w‖ ≤ n`, the case of no centers of `TauCeti.exists_cutoff_puncturedPlaneHeight`,
  whose derivatives have size `O(1/n)` on the annulus `n ≤ ‖w‖ ≤ 2n`, the weighted term
  `∫ (1 + ‖w‖²) ‖D_u^* (χ_n η)‖²` is at most a constant times the tail `∫_{‖w‖ ≥ n} ‖η‖²`,
  which tends to zero. On the end the `W^{1,2}` energy of the pullback
  `η' = η (φ ·) ∘ (a + b J)` controls the `L²` norm of `η`, inverting `a + b J`
  (`TauCeti.AlmostComplexStructure.mul_opNorm_le_opNorm_comp_smul_add_smul`) and changing
  variables along the end lift `φ`. Letting `n → ∞` gives `∫ ‖η‖² ≤ A ∫_{‖w‖ ≤ b} ‖η‖²`
  (`TauCeti.SymplecticForm.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`,
  for the height `‖w‖`).
* **Peetre's argument.** Given this estimate, Peetre's argument
  (`finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le`,
  in the namespace `TauCeti.SymplecticForm`) shows that the orthogonal complement of the range is
  finite-dimensional
  (`finiteDimensional_orthogonal_range_floerConformalSobolevOperator_positive`, in the namespace
  `TauCeti.SymplecticForm`), and `D_u` is Fredholm
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_positive`).
* **Finite-energy planes.** Along a finite-energy solution of the Floer equation of the positive
  PSS plane with nondegenerate asymptotic orbit, both estimates hold and the coefficient field of
  `D_u` on conformal jets is bounded
  (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_finite_energy_positive`), so `D_u` is
  Fredholm
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive`).
  For structures `J` which are given on the end by the end coordinate, both follow from hypotheses
  on `J` alone
  (`isFredholm_floerConformalSobolevOperator_and_memLp_of_finite_energy_endStructure`, in the
  namespace `TauCeti.SymplecticForm`). Every PSS plane is the positive plane for a rescaled
  Hamiltonian (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`).

* **Surjectivity and the injectivity estimate.** If `D_u^*` satisfies the *injectivity
  estimate*, the semi-Fredholm estimate without its `L²` term on a disc, then the bound above
  holds with no disc at all, and every cokernel element vanishes
  (`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot`); with
  the closed range of `D_u`, it is onto
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_positive`). Conversely, if
  `D_u` is onto, the open mapping theorem bounds the `L²` norm of a compactly supported covector
  field by `∫ (1 + ‖w‖²) ‖D_u^* η‖²`
  (`exists_integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_surjective`, in the
  namespace `TauCeti.SymplecticForm`), which absorbs the `L²` term of the semi-Fredholm estimate
  of `D_u^*`
  (`exists_forall_le_mul_integral_floerLinearizationAdjoint_of_surjective_positive`, in the
  namespace `TauCeti.SymplecticForm`). So if `D_u` and `D_u^*` satisfy their semi-Fredholm
  estimates, `D_u` is onto exactly when `D_u^*` satisfies the injectivity estimate with the same
  end and disc as its semi-Fredholm estimate
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_positive_iff`).

The target is a symplectic vector space. The index of `D_u` is not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  Fredholm theory of the perturbed planes of the PSS maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint, the
  regularity of its weak solutions and the Fredholm property of real Cauchy–Riemann operators on
  punctured Riemann surfaces.
-/

public section

open Set Function Filter MeasureTheory Real
open scoped ENNReal NNReal Manifold Topology InnerProductSpace
open TauCeti.Complex (realChart contDiff_realChart)

namespace TauCeti

namespace Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **`J` is bounded along `u`** when it is continuous along a continuous `u`, and equal on the end
`‖w‖ > r` to a continuous family `J_q(t)` of period one while `u` takes values in a compact set. -/
theorem exists_forall_norm_almostComplexStructure_le_of_periodic_end {K : Set V} (hK : IsCompact K)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : Continuous fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V} {r : ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContinuousAt
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : Continuous u)
    (hJr : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K) :
    ∃ B, ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B := by
  obtain ⟨BK, hBK⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hJq.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ K))
  obtain ⟨B₀, hB₀⟩ := (isCompact_setOf_norm_equivRealProdCLM_symm_le r).exists_bound_of_continuousOn
    (continuous_comp_prodMk_of_continuousAt hJ hu).continuousOn
  refine ⟨max B₀ BK, fun z ↦ ?_⟩
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ r with hz | hz
  · exact (hB₀ z hz).trans (le_max_left _ _)
  · -- On the end, `J_q(t) = J_q(t - ⌊t⌋)` with `t - ⌊t⌋ ∈ [0, 1]`.
    set t := (positive.endCoord (Complex.equivRealProdCLM.symm z)).im
    rw [hJr z hz, ← hJqper.apply_fract t]
    exact (hBK (Int.fract t, u z) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      huK z hz⟩).trans (le_max_right _ _)

end Floer.PSSPlane

namespace SymplecticForm

open Floer Floer.PSSPlane ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The `L²` norm of a cokernel element is controlled on a disc -/

section Estimate

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The `L²` norm on the end from the pulled-back field.** If `‖J(z, u z)‖ ≤ B` everywhere, then
for a `C¹` covector field `g` of compact support, the `L²` norm of `g` on the part
`‖w‖ > exp (2π R)` of the plane is at most `(1 + B)²` times the `W^{1,2}` energy of its pullback
`g' = g (φ ·) ∘ (a + b J)` on the half-cylinder `s > R`, `0 ≤ t ≤ 1` of the end of the positive
plane, `φ` its end lift. -/
private theorem setIntegral_norm_sq_le_mul_setIntegral_sobolevDensity_covectorPullback
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ContDiff ℝ 1 u) {B : ℝ}
    (hB : ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {g : ℝ × ℝ → V →L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (R : ℝ) :
    ∫ z in {z : ℝ × ℝ | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖}, ‖g z‖ ^ 2 ≤
      (1 + B) ^ 2 * ∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
        (realChart positive.cylindricalEndLift)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  set φ := realChart positive.cylindricalEndLift
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  have hS : MeasurableSet (Ioi R ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Ico
  have hφ : ContDiff ℝ 2 φ := contDiff_realChart positive.contDiff_cylindricalEndLift
  have hint' : IntegrableOn (fun ζ ↦ (1 + B) ^ 2 * sobolevDensity (covectorPullback φ J' u g) ζ)
      (Ioi R ×ˢ Icc 0 1) :=
    (integrableOn_sobolevDensity_covectorPullback_positive hJ hu hg hgc R).const_mul _
  -- Change variables along the end lift, which is injective on the half-strip.
  have hIoi : {s : ℝ | R < positive.endSign * s} = Ioi R := by
    ext s
    simp [endSign_positive]
  rw [← positive.image_realChart_cylindricalEndLift_prod_Ico, hIoi,
    integral_image_eq_integral_of_eq_abs_det_smul hS
    ((positive.injOn_realChart_cylindricalEndLift 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add])))
    (fun ζ _ ↦ (hφ.differentiable (by norm_num)) ζ) (fun ζ _ ↦ rfl), ← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ζ ↦ by positivity)
    (hint'.mono_set (prod_mono subset_rfl Ico_subset_Icc_self))
    ((ae_restrict_iff' hS).2 (ae_of_all _ fun ζ _ ↦ ?_))).trans
    (setIntegral_mono_set hint' (ae_of_all _ fun ζ ↦ by
      have := sobolevDensity_nonneg (covectorPullback φ J' u g) ζ
      positivity) (ae_of_all _ (prod_mono subset_rfl Ico_subset_Icc_self)))
  rw [smul_eq_mul]
  exact abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart
    (positive.hasDerivAt_cylindricalEndLift _)
    (positive.det_fderiv_realChart_cylindricalEndLift_pos ζ) J u g (hB _)

/-- **The a priori estimate on the plane.** Let `J` be `C¹` along a `C¹` map `u`, with
`‖J(z, u z)‖ ≤ B`, and let the formal adjoint `D_u^*` satisfy the semi-Fredholm estimate of the
positive PSS plane with constants `C` and `R` and the `L²` norm on a set `K_b`, as in
`exists_integral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero`. Then every `C²` covector field
`g` of compact support satisfies
`∫ ‖g‖² ≤ max 1 (1 + B)² max C 0 (∫ (1 + ‖w‖²) ‖D_u^* g‖² + ∫_{K_b} ‖g‖²)`: on
the disc `‖w‖ ≤ e^{2πR}` the `L²` norm of `g` is bounded by its energy, and off it by the energy of
its pullback to the end. -/
private theorem integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_add
    (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ContDiff ℝ 1 u) {B : ℝ}
    (hB : ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B) {Kb : Set (ℝ × ℝ)}
    {C R : ℝ}
    (hadj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          sobolevDensity η z ≤
        C * ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in Kb, ‖η z‖ ^ 2))
    {g : ℝ × ℝ → V →L[ℝ] ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ z, ‖g z‖ ^ 2 ≤ max 1 ((1 + B) ^ 2) * max C 0 *
      ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) +
        ∫ z in Kb, ‖g z‖ ^ 2) := by
  have hρ (z : ℝ × ℝ) : 0 < PSSPlane.cylindricalWeight z :=
    PSSPlane.isWeight_cylindricalWeight.pos z (mem_univ z)
  have hest := hadj hg hgc
  set D₀ := {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)}
  have hD₀ : IsCompact D₀ := isCompact_setOf_norm_equivRealProdCLM_symm_le _
  have hgi : Integrable fun z ↦ ‖g z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun z ↦ ‖g z‖ ^ 2)
      (hg.continuous.norm.pow 2) (hgc.comp_left (g := fun v : V →L[ℝ] ℝ ↦ ‖v‖ ^ 2) (by simp))
  have hDisc := setIntegral_norm_sq_le_setIntegral_sobolevDensity hD₀
    (hg.of_le one_le_two) fun _ _ ↦ rfl
  have hEnd := setIntegral_norm_sq_le_mul_setIntegral_sobolevDensity_covectorPullback hJ hu hB
    (hg.of_le one_le_two) hgc R
  rw [show {z : ℝ × ℝ | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} = D₀ᶜ by
    ext z; simp [D₀]] at hEnd
  have hsplit := integral_add_compl hD₀.measurableSet hgi
  have hE0 : 0 ≤ ∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
      (realChart positive.cylindricalEndLift)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u g) ζ :=
    setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Icc) fun ζ _ ↦
      sobolevDensity_nonneg _ ζ
  have hDc0 : 0 ≤ ∫ z in D₀, sobolevDensity g z :=
    setIntegral_nonneg hD₀.measurableSet fun z _ ↦ sobolevDensity_nonneg _ z
  have hW0 : 0 ≤ ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2 :=
    integral_nonneg fun z ↦ by have := (hρ z).le; positivity
  have hP0 : 0 ≤ ∫ z in Kb, ‖g z‖ ^ 2 := integral_nonneg fun z ↦ sq_nonneg _
  -- On the disc the `L²` norm is bounded by the energy, and off it by the energy on the end.
  have hX : ∫ z, ‖g z‖ ^ 2 ≤ (1 + B) ^ 2 * (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity
      (covectorPullback (realChart positive.cylindricalEndLift)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u g) ζ) +
      ∫ z in D₀, sobolevDensity g z := by
    linarith
  refine (le_max_mul_max_mul_max_mul_add_of_le (C := C) hX hE0 hDc0 zero_le_one hW0 hP0
    (by rw [one_mul]; exact hest)).trans_eq ?_
  rw [max_self, mul_one]

/-- **The `L²` norm of a cokernel element is controlled on a bounded set.** Let `J` be `C¹` and
`K_s`, `K_t` be `C²` along a `C¹` map `u`, with `‖J(z, u z)‖ ≤ B`, let `K_b` be a measurable set
on which `‖w‖` is bounded, and let the formal adjoint `D_u^*` of the linearized Floer operator
satisfy the semi-Fredholm estimate of the positive PSS plane with the `L²` norm on `K_b`: for some
`C` and `R`, every `C²` covector field `η` of compact support satisfies

`∫_{s > R} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) + ∫_{‖w‖ ≤ e^{2πR}} (‖∂s η‖² + ‖∂t η‖² + ‖η‖²)`
`  ≤ C (∫ (1 + ‖w‖²) ‖D_u^* η‖² + ∫_{K_b} ‖η‖²)`,

with `η'` the pullback of `η` to the end (`TauCeti.Floer.covectorPullback`). Then there is `A ≥ 0`
such that every square-integrable `C²` covector field `η` with `D_u^* η = 0` satisfies
`∫ ‖η‖² ≤ A ∫_{K_b} ‖η‖²`. For `K_b` the disc `‖w‖ ≤ e^{2π (R + 1)}` this is the bound of
Peetre's argument, and for `K_b = ∅` it says that `η = 0`. This is
`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff` on the whole plane, for the
height `‖w‖` and the radial cutoffs `χ_n` of the plane minus no centers
(`TauCeti.exists_cutoff_puncturedPlaneHeight`), whose derivatives are supported where
`‖w‖ ≥ n`. -/
private theorem exists_integral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero
    (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ContDiff ℝ 1 u) {B : ℝ}
    (hB : ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B) {Kb : Set (ℝ × ℝ)}
    (hKb : MeasurableSet Kb) {N : ℝ} (hN : ∀ z ∈ Kb, ‖Complex.equivRealProdCLM.symm z‖ ≤ N)
    {C R : ℝ}
    (hadj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          sobolevDensity η z ≤
        C * ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in Kb, ‖η z‖ ^ 2)) :
    ∃ A, 0 ≤ A ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η →
      (∀ z, ω.floerLinearizationAdjoint (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        Ks Kt u η z = 0) → Integrable (fun z ↦ ‖η z‖ ^ 2) →
      ∫ z, ‖η z‖ ^ 2 ≤ A * ∫ z in Kb, ‖η z‖ ^ 2 := by
  set m := max 1 ((1 + B) ^ 2)
  have hA : 0 ≤ m * max C 0 := mul_nonneg (le_max_of_le_left zero_le_one) (le_max_right _ _)
  have hρ (z : ℝ × ℝ) : 0 < PSSPlane.cylindricalWeight z :=
    PSSPlane.isWeight_cylindricalWeight.pos z (mem_univ z)
  -- The cutoffs of the plane minus no centers, whose height is `‖w‖`: `ρ^{-1/2} = √(1 + ‖w‖²)`.
  have hρw (z : ℝ × ℝ) :
      (√(PSSPlane.cylindricalWeight z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖ := by
    rw [← Real.sqrt_inv, inv_cylindricalWeight, Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg (Complex.equivRealProdCLM.symm z)]
  obtain ⟨M, hM⟩ := exists_cutoff_puncturedPlaneHeight (c := fun i : Empty ↦ i.elim)
    (Function.injective_of_subsingleton _) hρw fun _ i ↦ i.elim
  have hU : {z : ℝ × ℝ | ∀ i : Empty, Complex.equivRealProdCLM.symm z ≠ i.elim} = univ := by
    simp
  have hh (z : ℝ × ℝ) :
      puncturedPlaneHeight (fun i : Empty ↦ i.elim) z = ‖Complex.equivRealProdCLM.symm z‖ := by
    simp [puncturedPlaneHeight_apply]
  simp only [hU, hh] at hM
  refine ⟨m * max C 0, hA, fun η hη hD hηi ↦
    (setIntegral_univ (f := fun z ↦ ‖η z‖ ^ 2)).symm.trans_le
    (setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff ω isOpen_univ
      (fun z _ ↦ hρ z) (fun z _ ↦ hJ z) (fun z _ ↦ hu.contDiffAt) (fun z _ ↦ hB z)
      Complex.equivRealProdCLM.symm.continuous.norm.measurable
      (hM.mono fun _ ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ.of_le (by simp), h⟩)
      hKb (subset_univ _) hN hA
      (fun g hg hgc _ ↦ (setIntegral_univ (f := fun z ↦ ‖g z‖ ^ 2)).trans_le
        (integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_add ω hJ hu hB hadj hg hgc))
      hη.contDiffOn (fun z _ ↦ hD z) hηi.integrableOn)⟩

end Estimate

/-! ### The cokernel is finite-dimensional -/

section Fredholm

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The cokernel of the linearized operator of a PSS plane is finite-dimensional.** Let `J` be
`C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a `C³` map `u`, with `J` compatible
along `u` and `‖J(z, u z)‖ ≤ B`, and let the coefficient field of `D_u` on conformal jets be
essentially bounded. Suppose that the formal adjoint `D_u^*` satisfies the semi-Fredholm estimate
of the positive PSS plane (as in
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_positive`).
Then the orthogonal complement of the range of the realization
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is finite-dimensional. -/
theorem finiteDimensional_orthogonal_range_floerConformalSobolevOperator_positive
    (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 3 u)
    (hc : ∀ z, ω.Compatible (J z (u z))) {B : ℝ}
    (hB : ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict univ))
    {C R : ℝ}
    (hadj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          sobolevDensity η z ≤
        C * ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖η z‖ ^ 2)) :
    FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ := by
  obtain ⟨A, -, hglob⟩ := exists_integral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero ω
    (fun z ↦ (hJ z).of_le (by norm_num)) (hu.of_le (by norm_num)) hB
    (isCompact_setOf_norm_equivRealProdCLM_symm_le _).measurableSet (fun z hz ↦ hz) hadj
  refine finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le
    ω PSSPlane.isWeight_cylindricalWeight (fun z _ ↦ hJ z) (fun z _ ↦ hKs z) (fun z _ ↦ hKt z)
    (fun z _ ↦ hu.contDiffAt) (fun z _ ↦ hc z) hM (A := A)
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * (R + 1)))) (subset_univ _)
    fun η hη hD hηi ↦ ?_
  rw [Measure.restrict_univ]
  exact hglob (contDiffOn_univ.1 hη) (fun z ↦ hD z (mem_univ z)) (integrableOn_univ.1 hηi)

/-- **The linearized operator of a PSS plane is Fredholm.** Let `J` be `C³` and `K_s`, `K_t` be
`C⁴` at the points `(z, u z)` along a `C³` map `u`, with `J` compatible along `u` and
`‖J(z, u z)‖ ≤ B`, and let the coefficient field of `D_u` on conformal jets be essentially bounded.
If `D_u` satisfies the semi-Fredholm estimate of the positive PSS plane (as in
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearization_add_of_finite_energy`)
and its formal adjoint `D_u^*` satisfies the corresponding estimate (as in
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_positive`),
then the realization `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is Fredholm. The kernel and the closed range
come from the estimate of `D_u`, the finite cokernel from that of `D_u^*`: the orthogonal
complement of the range is finite-dimensional (the theorem
`finiteDimensional_orthogonal_range_floerConformalSobolevOperator_positive` of this namespace). -/
theorem isFredholm_floerConformalSobolevOperator_positive (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 3 u)
    (hc : ∀ z, ω.Compatible (J z (u z))) {B : ℝ}
    (hB : ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict univ))
    {C R : ℝ} (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      (∫ ζ in {s : ℝ | R < positive.endSign * s} ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart positive.cylindricalEndLift) ζ‖ ^ 2)) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
            ‖ξ z‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖ξ z‖ ^ 2))
    {C' R' : ℝ}
    (hadj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R' ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R')},
          sobolevDensity η z ≤
        C' * ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R' + 1))},
            ‖η z‖ ^ 2)) :
    (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm := by
  exact .of_finite_ker_of_isClosed_range_of_finite_orthogonal _
    (finiteDimensional_ker_floerConformalSobolevOperator_pssPlane ω positive hM hest)
    (isClosed_range_floerConformalSobolevOperator_pssPlane ω positive hM hest)
    (finiteDimensional_orthogonal_range_floerConformalSobolevOperator_positive ω hJ hKs hKt
      hu hc hB hM hadj)

/-- On the end of the positive plane, the slice defect of a map `u` read in end coordinates has
period one in the angular coordinate, for a Hamiltonian of period one. -/
private theorem sliceDefect_comp_realChart_positive_add_one (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (u : ℝ × ℝ → V) (s t : ℝ) :
    sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
        (u ∘ realChart positive.cylindricalEndLift) (s, t + 1) =
      sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
        (u ∘ realChart positive.cylindricalEndLift) (s, t) := by
  set v := u ∘ realChart positive.cylindricalEndLift
  have hv : (fun ζ : ℝ × ℝ ↦ v (ζ + (0, 1))) = v := funext fun ζ ↦ by
    have h : ζ + (0, 1) = (ζ.1, ζ.2 + 1) := by ext <;> simp
    simp only [v, comp_apply, h]
    exact congrArg u (realChart_positive_add_one ζ.1 ζ.2)
  have hd : fderiv ℝ v ((s, t) + (0, 1)) = fderiv ℝ v (s, t) := by
    rw [← fderiv_comp_add_right, hv]
  have hval : v ((s, t) + (0, 1)) = v (s, t) := congrFun hv (s, t)
  simp only [Prod.mk_add_mk, add_zero] at hd hval
  rw [sliceDefect_def, sliceDefect_def, hd, hval, hH t]

/-- If the slice defects of `u` on the end of the positive plane tend uniformly to zero over
`t ∈ [0, 1]`, they are at most `1` far out on the end, for every `t`, since they have period one
in `t`. -/
private theorem exists_forall_norm_sliceDefect_le_one (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : Periodic H 1) {u : ℝ × ℝ → V}
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart positive.cylindricalEndLift) (s, t)) 0 atTop (Icc 0 1)) :
    ∃ T₀, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ 1 := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hδ) 1 one_pos)
  refine ⟨T₀, ?_⟩
  rintro ⟨s, t⟩ (hs : T₀ ≤ s)
  have hper : Periodic (fun t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
      (u ∘ realChart positive.cylindricalEndLift) (s, t)) 1 :=
    fun t ↦ sliceDefect_comp_realChart_positive_add_one ω hH u s t
  have h := hT₀ s hs (Int.fract t) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [Pi.zero_apply, dist_zero_left] at h
  rw [← hper.apply_fract t]
  exact h.le

/-- **The coefficient field along a finite-energy PSS plane is bounded.** Let `H` be a `C³`
Hamiltonian of period one in time, with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set `K` are nondegenerate. Let `u` be a `C¹` map of the plane,
`C³` on the end `‖w‖ > r`, that solves the Floer equation of the positive PSS plane for `H` on that
end, with finite energy there and values in `K`, for almost complex structures `J` that are `C¹`
along `u` and equal on the end to a `C²` family `J_q(t)` of period one taming `ω` on `K`. Then the
coefficient field of the linearized operator `D_u` on conformal jets, for the cylindrical weight of
the plane, is essentially bounded. -/
theorem memLp_floerConformalJetCoeff_of_finite_energy_positive (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Tames (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {r : ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJr : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hu : ContDiff ℝ 1 u) (hur : ContDiffOn ℝ 3 u {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ) := by
  set φ := realChart positive.cylindricalEndLift
  obtain ⟨x, -, -, -, a, hsub, hJeq, -, hδ⟩ :=
    ω.exists_tendstoUniformlyOn_sliceDefect_of_finite_energy positive hH hHs hL hK hJq hJqper
      hJqK hJr hur huK hF hE hnd
  simp only [endSign_positive, one_mul] at hJeq hδ
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_sliceDefect_le_one ω hH hδ
  obtain ⟨Cu, hCu⟩ := hK.isBounded.exists_norm_le
  have hend (ζ : ℝ × ℝ) (hζ : max T₀ (a + 1) ≤ positive.endSign * ζ.1) :
      r < ‖Complex.equivRealProdCLM.symm (φ ζ)‖ := by
    rw [endSign_positive, one_mul] at hζ
    exact hsub (exp_lt_norm_realChart_positive (by linarith [le_max_right T₀ (a + 1)]))
  exact ω.memLp_floerConformalJetCoeff_pssPlane (p := positive) hH (hHs.of_le (by norm_num))
    hJ hu (hJq.of_le one_le_two) (T := max T₀ (a + 1))
    (fun ζ hζ ↦ hJeq ζ (by
      rw [endSign_positive, one_mul] at hζ
      linarith [le_max_right T₀ (a + 1)]))
    (fun ζ hζ ↦ hF _ (hend ζ hζ)) (Cu := Cu) (fun ζ hζ ↦ hCu _ (huK _ (hend ζ hζ)))
    (Cδ := 1) fun ζ hζ ↦ hT₀ ζ (by
      rw [endSign_positive, one_mul] at hζ
      exact (le_max_left _ _).trans hζ)

/-- **The linearized operator along a finite-energy PSS plane is Fredholm.** Let `H` be a `C⁴`
Hamiltonian of period one in time, with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set `K` are nondegenerate. Let `u` be a `C³` map of the plane that
solves the Floer equation of the positive PSS plane for `H` on the end `‖w‖ > r`, with finite
energy there and values in `K`, for almost complex structures `J` that are `C³` along `u`, equal on
the end to a `C²` family `J_q(t)` of period one compatible with `ω` on `K`, and compatible along `u`
on the disc `‖w‖ ≤ r`. Then the realization `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized
Floer operator is Fredholm. Every PSS plane is the positive plane for a rescaled Hamiltonian
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so this covers the negative plane as well. -/
theorem isFredholm_floerConformalSobolevOperator_of_finite_energy_positive
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Compatible (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {r : ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJr : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hu : ContDiff ℝ 3 u)
    (hc : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r → ω.Compatible (J z (u z)))
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | r < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0)) :
    (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm := by
  have hHs3 : ContDiff ℝ 3 (uncurry H) := hHs.of_le (by norm_num)
  have hJ1 (z : ℝ × ℝ) : ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z) :=
    (hJ z).of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  -- The two semi-Fredholm estimates of a finite-energy plane.
  obtain ⟨C, -, R, hest⟩ := ω.exists_forall_le_mul_integral_floerLinearization_add_of_finite_energy
    positive hH hHs3 hL hK hJq hJqper hJqK hJ1 hJr hu1 hu.contDiffOn hc huK hF hE hnd
  obtain ⟨C', -, R', hadj⟩ :=
    ω.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_of_finite_energy_positive hH
      hHs3 hL hK hJq hJqper hJqK hJ1 hJr hu1 hu.contDiffOn hc huK hF hE hnd
  -- Compatibility along `u`: on the disc by hypothesis, on the end from that of `J_q` on `K`.
  have hc' (z : ℝ × ℝ) : ω.Compatible (J z (u z)) := by
    rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ r with hz | hz
    · exact hc z hz
    · rw [hJr z hz]
      exact hJqK _ _ (huK z hz)
  -- `J` is bounded along `u`, and so is the coefficient field on conformal jets.
  obtain ⟨B, hB⟩ :=
    exists_forall_norm_almostComplexStructure_le_of_periodic_end hK hJq.continuous hJqper
      (fun z ↦ (hJ1 z).continuousAt) hu1.continuous hJr huK
  have hM := ω.memLp_floerConformalJetCoeff_of_finite_energy_positive hH hHs3 hL hK hJq hJqper
    (fun t y hy ↦ (hJqK t y hy).tames) hJ1 hJr hu1 hu.contDiffOn huK hF hE hnd
  have hKs (z : ℝ × ℝ) : ContDiffAt ℝ 4 (uncurry fun z x ↦
      positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) (z, u z) :=
    (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt
  have hKt (z : ℝ × ℝ) : ContDiffAt ℝ 4 (uncurry fun z x ↦
      positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) (z, u z) :=
    (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt
  exact isFredholm_floerConformalSobolevOperator_positive ω hJ hKs hKt hu hc' hB hM hest hadj

/-- **The operator along a finite-energy plane, for structures given on the end by the end
coordinate.** Let `H` be a `C⁴` Hamiltonian of period one in time, with globally Lipschitz
suspended vector field, whose one-periodic orbits in a compact set `K` are nondegenerate. Let `J`
be `C³` structures which beyond the height `T₀` of the end lift are a family `J_e(t)` of the end
coordinate, and let `u` be a `C³` map of the plane which on the end `‖w‖ > exp (2π T₀)` solves the
Floer equation of the positive PSS plane of `H`, with finite energy there and values in `K`. Suppose
that `J` is compatible with `ω` at the points of `K` and along `u`. Then `D_u` is Fredholm, with an
essentially bounded coefficient field on conformal jets. This is
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive` and
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_finite_energy_positive` with the
hypotheses on `J_e` derived from those on `J`. -/
theorem isFredholm_floerConformalSobolevOperator_and_memLp_of_finite_energy_endStructure
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJK : ∀ z, ∀ x ∈ K, ω.Compatible (J z x)) (hJu : ∀ z, ω.Compatible (J z (u z)))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hu : ContDiff ℝ 3 u)
    (huK : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in {z | Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm ∧
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ) := by
  have hJe₂ := contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le)
    (hJ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have hJper := periodic_endStructure_of_eq hJeq
  have hJec (t : ℝ) (x : V) (hx : x ∈ K) : ω.Compatible (Je t x) :=
    compatible_endStructure_of_eq (hJK · x hx) hJeq t
  have hJr (z : ℝ × ℝ) (hz : Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖) :=
    positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq (f := J) (g := Je)
      (fun ζ hζ ↦ hJeq ζ (by simpa using hζ.le)) hz
  exact ⟨ω.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive hH hHs hL hK hJe₂
      hJper hJec (fun _ ↦ hJ.contDiffAt) hJr hu (fun z _ ↦ hJu z) huK hF hE hnd,
    ω.memLp_floerConformalJetCoeff_of_finite_energy_positive hH (hHs.of_le (by norm_num)) hL hK
      hJe₂ hJper (fun t x hx ↦ (hJec t x hx).tames)
      (fun _ ↦ (hJ.of_le (by norm_num)).contDiffAt) hJr (hu.of_le (by norm_num)) hu.contDiffOn
      huK hF hE hnd⟩

end Fredholm

/-! ### The injectivity estimate of the formal adjoint and surjectivity -/

section Surjective

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The injectivity estimate of the formal adjoint kills the cokernel of a PSS plane.** Let `J`
be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a `C³` map `u`, and let the
coefficient field of `D_u` on conformal jets be essentially bounded. Suppose that for some `C` and
`R` the formal adjoint satisfies the injectivity estimate

`∫_{s > R} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) + ∫_{‖w‖ ≤ e^{2πR}} (‖∂s η‖² + ‖∂t η‖² + ‖η‖²)`
`  ≤ C ∫ (1 + ‖w‖²) ‖D_u^* η‖²`

for every `C²` covector field `η` of compact support, with `η'` the pullback of `η` to the end of
the positive plane (`TauCeti.Floer.covectorPullback`): the semi-Fredholm estimate of the formal
adjoint without its `L²` term on a disc. Then the orthogonal complement of the range of the
realization `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_positive_eq_bot (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 3 u)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict univ))
    {C R : ℝ}
    (hinj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          sobolevDensity η z ≤
        C * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ := by
  have hJ1 (z : ℝ × ℝ) : ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z) :=
    (hJ z).of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  -- `J` is bounded along `u`, since the coefficient field is.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_memLp_floerConformalJetCoeff ω isOpen_univ
    (fun z _ ↦ ((hJ1 z).comp₂ contDiffAt_id hu1.contDiffAt).continuousAt.continuousWithinAt) hM
  -- The injectivity estimate is the semi-Fredholm estimate with the `L²` norm on `∅`, so cokernel
  -- elements have `∫ ‖η‖² ≤ A ∫_∅ ‖η‖² = 0`.
  obtain ⟨A, -, hglob⟩ := exists_integral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero ω hJ1 hu1
    (fun z ↦ hB z (mem_univ z)) MeasurableSet.empty (N := 0) (fun z hz ↦ absurd hz (notMem_empty z))
    (C := C) (R := R) fun η hη hηc ↦ (hinj hη hηc).trans_eq (by
      rw [Measure.restrict_empty, integral_zero_measure, add_zero])
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos
    PSSPlane.isWeight_cylindricalWeight (fun z _ ↦ hJ z) (fun z _ ↦ hKs z) (fun z _ ↦ hKt z)
    (fun z _ ↦ hu.contDiffAt) hM fun η hη hD hηi ↦ ?_
  simpa using hglob (contDiffOn_univ.1 hη) (fun z ↦ hD z (mem_univ z)) (integrableOn_univ.1 hηi)

/-- **Under the injectivity estimate the linearized operator of a PSS plane is onto.** Let `J` be
`C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a `C³` map `u`, and let the
coefficient field of `D_u` on conformal jets be essentially bounded. If `D_u` satisfies the
semi-Fredholm estimate of the positive PSS plane (as in
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearization_add_of_finite_energy`),
which makes its range closed, and its formal adjoint satisfies the injectivity estimate of
`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot`, then the
realization `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is onto. -/
theorem surjective_floerConformalSobolevOperator_positive (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 3 u)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict univ))
    {C R : ℝ} (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      (∫ ζ in {s : ℝ | R < positive.endSign * s} ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart positive.cylindricalEndLift) ζ‖ ^ 2)) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
            ‖ξ z‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖ξ z‖ ^ 2))
    {C' R' : ℝ}
    (hinj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R' ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R')},
          sobolevDensity η z ≤
        C' * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    Surjective (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) := by
  set D := ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  -- The range is closed, hence complete, and its orthogonal complement is zero.
  have hcl : IsClosed (SetLike.coe D.range) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      isClosed_range_floerConformalSobolevOperator_pssPlane ω positive hM hest
  have : CompleteSpace D.range := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
    (orthogonal_range_floerConformalSobolevOperator_positive_eq_bot ω hJ hKs hKt hu hM hinj))

/-- **A PSS plane whose linearized operator is onto satisfies the injectivity estimate.** Let `J`
be `C¹` and `K_s`, `K_t` be `C²` at the points `(z, u z)` along a `C¹` map `u`, and suppose that
the formal adjoint satisfies the semi-Fredholm estimate of the positive PSS plane with constants
`C` and `R` (as in
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_positive`).
If the realization `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is onto, then the formal adjoint satisfies the
injectivity estimate with the same `R`: the `L²` norm on the disc in the semi-Fredholm estimate
is bounded by `∫ (1 + ‖w‖²) ‖D_u^* η‖²` (the theorem
`exists_integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_surjective` of this
namespace).
This is the converse of `TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_positive`:
a regular plane, one whose linearized operator is onto, is regular in the sense of the injectivity
estimate. -/
theorem exists_forall_le_mul_integral_floerLinearizationAdjoint_of_surjective_positive
    (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u) {C R : ℝ}
    (hadj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          sobolevDensity η z ≤
        C * ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖η z‖ ^ 2))
    (hD : Surjective (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)) :
    ∃ C', 0 ≤ C' ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          sobolevDensity η z ≤
        C' * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2 := by
  obtain ⟨A, hA, hlow⟩ :=
    ω.exists_integral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_surjective
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      PSSPlane.isWeight_cylindricalWeight (fun z _ ↦ hJ z) (fun z _ ↦ hKs z) (fun z _ ↦ hKt z)
      (fun z _ ↦ hu.contDiffAt) hD
  refine ⟨max C 0 * (1 + A), by positivity, fun η hη hηc ↦ ?_⟩
  set W := ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg fun z ↦ by
    have := (PSSPlane.isWeight_cylindricalWeight.pos z (mem_univ z)).le
    positivity
  -- The `L²` norm on the disc is at most the `L²` norm on the plane, hence at most `A W`.
  have hηi : Integrable fun z ↦ ‖η z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun z ↦ ‖η z‖ ^ 2)
      (hη.continuous.norm.pow 2) (hηc.comp_left (g := fun v : V →L[ℝ] ℝ ↦ ‖v‖ ^ 2) (by simp))
  have hP : ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
      ‖η z‖ ^ 2 ≤ A * W :=
    (setIntegral_le_integral hηi (ae_of_all _ fun z ↦ sq_nonneg _)).trans
      (hlow (hη.of_le one_le_two) hηc (subset_univ _))
  calc _ ≤ C * (W + _) := hadj hη hηc
    _ ≤ max C 0 * (W + A * W) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
    _ = max C 0 * (1 + A) * W := by ring

/-- **The linearized operator of a PSS plane is onto exactly when its formal adjoint satisfies the
injectivity estimate.** Let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a
`C³` map `u`, and let the coefficient field of `D_u` on conformal jets be essentially bounded.
Suppose that `D_u` and its formal adjoint satisfy the semi-Fredholm estimates of the positive PSS
plane (as in
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearization_add_of_finite_energy` and
`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_positive`),
the latter with constants `C'` and `R'`. Then the realization `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is
onto if and only if, for some `C''`, the formal adjoint satisfies the injectivity estimate of
`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot` with the
constants `C''` and `R'`. -/
theorem surjective_floerConformalSobolevOperator_positive_iff (ω : SymplecticForm V)
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 4 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 3 u)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict univ))
    {C R : ℝ} (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      (∫ ζ in {s : ℝ | R < positive.endSign * s} ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart positive.cylindricalEndLift) ζ‖ ^ 2)) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
            ‖ξ z‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖ξ z‖ ^ 2))
    {C' R' : ℝ}
    (hadj : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi R' ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R')},
          sobolevDensity η z ≤
        C' * ((∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R' + 1))},
            ‖η z‖ ^ 2)) :
    Surjective (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ↔
      ∃ C'', ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
        (∫ ζ in Ioi R' ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
            (realChart positive.cylindricalEndLift)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R')},
            sobolevDensity η z ≤
          C'' * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2 := by
  refine ⟨fun hD ↦ ?_, fun ⟨C'', hinj⟩ ↦
    surjective_floerConformalSobolevOperator_positive ω hJ hKs hKt hu hM hest hinj⟩
  obtain ⟨C'', -, hinj⟩ :=
    exists_forall_le_mul_integral_floerLinearizationAdjoint_of_surjective_positive ω
      (fun z ↦ (hJ z).of_le (by norm_num)) (fun z ↦ (hKs z).of_le (by norm_num))
      (fun z ↦ (hKt z).of_le (by norm_num)) (hu.of_le (by norm_num)) hadj hD
  exact ⟨C'', hinj⟩

end Surjective

end SymplecticForm

end TauCeti
