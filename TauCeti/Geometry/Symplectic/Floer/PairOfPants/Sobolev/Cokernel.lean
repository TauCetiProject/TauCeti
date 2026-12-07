/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel

/-!
# The adjoint injectivity estimate kills the cokernel on the pair of pants

Let `u` be a map from the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, to
a finite-dimensional real inner product space `V` with a symplectic form `ω`, and let
`D_u : W^{1,2}_0(S, V) → L²(S, V)` be the realization of the linearized Floer operator for the
cylindrical weight `ρ` (`TauCeti.SymplecticForm.floerConformalSobolevOperator`). The formal adjoint
`D_u^*` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`) satisfies the *injectivity estimate*
with constant `C` if

`E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`

for every `C²` covector field `η` with compact support in `S`, where `E_u(η)` is the `W^{1,2}`
energy of `η` read in the positive end charts `φ'_q` beyond a height `T ≥ 0` as the `(0, 1)`-forms
`η'_q = η (φ'_q ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus the `W^{1,2}` energy of
`η` on the truncation `S_T`. This file proves that the estimate forces the cokernel of `D_u` to
vanish: the orthogonal complement of the range of `D_u` is zero
(`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot`).
This is the sense in which the injectivity estimate of the formal adjoint expresses that `D_u` is
onto. When the range of `D_u` is closed, as it is when the ends of `u` converge to nondegenerate
orbits (`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_pairOfPants`), the
operator is then onto.

Only the part of the estimate on the truncation is needed: if
`∫_{S_T} ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` for every such `η`, the cokernel vanishes
(`orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_setIntegral_norm_sq_le`,
in the namespace `TauCeti.SymplecticForm`). So the criterion also applies to energies read in
other end charts, such as the recentred output end of the input-exchange family.

* **Cokernel elements are regular.** An element `h ∈ L²(S, V)` orthogonal to the range is
  represented by a covector field `η`, `C²` on `S`, with `D_u^* η = 0` there
  (`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`).
* **Cutoffs.** The weight satisfies `ρ^{-1/2} ≤ |w|` and `ρ^{-1/2} ≤ |w - 1|`, so the cutoffs of
  the plane minus the centers `0` and `1` (`TauCeti.exists_cutoff_puncturedPlaneHeight`) have
  `ρ^{-1/2} |dχ_n|` bounded uniformly in `n`. Applying the estimate to the cut-off fields `χ_n η`
  shows that `η` vanishes on the disc of radius `1/2` about `-1`, which lies in `S_T`.
* **Unique continuation.** Since `S` is connected, `η` then vanishes on `S`
  (`orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le`, in the
  namespace `TauCeti.SymplecticForm`).

The target is a symplectic vector space.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint, the
  regularity of its weak solutions and the surjectivity of real Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the linearized operator of the pair of pants.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal InnerProductSpace

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Cutoffs on the pair of pants -/

/-- The finite punctures `0` and `1` of the pair of pants, as the centers of the plane minus
finitely many points. -/
private noncomputable def finiteCenters : Fin 2 → ℂ := ![0, 1]

/-- The pair of pants is the plane minus the centers `0` and `1`. -/
private theorem setOf_forall_ne_finiteCenters :
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ finiteCenters i} =
      thricePuncturedSphereReal := by
  ext z
  simp [finiteCenters, Fin.forall_fin_two, mem_thricePuncturedSphereReal_iff]

/-- **Cutoffs on the pair of pants.** There is `M` such that for every large `n` there is a smooth
cutoff `χ` with compact support in `S`, equal to `1` where the height `|w| + 2 / |w| + 2 / |w - 1|`
is less than `n`, with `ρ^{-1/2} |dχ| ≤ M` where the height is at least `n` and `dχ = 0` at the
other points of `S`, for the cylindrical weight `ρ`. -/
private theorem exists_cutoff_pairOfPants :
    ∃ M, ∀ᶠ n : ℕ in atTop, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ thricePuncturedSphereReal ∧
      (∀ z ∈ thricePuncturedSphereReal, puncturedPlaneHeight finiteCenters z < n → χ z = 1) ∧
      ∀ z ∈ thricePuncturedSphereReal, (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ χ z‖ ≤
        {z | (n : ℝ) ≤ puncturedPlaneHeight finiteCenters z}.indicator (fun _ ↦ M) z := by
  have hinj : Injective finiteCenters := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [finiteCenters]
  -- The weight dominates `|w|⁻²` and `|w - 1|⁻²`, the conditions of the punctured-plane cutoffs.
  have hρ (z : ℝ × ℝ) :
      (√(cylindricalWeight z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖ := by
    by_cases hz : Complex.equivRealProdCLM.symm z = endCenter inf
    · have h1 : cylindricalWeight z = 1 := by
        rw [endCenter_inf] at hz
        simp [cylindricalWeight_apply, hz]
      rw [h1, Real.sqrt_one, inv_one]
      linarith [norm_nonneg (Complex.equivRealProdCLM.symm z)]
    · have h := inv_sqrt_cylindricalWeight_le_norm_sub_endCenter inf hz
      rw [endCenter_inf, sub_zero] at h
      linarith
  have hρc (z : ℝ × ℝ) (i : Fin 2) (hz : Complex.equivRealProdCLM.symm z ≠ finiteCenters i) :
      (√(cylindricalWeight z))⁻¹ ≤ ‖Complex.equivRealProdCLM.symm z - finiteCenters i‖ := by
    fin_cases i
    · have h := inv_sqrt_cylindricalWeight_le_norm_sub_endCenter zero (z := z)
        (by simpa [finiteCenters] using hz)
      simpa [finiteCenters] using h
    · have h := inv_sqrt_cylindricalWeight_le_norm_sub_endCenter one (z := z)
        (by simpa [finiteCenters] using hz)
      simpa [finiteCenters] using h
  obtain ⟨M, hM⟩ := exists_cutoff_puncturedPlaneHeight hinj hρ hρc
  rw [setOf_forall_ne_finiteCenters] at hM
  refine ⟨M, hM.mono ?_⟩
  rintro n ⟨χ, hχ, h⟩
  exact ⟨χ, hχ.of_le (by simp), h⟩

/-- The disc of radius `1 / 2` about `-1` lies in the truncation `S₀`. -/
private theorem ball_subset_truncation_zero : Metric.ball (-1 : ℂ) (1 / 2) ⊆ truncation 0 := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
  have h₁ := norm_sub_le (w + 1) w
  have h₂ := norm_sub_le (w + 1) (w - 1)
  have h₃ := norm_sub_le (w + 1) 1
  rw [add_sub_cancel_left, norm_one] at h₁
  rw [show w + 1 - (w - 1) = 2 by ring, Complex.norm_two] at h₂
  rw [add_sub_cancel_right, norm_one] at h₃
  exact mem_truncation_zero_iff.2 ⟨by linarith, by linarith, by linarith⟩

/-! ### The cokernel vanishes -/

/-- **An injectivity estimate on a truncation kills the cokernel on the pair of pants.** Let `J`
be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a map `u` that is `C³` on the
pair of pants `S`, and let the coefficient field of the linearized Floer operator `D_u` on the
conformal jets of the cylindrical weight `ρ` be essentially bounded on `S`. Suppose that for some
`T ≥ 0` the formal adjoint bounds the `L²` norm on the truncation `S_T`,
`∫_{S_T} ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`, for every `C²` covector field `η` with compact support in
`S`. Then the orthogonal complement of the range of the realization
`D_u : W^{1,2}_0(S, V) → L²(S, V)` is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_setIntegral_norm_sq_le
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {T C : ℝ} (hT : 0 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, ‖η z‖ ^ 2 ≤
        C * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ := by
  -- The disc of radius `1 / 2` about `-1`, in real coordinates, is a nonempty open subset of `S_T`.
  set W := Complex.equivRealProdCLM.symm ⁻¹' Metric.ball (-1 : ℂ) (1 / 2)
  have hWT : W ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation T :=
    preimage_mono (ball_subset_truncation_zero.trans (truncation_mono hT))
  have hWne : W.Nonempty := ⟨Complex.equivRealProdCLM (-1), by
    rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨M, hcut⟩ := exists_cutoff_pairOfPants
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le
    isConnected_thricePuncturedSphereReal.isPreconnected isWeight_cylindricalWeight hJ hKs hKt hu
    hM (measurable_puncturedPlaneHeight finiteCenters) hcut
    (Metric.isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous) hWne
    (hWT.trans (preimage_truncation_subset_thricePuncturedSphereReal T)) (le_max_right C 0)
    fun η hη hηc hηS ↦ ?_
  -- The estimate on `S_T` restricts to the disc, and its constant may be taken nonnegative.
  have hTc := isCompact_preimage_truncation T
  refine (setIntegral_mono_set
    ((hη.continuous.norm.pow 2).continuousOn.integrableOn_compact hTc)
    (ae_of_all _ fun z ↦ sq_nonneg ‖η z‖) (ae_of_all _ fun z hz ↦ hWT hz)).trans
    ((hest hη hηc hηS).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ?_))
  exact integral_nonneg fun z ↦ mul_nonneg (inv_nonneg.2 (cylindricalWeight_nonneg z))
    (sq_nonneg _)

/-- **The injectivity estimate of the formal adjoint kills the cokernel on the pair of pants.** Let
`J` be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a map `u` that is `C³` on the
pair of pants `S`, and let the coefficient field of the linearized Floer operator `D_u` on the
conformal jets of the cylindrical weight `ρ` be essentially bounded on `S`. Suppose that for some
`T ≥ 0` the formal adjoint satisfies the injectivity estimate
`E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` for every `C²` covector field `η` with compact support in `S`, where
`E_u(η)` is the energy of the `(0, 1)`-forms `η'_q = η (φ'_q ·) ∘ (a' + b' J)` on the half-cylinders
`s > T` of the three ends plus the `W^{1,2}` energy of `η` on the truncation `S_T`. Then the
orthogonal complement of the range of the realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {T C : ℝ} (hT : 0 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart q)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ :=
  ω.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_setIntegral_norm_sq_le hJ
    hKs hKt hu hM hT fun _ hη hηc hηS ↦
      ((setIntegral_norm_sq_le_adjointEnergy positiveEndChart _ u T
        ((continuous_sobolevDensity (hη.of_le one_le_two)).continuousOn.integrableOn_compact
          (isCompact_preimage_truncation T))).trans_eq (adjointEnergy_def _ _ _ _ _ _)).trans
        (hest hη hηc hηS)

end TauCeti.SymplecticForm
