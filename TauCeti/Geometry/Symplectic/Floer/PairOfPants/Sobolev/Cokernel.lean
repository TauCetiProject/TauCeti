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
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Floer.UniqueContinuation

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
energy of `η` read in end charts `φ_q` beyond a height `T ≥ 0` as the `(0, 1)`-forms
`η'_q = η (φ_q ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus the `W^{1,2}` energy of
`η` on the truncation `S_T`. The charts are the positive end charts `φ'_q` for the pair-of-pants
data, and a chart recentred on the output end for the input-exchange family. This file proves that
the estimate forces the cokernel of `D_u` to vanish: the orthogonal complement of the range of
`D_u` is zero
(`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot`).
This is the sense in which the injectivity estimate of the formal adjoint expresses that `D_u` is
onto. When the range of `D_u` is closed, as it is when the ends of `u` converge to nondegenerate
orbits (`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_pairOfPants`), the
operator is then onto.

Only the part `∫_{S_T} ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` of the estimate on the truncation is used
(`orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_truncation` in the
namespace `TauCeti.SymplecticForm`), so the charts `φ_q` are arbitrary.

* **Cokernel elements are regular.** An element `h ∈ L²(S, V)` orthogonal to the range is
  represented by a covector field `η`, `C²` on `S`, with `D_u^* η = 0` there
  (`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`),
  so the cokernel vanishes once `∫_S ‖η‖² ≤ 0` for every such `η`
  (`orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos`, in the
  namespace `TauCeti.SymplecticForm`).
* **Cutoffs.** The weight satisfies `ρ^{-1/2} ≤ |w|` and `ρ^{-1/2} ≤ |w - 1|`, so the cutoffs of
  the plane minus the centers `0` and `1` (`TauCeti.exists_cutoff_puncturedPlaneHeight`) have
  `ρ^{-1/2} |dχ_n|` bounded uniformly in `n`, for a bound `B` of `J` along `u`. Such a bound
  exists because `J` is the leading coefficient of `D_u`, whose coefficient field is essentially
  bounded, and `J` is continuous along `u`
  (`TauCeti.SymplecticForm.exists_forall_norm_le_of_memLp_floerConformalJetCoeff`). Applying the
  estimate to the cut-off fields `χ_n η`, which are `η` on `S_T` for large `n`, gives
  `∫_{S_T} ‖η‖² = 0`
  (`setIntegral_norm_sq_eq_zero_of_floerLinearizationAdjoint_eq_zero_of_cutoff` in the namespace
  `TauCeti.SymplecticForm`).
* **Unique continuation.** For `T ≥ 0` the truncation `S_T` has nonempty interior
  (`TauCeti.ThricePuncturedSphere.nonempty_interior_truncation`), on which the continuous field
  `η` therefore vanishes. Since `S` is connected and `D_u^* η = 0`, unique
  continuation for the formal adjoint
  (`TauCeti.SymplecticForm.eqOn_zero_of_floerLinearizationAdjoint_eq_zero_of_eqOn_zero`) gives
  `η = 0` on `S`.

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

/-! ### Cokernel elements vanish on the truncation -/

/-- On the truncation `S_T`, the height `|w| + 2 / |w| + 2 / |w - 1|` of the cutoffs on the pair of
pants is at most `2 exp (2πT) + 2 (4 / exp (-2πT))`. -/
private theorem puncturedPlaneHeight_le_of_mem_truncation {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T) :
    puncturedPlaneHeight finiteCenters z ≤
      2 * exp (2 * π * T) + 2 * (4 / exp (-(2 * π * T))) := by
  rw [mem_preimage, truncation_eq] at hz
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hz
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at h₀ h₁ h₂
  have hd : 0 < exp (-(2 * π * T)) := exp_pos _
  have hb (a : ℝ) (ha : exp (-(2 * π * T)) / 2 ≤ a) : 2 / a ≤ 4 / exp (-(2 * π * T)) := by
    rw [div_le_div_iff₀ (by linarith) hd]
    linarith
  simp only [puncturedPlaneHeight_apply, Fin.sum_univ_two, finiteCenters, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]
  linarith [hb _ h₀, hb _ h₁]

/-- **An injectivity estimate on a truncation kills the cokernel on the pair of pants.** Let `J` be
`C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a map `u` that is `C³` on the pair of
pants `S`, and let the coefficient field of the linearized Floer operator `D_u` on the conformal
jets of the cylindrical weight `ρ` be essentially bounded on `S`. Suppose that for some `T ≥ 0`
every `C²` covector field `η` with compact support in `S` satisfies
`∫_{S_T} ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` on the truncation `S_T`. Then the orthogonal complement of the
range of the realization `D_u : W^{1,2}_0(S, V) → L²(S, V)` is zero.

No estimate on the ends is needed: a cokernel element vanishes on the truncation by the estimate,
hence on `S` by unique continuation. -/
theorem orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_truncation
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
  have hS := isOpen_thricePuncturedSphereReal
  have hJ1 (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu1 (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal T
  -- The constants: a bound of `J` along `u`, the cutoffs and an open set inside `S_T`.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_memLp_floerConformalJetCoeff ω hS
    (fun z hz ↦ ((hJ1 z hz).comp₂ contDiffAt_id (hu1 z hz)).continuousAt.continuousWithinAt) hM
  obtain ⟨M, hcut⟩ := exists_cutoff_pairOfPants
  -- The open set `O`, the interior of `S_T` in real coordinates, is nonempty.
  set O := Complex.equivRealProdCLM.symm ⁻¹' interior (truncation T)
  have hO : IsOpen O := isOpen_interior.preimage Complex.equivRealProdCLM.symm.continuous
  have hOne : O.Nonempty := (nonempty_interior_truncation hT).preimage
    Complex.equivRealProdCLM.symm.surjective
  have hOT : O ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation T :=
    preimage_mono interior_subset
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos
    isWeight_cylindricalWeight hJ hKs hKt hu hM fun η hη hD hηi ↦ ?_
  -- A cokernel element vanishes on the truncation, by the estimate applied to its cut-offs.
  have hT0 := ω.setIntegral_norm_sq_eq_zero_of_floerLinearizationAdjoint_eq_zero_of_cutoff hS
    (fun z hz ↦ isWeight_cylindricalWeight.pos z hz) hJ1 hu1 hB
    (measurable_puncturedPlaneHeight finiteCenters) hcut (measurableSet_preimage_truncation T)
    hTS (fun z hz ↦ puncturedPlaneHeight_le_of_mem_truncation hz) (le_max_right C 0)
    (fun g hg hgc hgS ↦ (hest hg hgc hgS).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (integral_nonneg fun z ↦ by have := cylindricalWeight_nonneg z; positivity)))
    hη hD hηi
  -- Being continuous, it vanishes on the open set `O ⊆ S_T`.
  have hηO : ContinuousOn (fun z ↦ ‖η z‖ ^ 2) O :=
    ((hη.continuousOn.mono (hOT.trans hTS)).norm).pow 2
  have hO0 : ∫ z in O, ‖η z‖ ^ 2 = 0 :=
    le_antisymm ((setIntegral_mono_set (hηi.mono_set hTS) (ae_of_all _ fun z ↦ sq_nonneg _)
      (ae_of_all _ hOT)).trans hT0.le) (setIntegral_nonneg hO.measurableSet fun _ _ ↦ sq_nonneg _)
  have hηO0 : EqOn η 0 O := fun z hz ↦ by
    have h := Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun z ↦ sq_nonneg ‖η z‖) (hηi.mono_set (hOT.trans hTS))).1 hO0) hO hηO
      continuousOn_const hz
    simpa using h
  -- By unique continuation it vanishes on `S`.
  have hηS : EqOn η 0 thricePuncturedSphereReal :=
    eqOn_zero_of_floerLinearizationAdjoint_eq_zero_of_eqOn_zero hS
      isConnected_thricePuncturedSphereReal.isPreconnected hJ1 (fun z _ ↦ by ext v; simp)
      (fun z hz ↦ (hKs z hz).of_le (by norm_num)) (fun z hz ↦ (hKt z hz).of_le (by norm_num))
      (fun z hz ↦ (hu1 z hz).contDiffWithinAt) (hη.of_le one_le_two) hD hO hOne
      (hOT.trans hTS) hηO0
  calc ∫ z in thricePuncturedSphereReal, ‖η z‖ ^ 2 = ∫ _ in thricePuncturedSphereReal, (0 : ℝ) :=
        setIntegral_congr_fun hS.measurableSet fun z hz ↦ by simp [hηS hz]
    _ ≤ 0 := by simp

/-- **The injectivity estimate of the formal adjoint kills the cokernel on the pair of pants.** Let
`J` be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a map `u` that is `C³` on the
pair of pants `S`, and let the coefficient field of the linearized Floer operator `D_u` on the
conformal jets of the cylindrical weight `ρ` be essentially bounded on `S`. Let `φ_q` be maps of the
plane, one for each end `q`, such as the positive end charts `φ'_q`. Suppose that for some `T ≥ 0`
the formal adjoint satisfies the injectivity estimate `E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` for every `C²`
covector field `η` with compact support in `S`, where `E_u(η)` is the energy of the `(0, 1)`-forms
`η'_q = η (φ_q ·) ∘ (a' + b' J)` on the half-cylinders `s > T` plus the `W^{1,2}` energy of `η` on
the truncation `S_T`. Then the orthogonal complement of the range of the realization
`D_u : W^{1,2}_0(S, V) → L²(S, V)` is zero. This is the case of
`orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_truncation` in which the
estimate also controls the forms `η'_q`. -/
theorem orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot (ω : SymplecticForm V)
    {φ : Puncture → ℝ × ℝ → ℝ × ℝ}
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
      (∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ q)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ := by
  refine ω.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot_of_truncation hJ hKs
    hKt hu hM hT fun η hη hηc hηS ↦ le_trans ?_ (hest hη hηc hηS)
  -- The `L²` norm on the truncation is part of the energy.
  have hTr := isCompact_preimage_truncation T
  refine (setIntegral_mono_on ((hη.continuous.norm.pow 2).continuousOn.integrableOn_compact hTr)
    ((continuous_sobolevDensity (hη.of_le one_le_two)).continuousOn.integrableOn_compact hTr)
    hTr.measurableSet fun z _ ↦ norm_sq_le_sobolevDensity η z).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun q _ ↦ setIntegral_nonneg
      (measurableSet_Ioi.prod measurableSet_Icc) fun ζ _ ↦ sobolevDensity_nonneg _ ζ))

end TauCeti.SymplecticForm
