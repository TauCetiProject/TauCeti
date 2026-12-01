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
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal
import TauCeti.MeasureTheory.Function.Jacobian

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

* **Cokernel elements are regular.** An element `h ∈ L²(S, V)` orthogonal to the range is
  represented by a covector field `η`, `C²` on `S`, with `D_u^* η = 0` there
  (`TauCeti.SymplecticForm.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero`).
* **The `L²` norm from the energies.** The truncation `S_T` and the images of the bands
  `(T, ∞) × [0, 1)` under the end charts cover `S`
  (`TauCeti.Floer.subset_preimage_truncation_union_iUnion_image_positiveEndChart`). The end charts
  are holomorphic, so changing variables along them bounds `∫_S ‖g‖²` by `(1 + B)²` times the
  energies on the ends plus the energy on `S_T`, for a bound `B` of `J` along `u`. Such a bound
  exists because `J` is the leading coefficient of `D_u`, whose coefficient field is essentially
  bounded, and `J` is continuous along `u`.
* **Cutoffs.** The weight satisfies `ρ^{-1/2} ≤ |w|` and `ρ^{-1/2} ≤ |w - 1|`, so the cutoffs of
  the plane minus the centers `0` and `1` (`TauCeti.exists_cutoff_puncturedPlaneHeight`) have
  `ρ^{-1/2} |dχ_n|` bounded uniformly in `n`. Applying the estimate to the cut-off fields `χ_n η`
  (`TauCeti.SymplecticForm.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`,
  with the empty compact set) gives `∫_S ‖η‖² = 0`.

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

/-! ### `J` is bounded along `u` -/

/-- **`J` is bounded along `u` when the coefficients are.** On an open set `U` on which `J` is
continuous along `u`, an essentially bounded coefficient field of `D_u` on conformal jets bounds
`‖J(z, u z)‖` at every point of `U`: `J(z, u z)` is the leading coefficient of `D_u`. -/
private theorem exists_forall_norm_le_of_memLp_floerConformalJetCoeff (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V} (hJ : ContinuousOn (fun z ↦ J z (u z)) U)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U)) :
    ∃ B, ∀ z ∈ U, ‖J z (u z)‖ ≤ B := by
  set B := (eLpNorm (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U)).toReal
  -- Almost everywhere on `U`, the leading coefficient is bounded by the essential supremum.
  have hae : ∀ᵐ z ∂volume.restrict U, ‖J z (u z)‖ ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := ω.floerConformalJetCoeff ρ J Ks Kt u)
      (μ := volume.restrict U)] with z hz
    rw [← eLpNorm_exponent_top hM.aestronglyMeasurable] at hz
    refine (norm_le_norm_firstOrderJetCoeff_left _
      ((√(ρ z))⁻¹ • ω.floerLinearizationCoeff J Ks Kt u z)).trans ?_
    rw [← floerConformalJetCoeff_def]
    exact (toReal_eNorm _).symm.trans_le (ENNReal.toReal_mono hM.eLpNorm_ne_top hz)
  -- The points of `U` where the bound fails form an open null set, hence an empty one.
  have hae' : ∀ᵐ z, z ∈ U → ‖J z (u z)‖ ≤ B := (ae_restrict_iff' hU.measurableSet).1 hae
  have hnull : volume (U ∩ (fun z ↦ ‖J z (u z)‖) ⁻¹' Ioi B) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae')
    intro z hz hle
    exact not_le.2 hz.2 (hle hz.1)
  have hempty := (hJ.norm.isOpen_inter_preimage hU isOpen_Ioi).eq_empty_of_measure_zero hnull
  exact ⟨B, fun z hz ↦ not_lt.1 fun h ↦ hempty.subset ⟨hz, h⟩⟩

/-! ### The `L²` norm from the energies on the ends -/

/-- **The `L²` density on the band of an end.** If `‖J(z, u z)‖ ≤ B` on `S` and `ζ` lies beyond the
height `0` of the end `q`, then `|det dφ'_q(ζ)| ‖g(φ'_q ζ)‖²` is at most `(1 + B)²` times the energy
density at `ζ` of the pulled-back form: the positive end chart `φ'_q` is the real chart of a
holomorphic map. -/
private theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {B : ℝ}
    (hB : ∀ z ∈ thricePuncturedSphereReal, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (g : ℝ × ℝ → V →L[ℝ] ℝ) (q : Puncture) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    |(fderiv ℝ (positiveEndChart q) ζ).det| * ‖g (positiveEndChart q ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback (positiveEndChart q)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  have hφ := positiveEndChart_eq_realChart q
  have hf : HasDerivAt (fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w)) _
      (Complex.equivRealProdCLM.symm ζ) :=
    (q.hasDerivAt_cylindricalEndLift _).comp _
      ((hasDerivAt_id (Complex.equivRealProdCLM.symm ζ)).const_mul (q.endSign : ℂ))
  have h := abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart hf
    (by rw [← hφ]; exact det_fderiv_positiveEndChart_pos q ζ) J u g (B := B)
    (by rw [← hφ]; exact hB _ (positiveEndChart_mem_thricePuncturedSphereReal hζ))
  rwa [← hφ] at h

/-- **The `L²` norm on the pair of pants from the energies.** Let `J` and `u` be `C¹` along `u` on
`S`, with `‖J(z, u z)‖ ≤ B` there, and let `T ≥ 0`. Then for every `C¹` covector field `g` with
compact support in `S`, `∫_S ‖g‖²` is at most `(1 + B)²` times the energies of the pulled-back
forms on the half-cylinders `s > T` of the three ends, plus the `W^{1,2}` energy of `g` on the
truncation `S_T`. -/
private theorem setIntegral_norm_sq_le_of_pairOfPants {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z) {B : ℝ}
    (hB : ∀ z ∈ thricePuncturedSphereReal, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {g : ℝ × ℝ → V →L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgS : tsupport g ⊆ thricePuncturedSphereReal) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in thricePuncturedSphereReal, ‖g z‖ ^ 2 ≤
      (1 + B) ^ 2 * (∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (positiveEndChart q) (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity g z := by
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  set S : Set (ℝ × ℝ) := Ioi T ×ˢ Ico 0 1
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ico
  have hTr := isCompact_preimage_truncation T
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  -- The energies on the bands and on the truncation are finite and nonnegative.
  set E : Puncture → ℝ := fun q ↦ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
    sobolevDensity (covectorPullback (positiveEndChart q) J' u g) ζ
  set Ec : ℝ := ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity g z
  have hP : MeasurableSet (Ioi T ×ˢ Icc (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Icc
  have hE0 (q : Puncture) : 0 ≤ E q := setIntegral_nonneg hP fun ζ _ ↦ sobolevDensity_nonneg _ ζ
  have hEs0 : 0 ≤ ∑ q, (1 + B) ^ 2 * E q :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (sq_nonneg _) (hE0 q)
  have hEc0 : 0 ≤ Ec := setIntegral_nonneg hTr.measurableSet fun z _ ↦ sobolevDensity_nonneg _ z
  have hlint {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (Ioi T ×ˢ Icc 0 1)) (hG0 : ∀ ζ, 0 ≤ G ζ) :
      ∫⁻ ζ in S, ENNReal.ofReal ((1 + B) ^ 2 * G ζ) ≤
        ENNReal.ofReal ((1 + B) ^ 2 * ∫ ζ in Ioi T ×ˢ Icc 0 1, G ζ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hG.const_mul _)
      (ae_of_all _ fun ζ ↦ by have := hG0 ζ; positivity)]
    exact lintegral_mono_set (prod_mono subset_rfl Ico_subset_Icc_self)
  -- Cover `S` by the truncation and the bands, and compare the lower integrals.
  have hFi : Integrable fun z ↦ ‖g z‖ ^ 2 := (memLp_two_iff_integrable_sq_norm
    hg.continuous.aestronglyMeasurable).1 (hg.continuous.memLp_of_hasCompactSupport hgc)
  have hlin : ENNReal.ofReal (∫ z in thricePuncturedSphereReal, ‖g z‖ ^ 2) ≤
      ENNReal.ofReal Ec + ∑ q, ENNReal.ofReal ((1 + B) ^ 2 * E q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFi.integrableOn (ae_of_all _ fun z ↦ by positivity)]
    refine (lintegral_mono_set (subset_preimage_truncation_union_iUnion_image_positiveEndChart
      T)).trans <| (lintegral_union_le _ _ _).trans (add_le_add ?_
        ((lintegral_iUnion_le _ _).trans ?_))
    · rw [ofReal_integral_eq_lintegral_ofReal
        ((continuous_sobolevDensity hg).continuousOn.integrableOn_compact hTr)
        (ae_of_all _ fun z ↦ sobolevDensity_nonneg _ z)]
      exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (norm_sq_le_sobolevDensity g z)
    · rw [tsum_fintype]
      refine Finset.sum_le_sum fun q _ ↦ (lintegral_image_ofReal_le_of_abs_det_mul_le volume
        hS.nullMeasurableSet
        (fun ζ _ ↦ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero
          ζ).hasFDerivAt.hasFDerivWithinAt)
        ((injOn_positiveEndChart q 0).mono (prod_mono (subset_univ _) (by norm_num)))
        fun ζ hζ ↦ abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart hB g q
          (hT.trans_lt hζ.1)).trans ?_
      exact hlint (integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord
        (fun z hz ↦ by simpa only [uncurry_def] using hJ z hz) hu
        hg hgc hgS (contDiff_positiveEndChart q 2)
        (fun ζ _ ↦ (fst_positiveEndCoord_positiveEndChart q ζ).ge) T) (sobolevDensity_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (sq_nonneg _) (hE0 q),
    ← ENNReal.ofReal_add hEc0 hEs0] at hlin
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
  rw [← Finset.mul_sum] at hle
  linarith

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

/-! ### The a priori estimate -/

/-- **The a priori estimate on the pair of pants.** Let `J` and `u` be `C¹` along `u` on `S`, with
`‖J(z, u z)‖ ≤ B` there, let `T ≥ 0`, and let `g` be a `C²` covector field with compact support in
`S` whose energies on the ends beyond `T` and on `S_T` are at most `C ∫ ρ⁻¹ ‖D_u^* g‖²`, as in the
injectivity estimate of the formal adjoint. Then
`∫_S ‖g‖² ≤ max 1 (1 + B)² max C 0 (∫ ρ⁻¹ ‖D_u^* g‖² + ∫_∅ ‖g‖²)`: the a priori estimate of
`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff` with nothing on the
right but the weighted norm of the adjoint. -/
private theorem setIntegral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_pairOfPants
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 u z) {B : ℝ}
    (hB : ∀ z ∈ thricePuncturedSphereReal, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {T C : ℝ} (hT : 0 ≤ T) {g : ℝ × ℝ → V →L[ℝ] ℝ}
    (hest : (∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
        (positiveEndChart q) (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity g z ≤
      C * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hgS : tsupport g ⊆ thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ‖g z‖ ^ 2 ≤ max 1 ((1 + B) ^ 2) * max C 0 *
      ((∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) +
        ∫ z in (∅ : Set (ℝ × ℝ)), ‖g z‖ ^ 2) := by
  rw [Measure.restrict_empty, integral_zero_measure, add_zero]
  have hL := setIntegral_norm_sq_le_of_pairOfPants hJ hu hB (hg.of_le one_le_two) hgc hgS hT
  have hIoi : MeasurableSet (Ioi T ×ˢ Icc (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Icc
  have hE0 : 0 ≤ ∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
      (positiveEndChart q) (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ :=
    Finset.sum_nonneg fun q _ ↦ setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ
  have hD0 : 0 ≤ ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity g z :=
    setIntegral_nonneg (isCompact_preimage_truncation T).measurableSet
      fun z _ ↦ sobolevDensity_nonneg _ z
  have hW0 : 0 ≤ ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2 :=
    integral_nonneg fun z ↦ by have := cylindricalWeight_nonneg z; positivity
  have h := le_max_mul_max_mul_max_mul_add_of_le hL hE0 hD0 zero_le_one hW0 le_rfl
    (by simpa only [one_mul, add_zero] using hest)
  simpa only [max_self, mul_one, add_zero] using h

/-! ### The cokernel vanishes -/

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
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).rangeᗮ = ⊥ := by
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  have hS := isOpen_thricePuncturedSphereReal
  have hJ1 (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu1 (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- The constants: a bound of `J` along `u` and the cutoffs.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_memLp_floerConformalJetCoeff ω hS
    (fun z hz ↦ ((hJ1 z hz).comp₂ contDiffAt_id (hu1 z hz)).continuousAt.continuousWithinAt) hM
  obtain ⟨M, hcut⟩ := exists_cutoff_pairOfPants
  refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
  -- The cokernel element `h` is a `C²` covector field `η` annihilated by `D_u^*`.
  obtain ⟨η, hη, hηae, hD⟩ :=
    ω.exists_contDiffOn_ae_eq_forall_floerLinearizationAdjoint_eq_zero (J := J') (u := u)
      isWeight_cylindricalWeight hJ (fun z _ ↦ (J z (u z)).toContinuousLinearMap_mul_self) hKs hKt
      hu hM hh
  have hnorm : (fun z ↦ ‖h z‖ ^ 2) =ᵐ[volume.restrict thricePuncturedSphereReal]
      fun z ↦ ‖η z‖ ^ 2 := hηae.mono fun z hz ↦ by simp only [← hz, innerSL_apply_norm]
  have hηi : IntegrableOn (fun z ↦ ‖η z‖ ^ 2) thricePuncturedSphereReal :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).1 (Lp.memLp h)).congr hnorm
  -- Cutting `η` off along the height and applying the a priori estimate gives `∫_S ‖η‖² = 0`.
  have hle := ω.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff hS
    (fun z hz ↦ isWeight_cylindricalWeight.pos z hz) hJ1 hu1 hB
    (measurable_puncturedPlaneHeight finiteCenters) hcut MeasurableSet.empty (empty_subset _)
    (N := 0) (fun z hz ↦ absurd hz (notMem_empty z))
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (le_max_right _ _))
    (fun g hg hgc hgS ↦ setIntegral_norm_sq_le_mul_integral_floerLinearizationAdjoint_of_pairOfPants
      ω hJ1 hu1 hB hT (hest hg hgc hgS) hg hgc hgS) hη hD hηi
  rw [Measure.restrict_empty, integral_zero_measure, mul_zero] at hle
  have hzero : (fun z ↦ ‖η z‖ ^ 2) =ᵐ[volume.restrict thricePuncturedSphereReal] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) hηi).1
      (le_antisymm hle (integral_nonneg fun z ↦ by positivity))
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [hnorm, hzero] with z hz hz0
  simpa using hz.trans hz0

end TauCeti.SymplecticForm
