/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching

/-!
# The estimate of the formal adjoint along the capped input-exchange family pre-glued at its output

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c` (`TauCeti.Floer.cappedEndChart c false`). Let `u`
solve the Floer equation of `K_c`, converging along the recentred output end to an orbit `x`, and
let `v` be a Floer cylinder breaking off there. Gluing the broken configuration starts from the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the recentred end and
the translate of `v` beyond `R + 1`. The Newton iteration that corrects `w_R` to a solution needs a
right inverse of the linearized operator along `w_R` whose norm does not depend on `R`, and for
regular `u` and `v` it comes from an injectivity estimate for the formal adjoint `D^*_{w_R}`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant independent of `R`.

The energy of a covector field `η` is measured as in the semi-Fredholm estimate of the adjoint
along the capped family
(`exists_forall_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_add` in the
namespace `TauCeti.SymplecticForm`): on each end `e` of the capped surface the `W^{1,2}` energy
beyond a height `T` of `η` read as a `(0, 1)`-form in the end chart
`TauCeti.Floer.cappedEndChart c e` (`TauCeti.Floer.covectorPullback`), the positive end chart `φ'_1`
on the input end and `φ_c` on the output end, and on the core `Σ_T` (`TauCeti.Floer.cappedCore c T`)
the `W^{1,2}` energy of `η`. The
adjoint is measured by `∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ` of the capped surface
(`TauCeti.Floer.cappedCylindricalWeight`).

The injectivity estimate along `w_R` is patched together from two pieces, as at the output end of
the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Adjoint`):

* **the near part**, where `w_R = u`, from the injectivity estimate for `D^*_u` on all of the capped
  surface, which expresses that `u` is regular;
* **the far part** of the recentred output end, where `w_R` is close to the translate of `v`, from
  the end estimate of
  `eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueAffineEnd`
  against the weight `|z - c|²`, which beyond the height `0` of the recentred end is at most `8 ρ⁻¹`
  (`TauCeti.Floer.norm_sub_sq_le_inv_cappedCylindricalWeight`).

The covector field is cut as `η = f η + (1 - f) η` by the cutoff
`f = TauCeti.Floer.recenteredCutoff c a b` of the longitudinal coordinate of the recentred end,
rising from `0` to `1` on a neck `[a, b]`. The
error `D^*(f η) - f D^* η` is the derivative of the cutoff times `η` read in `φ_c`; in
`∫ ρ⁻¹ ‖·‖²` one factor of the Jacobian `4π² |z - c|²` of `φ_c` is absorbed by the change of
variables, and the other by `ρ⁻¹ ≤ max (|z|², 1/4) ≤ 4 |z - c|²`, so a long neck absorbs the error
(`TauCeti.SymplecticForm.lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le`, for any
domain and weight). The capped surface has two ends and a core containing the capped puncture `0`
in place of the three ends and the truncation of the pair of pants, so the energy, its splitting
along the cutoff, the absorption at a long neck and the energy of the far piece are set up here for
the capped surface, following the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Patching`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain`:
  if `w` agrees with `u` near the part of the capped surface up to the height `b` of the output end
  recentred at `c`, `D^*_u` satisfies the injectivity estimate with constant `C₀`, `D^*_w` controls
  with constant `C₁` the energy in the recentred chart of covector fields supported beyond the
  height `r` of the recentred end, and the neck `[a, b]` is long, then `D^*_w` satisfies the
  injectivity estimate with constant `8 (C₀ + C₁)`.
* `eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueAffineEnd_of_cappedExchange`:
  along the capped input-exchange family, for every large `R`, the injectivity estimates for
  `D^*_u` and `D^*_v` give the injectivity estimate along `w_R` with the constant
  `8 (C₀ + 512 π² Cv)`, which does not depend on `R`.

The target is a symplectic vector space. The Sobolev completion and the right inverse along `w_R`
are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the unit
  of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology ENNReal Real

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {c : ℝ}

/-! ### The chart of the recentred output end -/

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, the inverse of the
cylindrical weight of the capped surface is at most the Jacobian `4π² |z - c|²` of the recentred
chart: there `|z - c| ≥ 2`, so `ρ⁻¹ ≤ max (|z|², 1/4) ≤ 4 |z - c|²`. -/
private theorem inv_cappedCylindricalWeight_le_det_fderiv_cappedEndChart (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (cappedCylindricalWeight (cappedEndChart c false ζ))⁻¹ ≤
      (fderiv ℝ (cappedEndChart c false) ζ).det := by
  set y := Complex.equivRealProdCLM.symm (cappedEndChart c false ζ) with hy_def
  have hyc : y - c = Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) := by
    rw [hy_def, cappedEndChart_false, TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero,
      add_sub_cancel_right]
  have hdet : (fderiv ℝ (cappedEndChart c false) ζ).det = 4 * π ^ 2 * ‖y - c‖ ^ 2 := by
    rw [cappedEndChart_false, fderiv_add_const, det_fderiv_positiveEndChart, endCenter_inf,
      sub_zero, hyc]
  have hd : 2 ≤ ‖y - c‖ := by
    have h := norm_equivRealProdCLM_symm_positiveEndChart_inf ζ.1 ζ.2
    rw [Prod.mk.eta] at h
    rw [hyc, h]
    linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * π * ζ.1)]
  have hc : ‖(c : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hc₀]; exact hc₁
  have hy : ‖y‖ ≤ ‖y - c‖ + 1 := by linarith [norm_le_insert' y (c : ℂ)]
  have hA : 0 < max (Complex.normSq y) (1 / 4) := lt_max_of_lt_right (by norm_num)
  have hle : (max (Complex.normSq y) (1 / 4))⁻¹ ≤
      cappedCylindricalWeight (cappedEndChart c false ζ) := by
    rw [cappedCylindricalWeight_apply, ← hy_def]
    exact le_add_of_nonneg_right (inv_nonneg.2 (Complex.normSq_nonneg _))
  refine (inv_anti₀ (inv_pos.2 hA) hle).trans ?_
  rw [inv_inv, hdet, Complex.normSq_eq_norm_sq]
  have h₃ : 4 ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg y, sq_nonneg ‖y - c‖]
  · nlinarith [sq_nonneg ‖y - c‖]

/-- Off the image under the recentred chart `φ_c` of the neck `[a, b] × [0, 1)`, `a > 0`, the cutoff
has derivative zero. -/
private theorem fderiv_recenteredCutoff_eq_zero_of_notMem_image {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {z : ℝ × ℝ} (hz : z ∉ cappedEndChart c false '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (recenteredCutoff c a b) z = 0 := by
  refine fderiv_recenteredCutoff_eq_zero ha hab fun h ↦ ?_
  have hc := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm (z - (c, 0)))
    (by rw [← fst_positiveEndCoord]; linarith [h.1])
  refine hz ⟨endBandCoord inf (z - (c, 0)), ⟨?_, (endBandCoord_mem inf (z - (c, 0))).2⟩, ?_⟩
  · simp only [endBandCoord_apply, mem_Icc]
    exact ⟨h.1.le, h.2.le⟩
  · rw [cappedEndChart_false]
    simp only [positiveEndChart_endBandCoord inf hc, sub_add_cancel]

/-! ### The energy of a covector field on the capped surface -/

/-- The energy of a covector field `η` on the capped surface along `w`: the `W^{1,2}` energy beyond
the height `T` of `η` read in the chart `TauCeti.Floer.cappedEndChart c e` of each end `e`, plus
that of `η` on the core `Σ_T`. -/
private noncomputable def cappedAdjointEnergy (c : ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (w : ℝ × ℝ → V) (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) : ℝ :=
  (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e) J w η)
    ζ) + ∫ z in cappedCore c T, sobolevDensity η z

omit [FiniteDimensional ℝ V] in
private theorem cappedAdjointEnergy_def (c : ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V)
    (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    cappedAdjointEnergy c J w T η =
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (cappedEndChart c e) J w η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z :=
  (rfl)

omit [FiniteDimensional ℝ V] in
private theorem cappedAdjointEnergy_nonneg (c : ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V)
    (T : ℝ) (η : ℝ × ℝ → V →L[ℝ] ℝ) : 0 ≤ cappedAdjointEnergy c J w T η :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
    (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)

omit [FiniteDimensional ℝ V] in
/-- **Splitting the energy.** For a `C¹` function `f` on the capped surface, the energy of a `C¹`
covector field `η` with compact support in the capped surface is at most twice the sum of the
energies of `f η` and `(1 - f) η`. -/
private theorem cappedAdjointEnergy_le_add {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (c T : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f cappedDomain) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ cappedDomain) :
    cappedAdjointEnergy c J w T η ≤ 2 * cappedAdjointEnergy c J w T (fun z ↦ f z • η z) +
      2 * cappedAdjointEnergy c J w T (fun z ↦ (1 - f z) • η z) := by
  have hpiece {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g cappedDomain) :
      ContDiff ℝ 1 (fun z ↦ g z • η z) ∧ HasCompactSupport (fun z ↦ g z • η z) ∧
        tsupport (fun z ↦ g z • η z) ⊆ cappedDomain :=
    ⟨(ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hg hη.contDiffOn
      isOpen_cappedDomain hηS,
      hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _)),
      (tsupport_smul_subset_right _ _).trans hηS⟩
  obtain ⟨h₁, h₁c, h₁S⟩ := hpiece hf
  obtain ⟨h₂, h₂c, h₂S⟩ := hpiece (contDiffOn_const.sub hf)
  have hsum : η = (fun z ↦ f z • η z) + fun z ↦ (1 - f z) • η z :=
    funext fun z ↦ by rw [Pi.add_apply]; module
  have hpb (e : Bool) : covectorPullback (cappedEndChart c e) J w η =
      covectorPullback (cappedEndChart c e) J w (fun z ↦ f z • η z) +
        covectorPullback (cappedEndChart c e) J w (fun z ↦ (1 - f z) • η z) :=
    funext fun ζ ↦ by
      rw [Pi.add_apply, covectorPullback_fun_smul, covectorPullback_fun_smul]; module
  have hK (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) :
      IntegrableOn (sobolevDensity θ) (cappedCore c T) :=
    (continuous_sobolevDensity hθ).continuousOn.integrableOn_compact (isCompact_cappedCore c T)
  have hends : ∀ e ∈ Finset.univ, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (cappedEndChart c e) J w η) ζ ≤
      2 * (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (cappedEndChart c e) J w (fun z ↦ f z • η z)) ζ) +
      2 * ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (cappedEndChart c e) J w (fun z ↦ (1 - f z) • η z)) ζ :=
    fun e _ ↦ hpb e ▸ setIntegral_sobolevDensity_add_le (measurableSet_Ioi.prod measurableSet_Icc)
      (fun ζ _ ↦ (contDiff_covectorPullback (n := 1) (contDiff_cappedEndChart e) hJ hw h₁
        h₁S).differentiable one_ne_zero ζ)
      (integrableOn_sobolevDensity_covectorPullback_cappedEndChart hJ hw h₁ h₁c h₁S e T)
      (integrableOn_sobolevDensity_covectorPullback_cappedEndChart hJ hw h₂ h₂c h₂S e T)
  have hcore := setIntegral_sobolevDensity_add_le (isCompact_cappedCore c T).isClosed.measurableSet
    (fun z _ ↦ h₁.differentiable one_ne_zero z) (hK _ h₁) (hK _ h₂)
  rw [← hsum] at hcore
  have := add_le_add (Finset.sum_le_sum hends) hcore
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  simp only [cappedAdjointEnergy_def]
  linarith

omit [FiniteDimensional ℝ V] in
/-- **The neck is part of the energy.** The square norm of `η` read in the recentred chart over the
neck `[a, b] × [0, 1)`, beyond the height `T < a`, is at most the energy of `η`. -/
private theorem setIntegral_norm_covectorPullback_sq_le_cappedAdjointEnergy
    {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) {T a b : ℝ} (hTa : T < a)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ cappedDomain) :
    ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback (cappedEndChart c false) J w η ζ‖ ^ 2 ≤
      cappedAdjointEnergy c J w T η := by
  have hI := integrableOn_sobolevDensity_covectorPullback_cappedEndChart (c := c) hJ hw hη hηc
    hηS false T
  have hsub : Icc a b ×ˢ Ico (0 : ℝ) 1 ⊆ Ioi T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun _ hx ↦ hTa.trans_le hx.1) Ico_subset_Icc_self
  calc _ ≤ ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c false) J w η) ζ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hI.mono_set hsub)
          (ae_of_all _ fun _ ↦ norm_sq_le_sobolevDensity _ _)
    _ ≤ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c false) J w η) ζ :=
        setIntegral_mono_set hI (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
          (ae_of_all _ fun _ hx ↦ hsub hx)
    _ ≤ cappedAdjointEnergy c J w T η :=
        (Finset.single_le_sum (f := fun e ↦ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c e) J w η) ζ)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
          (Finset.mem_univ false)).trans
        (le_add_of_nonneg_right (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _))

/-- **Patching along the cutoff at a long neck of the recentred end.** Let `(J, K_s, K_t)` be data
on the capped surface with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w` that is `C¹` there, and
let `f = TauCeti.Floer.recenteredCutoff c a b` for `0 ≤ T < a < b` and `c ∈ [0, 1]`. If the neck is
long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the supremum `M` of the derivative of the smooth transition
function, and the energies of the pieces `f η` and `(1 - f) η` of a `C¹` covector field `η` with
compact support in the capped surface are at most `C₁` and `C₀` times `∫ ρ⁻¹ ‖D^*_w ·‖²`, then
`E(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²`. -/
private theorem cappedAdjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w : ℝ × ℝ → V} (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {T a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTa : T < a) (hab : a < b) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ cappedDomain)
    (hfar : cappedAdjointEnergy c J w T (fun z ↦ recenteredCutoff c a b z • η z) ≤
      C₁ * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ recenteredCutoff c a b z • η z) z‖ ^ 2)
    (hnear : cappedAdjointEnergy c J w T (fun z ↦ (1 - recenteredCutoff c a b z) • η z) ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w
          (fun z ↦ (1 - recenteredCutoff c a b z) • η z) z‖ ^ 2) :
    cappedAdjointEnergy c J w T η ≤ 8 * (C₀ + C₁) *
      ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  have ha : 0 < a := hT.trans_lt hTa
  set f := recenteredCutoff c a b
  have hf : ContDiffOn ℝ 1 f cappedDomain := (contDiff_recenteredCutoff ha hab).contDiffOn
  have hψ (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) : 0 < ζ.1 := ha.trans_le hζ.1.1
  have hψS (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) :
      cappedEndChart c false ζ ∈ cappedDomain := by
    rw [cappedEndChart_false, mem_cappedDomain]
    exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ (hψ ζ hζ)
  -- The adjoint on each cut piece, up to the error of the cutoff on the neck.
  have hX (g : ℝ × ℝ → ℝ) (hg : g = f ∨ g = fun z ↦ 1 - f z) :=
    ω.integral_mul_norm_floerLinearizationAdjoint_fun_smul_sq_le_of_lintegral_le
      isOpen_cappedDomain hJ hKs hKt hw
      (continuousOn_inv_cappedCylindricalWeight.mono fun _ ↦ mem_cappedDomain.1)
      (fun z ↦ inv_nonneg.2 (cappedCylindricalWeight_nonneg z)) hf
      (fun z _ ↦ recenteredCutoff_mem_Icc c a b z) hg hη hηc hηS
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (ω.lintegral_mul_norm_floerLinearizationAdjoint_fun_smul_sub_sq_le hJ hw hab
        (contDiff_cappedEndChart false)
        ((injOn_cappedEndChart false).mono (prod_mono (subset_univ _) subset_rfl)) hψS
        (fun ζ _ ↦ by
          rw [cappedEndChart_false, fderiv_add_const]
          exact isComplexLinearMap_fderiv_positiveEndChart inf ζ)
        (fun ζ hζ ↦ inv_pos.2
          (isWeight_cappedCylindricalWeight.pos _ (mem_cappedDomain.1 (hψS ζ hζ))))
        (fun ζ hζ ↦ inv_cappedCylindricalWeight_le_det_fderiv_cappedEndChart hc₀ hc₁
          (hψ ζ hζ).le)
        (fun z hz ↦ (hf.contDiffAt (isOpen_cappedDomain.mem_nhds hz)).differentiableAt
          one_ne_zero)
        (recenteredCutoff_comp_cappedEndChart c a b)
        (fun z _ hz ↦ fderiv_recenteredCutoff_eq_zero_of_notMem_image ha hab hz) hη hηS)
  -- The neck term is part of the energy of `η`, and the long neck absorbs it.
  exact le_mul_of_le_two_mul_add_two_mul hab hC₀ hC₁ hneck
    (cappedAdjointEnergy_le_add hJ hw c T hf hη hηc hηS)
    (hfar.trans (mul_le_mul_of_nonneg_left (hX f (Or.inl rfl)) hC₁))
    (hnear.trans (mul_le_mul_of_nonneg_left (hX _ (Or.inr rfl)) hC₀))
    (setIntegral_norm_covectorPullback_sq_le_cappedAdjointEnergy hJ hw hTa hη hηc hηS)
    (cappedAdjointEnergy_nonneg c J w T η)

omit [FiniteDimensional ℝ V] in
/-- **The far piece only sees the output end.** A covector field supported beyond the height
`T ≥ 0` of the output end recentred at `c ∈ [0, 1]` vanishes on the core `Σ_T` and on the input end
beyond the height `0`, so its energy is at most that of its pullback to the recentred chart beyond
the height `0`. -/
private theorem cappedAdjointEnergy_le_of_tsupport_subset {J : ℝ × ℝ → V → V →L[ℝ] V}
    {w : ℝ × ℝ → V} (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {T : ℝ}
    (hT : 0 ≤ T) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z | z ∈ cappedDomain ∧ T < cappedEndCoord c false z}) :
    cappedAdjointEnergy c J w T θ ≤ ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (cappedEndChart c false) J w θ) ζ := by
  -- On the core `Σ_T` the field vanishes near every point.
  have hcore : ∫ z in cappedCore c T, sobolevDensity θ z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hzθ : z ∉ tsupport θ := fun h ↦ by
      linarith [(hθS h).2, ((mem_cappedCore_iff_forall_cappedEndCoord_le hT).1 hz).2 false]
    rw [sobolevDensity_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hzθ),
      sobolevDensity_zero]
  -- On the input end its pullback vanishes beyond the height `0`.
  have hin : ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (cappedEndChart c true) J w θ) ζ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
    have h0 : covectorPullback (cappedEndChart c true) J w θ =ᶠ[𝓝 ζ] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (hT.trans_lt hζ.1)] with ζ' hζ'
      refine covectorPullback_eq_zero_of_apply_eq_zero _ _ _
        (image_eq_zero_of_notMem_tsupport fun h ↦ ?_)
      have := cappedEndCoord_nonpos_of_ne hc₀ hc₁ (by decide : true ≠ false)
        (z := cappedEndChart c true ζ') (by rwa [cappedEndCoord_cappedEndChart])
      linarith [(hθS h).2]
    rw [sobolevDensity_congr_of_eventuallyEq h0, sobolevDensity_zero]
  rw [cappedAdjointEnergy_def, hcore, add_zero, Fintype.sum_bool, hin, zero_add]
  exact setIntegral_mono_set
    (integrableOn_sobolevDensity_covectorPullback_cappedEndChart hJ hw hθ hθc
      (fun z hz ↦ (hθS hz).1) false 0)
    (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
    (ae_of_all _ fun _ hx ↦ prod_mono (Ioi_subset_Ioi hT) subset_rfl hx)

omit [FiniteDimensional ℝ V] in
/-- The far piece `f η` is supported beyond the height `a` of the recentred end. -/
private theorem tsupport_recenteredCutoff_smul_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ cappedDomain) :
    tsupport (fun z ↦ recenteredCutoff c a b z • η z) ⊆
      {z | z ∈ cappedDomain ∧ a ≤ cappedEndCoord c false z} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  rw [cappedEndCoord_false] at h
  filter_upwards [recenteredCutoff_eventuallyEq_zero ha hab h] with y hy
  simp [hy]

omit [FiniteDimensional ℝ V] in
/-- The near piece `(1 - f) η` is supported up to the height `b` of the recentred end. -/
private theorem tsupport_one_sub_recenteredCutoff_smul_subset {a b : ℝ} (hb : 0 ≤ b)
    (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ cappedDomain) :
    tsupport (fun z ↦ (1 - recenteredCutoff c a b z) • η z) ⊆
      {z | z ∈ cappedDomain ∧ cappedEndCoord c false z ≤ b} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  rw [cappedEndCoord_false] at h
  filter_upwards [recenteredCutoff_eventuallyEq_one hb hab h] with y hy
  simp [hy]

/-- **Moving an estimate to a map that agrees near the support.** If `w = u` near every point of
the support of a covector field `θ`, an estimate of the energy of `θ` along `u` by
`∫ ρ⁻¹ ‖D^*_u θ‖²` is the same estimate along `w`. -/
private theorem cappedAdjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u w : ℝ × ℝ → V} (T C : ℝ) {θ : ℝ × ℝ → V →L[ℝ] ℝ}
    (hwu : ∀ z ∈ tsupport θ, w =ᶠ[𝓝 z] u)
    (hu : cappedAdjointEnergy c J u T θ ≤ C * ∫ z, (cappedCylindricalWeight z)⁻¹ *
      ‖ω.floerLinearizationAdjoint J Ks Kt u θ z‖ ^ 2) :
    cappedAdjointEnergy c J w T θ ≤ C * ∫ z, (cappedCylindricalWeight z)⁻¹ *
      ‖ω.floerLinearizationAdjoint J Ks Kt w θ z‖ ^ 2 := by
  have hpb (e : Bool) : covectorPullback (cappedEndChart c e) J w θ =
      covectorPullback (cappedEndChart c e) J u θ :=
    covectorPullback_congr_map_of_support _ J θ fun z hz ↦ (hwu z (subset_tsupport _ hz)).eq_of_nhds
  rw [ω.floerLinearizationAdjoint_congr_map_of_tsupport J Ks Kt θ hwu]
  simpa only [cappedAdjointEnergy_def, hpb] using hu

/-! ### The patched estimate -/

/-- **Patching the estimate of the formal adjoint at a long neck of the recentred output end of the
capped surface.** Let `(J, K_s, K_t)` be data on the capped surface `ℂ ∖ {1}` with `J` `C¹` and
`K_s`, `K_t` `C²` along a map `w` that is `C¹` there, let `c ∈ [0, 1]`, and let `u` be a map that
agrees with `w` near every point of the capped surface whose longitudinal coordinate on the output
end recentred at `c` is at most `b`. Suppose that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support in the
  capped surface, where `E_u(η)` is the energy of `η` read beyond the height `T` in the charts
  `TauCeti.Floer.cappedEndChart c e` of the two ends, as the `(0, 1)`-forms
  `η' = η (φ ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus the energy of `η` on the
  core `Σ_T`, and `ρ` is the cylindrical weight of the capped surface;
* **along `w`, far out on the recentred output end**, every such `η` supported beyond the height
  `r` of the recentred end satisfies
  `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`, with `η'` read in the
  recentred chart `φ_c(ζ) = φ'_∞(ζ) + (c, 0)`.

If `0 ≤ T < a < b`, `r < a` and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²` on all of the capped surface. -/
theorem sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u w : ℝ × ℝ → V} (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {T r a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTa : T < a) (hra : r < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hwu : ∀ z ∈ cappedDomain, cappedEndCoord c false z ≤ b → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c e) J u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ cappedDomain ∧ r < cappedEndCoord c false z} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (cappedEndChart c false) J w η) ζ ≤
        C₁ * ∫ z, (cappedCylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ cappedDomain) :
    (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (cappedEndChart c e) J w η) ζ) +
      ∫ z in cappedCore c T, sobolevDensity η z ≤
    8 * (C₀ + C₁) *
      ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  -- The left side is the energy on the capped surface by definition.
  rw [← cappedAdjointEnergy_def]
  have ha : 0 < a := hT.trans_lt hTa
  set f := recenteredCutoff c a b
  have hf : ContDiffOn ℝ 2 f cappedDomain := (contDiff_recenteredCutoff ha hab).contDiffOn
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  -- The far piece `f η` lives beyond the height `a > r` of the recentred output end.
  have hfarA := tsupport_recenteredCutoff_smul_subset (c := c) ha.le hab hηS
  have hfarS : tsupport (fun z ↦ f z • η z) ⊆
      {z | z ∈ cappedDomain ∧ r < cappedEndCoord c false z} := fun z hz ↦
    ⟨(hfarA hz).1, hra.trans_le (hfarA hz).2⟩
  -- The near piece `(1 - f) η` lives up to the height `b`, where `w = u`.
  have hnearS := tsupport_one_sub_recenteredCutoff_smul_subset (c := c) (ha.trans hab).le hab hηS
  have h₁ : ContDiff ℝ 2 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hf hη.contDiffOn
      isOpen_cappedDomain hηS
  have h₂ : ContDiff ℝ 2 fun z ↦ (1 - f z) • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (contDiffOn_const.sub hf) hη.contDiffOn isOpen_cappedDomain hηS
  -- The estimate of the near piece along `u` is the same estimate along `w`.
  have hnear := cappedAdjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω J
    Ks Kt T C₀ (fun z hz ↦ hwu z (hnearS hz).1 (hnearS hz).2)
    ((cappedAdjointEnergy_def ..).trans_le (hu h₂ (hc _) fun z hz ↦ (hnearS hz).1))
  exact cappedAdjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff ω hJ hKs hKt hw
    hc₀ hc₁ hT hTa hab hC₀ hC₁ hneck (hη.of_le one_le_two) hηc hηS
    ((cappedAdjointEnergy_le_of_tsupport_subset hJ hw hc₀ hc₁ hT (h₁.of_le one_le_two) (hc f)
      fun z hz ↦ ⟨(hfarA hz).1, hTa.trans_le (hfarA hz).2⟩).trans
      (hfar h₁ (hc f) hfarS)) hnear

/-! ### Along the capped input-exchange family -/

/-- **From the weight `|z - c|²` to the weight `ρ⁻¹`.** For a covector field `η` with compact
support beyond the height `r ≥ 0` of the output end recentred at `c ∈ [0, 1]`, a bound by
`∫ |z - c|² ‖D^* η‖²` gives a bound by `8 ∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ` of the
capped surface. -/
private theorem mul_integral_norm_sub_sq_le_of_cappedDomain (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ cappedDomain, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 w z) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηR : tsupport η ⊆ {z | z ∈ cappedDomain ∧ r < cappedEndCoord c false z}) (C : ℝ) :
    C * ∫ z, ‖Complex.equivRealProdCLM.symm z - c‖ ^ 2 *
        ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 ≤
      max C 0 * 8 * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 :=
  ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le (fun _ ↦ sq_nonneg _)
    (fun z hz ↦ norm_sub_sq_le_inv_cappedCylindricalWeight hc₀ hc₁
      (by rw [← cappedEndCoord_false]; linarith [(hηR hz).2]))
    (ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_cappedDomain hJ hKs hKt hw
      (continuousOn_inv_cappedCylindricalWeight.mono fun _ ↦ mem_cappedDomain.1) hη subset_rfl hηc
      fun z hz ↦ (hηR hz).1) C

/-- **The estimate of the formal adjoint along the capped input-exchange family pre-glued at its
output end.** For `L > 4`, `0 ≤ c ≤ 1` and one-periodic jointly `C²` Hamiltonians `H`, let `J(z, y)`
be structures, `C¹` on the capped surface `ℂ ∖ {1}` times `V`, which are `J_e(t)` at the points of
the recentred output end chart `φ_c(ζ) = φ'_∞(ζ) + (c, 0)` beyond the height `2`, for a `C²` family
`J_e`. Let `x` be a one-periodic orbit of the end Hamiltonian `H'_∞` of the positive output end, let
`u` be `C¹` on the capped surface, `C²` and a solution of the Floer equation of the capped
input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c` at those points, and let `v`
be a `C²` Floer cylinder for `J_e(t)` and `H'_∞(t) dt`, of period one in `t`. Suppose that `u ∘ φ_c`
converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the capped surface, where `E_u(η)` is the energy of
  `η` read beyond the height `T ≥ 0` in the charts `TauCeti.Floer.cappedEndChart c e` of the input
  end and the recentred output end, as the `(0, 1)`-forms `η (φ ·) ∘ (a' + b' J)`, plus the energy
  of `η` on the core `Σ_T`, and `ρ` is the cylindrical weight of the capped surface;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` of the linearized Floer
operator of the capped input-exchange datum along the map `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 512 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support in the capped surface. The constant does not
depend on `R`. -/
theorem
eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueAffineEnd_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hu₂ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (preglueAffineEnd c 1 inf x u v R) η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      8 * (C₀ + 512 * π ^ 2 * Cv) * ∫ z, (cappedCylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd c 1 inf x u v R) η z‖ ^ 2 := by
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((contDiff_uncurry_positiveEndHamiltonian (hHs inf)).of_le one_le_two) hx
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  have hC₁ : 0 ≤ 512 * π ^ 2 * Cv := by positivity
  -- The far estimate against the weight `|z - c|²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_preglueAffineEnd
    ω hH hHs hL hc₀ hc₁ (fun ζ hζ y ↦ hJ _ (mem_cappedDomain.2
      (equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ (by linarith))) y) hJe hJeq
    hx hxp hu₂ hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
  filter_upwards [hfar, eventually_ge_atTop (max (max (2 * T) 8)
    (2 * (√(8 * (C₀ + 512 * π ^ 2 * Cv)) * M) + 6))] with R hfarR hR η hη hηc hηS
  have hRT : 2 * T ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR8 : 8 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + 512 * π ^ 2 * Cv)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  have hw' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) :
      ContDiffAt ℝ 1 (preglueAffineEnd c 1 inf x u v R) z :=
    (contDiffOn_preglueAffineEnd_inf one_ne_zero hx₁ hxp (hv.of_le one_le_two) hvp
      (by linarith : 1 ≤ R) isOpen_cappedDomain hu).contDiffAt (isOpen_cappedDomain.mem_nhds hz)
  have hJ' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) :
      ContDiffAt ℝ 1 (uncurry fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (z, y) := by
    simpa only [uncurry_def] using hJ z hz y
  have hK (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) (e : ℂ) :=
    contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (mem_cappedDomain.1 hz) y e
  -- The neck `[R / 2 + 1, R - 2]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + 512 * π ^ 2 * Cv) * M ^ 2 ≤ (R - 2 - (R / 2 + 1)) ^ 2 :=
    calc 8 * (C₀ + 512 * π ^ 2 * Cv) * M ^ 2 =
          (√(8 * (C₀ + 512 * π ^ 2 * Cv)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 2 - (R / 2 + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_cappedDomain
    ω (fun z hz ↦ hJ' z hz _) (fun z hz ↦ hK z hz _ 1) (fun z hz ↦ hK z hz _ Complex.I) hw' hc₀ hc₁
    hT (by linarith) (by linarith : R / 2 < R / 2 + 1) (by linarith) hC₀ hC₁ hneck
    (fun z _ hz ↦ preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt (by linarith)
      (by rw [cappedEndCoord_false] at hz; linarith)) hest
    (fun θ hθ hθc hθR ↦ ?_) hη hηc hηS
  -- The far estimate, against the weight `ρ⁻¹`.
  have hθR' (z : ℝ × ℝ) (hz : z ∈ tsupport θ) : R / 2 < (positiveEndCoord inf (z - (c, 0))).1 :=
    cappedEndCoord_false (c := c) z ▸ (hθR hz).2
  rw [cappedEndChart_false]
  refine (hfarR hθ hθc fun z hz ↦ mem_endRegion.2
    ⟨inf.ne_endCenter_of_endSign_mul_re_endCoord_pos (by
      rw [← fst_positiveEndCoord]; linarith [hθR' z hz]), hθR' z hz⟩).trans ?_
  refine (mul_integral_norm_sub_sq_le_of_cappedDomain ω (fun z hz ↦ hJ' z hz _)
    (fun z hz ↦ hK z hz _ 1) (fun z hz ↦ hK z hz _ Complex.I) hw' hc₀ hc₁
    (by linarith : 0 ≤ R / 2) (hθ.of_le one_le_two) hθc hθR _).trans_eq ?_
  rw [max_eq_left (by positivity)]
  ring

end TauCeti.SymplecticForm
