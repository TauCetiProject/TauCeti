/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density

import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Adjoint

/-!
# The formal adjoint along a pair of pants pre-glued to a Floer cylinder

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q`, read in the positive end chart
`φ'_q` (`TauCeti.Floer.positiveEndChart`), converges to a nondegenerate orbit `x`, and let `v` be a
Floer cylinder converging to `x` as `s → -∞`. Gluing the broken configuration `(u, v)` starts from
the pre-glued map `w_R` (`TauCeti.Floer.preglueEnd`), which is `u` up to the height
`R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that
corrects `w_R` to a solution needs a right inverse of the linearized operator along `w_R` whose
norm is bounded independently of `R`; for regular `u` and `v` it comes from an injectivity
estimate for the formal adjoint `D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`)
with a constant independent of `R`, as for broken Floer cylinders in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint`.

This file proves that estimate on the far part of the end, where `w_R` is close to the
translate of `v`: for every large `R`, every `C²` covector field `η` supported in the part
`±s > R / 2` of the end `q` satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C' ∫ |z - c_q|² ‖D^*_{w_R} η (z)‖²`

(`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd`),
where `η' = η (φ'_q ·) ∘ (a + b J)` is `η` read in the end chart (`TauCeti.Floer.covectorPullback`),
`c_q` is the center of the end, and `C'` depends only on the estimate for the formal adjoint of
`v`, not on `R`. It is the counterpart along `w_R` of the end estimate
`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint` along a
Floer pair of pants.

This is the case of the positive end chart `φ'_q` of the estimate along a map pre-glued at any
holomorphic end of `TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Adjoint`,
`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEndChart`,
with the Jacobian
`det dφ'_q = 4π² |z - c_q|²` of the chart as the weight: beyond the height `2` the pair-of-pants
perturbation pulls back to the cylindrical datum `H'_q(t) dt`
(`TauCeti.Floer.perturbationPullback_positiveEndChart_stdComplexLineImag_of_le`), and on covector
fields supported far out on the end the formal adjoint of the data `(J, K_s, K_t)` is that of the
pair-of-pants data.

The same holds at an end moved by an affine map `A(w) = c + a w`, `a ≠ 0`, such as an input end of
a sphere with moving input ends or the recentred output end of the input-exchange family, for the
map `w_R = preglueAffineEnd c a q x u v R` pre-glued there (`TauCeti.Floer.preglueAffineEnd`). If
the datum `w ↦ K(A w) ∘ (a ·)` is `H_q(t) dt` far out on the end `q`, then every `C²` covector
field `η` with compact support in the part `±s > R / 2` of the moved end satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ |z - c'_q|² ‖D^*_{w_R} η (z)‖²`

where `c'_q = c + a c_q` is the moved centre of the end and `η'` is now `η` read in the moved end
chart `A ∘ φ'_q`, whose Jacobian is `4π² |z - c'_q|²`
(`TauCeti.Floer.det_fderiv_realChart_add_mul_comp_positiveEndChart`). This is
`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd`
in the namespace `TauCeti.SymplecticForm`.

The target is a symplectic vector space. The estimate on the rest of `S`, where `w_R` is `u`, and
the patching of the two into an injectivity estimate on all of `S`, are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
open scoped Topology NNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The formal adjoint along the pre-glued pair of pants, for the pair-of-pants data, on a `C²`
covector field supported beyond the height `R₁` of the end `q`, is continuous when `J` is `C¹` on
`S × V`, `u` is `C²` there and `x`, `v` are `C²` and of period one. -/
private theorem continuous_floerLinearizationAdjoint_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {q : Puncture}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ R : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {x : ℝ → V} {u v : ℝ × ℝ → V}
    (hwC : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      ContDiffAt ℝ 2 (preglueEnd q x u v R) (positiveEndChart q ζ))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηR : tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R₁ < (positiveEndCoord q z).1}) :
    Continuous (ω.floerLinearizationAdjoint (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd q x u v R) η) := by
  refine continuous_floerLinearizationAdjoint_of_tsupport_subset
    (U := {z | z ∈ thricePuncturedSphereReal ∧ R₁ < (positiveEndCoord q z).1})
    (fun z hz ↦ by simpa only [Function.uncurry_def] using hJ z hz.1 _)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz.1 _ 1)
    (fun z hz ↦ contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz.1 _ Complex.I)
    (fun z hz ↦ ?_) (hη.of_le one_le_two) hηR
  have hc := Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.1) q
  simpa only [positiveEndChart_positiveEndCoord q hc] using
    (hwC (positiveEndCoord q z) hz.2.le).of_le one_le_two

/-- **The end estimate of the formal adjoint along the pre-glued pair of pants.** Let `H_q` be
jointly `C²` period-one Hamiltonians, and let `(J, K_s, K_t)` be Floer data on `S = ℂ ∖ {0, 1}`,
with `J` `C¹` on `S × V`, which far out on the end `q`, beyond the height `R₁`, are a `C²` family
of structures `J_q(t)` and the pair-of-pants perturbation of `H`. Let `x` be a one-periodic orbit
of the positive end Hamiltonian `H'_q`. Let `u` be a map on `S` which is `C²` and solves the Floer
equation beyond `R₁` on the end `q`, and let `v` be a `C²` Floer cylinder for `J_q(t)` and
`H'_q(t) dt`, of period one in `t`. Suppose that `u ∘ φ'_q` converges to `x` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the formal adjoint `D^*_v`
satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector fields of
period one in `t` vanishing outside a strip. Then for every large gluing parameter `R`, every
`C²` covector field `η` with compact support in the part `±s > R / 2` of the end `q` satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ |z - c_q|² ‖D^*_{w_R} η (z)‖²`

for the formal adjoint `D^*_{w_R}` of the linearized Floer operator of the data `(J, K_s, K_t)`
along the pre-glued map `w_R = preglueEnd q x u v R`, where
`η' = η (φ'_q ·) ∘ (a + b J)` is `η` read in the end chart as a `(0, 1)`-form
(`TauCeti.Floer.covectorPullback`) and `c_q` is the center of the end. The constant does not
depend on `R`. -/
theorem
eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (q : Puncture)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart q ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ))) (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R / 2 < (positiveEndCoord q z).1} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R)
          η) ζ ≤
        64 * Real.pi ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            Ks Kt (preglueEnd q x u v R) η z‖ ^ 2 := by
  -- Work beyond the height `R₂ = max R₁ 2`, where the perturbation is `H'_q(t) dt` in the chart.
  set R₂ := max R₁ 2
  have hR₂ (ζ : ℝ × ℝ) (h : R₂ < ζ.1) : R₁ ≤ ζ.1 := (le_max_left _ _).trans h.le
  have hS (ζ : ℝ × ℝ) (h : R₂ < ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith [le_max_right R₁ 2])
  have hKH (w : ℂ) (y : V) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :
      pairOfPantsPerturbation H w y = H q (q.endCoord w).im y • q.endAngularForm w :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hw y
  have hx₂ : ContDiff ℝ 2 x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
      ((contDiff_uncurry_positiveEndHamiltonian (hHs q)).of_le (by norm_num)) hx).of_le
      (by norm_num)
  -- The estimate in the positive end chart, whose Jacobian is `4π² |z - c_q|²`, for the
  -- pair-of-pants data.
  have hest :=
   eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEndChart
      ω (contDiff_uncurry_positiveEndHamiltonian (hHs q)) hJe (isEndChart_positiveEndChart q)
      (contDiff_positiveEndChart q (⊤ : ℕ∞)) (R₁ := R₂)
      (fun ζ _ ↦ isComplexLinearMap_fderiv_positiveEndChart q ζ)
      (fun ζ _ ↦ det_fderiv_positiveEndChart_pos q ζ)
      ((injOn_positiveEndChart q 0).mono
        (prod_mono (subset_univ _) (by rw [zero_add]; exact Ioo_subset_Ico_self)))
      (fun ζ hζ y ↦ hJ _ (hS ζ hζ) y) (fun ζ hζ ↦ hJeq ζ (hR₂ ζ hζ))
      (fun ζ hζ ↦ funext (perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH
        ((le_max_right _ _).trans hζ.le)))
      (fun ζ hζ ↦ funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH
        (hH q) ((le_max_right _ _).trans hζ.le)))
      hx hxp (fun ζ hζ ↦ hu ζ (hR₂ ζ hζ)) (fun ζ hζ ↦ hF ζ (hR₂ ζ hζ)) hv hvp hvF hκ hux hdux
      hvx hdvx hCv hestv
      (w := fun z ↦ 4 * Real.pi ^ 2 * ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2)
      (by fun_prop) (fun z ↦ by positivity) (fun ζ _ ↦ (det_fderiv_positiveEndChart q ζ).le)
  filter_upwards [hest, eventually_ge_atTop 1, eventually_gt_atTop (2 * R₂)] with R hR hR₁ hRR₂ η
    hη hηc hηR
  -- On the support of `η`, beyond `R / 2 > R₁`, the data are the pair-of-pants data.
  have hRη (z : ℝ × ℝ) (hz : z ∈ tsupport η) : R₁ < (positiveEndCoord q z).1 := by
    linarith [(hηR hz).2, le_max_left R₁ 2]
  rw [← ω.floerLinearizationAdjoint_congr_data_of_tsupport
    (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (preglueEnd q x u v R) η
      fun z hz ↦ ⟨EventuallyEq.rfl, (hK z (hηR hz).1 (hRη z hz).le).1.symm,
        (hK z (hηR hz).1 (hRη z hz).le).2.symm⟩]
  -- The adjoint along the pre-glued pair of pants is continuous.
  have hD := continuous_floerLinearizationAdjoint_preglueEnd ω hH hHs hJ
    (fun ζ hζ ↦ contDiffAt_preglueEnd_positiveEndChart hx₂ hxp hvp hR₁ (hu ζ hζ) hv.contDiffAt) hη
    fun z hz ↦ ⟨(hηR hz).1, hRη z hz⟩
  -- In the end chart `η` vanishes outside a finite band `(R / 2, b) × ℝ`.
  obtain ⟨b, -, hvan⟩ := exists_forall_comp_positiveEndChart_eq_zero hηc hηR
  rw [preglueEnd_eq_preglueEndChart] at hD ⊢
  refine (hR hη hηc hvan hD).trans_eq ?_
  simp only [mul_assoc, integral_const_mul]
  ring


/-! ### The end estimate at a moved end -/

section MovedEnd

open TauCeti.Complex (realChart contDiff_realChart realChart_add_mul_realChart_sub_div
  realChart_sub_div_realChart_add_mul realChart_add_mul_injective)

variable {q : Puncture} {c a : ℂ}

/-- A point whose image under `w ↦ (w - c) / a` lies off the centre `c_q` of the end `q` lies off
the moved centre `c + a c_q`. -/
private theorem equivRealProdCLM_symm_ne_add_mul_endCenter (ha : a ≠ 0) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm (realChart (fun w ↦ (w - c) / a) z) ≠ q.endCenter) :
    Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter := fun h ↦ hz (by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, h, add_sub_cancel_left,
    mul_div_cancel_left₀ _ ha])

/-- A point of the part `s > T` of the end `q` moved by `A(w) = c + a w` is the image under the
moved end chart `A ∘ φ'_q` of its end coordinates read through `A⁻¹`. -/
private theorem realChart_add_mul_positiveEndChart_positiveEndCoord (ha : a ≠ 0) {T : ℝ}
    {z : ℝ × ℝ} (hz : realChart (fun w ↦ (w - c) / a) z ∈ endRegion q T) :
    realChart (fun w ↦ c + a * w)
      (positiveEndChart q (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z))) = z := by
  rw [positiveEndChart_positiveEndCoord q (mem_endRegion.1 hz).1,
    realChart_add_mul_realChart_sub_div ha]

/-- A function with compact support in the part `s > T` of the end `q` moved by `A(w) = c + a w`
vanishes in the moved end chart `A ∘ φ'_q` outside a finite band `(T, b) × ℝ`. -/
private theorem exists_forall_realChart_add_mul_positiveEndChart_eq_zero {M : Type*} [Zero M]
    (ha : a ≠ 0) {T : ℝ} {f : ℝ × ℝ → M} (hfc : HasCompactSupport f)
    (hfT : tsupport f ⊆ realChart (fun w ↦ (w - c) / a) ⁻¹' endRegion q T) :
    ∃ b, ∀ s t, s ∉ Ioo T b →
      f (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) = 0 := by
  -- The longitudinal coordinate of the moved end is bounded on the support of `f`.
  obtain ⟨N, hN⟩ := hfc.isCompact.exists_bound_of_continuousOn fun z hz ↦
    ((continuousAt_fst_positiveEndCoord q (mem_endRegion.1 (hfT hz)).1).comp
      (contDiff_realChart (n := 0) (by fun_prop)).continuous.continuousAt).continuousWithinAt
  refine ⟨max N T + 1, fun s t hs ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hs ?_⟩
  have hfst : (positiveEndCoord q (realChart (fun w ↦ (w - c) / a)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))))).1 = s := by
    rw [realChart_sub_div_realChart_add_mul ha, fst_positiveEndCoord_positiveEndChart]
  have hT := (mem_endRegion.1 (hfT h)).2
  have hNs := (Real.le_norm_self _).trans (hN _ h)
  simp only [comp_apply, hfst] at hT hNs
  exact ⟨hT, by linarith [le_max_left N T]⟩

/-- The formal adjoint along the map pre-glued at the end `q` moved by `A(w) = c + a w`, on a `C²`
covector field supported in the part `s > R₁` of the moved end, is continuous when `J` is `C¹`, the
components of `K` are `C²` and `u` is `C²` at the points of the moved end chart beyond `R₁`, and
`x`, `v` are `C²` and of period one. -/
private theorem continuous_floerLinearizationAdjoint_preglueAffineEnd (ω : SymplecticForm V)
    (ha : a ≠ 0) {K : ℂ → V → ℂ →L[ℝ] ℝ} {R₁ R : ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 2
      (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ), y))
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 2
      (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ), y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ), y))
    {x : ℝ → V} (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      ContDiffAt ℝ 2 u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηU : tsupport η ⊆ realChart (fun w ↦ (w - c) / a) ⁻¹' endRegion q R₁) :
    Continuous (ω.floerLinearizationAdjoint (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueAffineEnd c a q x u v R) η) := by
  -- Every point of the part `s > R₁` of the moved end is the image under the moved end chart of
  -- a point beyond `R₁`.
  have hUψ (z : ℝ × ℝ) (hz : z ∈ realChart (fun w ↦ (w - c) / a) ⁻¹' endRegion q R₁) :
      ∃ ζ : ℝ × ℝ, R₁ < ζ.1 ∧ realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) = z :=
    ⟨_, (mem_endRegion.1 (mem_preimage.1 hz)).2,
      realChart_add_mul_positiveEndChart_positiveEndCoord ha (mem_preimage.1 hz)⟩
  refine ω.continuous_floerLinearizationAdjoint_of_tsupport_subset
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (hη.of_le one_le_two) hηU
  · obtain ⟨ζ, hζ, rfl⟩ := hUψ z hz
    simpa only [Function.uncurry_def] using hJ ζ hζ _
  · obtain ⟨ζ, hζ, rfl⟩ := hUψ z hz
    exact hKs ζ hζ _
  · obtain ⟨ζ, hζ, rfl⟩ := hUψ z hz
    exact hKt ζ hζ _
  · have hc := equivRealProdCLM_symm_ne_add_mul_endCenter ha (mem_endRegion.1 (mem_preimage.1 hz)).1
    obtain ⟨ζ, hζ, rfl⟩ := hUψ z hz
    exact (contDiffAt_preglueAffineEnd ha hx hxp hv hvp hR hc (hu ζ hζ)).of_le one_le_two

/-- **The end estimate of the formal adjoint at a moved end.** Let `A(w) = c + a w`, `a ≠ 0`, and
let `K` be a perturbation datum on `ℂ` such that the datum `w ↦ K(A w) ∘ (a ·)` is `H_q(t) dt`
beyond the height `R₁` of the end `q`, for a jointly `C²` period-one Hamiltonian `H_q`. Let
`J(z, y)` be structures which are `J_e(t)` at the points of the moved end chart `A ∘ φ'_q` beyond
`R₁`, for a `C²` family `J_e`, and suppose that `J` is `C¹` and the components of `K` are `C²`
there. Let `x` be a one-periodic orbit of the positive end Hamiltonian `H'_q`, let `u` be `C²` and
solve the Floer equation for `(J, K)` at those points, and let `v` be a `C²` Floer cylinder for
`J_e(t)` and `H'_q(t) dt`, of period one in `t`. Suppose that `u ∘ A ∘ φ'_q` converges to `x` in
`C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the formal adjoint
`D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
fields of period one in `t` vanishing outside a strip. Then for every large gluing parameter `R`,
every `C²` covector field `η` with compact support in the part `±s > R / 2` of the moved end
satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ |z - c'_q|² ‖D^*_{w_R} η (z)‖²`

for the formal adjoint `D^*_{w_R}` of the linearized Floer operator of `(J, K)` along the map
`w_R = preglueAffineEnd c a q x u v R` pre-glued at the moved end, where `η'` is `η` read in the
moved end chart as a `(0, 1)`-form (`TauCeti.Floer.covectorPullback`) and `c'_q = c + a c_q` is the
moved centre of the end, `c_q` being the centre of `q`. The constant does not depend on `R`. -/
theorem
eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd
    (ω : SymplecticForm V) (q : Puncture) {c a : ℂ} (ha : a ≠ 0) {K : ℂ → V → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → V → ℝ} {R₁ : ℝ}
    (hKH : ∀ w y, R₁ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) y).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im y • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 2
      (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ), y))
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 2
      (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ), y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ), y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      ContDiffAt ℝ 2 u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)))
    (hF : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))
        (u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ realChart (fun w ↦ (w - c) / a) ⁻¹' endRegion q (R / 2) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (preglueAffineEnd c a q x u v R) η) ζ ≤
        64 * Real.pi ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z - (c + a * q.endCenter)‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd c a q x u v R) η z‖ ^ 2 := by
  have hx₂ : ContDiff ℝ 2 x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
      ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le (by norm_num)) hx).of_le
      (by norm_num)
  -- The moved end chart avoids the moved centre, so its Jacobian is positive.
  have hψc (ζ : ℝ × ℝ) : Complex.equivRealProdCLM.symm
      ((realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ) ≠ c + a * q.endCenter :=
    equivRealProdCLM_symm_ne_add_mul_endCenter ha (by
      rw [comp_apply, realChart_sub_div_realChart_add_mul ha]
      exact equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  -- The estimate in the moved end chart, with its Jacobian `4π² |z - (c + a c_q)|²` as weight.
  have hest :=
   eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEndChart
      ω (contDiff_uncurry_positiveEndHamiltonian hHs) hJe
      (isEndChart_realChart_add_mul_comp_positiveEndChart q ha)
      ((contDiff_realChart (by fun_prop)).comp (contDiff_positiveEndChart q _)) (R₁ := R₁)
      (fun ζ _ ↦ isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart q c a ζ)
      (fun ζ _ ↦ by
        rw [det_fderiv_realChart_add_mul_comp_positiveEndChart]
        have := sub_ne_zero.2 (hψc ζ)
        positivity)
      ((realChart_add_mul_injective ha).comp_injOn ((injOn_positiveEndChart q 0).mono
        (prod_mono (subset_univ _) (by rw [zero_add]; exact Ioo_subset_Ico_self))))
      hJ hJeq
      (fun ζ hζ ↦
        perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le hKH
          hζ.le)
      (fun ζ hζ ↦
        perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le hKH
          hH hζ.le)
      hx hxp hu hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
      (w := fun z ↦ 4 * Real.pi ^ 2 *
        ‖Complex.equivRealProdCLM.symm z - (c + a * q.endCenter)‖ ^ 2)
      (by fun_prop) (fun z ↦ by positivity)
      (fun ζ _ ↦ (det_fderiv_realChart_add_mul_comp_positiveEndChart q c a ζ).le)
  filter_upwards [hest, eventually_ge_atTop 1, eventually_gt_atTop (2 * R₁)] with R hR hR₁ hRR₁ η
    hη hηc hηR
  -- On the support of `η` the data are regular, so the formal adjoint along `w_R` is continuous.
  have hD := continuous_floerLinearizationAdjoint_preglueAffineEnd ω ha hKs hKt hJ hx₂ hxp hu hv
    hvp hR₁ hη fun z hz ↦ by
      have h := mem_endRegion.1 (mem_preimage.1 (hηR hz))
      exact mem_preimage.2 (mem_endRegion.2 ⟨h.1, by linarith [h.2]⟩)
  -- In the moved end chart `η` vanishes outside a finite band `(R / 2, b) × ℝ`.
  obtain ⟨b, hvan⟩ := exists_forall_realChart_add_mul_positiveEndChart_eq_zero ha hηc hηR
  rw [preglueAffineEnd_eq_preglueEndChart] at hD ⊢
  refine (hR hη hηc (b := b) hvan hD).trans_eq ?_
  simp only [mul_assoc, integral_const_mul]
  ring

end MovedEnd

end TauCeti.SymplecticForm
