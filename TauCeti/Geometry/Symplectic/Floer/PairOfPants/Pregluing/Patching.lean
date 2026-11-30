/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Patching the estimate of the formal adjoint along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at an orbit `x`. Gluing the broken configuration
starts from the pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`),
which is `u` up to the height `R - 1` of the end `q` and the translate of `v` beyond `R + 1`. The
Newton iteration that corrects `w_R` to a solution needs a right inverse of the linearized operator
along `w_R` whose norm does not depend on `R`. For regular `u` and `v` it comes from an injectivity
estimate for the formal adjoint `D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`)
with a constant independent of `R`, as for broken Floer cylinders in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint`.

The energy of a covector field `η` is measured as in the semi-Fredholm estimate of the adjoint on
the pair of pants (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm`): on each end `p`
the `W^{1,2}` energy beyond a height `T` of the `(0, 1)`-form `η'_p = η (φ'_p ·) ∘ (a' + b' J)`,
`η` read in the positive end chart `φ'_p` (`TauCeti.Floer.covectorPullback`), and on the
truncation `S_T` the `W^{1,2}` energy of `η`; the adjoint is measured by `∫ ρ⁻¹ ‖D^* η‖²` for the
cylindrical weight `ρ` (`TauCeti.Floer.cylindricalWeight`). This file patches the injectivity
estimate along `w_R` together from two pieces:

* **the near part**, where `w_R = u`, from the injectivity estimate for `D^*_u` on all of `S`,
  which expresses that `u` is regular;
* **the far part** of the end `q`, where `w_R` is close to the translate of `v`, from an estimate
  for covector fields supported in the part `±s > R / 2` of the end, which is a hypothesis here.

The covector field is cut as `η = f η + (1 - f) η` by a cutoff `f = ψ((±s - a) / (b - a))` of the
signed longitudinal coordinate `±s` of the end `q`, for the smooth transition function `ψ`, rising
from `0` to `1` on a neck `[a, b]`. The only error is `D^*(f η) - f D^* η`, where the adjoint
differentiates the cutoff (`TauCeti.SymplecticForm.floerLinearizationAdjoint_fun_smul`). Read at
`φ'_q(ζ)`, the derivative of `f` is `β' (a', b') / (a'² + b'²)` for the complex derivative
`a' + i b'` of `φ'_q` and the derivative `β'` of the cutoff in `s`, so the error is
`-(β' / det dφ'_q) η'_q(ζ)`. In `∫ ρ⁻¹ ‖·‖²` one Jacobian is absorbed by the change of variables
along `φ'_q`, and the other by `ρ⁻¹ ≤ |z - c_q|² ≤ det dφ'_q` for the center `c_q` of the end
(`TauCeti.Floer.inv_norm_sub_endCenter_sq_le_cylindricalWeight`). So the error is at most
`(M / (b - a))²` times the energy of `η`, where `M` is the supremum of `ψ'`, and a long neck
absorbs it.

## Main results

* `sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`:
  if `w` agrees with `u` near the part `±s ≤ b` of `S`, `D^*_u` satisfies the injectivity estimate
  with constant `C₀`, `D^*_w` controls with constant `C₁` the end energy of covector fields
  supported in `±s > r`, and `8 (C₀ + C₁) M² ≤ (b - a)²` with `T ≤ r < a`, then `D^*_w` satisfies
  the injectivity estimate with constant `8 (C₀ + C₁)`.
* `eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd`:
  for the pre-glued pair of pants, eventually in `R`, the estimate on the far part `±s > R / 2`
  with constant `C₁` gives the injectivity estimate along `w_R` with the constant `8 (C₀ + C₁)`,
  which does not depend on `R`.

The target is a symplectic vector space. The estimate on the far part, the Sobolev completion and
the right inverse along `w_R` are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The cutoff along the neck -/

/-- The cutoff `ψ((±s - a) / (b - a))` of the end `q`, for the smooth transition function `ψ` and
the signed longitudinal coordinate `±s` of the end: it is `0` where `±s ≤ a` and `1` where
`±s ≥ b`. -/
private noncomputable def gluingCutoff (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((positiveEndCoord q z).1 - a) / (b - a))

private theorem hasFDerivAt_gluingCutoff (q : Puncture) (a b : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    HasFDerivAt (gluingCutoff q a b)
      (deriv Real.smoothTransition (((positiveEndCoord q z).1 - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z) z := by
  have hs : HasFDerivAt (fun w ↦ (positiveEndCoord q w).1)
      (fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z) z :=
    ((contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 1)).differentiableAt
      one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [gluingCutoff, div_eq_mul_inv]
  · simp only [div_eq_mul_inv]

private theorem contDiffAt_gluingCutoff (q : Puncture) (a b : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) {n : ℕ∞} : ContDiffAt ℝ n (gluingCutoff q a b) z :=
  Real.smoothTransition.contDiff.contDiffAt.comp z
    (((contDiffAt_fst_positiveEndCoord_of_mem q hz).sub contDiffAt_const).div_const _)

private theorem gluingCutoff_mem_Icc (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) :
    gluingCutoff q a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem gluingCutoff_eq_zero {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : (positiveEndCoord q z).1 ≤ a) : gluingCutoff q a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem gluingCutoff_eq_one {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : b ≤ (positiveEndCoord q z).1) : gluingCutoff q a b z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- Off the neck `a < ±s < b` of the end `q`, the cutoff has derivative zero on `S`. -/
private theorem fderiv_gluingCutoff_eq_zero {q : Puncture} {a b : ℝ} (hab : a < b)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : (positiveEndCoord q z).1 ∉ Ioo a b) : fderiv ℝ (gluingCutoff q a b) z = 0 := by
  rw [(hasFDerivAt_gluingCutoff q a b hz).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a)), zero_smul]

/-- The cutoff read in the positive end chart of `q` is a function of `s` alone. -/
private theorem gluingCutoff_comp_positiveEndChart (q : Puncture) (a b : ℝ) :
    gluingCutoff q a b ∘ positiveEndChart q =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  simp [gluingCutoff, fst_positiveEndCoord_positiveEndChart]

/-- **The derivative of the cutoff on the end.** At `φ'_q(ζ)` with `ζ.1 > 0`, the derivative of the
cutoff is `β' (a', b') / (a'² + b'²)` for the complex derivative `a' + i b'` of the positive end
chart at `ζ` and the derivative `β'` of the cutoff in the end coordinate `s`. -/
private theorem fderiv_gluingCutoff_positiveEndChart (q : Puncture) (a b : ℝ) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) :
    fderiv ℝ (gluingCutoff q a b) (positiveEndChart q ζ) (1, 0) =
        ((fderiv ℝ (positiveEndChart q) ζ).det)⁻¹ *
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 *
            (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) ∧
      fderiv ℝ (gluingCutoff q a b) (positiveEndChart q ζ) (0, 1) =
        ((fderiv ℝ (positiveEndChart q) ζ).det)⁻¹ *
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 *
            (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) := by
  set L := fderiv ℝ (gluingCutoff q a b) (positiveEndChart q ζ)
  set β' := deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
  -- The chain rule for `f ∘ φ'_q = ψ((s - a) / (b - a))`.
  have hg : HasFDerivAt (fun ζ : ℝ × ℝ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
      (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) •
        (b - a)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) ζ := by
    simpa only [div_eq_mul_inv] using
      (((hasFDerivAt_fst (p := ζ)).sub_const a).mul_const (b - a)⁻¹).smoothTransition
  have hc := (hasFDerivAt_gluingCutoff q a b hz).differentiableAt.hasFDerivAt.comp ζ
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ).hasFDerivAt
  rw [gluingCutoff_comp_positiveEndChart] at hc
  have hL (v : ℝ × ℝ) : L (fderiv ℝ (positiveEndChart q) ζ v) = β' * v.1 := by
    have := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T v) (hc.unique hg)
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul] at this
    rw [this]
    ring
  set a' := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b' := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  have hdet : (fderiv ℝ (positiveEndChart q) ζ).det = a' ^ 2 + b' ^ 2 := by
    rw [← sq_positiveEndChartScale, sq_positiveEndChartScale_eq_sq_add_sq]
  have hD : a' ^ 2 + b' ^ 2 ≠ 0 := hdet ▸ (det_fderiv_positiveEndChart_pos q ζ).ne'
  have hlin (c d : ℝ) : L (c, d) = c * L (1, 0) + d * L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  have h₁ : a' * L (1, 0) + b' * L (0, 1) = β' := by
    have := hL (1, 0)
    rwa [show fderiv ℝ (positiveEndChart q) ζ (1, 0) = (a', b') from Prod.mk.eta.symm, hlin,
      mul_one] at this
  have h₂ : -b' * L (1, 0) + a' * L (0, 1) = 0 := by
    have := hL (0, 1)
    rwa [fderiv_positiveEndChart_apply_zero_one, hlin, mul_zero] at this
  rw [hdet]
  constructor
  · field_simp
    linear_combination a' * h₁ - b' * h₂
  · field_simp
    linear_combination b' * h₁ + a' * h₂

/-! ### The error of the cutoff -/

/-- **The adjoint of the cut-off field in the end chart.** At `φ'_q(ζ)` with `ζ.1 > 0`,
multiplying `η` by the cutoff changes the formal adjoint by `-(β' / det dφ'_q) η'(ζ)`, where
`η' = η (φ'_q ·) ∘ (a' + b' J)` is `η` read in the end chart (`TauCeti.Floer.covectorPullback`)
and `β'` is the derivative of the cutoff in the end coordinate `s`. -/
private theorem floerLinearizationAdjoint_gluingCutoff_smul_sub (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (q : Puncture) (a b : ℝ) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (hη : DifferentiableAt ℝ η (positiveEndChart q ζ))
    (hJw : DifferentiableAt ℝ (fun z ↦ J z (w z)) (positiveEndChart q ζ)) :
    ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ gluingCutoff q a b z • η z)
        (positiveEndChart q ζ) -
      gluingCutoff q a b (positiveEndChart q ζ) •
        ω.floerLinearizationAdjoint J Ks Kt w η (positiveEndChart q ζ) =
      -(((fderiv ℝ (positiveEndChart q) ζ).det)⁻¹ *
          (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) •
        covectorPullback (positiveEndChart q) J w η ζ := by
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
  obtain ⟨h₁, h₂⟩ := fderiv_gluingCutoff_positiveEndChart q a b hζ
  rw [floerLinearizationAdjoint_fun_smul (hasFDerivAt_gluingCutoff q a b hz).differentiableAt hη
    hJw, stdComplexLineReal_eq, stdComplexLineImag_eq, h₁, h₂, covectorPullback_eq_add,
    stdComplexLineReal_eq]
  module

omit [FiniteDimensional ℝ V] in
/-- **The error of the cutoff, pointwise in the end chart.** If `e = -(β' / det dφ'_q) θ` is the
error of `floerLinearizationAdjoint_gluingCutoff_smul_sub` at `φ'_q(ζ)`, then
`det dφ'_q · ρ⁻¹ ‖e‖² ≤ (M / (b - a))² ‖θ‖²` there, for the cylindrical weight `ρ` and the supremum
`M` of `ψ'`: one factor of the Jacobian is absorbed by the weight, since `ρ⁻¹ ≤ |z - c_q|²` and
`det dφ'_q = 4π² |z - c_q|²`. -/
private theorem det_mul_inv_cylindricalWeight_mul_norm_sq_le {a b : ℝ} (hab : a < b)
    (q : Puncture) (ζ : ℝ × ℝ) (θ : V →L[ℝ] ℝ) :
    (fderiv ℝ (positiveEndChart q) ζ).det * ((cylindricalWeight (positiveEndChart q ζ))⁻¹ *
        ‖-(((fderiv ℝ (positiveEndChart q) ζ).det)⁻¹ *
          (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) • θ‖ ^ 2) ≤
      ((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 * ‖θ‖ ^ 2 := by
  set D := (fderiv ℝ (positiveEndChart q) ζ).det
  set c := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  set β' := deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹
  set M := ⨆ s, deriv Real.smoothTransition s
  have hc : 0 < c :=
    norm_pos_iff.2 (sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  have hD : D = 4 * Real.pi ^ 2 * c ^ 2 := det_fderiv_positiveEndChart q ζ
  have hD0 : 0 < D := det_fderiv_positiveEndChart_pos q ζ
  -- The weight: `ρ⁻¹ ≤ c² ≤ D`.
  have hρ : (cylindricalWeight (positiveEndChart q ζ))⁻¹ ≤ D := by
    refine (inv_le_of_inv_le₀ (by positivity)
      (inv_norm_sub_endCenter_sq_le_cylindricalWeight q _)).trans ?_
    rw [hD]
    exact le_mul_of_one_le_left (sq_nonneg c) (by nlinarith [Real.two_le_pi])
  -- The derivative of the cutoff: `0 ≤ β' ≤ M / (b - a)`.
  have hba : 0 < b - a := sub_pos.2 hab
  have hβ0 : 0 ≤ β' := mul_nonneg (Real.smoothTransition.deriv_nonneg _) (inv_nonneg.2 hba.le)
  have hβ : β' ≤ M / (b - a) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.smoothTransition.deriv_le_iSup _) (inv_nonneg.2 hba.le)
  rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  calc D * ((cylindricalWeight (positiveEndChart q ζ))⁻¹ * ((D⁻¹ * β') ^ 2 * ‖θ‖ ^ 2)) =
        ((cylindricalWeight (positiveEndChart q ζ))⁻¹ / D) * (β' ^ 2 * ‖θ‖ ^ 2) := by
        field_simp
    _ ≤ 1 * ((M / (b - a)) ^ 2 * ‖θ‖ ^ 2) := by
        gcongr
        exact (div_le_one hD0).2 hρ
    _ = (M / (b - a)) ^ 2 * ‖θ‖ ^ 2 := one_mul _

/-- **The error of the cutoff, integrated.** For a `C¹` covector field `η` with support in `S`
and `0 < a < b`, the `ρ⁻¹`-weighted square norm of `D^*(f η) - f D^* η`, for the cutoff `f` of the
neck `a ≤ ±s ≤ b` of the end `q`, is at most `(M / (b - a))²` times the `L²` norm of `η` read in
the end chart over the neck: the error only lives on the neck, and is the derivative of the
cutoff times `η'`. -/
private theorem lintegral_inv_cylindricalWeight_mul_norm_sq_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η)
    (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    ∫⁻ z, ENNReal.ofReal ((cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ gluingCutoff q a b z • η z) z -
          gluingCutoff q a b z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2) ≤
      ENNReal.ofReal (((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 *
        ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback (positiveEndChart q) J w η ζ‖ ^ 2) := by
  have hJw (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      DifferentiableAt ℝ (fun z ↦ J z (w z)) z :=
    ((hJ z hz).comp₂ contDiffAt_id (hw z hz)).differentiableAt one_ne_zero
  -- The error vanishes off the image of the neck `[a, b] × [0, 1)` under the end chart.
  have hsupp : support (fun z ↦ ENNReal.ofReal ((cylindricalWeight z)⁻¹ *
      ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ gluingCutoff q a b z • η z) z -
        gluingCutoff q a b z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)) ⊆
      positiveEndChart q '' (Icc a b ×ˢ Ico 0 1) := by
    intro z hz
    by_contra hz'
    refine hz ?_
    suffices h : ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ gluingCutoff q a b z • η z) z -
        gluingCutoff q a b z • ω.floerLinearizationAdjoint J Ks Kt w η z = 0 by
      simp [h]
    by_cases hzη : z ∈ tsupport η
    · have hzS := hηS hzη
      have hc := Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hzS) q
      have hs : (positiveEndCoord q z).1 ∉ Ioo a b := fun h ↦ hz'
        ⟨endBandCoord q z, ⟨by rw [endBandCoord_apply]; exact ⟨h.1.le, h.2.le⟩,
          (endBandCoord_mem q z).2⟩,
          positiveEndChart_endBandCoord q hc⟩
      rw [floerLinearizationAdjoint_fun_smul (hasFDerivAt_gluingCutoff q a b hzS).differentiableAt
        (hη.differentiable one_ne_zero z) (hJw z hzS), fderiv_gluingCutoff_eq_zero hab hzS hs]
      simp
    · rw [floerLinearizationAdjoint_of_notMem_tsupport
        (fun h ↦ hzη (tsupport_smul_subset_right _ _ h)),
        floerLinearizationAdjoint_of_notMem_tsupport hzη, smul_zero, sub_zero]
  -- `η'` is continuous, so its square norm is integrable over the neck.
  have hη' : Continuous (covectorPullback (positiveEndChart q) J w η) :=
    (contDiff_covectorPullback (n := 1) (contDiff_positiveEndChart q _) hJ hw hη hηS).continuous
  have hint : IntegrableOn (fun ζ ↦ ‖covectorPullback (positiveEndChart q) J w η ζ‖ ^ 2)
      (Icc a b ×ˢ Ico (0 : ℝ) 1) :=
    ((hη'.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono subset_rfl Ico_subset_Icc_self)
  rw [← setLIntegral_eq_of_support_subset hsupp,
    lintegral_image_positiveEndChart q measurableSet_Icc, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity)]
  refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  have hζ0 : 0 < ζ.1 := ha.trans_le hζ.1.1
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (det_fderiv_positiveEndChart_pos q ζ),
    floerLinearizationAdjoint_gluingCutoff_smul_sub ω q a b hζ0 (hη.differentiable one_ne_zero _)
      (hJw _ (positiveEndChart_mem_thricePuncturedSphereReal hζ0))]
  exact ENNReal.ofReal_le_ofReal (det_mul_inv_cylindricalWeight_mul_norm_sq_le hab q ζ _)

/-! ### The adjoint on the two cut pieces -/

omit [FiniteDimensional ℝ V] in
/-- A function `C²` on `S` times a `C²` covector field supported in `S` is `C²`. -/
private theorem contDiff_smul_of_tsupport_subset {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 f z) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 2 η) (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    ContDiff ℝ 2 fun z ↦ f z • η z :=
  (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
    (fun z hz ↦ (hf z hz).contDiffWithinAt) hη.contDiffOn isOpen_thricePuncturedSphereReal hηS

/-- If `F ≤ 2 P + 2 G` pointwise, with `F` and `P` integrable and nonnegative, and the lower
integral of `G ≥ 0` is at most `E`, then `∫ F ≤ 2 ∫ P + 2 E`. -/
private theorem integral_le_two_mul_add_two_mul {F P G : ℝ × ℝ → ℝ} (hF : Integrable F)
    (hP : Integrable P) (hF0 : ∀ z, 0 ≤ F z) (hP0 : ∀ z, 0 ≤ P z)
    (h : ∀ z, F z ≤ 2 * P z + 2 * G z) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ z, ENNReal.ofReal (G z) ≤ ENNReal.ofReal E) :
    ∫ z, F z ≤ 2 * (∫ z, P z) + 2 * E := by
  have hIP : 0 ≤ ∫ z, P z := integral_nonneg hP0
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hF.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  calc ∫⁻ z, ENNReal.ofReal (F z)
      ≤ ∫⁻ z, (ENNReal.ofReal (2 * P z) + 2 * ENNReal.ofReal (G z)) := by
        refine lintegral_mono fun z ↦ (ENNReal.ofReal_le_ofReal (h z)).trans ?_
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (2 * ∫ z, P z) + 2 * ∫⁻ z, ENNReal.ofReal (G z) := by
        rw [lintegral_add_left' (hP.aemeasurable.const_mul 2).ennreal_ofReal,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hP.const_mul 2)
            (ae_of_all _ fun z ↦ by have := hP0 z; positivity)]
    _ ≤ ENNReal.ofReal (2 * ∫ z, P z) + 2 * ENNReal.ofReal E := by gcongr
    _ = ENNReal.ofReal (2 * (∫ z, P z) + 2 * E) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

omit [FiniteDimensional ℝ V] in
/-- `‖c x + y‖² ≤ 2 ‖x‖² + 2 ‖y‖²` for `|c| ≤ 1`. -/
private theorem norm_smul_add_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : |c| ≤ 1) (x y : E) : ‖c • x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hcx : ‖c • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have := (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le (c • x) y).trans (add_le_add hcx le_rfl)) 2).trans add_sq_le
  linarith

/-- **The adjoint on the two pieces of a cut covector field.** For a `C²` covector field `η` with
compact support in `S` and `0 < a < b`, cut by the cutoff `f` of the neck `a ≤ ±s ≤ b` of the end
`q` into `f η` and `(1 - f) η`, the `ρ⁻¹`-weighted `L²` norm of the formal adjoint on each piece is
at most `2 ∫ ρ⁻¹ ‖D^* η‖² + 2 (M / (b - a))² ∫ ‖η'‖²`, the last integral over the neck in the end
chart. -/
private theorem integral_floerLinearizationAdjoint_cut_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ thricePuncturedSphereReal)
    {g : ℝ × ℝ → ℝ} (hg : g = gluingCutoff q a b ∨ g = fun z ↦ 1 - gluingCutoff q a b z) :
    ∫ z, (cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ g z • η z) z‖ ^ 2 ≤
      2 * (∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2) +
        2 * (((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 *
          ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
            ‖covectorPullback (positiveEndChart q) J w η ζ‖ ^ 2) := by
  set f := gluingCutoff q a b
  set err := fun z ↦ ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z -
    f z • ω.floerLinearizationAdjoint J Ks Kt w η z
  have hf : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 f z :=
    fun z hz ↦ contDiffAt_gluingCutoff q a b hz
  have hg2 : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 g z := by
    rcases hg with rfl | rfl
    exacts [hf, fun z hz ↦ contDiffAt_const.sub (hf z hz)]
  have hθ := contDiff_smul_of_tsupport_subset hg2 hη hηS
  have hρ (z : ℝ × ℝ) : 0 ≤ (cylindricalWeight z)⁻¹ := inv_nonneg.2 (cylindricalWeight_nonneg z)
  -- Pointwise, `D^* (g η) = g D^* η ± err` with `|g| ≤ 1`.
  have hpt (z : ℝ × ℝ) : ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ g z • η z) z‖ ^ 2 ≤
      2 * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 + 2 * ‖err z‖ ^ 2 := by
    have hf01 := gluingCutoff_mem_Icc q a b z
    rcases hg with rfl | rfl
    · rw [show ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z =
          f z • ω.floerLinearizationAdjoint J Ks Kt w η z + err z by simp [err]]
      exact norm_smul_add_sq_le (abs_le.2 ⟨by linarith [hf01.1], hf01.2⟩) _ _
    · by_cases hz : z ∈ tsupport η
      · have hzS := hηS hz
        have hJw : DifferentiableAt ℝ (fun z ↦ J z (w z)) z :=
          ((hJ z hzS).comp₂ contDiffAt_id (hw z hzS)).differentiableAt one_ne_zero
        have h1f : (fun z ↦ (1 - f z) • η z) = η - fun z ↦ f z • η z :=
          funext fun z ↦ by rw [Pi.sub_apply]; module
        rw [h1f, floerLinearizationAdjoint_sub (hη.differentiable two_ne_zero z)
          ((contDiff_smul_of_tsupport_subset hf hη hηS).differentiable two_ne_zero z) hJw,
          show ω.floerLinearizationAdjoint J Ks Kt w η z -
              ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z =
            (1 - f z) • ω.floerLinearizationAdjoint J Ks Kt w η z + -err z by
            simp only [err]; module]
        have := norm_smul_add_sq_le (c := 1 - f z)
          (abs_le.2 ⟨by linarith [hf01.2], by linarith [hf01.1]⟩)
          (ω.floerLinearizationAdjoint J Ks Kt w η z) (-err z)
        rwa [norm_neg] at this
      · rw [floerLinearizationAdjoint_of_notMem_tsupport
          (fun h ↦ hz (tsupport_smul_subset_right _ _ h))]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
  have hint (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ1 : ContDiff ℝ 1 θ) (hθη : tsupport θ ⊆ tsupport η) :=
    ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_thricePuncturedSphereReal hJ hKs hKt
      hw continuousOn_inv_cylindricalWeight hθ1 hθη hηc hηS
  exact integral_le_two_mul_add_two_mul (hint _ (hθ.of_le one_le_two)
      (tsupport_smul_subset_right _ _)) (hint _ (hη.of_le one_le_two) subset_rfl)
    (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _)) (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _))
    (fun z ↦ (mul_le_mul_of_nonneg_left (hpt z) (hρ z)).trans_eq (by ring))
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (lintegral_inv_cylindricalWeight_mul_norm_sq_le ω hJ hw q ha hab (hη.of_le one_le_two) hηS)

/-! ### The energy of the two cut pieces -/

/-- The energy of a covector field `η` on the pair of pants along `w`, as on the left of the
semi-Fredholm estimate of the adjoint: the `W^{1,2}` energy of `η` read in the positive end charts
beyond the height `T`, plus that of `η` on the truncation `S_T`. -/
private noncomputable def adjointEnergy (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) : ℝ :=
  (∑ q, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ) +
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z

omit [FiniteDimensional ℝ V] in
private theorem adjointEnergy_nonneg (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) : 0 ≤ adjointEnergy J w T η :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
    (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)

omit [FiniteDimensional ℝ V] in
/-- **The far piece only sees one end.** A covector field supported in the part `±s > r` of the end
`q`, with `0 ≤ T ≤ r`, vanishes on the truncation `S_T` and on the other ends beyond the height
`0`, so its energy is at most that of its pullback to the end `q` beyond the height `0`. -/
private theorem adjointEnergy_le_of_tsupport_subset {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture) {T r : ℝ}
    (hT : 0 ≤ T) (hTr : T ≤ r) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1}) :
    adjointEnergy J w T θ ≤ ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (positiveEndChart q) J w θ) ζ := by
  -- On the core `S_T` the field vanishes near every point.
  have hcore : ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity θ z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hzθ : z ∉ tsupport θ := fun h ↦ by
      linarith [(hθS h).2, (mem_preimage_truncation_iff.1 hz).2 q]
    rw [sobolevDensity_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hzθ),
      sobolevDensity_zero]
  -- On the other ends its pullback vanishes beyond the height `0`.
  have hend (q' : Puncture) (hq' : q' ≠ q) : ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (positiveEndChart q') J w θ) ζ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ζ hζ ↦ ?_
    have h0 : covectorPullback (positiveEndChart q') J w θ =ᶠ[𝓝 ζ] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (hT.trans_lt hζ.1)] with ζ' hζ'
      refine covectorPullback_eq_zero_of_apply_eq_zero _ _ _
        (image_eq_zero_of_notMem_tsupport fun h ↦ ?_)
      have := fst_positiveEndCoord_nonpos_of_ne hq'
        (by rwa [fst_positiveEndCoord_positiveEndChart])
      linarith [(hθS h).2]
    rw [sobolevDensity_congr_of_eventuallyEq h0, sobolevDensity_zero]
  rw [adjointEnergy, hcore, add_zero,
    Finset.sum_eq_single q (fun q' _ hq' ↦ hend q' hq') (by simp)]
  exact setIntegral_mono_set
    (integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord hJ hw hθ hθc
      (fun z hz ↦ (hθS hz).1) (contDiff_positiveEndChart q 2)
      (fun ζ _ ↦ (fst_positiveEndCoord_positiveEndChart q ζ).ge) 0)
    (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
    (ae_of_all _ fun _ hx ↦ prod_mono (Ioi_subset_Ioi hT) subset_rfl hx)

omit [FiniteDimensional ℝ V] in
/-- **The near piece only sees `u`.** If `w` agrees with `u` near every point of a set `U`
containing the support of `θ`, the pullbacks of `θ` along `w` and along `u` agree. -/
private theorem covectorPullback_congr_of_tsupport_subset {J : ℝ × ℝ → V → V →L[ℝ] V}
    {u w : ℝ × ℝ → V} {θ : ℝ × ℝ → V →L[ℝ] ℝ} {U : Set (ℝ × ℝ)} (hθU : tsupport θ ⊆ U)
    (hwu : ∀ z ∈ U, w =ᶠ[𝓝 z] u) (φ : ℝ × ℝ → ℝ × ℝ) :
    covectorPullback φ J w θ = covectorPullback φ J u θ := by
  funext ζ
  by_cases h : φ ζ ∈ tsupport θ
  · rw [covectorPullback_apply, covectorPullback_apply, (hwu _ (hθU h)).eq_of_nhds]
  · have h0 := image_eq_zero_of_notMem_tsupport h
    rw [covectorPullback_eq_zero_of_apply_eq_zero _ _ _ h0,
      covectorPullback_eq_zero_of_apply_eq_zero _ _ _ h0]

/-- If `w` agrees with `u` near every point of a set `U` containing the support of `θ`, the formal
adjoints of `θ` along `w` and along `u` agree. -/
private theorem floerLinearizationAdjoint_congr_of_tsupport_subset (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u w : ℝ × ℝ → V}
    {θ : ℝ × ℝ → V →L[ℝ] ℝ} {U : Set (ℝ × ℝ)} (hθU : tsupport θ ⊆ U)
    (hwu : ∀ z ∈ U, w =ᶠ[𝓝 z] u) :
    ω.floerLinearizationAdjoint J Ks Kt w θ = ω.floerLinearizationAdjoint J Ks Kt u θ := by
  funext z
  by_cases h : z ∈ tsupport θ
  · have hz := hwu z (hθU h)
    have hc : (fun y ↦ (θ y).comp (J y (w y))) =ᶠ[𝓝 z] fun y ↦ (θ y).comp (J y (u y)) :=
      hz.mono fun _ hy ↦ by simp only [hy]
    rw [floerLinearizationAdjoint_def, floerLinearizationAdjoint_def, hc.fderiv_eq,
      ω.floerLinearizationCoeff_congr_of_eventuallyEq J Ks Kt hz]
  · rw [floerLinearizationAdjoint_of_notMem_tsupport h,
      floerLinearizationAdjoint_of_notMem_tsupport h]

omit [FiniteDimensional ℝ V] in
/-- The energy of a sum of two `C¹` fields over a measurable set is at most twice the sum of their
energies: `TauCeti.Floer.sobolevDensity_add_le`, integrated. -/
private theorem setIntegral_sobolevDensity_add_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {F₁ F₂ : ℝ × ℝ → E}
    (h₁ : ContDiff ℝ 1 F₁) (h₂ : ContDiff ℝ 1 F₂) (hi₁ : IntegrableOn (sobolevDensity F₁) s)
    (hi₂ : IntegrableOn (sobolevDensity F₂) s) :
    ∫ z in s, sobolevDensity (F₁ + F₂) z ≤
      2 * (∫ z in s, sobolevDensity F₁ z) + 2 * ∫ z in s, sobolevDensity F₂ z :=
  setIntegral_le_mul_add_mul_of_le hs (fun _ _ ↦ sobolevDensity_nonneg _ _) hi₁ hi₂ fun z _ ↦
    sobolevDensity_add_le (h₁.differentiable one_ne_zero z) (h₂.differentiable one_ne_zero z)

omit [FiniteDimensional ℝ V] in
/-- **Splitting the energy.** For `C²` functions `f` on `S`, the energy of a `C²` covector field
`η` with compact support in `S` is at most twice the sum of the energies of `f η` and
`(1 - f) η`. -/
private theorem adjointEnergy_le_add {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (T : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 f z) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    adjointEnergy J w T η ≤ 2 * adjointEnergy J w T (fun z ↦ f z • η z) +
      2 * adjointEnergy J w T (fun z ↦ (1 - f z) • η z) := by
  have hpiece {g : ℝ × ℝ → ℝ} (hg : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 g z) :
      ContDiff ℝ 1 (fun z ↦ g z • η z) ∧ HasCompactSupport (fun z ↦ g z • η z) ∧
        tsupport (fun z ↦ g z • η z) ⊆ thricePuncturedSphereReal :=
    ⟨(contDiff_smul_of_tsupport_subset hg hη hηS).of_le one_le_two,
      hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _)),
      (tsupport_smul_subset_right _ _).trans hηS⟩
  obtain ⟨h₁, h₁c, h₁S⟩ := hpiece hf
  obtain ⟨h₂, h₂c, h₂S⟩ := hpiece fun z hz ↦ (contDiffAt_const (c := (1 : ℝ))).sub (hf z hz)
  have hsum : η = (fun z ↦ f z • η z) + fun z ↦ (1 - f z) • η z :=
    funext fun z ↦ by rw [Pi.add_apply]; module
  have hpb (q : Puncture) : covectorPullback (positiveEndChart q) J w η =
      covectorPullback (positiveEndChart q) J w (fun z ↦ f z • η z) +
        covectorPullback (positiveEndChart q) J w (fun z ↦ (1 - f z) • η z) :=
    funext fun ζ ↦ by
      rw [Pi.add_apply, covectorPullback_fun_smul, covectorPullback_fun_smul]; module
  have hC (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ)
      (hθS : tsupport θ ⊆ thricePuncturedSphereReal) (q : Puncture) :
      ContDiff ℝ 1 (covectorPullback (positiveEndChart q) J w θ) :=
    contDiff_covectorPullback (φ := positiveEndChart q) (n := 1) (contDiff_positiveEndChart q _) hJ
      hw hθ hθS
  have hI (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
      (hθS : tsupport θ ⊆ thricePuncturedSphereReal) (q : Puncture) :=
    integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord hJ hw hθ hθc hθS
      (contDiff_positiveEndChart q 2) (fun ζ _ ↦ (fst_positiveEndCoord_positiveEndChart q ζ).ge) T
  have hK (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) :
      IntegrableOn (sobolevDensity θ) (Complex.equivRealProdCLM.symm ⁻¹' truncation T) :=
    (continuous_sobolevDensity hθ).continuousOn.integrableOn_compact
      (isCompact_preimage_truncation T)
  have hends : ∀ q ∈ Finset.univ, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ ≤
      2 * (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (positiveEndChart q) J w (fun z ↦ f z • η z)) ζ) +
      2 * ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (positiveEndChart q) J w (fun z ↦ (1 - f z) • η z)) ζ :=
    fun q _ ↦ hpb q ▸ setIntegral_sobolevDensity_add_le (measurableSet_Ioi.prod measurableSet_Icc)
      (hC _ h₁ h₁S q) (hC _ h₂ h₂S q)
      (hI _ h₁ h₁c h₁S q) (hI _ h₂ h₂c h₂S q)
  have hcore := setIntegral_sobolevDensity_add_le
    (isCompact_preimage_truncation T).isClosed.measurableSet h₁ h₂ (hK _ h₁) (hK _ h₂)
  rw [← hsum] at hcore
  have := add_le_add (Finset.sum_le_sum hends) hcore
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  simp only [adjointEnergy]
  linarith

/-! ### The patched estimate -/

omit [FiniteDimensional ℝ V] in
/-- The far piece `f η` is supported where `±s > r` on the end `q`, for `r < a`. -/
private theorem tsupport_gluingCutoff_smul_subset {q : Puncture} {r a b : ℝ} (hra : r < a)
    (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    tsupport (fun z ↦ gluingCutoff q a b z • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, lt_of_not_ge fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord_of_mem q hzS (n := 0)).continuousAt.eventually
    (Iio_mem_nhds (h.trans_lt hra))] with y hy
  simp [gluingCutoff_eq_zero hab (le_of_lt hy)]

omit [FiniteDimensional ℝ V] in
/-- The near piece `(1 - f) η` is supported where `±s ≤ b` on the end `q`. -/
private theorem tsupport_one_sub_gluingCutoff_smul_subset {q : Puncture} {a b : ℝ} (hab : a < b)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    tsupport (fun z ↦ (1 - gluingCutoff q a b z) • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ (positiveEndCoord q z).1 ≤ b} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord_of_mem q hzS (n := 0)).continuousAt.eventually
    (Ioi_mem_nhds h)] with y hy
  simp [gluingCutoff_eq_one hab (le_of_lt hy)]

omit [FiniteDimensional ℝ V] in
/-- The square norm of `η` read in the end chart over the neck `[a, b] × [0, 1)`, beyond the
height `T < a`, is part of the energy of `η`. -/
private theorem setIntegral_norm_covectorPullback_sq_le_adjointEnergy
    {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture) {T a b : ℝ}
    (hTa : T < a) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback (positiveEndChart q) J w η ζ‖ ^ 2 ≤
      adjointEnergy J w T η := by
  have hI := integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord hJ hw hη hηc
    hηS (contDiff_positiveEndChart q 2) (fun ζ _ ↦ (fst_positiveEndCoord_positiveEndChart q ζ).ge) T
  have hsub : Icc a b ×ˢ Ico (0 : ℝ) 1 ⊆ Ioi T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun _ hx ↦ hTa.trans_le hx.1) Ico_subset_Icc_self
  calc _ ≤ ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
        sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hI.mono_set hsub)
          (ae_of_all _ fun _ ↦ norm_sq_le_sobolevDensity _ _)
    _ ≤ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ :=
        setIntegral_mono_set hI (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
          (ae_of_all _ fun _ hx ↦ hsub hx)
    _ ≤ adjointEnergy J w T η :=
        (Finset.single_le_sum (f := fun q ↦ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
          (Finset.mem_univ q)).trans
        (le_add_of_nonneg_right (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _))

/-- **Patching the estimate of the formal adjoint at a long neck.** Let `(J, K_s, K_t)` be data on
`S = ℂ ∖ {0, 1}` with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w` that is `C¹` on `S`, and let
`u` be a map that agrees with `w` near every point of `S` whose signed longitudinal coordinate
`±s` on the end `q` is at most `b`. Suppose that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support in `S`,
  where `E_u(η)` is the energy of `η` read in the positive end charts `φ'_q` beyond the height `T`
  as the `(0, 1)`-forms `η' = η (φ'_q ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus
  the energy of `η` on the truncation `S_T`, and `ρ` is the cylindrical weight;
* **along `w`, far out on the end `q`**, every such `η` supported in the part `±s > r` of the end
  satisfies `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`.

If `0 ≤ T ≤ r < a < b` and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²` on all of `S`.

The covector field is cut as `η = f η + (1 - f) η` by a cutoff `f` of `±s` rising from `0` to `1`
on `[a, b]`. The cutoff only differentiates in `s`, and on the end its derivative is `β'` times the
inverse of the conformal factor of `φ'_q`, so the error `D^*(f η) - f D^* η` is `β'` times `η'`
divided by the Jacobian of `φ'_q`; in the norm `∫ ρ⁻¹ ‖·‖²` one Jacobian is absorbed by the change
of variables and the other by `ρ⁻¹ ≤ |z - c_q|²`. Since `|β'| ≤ M / (b - a)`, the error is at most
`(M / (b - a))²` times the energy of `η`, and a long neck absorbs it. -/
theorem sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture)
    {T r a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTr : T ≤ r) (hra : r < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hwu : ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ b → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (positiveEndChart p) J u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ ≤
        C₁ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (positiveEndChart p) J w η) ζ) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
    8 * (C₀ + C₁) *
      ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  change adjointEnergy J w T η ≤ _
  set f := gluingCutoff q a b
  set X := ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2
  set κ := ((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 with hκdef
  set B := ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1, ‖covectorPullback (positiveEndChart q) J w η ζ‖ ^ 2
  have hf : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 f z :=
    fun z hz ↦ contDiffAt_gluingCutoff q a b hz
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  have hX (g) := integral_floerLinearizationAdjoint_cut_le ω hJ hKs hKt hw q
    (hT.trans_lt (hTr.trans_lt hra)) hab hη hηc hηS (g := g)
  -- The far piece `f η` only sees the end `q` beyond the height `r`.
  have hfarS : tsupport (fun z ↦ f z • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1} :=
    tsupport_gluingCutoff_smul_subset hra hab hηS
  have h₁ := contDiff_smul_of_tsupport_subset hf hη hηS
  have hfar' : adjointEnergy J w T (fun z ↦ f z • η z) ≤ C₁ * (2 * X + 2 * (κ * B)) :=
    (adjointEnergy_le_of_tsupport_subset hJ hw q hT hTr (h₁.of_le one_le_two) (hc f) hfarS).trans
      ((hfar h₁ (hc f) hfarS).trans (mul_le_mul_of_nonneg_left (hX f (Or.inl rfl)) hC₁))
  -- The near piece `(1 - f) η` lives where `±s ≤ b`, where `w = u`.
  have hnearS : tsupport (fun z ↦ (1 - f z) • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ (positiveEndCoord q z).1 ≤ b} :=
    tsupport_one_sub_gluingCutoff_smul_subset hab hηS
  have hwu' : ∀ z ∈ {z | z ∈ thricePuncturedSphereReal ∧ (positiveEndCoord q z).1 ≤ b},
      w =ᶠ[𝓝 z] u := fun z hz ↦ hwu z hz.1 hz.2
  have hnear' : adjointEnergy J w T (fun z ↦ (1 - f z) • η z) ≤ C₀ * (2 * X + 2 * (κ * B)) := by
    have h := hu (contDiff_smul_of_tsupport_subset
      (fun z hz ↦ (contDiffAt_const (c := (1 : ℝ))).sub (hf z hz)) hη hηS) (hc _)
      (fun z hz ↦ (hnearS hz).1)
    rw [← floerLinearizationAdjoint_congr_of_tsupport_subset ω J Ks Kt hnearS hwu'] at h
    simp only [← covectorPullback_congr_of_tsupport_subset hnearS hwu'] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hX _ (Or.inr rfl)) hC₀)
  -- The neck term is part of the energy of `η`, and the long neck absorbs it.
  have hB := setIntegral_norm_covectorPullback_sq_le_adjointEnergy hJ hw q (b := b)
    (hTr.trans_lt hra) (hη.of_le one_le_two) hηc hηS
  have hκ : 4 * (C₀ + C₁) * κ ≤ 1 / 2 := by
    rw [hκdef, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (sub_pos.2 hab) 2)]
    linarith
  have hN := adjointEnergy_nonneg J w T η
  have e₁ := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * (C₀ + C₁) * κ)
  have e₂ := mul_le_mul_of_nonneg_right hκ hN
  have hsplit := adjointEnergy_le_add hJ hw T hf hη hηc hηS
  linarith

/-- **The estimate of the formal adjoint along the pre-glued pair of pants, from its far part.**
Let `(J, K_s, K_t)` be data on `S = ℂ ∖ {0, 1}` with `J` `C¹` and `K_s`, `K_t` `C²` on `S × V`.
Let `u` be `C¹` on `S`, and let `x` and `v` be a `C¹` loop and a `C¹` cylinder of period one in
`t`, so that the pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`)
is `u` up to the height `R - 1` of the end `q` and the translate of `v` beyond `R + 1`. Suppose that
the formal adjoint `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` of
`sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`, the
regularity of `u`. Then for every `C₁ ≥ 0` and every large gluing parameter `R`: if `D^*_{w_R}`
controls, with the constant `C₁`, the energy in the end chart of covector fields supported in the
part `±s > R / 2` of the end `q`, then `D^*_{w_R}` satisfies the injectivity estimate on all of `S`
with the constant `8 (C₀ + C₁)`, which does not depend on `R`.

The neck of the cutoff is `[R / 2 + 1, R - 2]`, below the height `R - 1` up to which `w_R = u`,
and its length `R / 2 - 3` eventually absorbs the error of the cutoff. The far estimate is what
the estimate for `D^*_v` gives along the translate of `v` by `2 R`. -/
theorem
  eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (q : Puncture) {x : ℝ → V} {u v : ℝ × ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {T C₀ C₁ : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (positiveEndChart p) J u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) :
    ∀ᶠ R in atTop,
      (∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
        tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R / 2 < (positiveEndCoord q z).1} →
        ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity
            (covectorPullback (positiveEndChart q) J (preglueEnd q x u v R) η) ζ ≤
          C₁ * ∫ z, (cylindricalWeight z)⁻¹ *
            ‖ω.floerLinearizationAdjoint J Ks Kt (preglueEnd q x u v R) η z‖ ^ 2) →
      ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
        tsupport η ⊆ thricePuncturedSphereReal →
        (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity
            (covectorPullback (positiveEndChart p) J (preglueEnd q x u v R) η) ζ) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
        8 * (C₀ + C₁) * ∫ z, (cylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint J Ks Kt (preglueEnd q x u v R) η z‖ ^ 2 := by
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  filter_upwards [eventually_ge_atTop (max (max (2 * T) 7) (2 * (√(8 * (C₀ + C₁)) * M) + 6))]
    with R hR hfar η hη hηc hηS
  have hRT : 2 * T ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR7 : 7 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + C₁)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  have hw := contDiffOn_preglueEnd (n := 1) (q := q) (R := R) hx hxp hu hv hvp (by linarith)
  -- The neck `[R / 2 + 1, R - 2]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + C₁) * M ^ 2 ≤ (R - 2 - (R / 2 + 1)) ^ 2 :=
    calc 8 * (C₀ + C₁) * M ^ 2 = (√(8 * (C₀ + C₁)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 2 - (R / 2 + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) q hT
    (by linarith) (by linarith) (by linarith) hC₀ hC₁ hneck
    (fun z hz h ↦ preglueEnd_eventuallyEq_of_lt
      (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) (by linarith))
    hest hfar hη hηc hηS

end TauCeti.SymplecticForm
