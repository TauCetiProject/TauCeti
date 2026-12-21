/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Maps of the complex plane in real coordinates

A map `f : ℂ → ℂ` of the plane, read in the real coordinates `ℝ × ℝ ≃ ℂ` given by
`Complex.equivRealProdCLM`, is `TauCeti.Complex.realChart f`, which sends `(s, t)` to the real
coordinates of `f (s + i t)` (`TauCeti.Complex.realChart_mk`). When `f` has complex derivative
`f'`, the real derivative of its real chart is multiplication by `f'`
(`TauCeti.Complex.hasFDerivAt_realChart`, `TauCeti.Complex.fderiv_realChart_apply`), whose real
determinant is `|f'|²`, so the Jacobian determinant of the real chart is nonnegative
(`TauCeti.Complex.det_fderiv_realChart`, `TauCeti.Complex.det_fderiv_realChart_nonneg`), and the
real derivative is nonzero when `f'` is (`TauCeti.Complex.fderiv_realChart_ne_zero`). By the
chain rule, the partial derivatives of `ξ ∘ realChart f` are those of `ξ` composed with the
conformal matrix of `f'` (`TauCeti.Complex.fderiv_comp_realChart_apply_one_zero`,
`TauCeti.Complex.fderiv_comp_realChart_apply_zero_one`), so the Jacobian times a weighted density
`r ‖ξ‖² + ‖∂₁ξ‖² + ‖∂₂ξ‖²` at the image point is controlled by the `W^{1,2}` density of
`ξ ∘ realChart f` (`TauCeti.Complex.det_fderiv_realChart_mul_le`). A map that is `C^n` over `ℂ`
is `C^n` over `ℝ` in real coordinates (`TauCeti.Complex.contDiff_realChart`), and likewise at a
point (`TauCeti.Complex.contDiffAt_realChart`); a map `C^n` over `ℝ` at a point is `C^n` in
real coordinates there (`TauCeti.Complex.contDiffAt_realChart_of_real`). The inversion `w ↦ w⁻¹`
in real coordinates is an involution (`TauCeti.Complex.realChart_inv_involutive`) that inverts the
Euclidean norm (`TauCeti.Complex.norm_equivRealProdCLM_symm_realChart_inv`), and sends the
punctured disc `0 < |w| < r⁻¹ / 2` outside the closed sup-norm disc of radius `r`
(`TauCeti.Complex.realChart_inv_notMem_closedBall`), so it carries the
neighbourhoods of infinity to the punctured neighbourhoods of `0` and back
(`TauCeti.Complex.tendsto_realChart_inv_cocompact`,
`TauCeti.Complex.tendsto_realChart_inv_nhdsNE_zero`). So a map of the plane which, read in the
chart `w ↦ w⁻¹` at `∞` and given a value `y` at `0`, is continuous at `0` tends to `y` at infinity
(`TauCeti.Complex.tendsto_cocompact_of_continuousAt_update_realChart_inv`). Away from `0` the
inversion is smooth
(`TauCeti.Complex.contDiffAt_realChart_inv`) with Jacobian determinant `|w⁻¹|⁴`
(`TauCeti.Complex.det_fderiv_realChart_inv`). Read through the inversion, a function vanishing on
the disc `|w| < r` vanishes on `|ζ| > r⁻¹` (`TauCeti.Complex.apply_realChart_inv_eq_zero`), and
also near `ζ = 0` when it has compact support
(`TauCeti.Complex.exists_pos_forall_apply_realChart_inv_eq_zero`).
The real chart of an injective map is injective (`TauCeti.Complex.realChart_injective`), and so is
the real chart of a map injective on a set, on the corresponding set
(`TauCeti.Complex.injOn_realChart`). The real chart maps the real coordinates of a set onto those
of its image (`TauCeti.Complex.image_realChart_preimage`).
An affine map `w ↦ c + a w` with `a ≠ 0` is inverted in real coordinates by `w ↦ (w - c) / a`
(`TauCeti.Complex.realChart_add_mul_realChart_sub_div`,
`TauCeti.Complex.realChart_sub_div_realChart_add_mul`), so it is injective and open there
(`TauCeti.Complex.realChart_add_mul_injective`, `TauCeti.Complex.isOpenMap_realChart_add_mul`);
affine maps with converging coefficients converge jointly in the point, and so do their inverses
when the limit scale is nonzero (`TauCeti.Complex.tendsto_realChart_add_mul`,
`TauCeti.Complex.tendsto_realChart_sub_div`). After a differentiable map, the derivative of
`w ↦ c + a w` in real coordinates is multiplication by `a`
(`TauCeti.Complex.fderiv_realChart_add_mul_comp_apply`). The translation `w ↦ c + 1 w` by a real
number `c` adds `(c, 0)` in real coordinates (`TauCeti.Complex.realChart_ofReal_add_one_mul`), its
inverse `w ↦ (w - c) / 1` subtracts `(c, 0)` (`TauCeti.Complex.realChart_sub_ofReal_div_one`), and
`w ↦ 0 + 1 w` is the identity there (`TauCeti.Complex.realChart_zero_add_one_mul`,
`TauCeti.Complex.realChart_zero_add_one_mul_eq_id`).
Adding or subtracting a real number `c` is adding or subtracting `(c, 0)` in real coordinates
(`TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero`,
`TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero`), so the translation `w ↦ c + w` is
`z ↦ z + (c, 0)` (`TauCeti.Complex.realChart_ofReal_add`), and the point reflection `w ↦ c - w`
is `z ↦ (c, 0) - z` (`TauCeti.Complex.equivRealProdCLM_symm_prodMk_zero_sub`). In real
coordinates, every part `‖w‖ > r` of the plane contains a part `‖w‖ > exp (2πa)` with `a` as
large as desired (`TauCeti.exists_le_exp_lt_norm_subset`). For any weight `ρ`, a cutoff `β` with
`|β| ≤ 1` satisfies `|w - p| √ρ |β| ≤ √K` wherever `ρ |w - p|² ≤ K` on its support
(`TauCeti.norm_sub_mul_sqrt_mul_le`).
The translated chart `w ↦ (w.re + c, w.im)` (`TauCeti.translateChart`) is a homeomorphism
`ℂ ≃ ℝ × ℝ`, smooth with smooth inverse (`TauCeti.contDiff_translateChart`,
`TauCeti.contDiff_translateChart_symm`). Read through it, the derivative of a map along `v` is its
derivative along `(v.re, v.im)` (`TauCeti.fderiv_comp_translateChart_apply`); in particular its
derivatives along `1` and `I` are its partial derivatives `∂s` and `∂t`
(`TauCeti.fderiv_comp_translateChart_one`, `TauCeti.fderiv_comp_translateChart_I`).
-/

public section

namespace TauCeti.Complex

/-- A map `f : ℂ → ℂ` of the plane, written in the real coordinates `ℝ × ℝ ≃ ℂ`. -/
noncomputable def realChart (f : ℂ → ℂ) : ℝ × ℝ → ℝ × ℝ :=
  Complex.equivRealProdCLM ∘ f ∘ Complex.equivRealProdCLM.symm

theorem realChart_apply (f : ℂ → ℂ) (z : ℝ × ℝ) :
    realChart f z = Complex.equivRealProdCLM (f (Complex.equivRealProdCLM.symm z)) :=
  (rfl)

/-- In real coordinates, `f` sends `(s, t)` to the real coordinates of `f (s + i t)`. -/
theorem realChart_mk (f : ℂ → ℂ) (s t : ℝ) :
    realChart f (s, t) = Complex.equivRealProdCLM (f (s + t * Complex.I)) := by
  rw [realChart_apply, Complex.equivRealProdCLM_symm_apply]

/-- In complex coordinates, the real chart of `f` is `f`. -/
@[simp]
theorem equivRealProdCLM_symm_realChart (f : ℂ → ℂ) (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (realChart f z) = f (Complex.equivRealProdCLM.symm z) :=
  Complex.equivRealProdCLM.symm_apply_apply _

/-- The real chart of `f` at the real coordinates of `w` is the real coordinates of `f w`. -/
theorem realChart_equivRealProdCLM (f : ℂ → ℂ) (w : ℂ) :
    realChart f (Complex.equivRealProdCLM w) = Complex.equivRealProdCLM (f w) := by
  rw [realChart_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- In real coordinates, the derivative of a map with complex derivative `f'` is multiplication
by `f'`. -/
theorem hasFDerivAt_realChart {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) :
    HasFDerivAt (realChart f)
      ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ).comp
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))) w :=
  Complex.equivRealProdCLM.hasFDerivAt.comp w
    ((hf.hasFDerivAt.restrictScalars ℝ).comp w Complex.equivRealProdCLM.symm.hasFDerivAt)

theorem fderiv_realChart_apply {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) (v : ℝ × ℝ) :
    fderiv ℝ (realChart f) w v =
      Complex.equivRealProdCLM (f' * Complex.equivRealProdCLM.symm v) := by
  rw [(hasFDerivAt_realChart hf).fderiv]
  simp [mul_comm]

/-- In real coordinates, the Jacobian determinant of a map with complex derivative `f'` is
`|f'|²`. -/
theorem det_fderiv_realChart {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) :
    (fderiv ℝ (realChart f) w).det = Complex.normSq f' := by
  rw [(hasFDerivAt_realChart hf).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- In real coordinates, the derivative of a map with complex derivative `f'` along `(1, 0)` is
`(Re f', Im f')`, whose squared norm `|f'|²` is the Jacobian determinant. -/
theorem sq_add_sq_fderiv_realChart {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) :
    (fderiv ℝ (realChart f) w (1, 0)).1 ^ 2 + (fderiv ℝ (realChart f) w (1, 0)).2 ^ 2 =
      (fderiv ℝ (realChart f) w).det := by
  rw [fderiv_realChart_apply hf, det_fderiv_realChart hf, Complex.normSq_apply]
  simp [sq]

/-- In real coordinates, the Jacobian determinant of a map with a complex derivative is
nonnegative. -/
theorem det_fderiv_realChart_nonneg {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) :
    0 ≤ (fderiv ℝ (realChart f) w).det := by
  rw [det_fderiv_realChart hf]
  exact Complex.normSq_nonneg f'

/-- In real coordinates, a map with nonzero complex derivative has nonzero derivative. -/
theorem fderiv_realChart_ne_zero {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w)) (hf' : f' ≠ 0) :
    fderiv ℝ (realChart f) w ≠ 0 := by
  intro h
  have h₁ := congrArg (fun L ↦ L (Complex.equivRealProdCLM 1)) h
  simp only [fderiv_realChart_apply hf, ContinuousLinearEquiv.symm_apply_apply, mul_one,
    zero_apply, map_eq_zero_iff _ Complex.equivRealProdCLM.injective] at h₁
  exact hf' h₁

/-- **The chain rule along a real chart, along `(1, 0)`.** If `f` has complex derivative
`f' = a + i b`, the derivative of `ξ ∘ realChart f` along `(1, 0)` is `a ∂₁ξ + b ∂₂ξ`, the partial
derivatives of `ξ` taken at the image point. -/
theorem fderiv_comp_realChart_apply_one_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ} {ξ : ℝ × ℝ → V}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w))
    (hξ : DifferentiableAt ℝ ξ (realChart f w)) :
    fderiv ℝ (ξ ∘ realChart f) w (1, 0) =
      f'.re • fderiv ℝ ξ (realChart f w) (1, 0) + f'.im • fderiv ℝ ξ (realChart f w) (0, 1) := by
  rw [fderiv_comp w hξ (hasFDerivAt_realChart hf).differentiableAt,
    ContinuousLinearMap.comp_apply, fderiv_realChart_apply hf,
    ← ContinuousLinearMap.apply_mk_eq_smul_add_smul]
  congr 1
  simp [Complex.equivRealProdCLM_symm_apply]

/-- **The chain rule along a real chart, along `(0, 1)`.** If `f` has complex derivative
`f' = a + i b`, the derivative of `ξ ∘ realChart f` along `(0, 1)` is `-b ∂₁ξ + a ∂₂ξ`, the partial
derivatives of `ξ` taken at the image point. -/
theorem fderiv_comp_realChart_apply_zero_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ} {ξ : ℝ × ℝ → V}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w))
    (hξ : DifferentiableAt ℝ ξ (realChart f w)) :
    fderiv ℝ (ξ ∘ realChart f) w (0, 1) =
      (-f'.im) • fderiv ℝ ξ (realChart f w) (1, 0) + f'.re • fderiv ℝ ξ (realChart f w) (0, 1) := by
  rw [fderiv_comp w hξ (hasFDerivAt_realChart hf).differentiableAt,
    ContinuousLinearMap.comp_apply, fderiv_realChart_apply hf,
    ← ContinuousLinearMap.apply_mk_eq_smul_add_smul]
  congr 1
  simp [Complex.equivRealProdCLM_symm_apply]

/-- **The weighted density along a real chart.** Let `f` have a complex derivative at `w`, and
let the weight `r` times the Jacobian of `realChart f` at `w` be at most `M`, with `2 ≤ M`. Then
the Jacobian times the weighted density `r ‖ξ‖² + ‖∂₁ξ‖² + ‖∂₂ξ‖²` at `realChart f w` is at most
`M` times the `W^{1,2}` density of `ξ ∘ realChart f` at `w`. -/
theorem det_fderiv_realChart_mul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℂ → ℂ} {f' : ℂ} {w : ℝ × ℝ} {ξ : ℝ × ℝ → V} {r M : ℝ}
    (hf : HasDerivAt f f' (Complex.equivRealProdCLM.symm w))
    (hξ : DifferentiableAt ℝ ξ (realChart f w)) (hr : r * (fderiv ℝ (realChart f) w).det ≤ M)
    (hM : 2 ≤ M) :
    (fderiv ℝ (realChart f) w).det *
        (r * ‖ξ (realChart f w)‖ ^ 2 + ‖fderiv ℝ ξ (realChart f w) (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ (realChart f w) (0, 1)‖ ^ 2) ≤
      M * (‖fderiv ℝ (ξ ∘ realChart f) w (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ ∘ realChart f) w (0, 1)‖ ^ 2 + ‖ξ (realChart f w)‖ ^ 2) := by
  set X := fderiv ℝ ξ (realChart f w) (1, 0)
  set Y := fderiv ℝ ξ (realChart f w) (0, 1)
  -- The conformal matrix of `f'` scales the squared partial derivatives by at most twice `|f'|²`.
  have hconf := le_two_mul_norm_smul_add_smul_sq_add_norm_neg_smul_add_smul_sq f'.re f'.im X Y
  rw [fderiv_comp_realChart_apply_one_zero hf hξ, fderiv_comp_realChart_apply_zero_one hf hξ]
  rw [det_fderiv_realChart hf, Complex.normSq_apply] at hr ⊢
  nlinarith [sq_nonneg ‖ξ (realChart f w)‖, sq_nonneg ‖f'.re • X + f'.im • Y‖,
    sq_nonneg ‖(-f'.im) • X + f'.re • Y‖]

/-- A map that is `C^n` over `ℂ` is `C^n` over `ℝ` in real coordinates. -/
theorem contDiff_realChart {f : ℂ → ℂ} {n : WithTop ℕ∞} (hf : ContDiff ℂ n f) :
    ContDiff ℝ n (realChart f) :=
  Complex.equivRealProdCLM.contDiff.comp
    ((hf.restrict_scalars ℝ).comp Complex.equivRealProdCLM.symm.contDiff)

/-- A map that is `C^n` over `ℝ` at a point is `C^n` in real coordinates there. -/
theorem contDiffAt_realChart_of_real {f : ℂ → ℂ} {n : WithTop ℕ∞} {w : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f (Complex.equivRealProdCLM.symm w)) :
    ContDiffAt ℝ n (realChart f) w :=
  Complex.equivRealProdCLM.contDiff.contDiffAt.comp w
    (hf.comp w Complex.equivRealProdCLM.symm.contDiff.contDiffAt)

/-- A map that is `C^n` over `ℂ` at a point is `C^n` over `ℝ` in real coordinates there. -/
theorem contDiffAt_realChart {f : ℂ → ℂ} {n : WithTop ℕ∞} {w : ℝ × ℝ}
    (hf : ContDiffAt ℂ n f (Complex.equivRealProdCLM.symm w)) :
    ContDiffAt ℝ n (realChart f) w :=
  contDiffAt_realChart_of_real (hf.restrict_scalars ℝ)

/-- The inversion `w ↦ w⁻¹`, read in real coordinates, is an involution. -/
theorem realChart_inv_involutive : Function.Involutive (realChart (·⁻¹)) := fun w ↦ by
  rw [realChart_apply, equivRealProdCLM_symm_realChart, inv_inv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The inversion, read in real coordinates, sends the point at infinity to `0`: it tends to `0`,
avoiding `0`, along the cocompact filter. -/
theorem tendsto_realChart_inv_cocompact :
    Filter.Tendsto (realChart (·⁻¹)) (Filter.cocompact (ℝ × ℝ)) (nhdsWithin 0 {0}ᶜ) := by
  have h₁ : Filter.Tendsto Complex.equivRealProdCLM.symm (Filter.cocompact (ℝ × ℝ))
      (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  have h₂ : Filter.Tendsto Complex.equivRealProdCLM (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine (Complex.equivRealProdCLM.toHomeomorph.map_punctured_nhds_eq 0).le.trans_eq ?_
    rw [ContinuousLinearEquiv.coe_toHomeomorph, map_zero]
  exact h₂.comp (Filter.tendsto_inv₀_cobounded'.comp h₁)

/-- The inversion, read in real coordinates, sends `0` to the point at infinity: along the
punctured neighbourhoods of `0` it tends to infinity, in the cocompact filter. -/
theorem tendsto_realChart_inv_nhdsNE_zero :
    Filter.Tendsto (realChart (·⁻¹)) (nhdsWithin 0 {0}ᶜ) (Filter.cocompact (ℝ × ℝ)) := by
  have h₁ : Filter.Tendsto Complex.equivRealProdCLM.symm (nhdsWithin 0 {0}ᶜ)
      (nhdsWithin 0 {0}ᶜ) := by
    refine (Complex.equivRealProdCLM.symm.toHomeomorph.map_punctured_nhds_eq 0).le.trans_eq ?_
    rw [ContinuousLinearEquiv.coe_toHomeomorph, map_zero]
  have h₂ : Filter.Tendsto Complex.equivRealProdCLM (Bornology.cobounded ℂ)
      (Filter.cocompact (ℝ × ℝ)) := by
    rw [Metric.cobounded_eq_cocompact]
    exact Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  exact h₂.comp (Filter.tendsto_inv₀_nhdsNE_zero.comp h₁)

/-- **A map continuous at `∞` tends to its value there.** If the map `u` of the plane, read in the
chart `w ↦ w⁻¹` at `∞` and given the value `y` at `0`, is continuous at `0`, then `u` tends to `y`
along the cocompact filter. -/
theorem tendsto_cocompact_of_continuousAt_update_realChart_inv {X : Type*} [TopologicalSpace X]
    {u : ℝ × ℝ → X} {y : X}
    (hu : ContinuousAt (Function.update (fun w ↦ u (realChart (·⁻¹) w)) 0 y) 0) :
    Filter.Tendsto u (Filter.cocompact (ℝ × ℝ)) (nhds y) := by
  have h := (hu.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_realChart_inv_cocompact
  rw [Function.update_self] at h
  refine h.congr' ?_
  filter_upwards [tendsto_realChart_inv_cocompact self_mem_nhdsWithin] with z hz
  rw [Function.comp_apply, Function.update_of_ne hz, realChart_inv_involutive z]

/-- The inversion inverts the Euclidean norm. -/
theorem norm_equivRealProdCLM_symm_realChart_inv (w : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (realChart (·⁻¹) w)‖ = ‖Complex.equivRealProdCLM.symm w‖⁻¹ := by
  rw [equivRealProdCLM_symm_realChart, norm_inv]

/-- The inversion sends a point `y ≠ 0` with `|y| < r⁻¹ / 2` outside the closed sup-norm disc
of radius `r`. -/
theorem realChart_inv_notMem_closedBall {r : ℝ} {y : ℝ × ℝ} (hy₀ : y ≠ 0)
    (hy : ‖Complex.equivRealProdCLM.symm y‖ < r⁻¹ / 2) :
    realChart (·⁻¹) y ∉ Metric.closedBall (0 : ℝ × ℝ) r := by
  have hpos : 0 < ‖Complex.equivRealProdCLM.symm y‖ := norm_pos_iff.2 (by simpa using hy₀)
  have hr : 0 < r := inv_pos.1 (by linarith)
  have h2 := norm_equivRealProdCLM_symm_le_two_mul (realChart (·⁻¹) y)
  rw [norm_equivRealProdCLM_symm_realChart_inv] at h2
  have h2y : 2 * r < ‖Complex.equivRealProdCLM.symm y‖⁻¹ :=
    (lt_inv_comm₀ (by positivity) hpos).2 (by rwa [mul_inv_rev, ← div_eq_mul_inv])
  rw [mem_closedBall_zero_iff, not_le]
  linarith

/-- Away from `0`, the Jacobian determinant of the inversion at `w` is `|w|⁻⁴ = |w⁻¹|⁴`. -/
theorem det_fderiv_realChart_inv {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ≠ 0) :
    (fderiv ℝ (realChart (·⁻¹)) w).det =
      ‖Complex.equivRealProdCLM.symm (realChart (·⁻¹) w)‖ ^ 4 := by
  rw [det_fderiv_realChart (hasDerivAt_inv hw), norm_equivRealProdCLM_symm_realChart_inv,
    Complex.normSq_eq_norm_sq, norm_neg, norm_inv, norm_pow]
  ring

/-- Away from `0`, the inversion is smooth in real coordinates. -/
theorem contDiffAt_realChart_inv {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ≠ 0)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (realChart (·⁻¹)) w :=
  contDiffAt_realChart (contDiffAt_inv ℂ hw)

/-- A function vanishing on the disc `|w| < r` vanishes, read through the inversion, on
`|ζ| > r⁻¹`. -/
theorem apply_realChart_inv_eq_zero {E : Type*} [Zero E] {f : ℝ × ℝ → E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ < r → f z = 0) {ζ : ℝ × ℝ}
    (hζ : r⁻¹ < ‖Complex.equivRealProdCLM.symm ζ‖) : f (realChart (·⁻¹) ζ) = 0 :=
  hf _ (by
    rw [norm_equivRealProdCLM_symm_realChart_inv]
    exact inv_lt_of_inv_lt₀ hr hζ)

/-- A compactly supported function vanishing on the disc `|w| < r` vanishes, read through the
inversion, on a neighbourhood `|ζ| < δ` of `ζ = 0`. -/
theorem exists_pos_forall_apply_realChart_inv_eq_zero {E : Type*} [Zero E] {f : ℝ × ℝ → E}
    (hc : HasCompactSupport f) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ < r → f z = 0) :
    ∃ δ > 0, ∀ ζ, ‖Complex.equivRealProdCLM.symm ζ‖ < δ → f (realChart (·⁻¹) ζ) = 0 := by
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn
    Complex.equivRealProdCLM.symm.continuous.continuousOn
  refine ⟨(max M 1)⁻¹, by positivity, fun ζ hζ ↦ ?_⟩
  by_cases hx : Complex.equivRealProdCLM.symm ζ = 0
  · have h0 : realChart (·⁻¹) ζ = 0 := by simp [realChart_apply, hx]
    exact h0 ▸ hf 0 (by simpa using hr)
  · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have h1 := hM _ hmem
    rw [norm_equivRealProdCLM_symm_realChart_inv] at h1
    have h2 : max M 1 < ‖Complex.equivRealProdCLM.symm ζ‖⁻¹ :=
      lt_inv_of_lt_inv₀ (norm_pos_iff.2 hx) hζ
    linarith [le_max_left M 1]

/-- The real chart of an injective map is injective. -/
theorem realChart_injective {f : ℂ → ℂ} (hf : Function.Injective f) :
    Function.Injective (realChart f) :=
  Complex.equivRealProdCLM.injective.comp (hf.comp Complex.equivRealProdCLM.symm.injective)

/-- In real coordinates, subtracting `(c, 0)` is subtracting the real number `c`. -/
theorem equivRealProdCLM_symm_sub_prodMk_zero (z : ℝ × ℝ) (c : ℝ) :
    Complex.equivRealProdCLM.symm (z - (c, 0)) = Complex.equivRealProdCLM.symm z - c := by
  apply Complex.ext <;> simp

/-- In real coordinates, `z ↦ (c, 0) - z` is the point reflection `w ↦ c - w` through the real
number `c`. -/
theorem equivRealProdCLM_symm_prodMk_zero_sub (c : ℝ) (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm ((c, 0) - z) = c - Complex.equivRealProdCLM.symm z := by
  apply Complex.ext <;> simp

/-- In real coordinates, adding `(c, 0)` is adding the real number `c`. -/
theorem equivRealProdCLM_symm_add_prodMk_zero (z : ℝ × ℝ) (c : ℝ) :
    Complex.equivRealProdCLM.symm (z + (c, 0)) = Complex.equivRealProdCLM.symm z + c := by
  apply Complex.ext <;> simp

/-- In real coordinates, the translation `w ↦ c + w` by a real number `c` is adding `(c, 0)`. -/
theorem realChart_ofReal_add (c : ℝ) (z : ℝ × ℝ) :
    realChart (fun w ↦ (c : ℂ) + w) z = z + (c, 0) := by
  apply Complex.equivRealProdCLM.symm.injective
  rw [equivRealProdCLM_symm_realChart, equivRealProdCLM_symm_add_prodMk_zero, add_comm]

/-- The real chart of a map injective on the image of `s` in `ℂ` is injective on `s`. -/
theorem injOn_realChart {f : ℂ → ℂ} {s : Set (ℝ × ℝ)}
    (hf : Set.InjOn f (Complex.equivRealProdCLM.symm '' s)) : Set.InjOn (realChart f) s :=
  fun _ hp _ hq h ↦ Complex.equivRealProdCLM.symm.injective <|
    hf (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hq)
      (by simpa using congrArg Complex.equivRealProdCLM.symm h)

/-- The real chart of `f` maps the real coordinates of a set `s` onto the real coordinates of
`f '' s`. -/
theorem image_realChart_preimage (f : ℂ → ℂ) (s : Set ℂ) :
    realChart f '' (Complex.equivRealProdCLM.symm ⁻¹' s) =
      Complex.equivRealProdCLM.symm ⁻¹' (f '' s) := by
  rw [realChart, Set.image_comp, Set.image_comp,
    Set.image_preimage_eq _ Complex.equivRealProdCLM.symm.surjective,
    Complex.equivRealProdCLM.image_eq_preimage_symm]

section Affine

open Filter Function Set Topology

/-- The affine map `w ↦ c + a w`, `a ≠ 0`, read in real coordinates, is inverted by
`w ↦ (w - c) / a`. -/
theorem realChart_add_mul_realChart_sub_div {c a : ℂ} (ha : a ≠ 0) (z : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (realChart (fun w ↦ (w - c) / a) z) = z := by
  simp only [realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [mul_div_cancel₀ _ ha, add_sub_cancel, ContinuousLinearEquiv.apply_symm_apply]

/-- The map `w ↦ (w - c) / a`, `a ≠ 0`, read in real coordinates, is inverted by `w ↦ c + a w`. -/
theorem realChart_sub_div_realChart_add_mul {c a : ℂ} (ha : a ≠ 0) (z : ℝ × ℝ) :
    realChart (fun w ↦ (w - c) / a) (realChart (fun w ↦ c + a * w) z) = z := by
  simp only [realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha, ContinuousLinearEquiv.apply_symm_apply]

/-- The affine map `w ↦ c + a w`, `a ≠ 0`, is injective in real coordinates. -/
theorem realChart_add_mul_injective {c a : ℂ} (ha : a ≠ 0) :
    Injective (realChart fun w ↦ c + a * w) := fun z z' h ↦ by
  rw [← realChart_sub_div_realChart_add_mul (c := c) ha z, h,
    realChart_sub_div_realChart_add_mul ha]

/-- Affine maps `w ↦ cₙ + aₙ w` with converging coefficients converge jointly in the point. -/
theorem tendsto_realChart_add_mul {ι : Type*} {l : Filter ι} {c a : ι → ℂ} {c₀ a₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (ha : Tendsto a l (𝓝 a₀)) (y : ℝ × ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ realChart (fun w ↦ c p.1 + a p.1 * w) p.2) (l ×ˢ 𝓝 y)
      (𝓝 (realChart (fun w ↦ c₀ + a₀ * w) y)) := by
  simp only [realChart_apply]
  exact Complex.equivRealProdCLM.continuous.continuousAt.tendsto.comp ((hc.comp tendsto_fst).add
    ((ha.comp tendsto_fst).mul
      ((Complex.equivRealProdCLM.symm.continuous.tendsto y).comp tendsto_snd)))

/-- The inverses `w ↦ (w - cₙ) / aₙ` of affine maps with converging coefficients, `aₙ → a₀ ≠ 0`,
converge jointly in the point. -/
theorem tendsto_realChart_sub_div {ι : Type*} {l : Filter ι} {c a : ι → ℂ} {c₀ a₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) (ha : Tendsto a l (𝓝 a₀)) (ha₀ : a₀ ≠ 0) (y : ℝ × ℝ) :
    Tendsto (fun p : ι × (ℝ × ℝ) ↦ realChart (fun w ↦ (w - c p.1) / a p.1) p.2) (l ×ˢ 𝓝 y)
      (𝓝 (realChart (fun w ↦ (w - c₀) / a₀) y)) := by
  simp only [realChart_apply]
  exact Complex.equivRealProdCLM.continuous.continuousAt.tendsto.comp
    ((((Complex.equivRealProdCLM.symm.continuous.tendsto y).comp tendsto_snd).sub
      (hc.comp tendsto_fst)).div (ha.comp tendsto_fst) ha₀)

/-- The translation `w ↦ c + 1 w` by a real `c`, read in real coordinates, adds `(c, 0)`. -/
theorem realChart_ofReal_add_one_mul (c : ℝ) (z : ℝ × ℝ) :
    realChart (fun w ↦ c + 1 * w) z = z + (c, 0) := by
  apply Complex.equivRealProdCLM.symm.injective
  rw [equivRealProdCLM_symm_realChart, equivRealProdCLM_symm_add_prodMk_zero, one_mul, add_comm]

/-- The inverse translation `w ↦ (w - c) / 1` by a real `c`, read in real coordinates, subtracts
`(c, 0)`. -/
theorem realChart_sub_ofReal_div_one (c : ℝ) (z : ℝ × ℝ) :
    realChart (fun w ↦ (w - c) / 1) z = z - (c, 0) := by
  apply Complex.equivRealProdCLM.symm.injective
  rw [equivRealProdCLM_symm_realChart, div_one, equivRealProdCLM_symm_sub_prodMk_zero]

/-- The identity written as the affine map `w ↦ 0 + 1 w` is the identity in real coordinates. -/
theorem realChart_zero_add_one_mul (z : ℝ × ℝ) : realChart (fun w ↦ 0 + 1 * w) z = z := by
  simp [realChart_apply]

/-- The identity written as the affine map `w ↦ 0 + 1 w` is, as a map, the identity in real
coordinates. -/
theorem realChart_zero_add_one_mul_eq_id : realChart (fun w ↦ 0 + 1 * w) = id :=
  funext realChart_zero_add_one_mul

/-- An affine map `w ↦ c + a w` with `a ≠ 0` is an open map in real coordinates. -/
theorem isOpenMap_realChart_add_mul {c a : ℂ} (ha : a ≠ 0) :
    IsOpenMap (realChart fun w ↦ c + a * w) := fun U hU ↦ by
  rw [image_eq_preimage_of_inverse (realChart_sub_div_realChart_add_mul (c := c) ha)
    (realChart_add_mul_realChart_sub_div ha)]
  exact hU.preimage (contDiff_realChart (n := 0) (by fun_prop)).continuous

/-- After a map `g` differentiable at `x`, the derivative of the affine map `w ↦ c + a w` in real
coordinates is multiplication by `a`. -/
theorem fderiv_realChart_add_mul_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (c a : ℂ) (v : E) :
    fderiv ℝ (fun y ↦ realChart (fun w ↦ c + a * w) (g y)) x v =
      Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (fderiv ℝ g x v)) := by
  have hA := (hasDerivAt_const_mul (x := Complex.equivRealProdCLM.symm (g x)) a).const_add c
  rw [fderiv_fun_comp x (hasFDerivAt_realChart hA).differentiableAt hg,
    ContinuousLinearMap.comp_apply, fderiv_realChart_apply hA]

end Affine

end TauCeti.Complex

namespace TauCeti

/-- In the real coordinates of `ℂ`, every part `‖w‖ > r` of the plane contains a part
`‖w‖ > exp (2πa)` with `a ≥ T₀`. -/
theorem exists_le_exp_lt_norm_subset (T₀ r : ℝ) :
    ∃ a : ℝ, T₀ ≤ a ∧
      {z : ℝ × ℝ | Real.exp (2 * Real.pi * a) < ‖Complex.equivRealProdCLM.symm z‖} ⊆
        {z | r < ‖Complex.equivRealProdCLM.symm z‖} := by
  have h := Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop Real.two_pi_pos)
  obtain ⟨a, ha, hr⟩ := ((Filter.eventually_ge_atTop T₀).and (h.eventually_ge_atTop r)).exists
  exact ⟨a, ha, fun _ hz ↦ hr.trans_lt hz⟩

/-- **A weighted cutoff is bounded by the weighted distance on its support.** For any weight `ρ`
on the real coordinates of `ℂ` and a point `p`, if `|β| ≤ 1` everywhere and `ρ |w - p|² ≤ K` at
every point `w ≠ p` where `β` does not vanish, then `|w - p| √ρ |β| ≤ √K` everywhere. -/
theorem norm_sub_mul_sqrt_mul_le {ρ β : ℝ × ℝ → ℝ} {p : ℂ} {K : ℝ} (hβ : ∀ z, |β z| ≤ 1)
    (hK : ∀ z ∈ Function.support β, Complex.equivRealProdCLM.symm z ≠ p →
      ρ z * ‖Complex.equivRealProdCLM.symm z - p‖ ^ 2 ≤ K) (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z - p‖ * (√(ρ z) * |β z|) ≤ √K := by
  set w := Complex.equivRealProdCLM.symm z
  rcases eq_or_ne w p with hwp | hwp
  · rw [hwp, sub_self, norm_zero, zero_mul]
    positivity
  by_cases hβ0 : β z = 0
  · rw [hβ0, abs_zero, mul_zero, mul_zero]
    positivity
  have hs : ‖w - p‖ * √(ρ z) ≤ √K := by
    rw [← Real.sqrt_sq (norm_nonneg (w - p)), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [hK z hβ0 hwp])
  calc ‖w - p‖ * (√(ρ z) * |β z|)
      = ‖w - p‖ * √(ρ z) * |β z| := by ring
    _ ≤ √K * 1 := mul_le_mul hs (hβ z) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = √K := mul_one _

/-! ### The translated chart -/

section TranslateChart

/-- The identification `w ↦ (w.re + c, w.im)` of `ℂ` with the plane `ℝ × ℝ`, translated by `c`
along the first coordinate. -/
noncomputable def translateChart (c : ℝ) : ℂ ≃ₜ ℝ × ℝ :=
  Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.addRight ((c, 0) : ℝ × ℝ))

/-- The translated chart sends `w` to `(w.re + c, w.im)`. -/
@[simp]
theorem translateChart_apply (c : ℝ) (w : ℂ) : translateChart c w = (w.re + c, w.im) := by
  simp [translateChart]

/-- The inverse of the translated chart sends `z` to the complex number with real coordinates
`(z.1 - c, z.2)`. -/
theorem translateChart_symm_apply (c : ℝ) (z : ℝ × ℝ) :
    (translateChart c).symm z = Complex.equivRealProdCLM.symm (z - ((c, 0) : ℝ × ℝ)) := by
  rw [Homeomorph.symm_apply_eq]
  simp [translateChart]

/-- The real part of the inverse of the translated chart at `z` is `z.1 - c`. -/
@[simp]
theorem translateChart_symm_apply_re (c : ℝ) (z : ℝ × ℝ) :
    ((translateChart c).symm z).re = z.1 - c := by
  simp [translateChart_symm_apply]

/-- The imaginary part of the inverse of the translated chart at `z` is `z.2`. -/
@[simp]
theorem translateChart_symm_apply_im (c : ℝ) (z : ℝ × ℝ) :
    ((translateChart c).symm z).im = z.2 := by
  simp [translateChart_symm_apply]

private theorem comp_translateChart_eq {X : Type*} (ξ : ℝ × ℝ → X) (c : ℝ) :
    ξ ∘ translateChart c =
      (fun z ↦ ξ (z + ((c, 0) : ℝ × ℝ))) ∘ Complex.equivRealProdCLM :=
  funext fun w ↦ by simp

/-- The translated chart `w ↦ (w.re + c, w.im)` is smooth. -/
theorem contDiff_translateChart (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (translateChart c) := by
  rw [← Function.id_comp (translateChart c), comp_translateChart_eq]
  exact (contDiff_id.add contDiff_const).comp Complex.equivRealProdCLM.contDiff

/-- The inverse `z ↦ (z.1 - c) + z.2 i` of the translated chart is smooth. -/
theorem contDiff_translateChart_symm (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (translateChart c).symm := by
  rw [funext (translateChart_symm_apply c)]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.sub contDiff_const)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the translated chart `w ↦ (w.re + c, w.im)`, the derivative of `ξ` along `v` is the
derivative of `ξ` along `(v.re, v.im)`. -/
theorem fderiv_comp_translateChart_apply (ξ : ℝ × ℝ → E) (c : ℝ) (w v : ℂ) :
    fderiv ℝ (ξ ∘ translateChart c) w v = fderiv ℝ ξ (translateChart c w) (v.re, v.im) := by
  rw [comp_translateChart_eq, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, fderiv_comp_add_right]
  simp

/-- In the translated chart `w ↦ (w.re + c, w.im)`, the derivative of `ξ` along `1` is its partial
derivative `∂s ξ`. -/
theorem fderiv_comp_translateChart_one (ξ : ℝ × ℝ → E) (c : ℝ) (w : ℂ) :
    fderiv ℝ (ξ ∘ translateChart c) w 1 = fderiv ℝ ξ (translateChart c w) (1, 0) := by
  simp [fderiv_comp_translateChart_apply]

/-- In the translated chart `w ↦ (w.re + c, w.im)`, the derivative of `ξ` along `I` is its partial
derivative `∂t ξ`. -/
theorem fderiv_comp_translateChart_I (ξ : ℝ × ℝ → E) (c : ℝ) (w : ℂ) :
    fderiv ℝ (ξ ∘ translateChart c) w Complex.I =
      fderiv ℝ ξ (translateChart c w) (0, 1) := by
  simp [fderiv_comp_translateChart_apply]

end TranslateChart

end TauCeti
