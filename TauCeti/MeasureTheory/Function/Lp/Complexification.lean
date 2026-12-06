/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complexification of operators between Lebesgue spaces of Hilbert-space-valued functions

For a real Hilbert space `X`, a bounded real operator `T : Lᵖ(μ; X) → L^q(ν; X)` complexifies to
the bounded complex operator

`T_ℂ f = T (re f) + i T (im f)`

between the Lebesgue spaces of functions with values in the `L²` complexification
`X_ℂ = WithLp 2 (Complexification X)`, where the real and imaginary parts of `f` are taken
pointwise. On `L²` this loses no constant, because `‖x + i y‖² = ‖x‖² + ‖y‖²`; on other exponents
it costs at most a factor `2`. This is how the complex Riesz–Thorin theorem is applied to real
operators (`ContinuousLinearMap.memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`).

## Main declarations

* `TauCeti.compLpL_complexificationReCLM_smul`, `TauCeti.compLpL_complexificationImCLM_smul`: the
  real and imaginary parts of `c • f` for `c ∈ ℂ`.
* `TauCeti.norm_compLpL_complexificationOfReal`, `TauCeti.eLpNorm_complexificationOfReal_comp`:
  the real embedding `X → X_ℂ` preserves `Lᵖ` norms, and
  `TauCeti.compLpL_complexificationReCLM_compLpL_complexificationOfReal`,
  `TauCeti.compLpL_complexificationImCLM_compLpL_complexificationOfReal` compute the real and
  imaginary parts of an embedded real function.
* `ContinuousLinearMap.complexifyLp`: the complexification `T_ℂ`, with
  `ContinuousLinearMap.complexifyLp_apply` and `ContinuousLinearMap.coeFn_complexifyLp`.
* `ContinuousLinearMap.norm_complexifyLp_le`: `‖T_ℂ‖ ≤ 2 ‖T‖`, and
  `ContinuousLinearMap.norm_complexifyLp_apply_le`: `‖T_ℂ f‖ ≤ ‖T‖ ‖f‖` on `L²`.
* `ContinuousLinearMap.coeFn_complexifyLp_ae_eq`: complexification preserves the agreement of two
  operators on common elements.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

open WithLp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The real part of `c • f` is `c.re • re f - c.im • im f`. -/
theorem compLpL_complexificationReCLM_smul (c : ℂ)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    (complexificationReCLM X).compLpL p μ (c • f) =
      c.re • (complexificationReCLM X).compLpL p μ f -
        c.im • (complexificationImCLM X).compLpL p μ f := by
  refine Lp.ext ?_
  filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) (c • f),
    (complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) f,
    (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) f, Lp.coeFn_smul c f,
    Lp.coeFn_sub (c.re • (complexificationReCLM X).compLpL p μ f)
      (c.im • (complexificationImCLM X).compLpL p μ f),
    Lp.coeFn_smul c.re ((complexificationReCLM X).compLpL p μ f),
    Lp.coeFn_smul c.im ((complexificationImCLM X).compLpL p μ f)] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, h3, h4, h5, h6, h7, Pi.sub_apply, Pi.smul_apply]
  simp [Complexification.smul_re]

/-- The imaginary part of `c • f` is `c.re • im f + c.im • re f`. -/
theorem compLpL_complexificationImCLM_smul (c : ℂ)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    (complexificationImCLM X).compLpL p μ (c • f) =
      c.re • (complexificationImCLM X).compLpL p μ f +
        c.im • (complexificationReCLM X).compLpL p μ f := by
  refine Lp.ext ?_
  filter_upwards [(complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) (c • f),
    (complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) f,
    (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) f, Lp.coeFn_smul c f,
    Lp.coeFn_add (c.re • (complexificationImCLM X).compLpL p μ f)
      (c.im • (complexificationReCLM X).compLpL p μ f),
    Lp.coeFn_smul c.re ((complexificationImCLM X).compLpL p μ f),
    Lp.coeFn_smul c.im ((complexificationReCLM X).compLpL p μ f)] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, h3, h4, h5, h6, h7, Pi.add_apply, Pi.smul_apply]
  simp [Complexification.smul_im, add_comm]

/-- Taking the real part pointwise does not increase the `Lᵖ` norm. -/
theorem norm_compLpL_complexificationReCLM_le
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ‖(complexificationReCLM X).compLpL p μ f‖ ≤ ‖f‖ :=
  (((complexificationReCLM X).compLpL p μ).le_opNorm f).trans (mul_le_of_le_one_left
    (norm_nonneg f) (((complexificationReCLM X).norm_compLpL_le).trans
      norm_complexificationReCLM_le))

/-- Taking the imaginary part pointwise does not increase the `Lᵖ` norm. -/
theorem norm_compLpL_complexificationImCLM_le
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ‖(complexificationImCLM X).compLpL p μ f‖ ≤ ‖f‖ :=
  (((complexificationImCLM X).compLpL p μ).le_opNorm f).trans (mul_le_of_le_one_left
    (norm_nonneg f) (((complexificationImCLM X).norm_compLpL_le).trans
      norm_complexificationImCLM_le))

omit [Fact (1 ≤ p)] in
/-- The real embedding `X → X_ℂ`, applied pointwise, preserves `Lᵖ` seminorms. -/
theorem eLpNorm_complexificationOfReal_comp {g : α → X}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => (complexificationOfRealₗᵢ X).toContinuousLinearMap (g x)) p μ =
      eLpNorm g p μ :=
  eLpNorm_congr_norm_ae
    ((complexificationOfRealₗᵢ X).toContinuousLinearMap.continuous.comp_aestronglyMeasurable hg)
    hg (Filter.Eventually.of_forall fun x => (complexificationOfRealₗᵢ X).norm_map (g x))

/-- The real embedding `X → X_ℂ`, applied pointwise, preserves `Lᵖ` norms. -/
theorem norm_compLpL_complexificationOfReal (g : Lp X p μ) :
    ‖(complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae ((complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL g),
    eLpNorm_complexificationOfReal_comp (Lp.aestronglyMeasurable g)]

/-- The real part of a real function embedded in `Lᵖ(μ; X_ℂ)` is the function itself. -/
theorem compLpL_complexificationReCLM_compLpL_complexificationOfReal (g : Lp X p μ) :
    (complexificationReCLM X).compLpL p μ
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g) = g := by
  refine Lp.ext ?_
  filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p)
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := p) g]
    with x h1 h2
  rw [h1, h2]
  simp

/-- The imaginary part of a real function embedded in `Lᵖ(μ; X_ℂ)` vanishes. -/
theorem compLpL_complexificationImCLM_compLpL_complexificationOfReal (g : Lp X p μ) :
    (complexificationImCLM X).compLpL p μ
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g) = 0 := by
  refine Lp.ext ?_
  filter_upwards [(complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p)
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := p) g,
    Lp.coeFn_zero X p μ] with x h1 h2 h3
  rw [h1, h2, h3]
  simp

end TauCeti

namespace ContinuousLinearMap

open TauCeti WithLp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The bound `‖T (re f) + i T (im f)‖ ≤ 2 ‖T‖ ‖f‖` of the complexification. -/
private theorem norm_complexifyLp_aux_le (T : Lp X p μ →L[ℝ] Lp X q ν)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ‖(complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationReCLM X).compLpL p μ f)) +
      Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationImCLM X).compLpL p μ f))‖ ≤ 2 * ‖T‖ * ‖f‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, norm_compLpL_complexificationOfReal,
    norm_compLpL_complexificationOfReal, two_mul, add_mul]
  exact add_le_add ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_compLpL_complexificationReCLM_le f) (norm_nonneg T)))
    ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_compLpL_complexificationImCLM_le f) (norm_nonneg T)))

/-- The complexification `T_ℂ f = T (re f) + i T (im f)` of a real operator between Lebesgue
spaces of `X`-valued functions, an operator between Lebesgue spaces of functions with values in
the `L²` complexification of `X`. -/
def complexifyLp (T : Lp X p μ →L[ℝ] Lp X q ν) :
    Lp (WithLp 2 (Complexification X)) p μ →L[ℂ] Lp (WithLp 2 (Complexification X)) q ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationReCLM X).compLpL p μ f)) +
        Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationImCLM X).compLpL p μ f))
      map_add' := fun f g => by simp only [_root_.map_add, smul_add]; abel
      map_smul' := fun c f => by
        simp only [compLpL_complexificationReCLM_smul, compLpL_complexificationImCLM_smul,
          _root_.map_sub, _root_.map_add, _root_.map_smul, RingHom.id_apply]
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        set A := (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationReCLM X).compLpL p μ f))
        set B := (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationImCLM X).compLpL p μ f))
        conv_rhs => rw [← Complex.re_add_im c]
        linear_combination (norm := module) Complex.I_mul_I • (-(c.im : ℂ) • B) }
    (2 * ‖T‖) (norm_complexifyLp_aux_le T)

/-- The complexification sends `f` to `T (re f) + i T (im f)`. -/
theorem complexifyLp_apply (T : Lp X p μ →L[ℝ] Lp X q ν)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    complexifyLp T f = (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationReCLM X).compLpL p μ f)) +
      Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationImCLM X).compLpL p μ f)) :=
  LinearMap.mkContinuous_apply _ _ _ f

/-- The complexification of a real operator has norm at most `2 ‖T‖`. -/
theorem norm_complexifyLp_le (T : Lp X p μ →L[ℝ] Lp X q ν) : ‖complexifyLp T‖ ≤ 2 * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Almost everywhere, the complexification sends `f` to `T (re f) (x) + i T (im f) (x)`. -/
theorem coeFn_complexifyLp (T : Lp X p μ →L[ℝ] Lp X q ν)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ⇑(complexifyLp T f) =ᵐ[ν] fun x =>
      complexificationOfRealₗᵢ X (T ((complexificationReCLM X).compLpL p μ f) x) +
        Complex.I • complexificationOfRealₗᵢ X (T ((complexificationImCLM X).compLpL p μ f) x) := by
  rw [complexifyLp_apply]
  filter_upwards [Lp.coeFn_add ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
      (T ((complexificationReCLM X).compLpL p μ f)))
      (Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationImCLM X).compLpL p μ f))),
    Lp.coeFn_smul Complex.I ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
      (T ((complexificationImCLM X).compLpL p μ f))),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := ν) (p := q)
      (T ((complexificationReCLM X).compLpL p μ f)),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := ν) (p := q)
      (T ((complexificationImCLM X).compLpL p μ f))] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, LinearIsometry.coe_toContinuousLinearMap]

/-- On `L²` the complexification has the same norm bound as the real operator, because
`‖T_ℂ f‖² = ‖T (re f)‖² + ‖T (im f)‖²` and `‖f‖² = ‖re f‖² + ‖im f‖²`. -/
theorem norm_complexifyLp_apply_le (T : Lp X 2 μ →L[ℝ] Lp X 2 ν)
    (f : Lp (WithLp 2 (Complexification X)) 2 μ) : ‖complexifyLp T f‖ ≤ ‖T‖ * ‖f‖ := by
  set a := T ((complexificationReCLM X).compLpL 2 μ f)
  set b := T ((complexificationImCLM X).compLpL 2 μ f)
  have hsq {m : Measure α} (g : Lp X 2 m) : Integrable (fun x => ‖g x‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hsq' (g : Lp X 2 ν) : Integrable (fun x => ‖g x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hT : ‖complexifyLp T f‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [Lp.norm_sq_eq_integral_of_ae_eq (coeFn_complexifyLp T f)]
    simp_rw [norm_sq_complexificationOfRealₗᵢ_add_I_smul]
    rw [integral_add (hsq' a) (hsq' b), Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq]
  have hf : ‖f‖ ^ 2 = ‖(complexificationReCLM X).compLpL 2 μ f‖ ^ 2 +
      ‖(complexificationImCLM X).compLpL 2 μ f‖ ^ 2 := by
    have hae : ⇑f =ᵐ[μ] fun x =>
        complexificationOfRealₗᵢ X ((complexificationReCLM X).compLpL 2 μ f x) +
          Complex.I • complexificationOfRealₗᵢ X ((complexificationImCLM X).compLpL 2 μ f x) := by
      filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := 2) f,
        (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := 2) f] with x h1 h2
      rw [h1, h2]
      exact (complexificationOfRealₗᵢ_re_add_I_smul_im (f x)).symm
    rw [Lp.norm_sq_eq_integral_of_ae_eq hae]
    simp_rw [norm_sq_complexificationOfRealₗᵢ_add_I_smul]
    rw [integral_add (hsq _) (hsq _), Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hT, mul_pow, hf, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)

/-- Complexification preserves the agreement of two operators on common elements. -/
theorem coeFn_complexifyLp_ae_eq {p₁ q₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)]
    (T₀ : Lp X p μ →L[ℝ] Lp X q ν) (T₁ : Lp X p₁ μ →L[ℝ] Lp X q₁ ν)
    (h : ∀ (f₀ : Lp X p μ) (f₁ : Lp X p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
    (f₀ : Lp (WithLp 2 (Complexification X)) p μ) (f₁ : Lp (WithLp 2 (Complexification X)) p₁ μ)
    (hf : ⇑f₀ =ᵐ[μ] ⇑f₁) : ⇑(complexifyLp T₀ f₀) =ᵐ[ν] ⇑(complexifyLp T₁ f₁) := by
  have hre : ⇑((complexificationReCLM X).compLpL p μ f₀) =ᵐ[μ]
      ⇑((complexificationReCLM X).compLpL p₁ μ f₁) := by
    filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) f₀,
      (complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p₁) f₁, hf] with x h1 h2 h3
    rw [h1, h2, h3]
  have him : ⇑((complexificationImCLM X).compLpL p μ f₀) =ᵐ[μ]
      ⇑((complexificationImCLM X).compLpL p₁ μ f₁) := by
    filter_upwards [(complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) f₀,
      (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p₁) f₁, hf] with x h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [coeFn_complexifyLp T₀ f₀, coeFn_complexifyLp T₁ f₁, h _ _ hre, h _ _ him]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end ContinuousLinearMap
