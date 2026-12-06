/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complexification of real operators between `ℝⁿ`-valued Lebesgue spaces

A bounded real-linear operator `S : Lᵃ(μ; ℝⁿ) → Lᵇ(ν; ℝᵐ)` extends to the complex-linear operator
`S_ℂ (f + i g) = S f + i S g` from `Lᵃ(μ; ℂⁿ)` to `Lᵇ(ν; ℂᵐ)`
(`ContinuousLinearMap.complexifyLp`), with real and imaginary parts taken componentwise by
`EuclideanSpace.reCLM` and `EuclideanSpace.imCLM`. This lets results about complex operators, such
as the Riesz–Thorin theorem, be applied to real ones.

* On real functions the extension is `S` itself
  (`ContinuousLinearMap.complexifyLp_ofRealCLM_compLpL`), its real and imaginary parts are `S`
  applied to those of its argument (`ContinuousLinearMap.reCLM_compLpL_complexifyLp`,
  `ContinuousLinearMap.imCLM_compLpL_complexifyLp`), and extensions of operators that agree on
  common elements agree on common elements (`ContinuousLinearMap.complexifyLp_ae_eq`).
* The extension has norm at most `2 ‖S‖` (`ContinuousLinearMap.norm_complexifyLp_apply_le`). On
  `L²` it has norm at most `‖S‖` (`ContinuousLinearMap.norm_complexifyLp_apply_le_of_two`), since
  `‖f + i g‖₂² = ‖f‖₂² + ‖g‖₂²` for real `f, g`.

Reading a real function as a complex one preserves every `Lᵖ` norm
(`TauCeti.eLpNorm_ofRealCLM_comp`).
-/

public section

noncomputable section

open MeasureTheory EuclideanSpace
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace TauCeti

/-- Reading a real `ℝⁿ`-valued function as a complex one preserves its `Lᵖ` norm. -/
theorem eLpNorm_ofRealCLM_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable g μ) (p : ℝ≥0∞) :
    eLpNorm (fun x => ofRealCLM (g x)) p μ = eLpNorm g p μ :=
  eLpNorm_congr_norm_ae (ofRealCLM.continuous.comp_aestronglyMeasurable hg) hg
    (.of_forall fun x => norm_ofRealCLM (g x))

end TauCeti

namespace ContinuousLinearMap

section Complexify

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {a b : ℝ≥0∞} [Fact (1 ≤ a)] [Fact (1 ≤ b)]

/-- The real part of `c • F` is `Re c • Re F - Im c • Im F`. -/
theorem reCLM_compLpL_smul (c : ℂ) (F : Lp (EuclideanSpace ℂ ι) a μ) :
    reCLM.compLpL a μ (c • F) =
      c.re • reCLM.compLpL a μ F - c.im • imCLM.compLpL a μ F := by
  refine Lp.ext ?_
  filter_upwards [reCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_sub (c.re • reCLM.compLpL a μ F) (c.im • imCLM.compLpL a μ F),
    Lp.coeFn_smul c.re (reCLM.compLpL a μ F), Lp.coeFn_smul c.im (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.sub_apply, Pi.smul_apply, reCLM_smul]

/-- The imaginary part of `c • F` is `Im c • Re F + Re c • Im F`. -/
theorem imCLM_compLpL_smul (c : ℂ) (F : Lp (EuclideanSpace ℂ ι) a μ) :
    imCLM.compLpL a μ (c • F) =
      c.im • reCLM.compLpL a μ F + c.re • imCLM.compLpL a μ F := by
  refine Lp.ext ?_
  filter_upwards [imCLM.coeFn_compLpL (c • F), Lp.coeFn_smul c F,
    Lp.coeFn_add (c.im • reCLM.compLpL a μ F) (c.re • imCLM.compLpL a μ F),
    Lp.coeFn_smul c.im (reCLM.compLpL a μ F), Lp.coeFn_smul c.re (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.add_apply, Pi.smul_apply, imCLM_smul]

/-- A complex function in `Lᵃ` is its real part plus `i` times its imaginary part. -/
theorem ofRealCLM_compLpL_reCLM_add_I_smul (F : Lp (EuclideanSpace ℂ ι) a μ) :
    ofRealCLM.compLpL a μ (reCLM.compLpL a μ F) +
      Complex.I • ofRealCLM.compLpL a μ (imCLM.compLpL a μ F) = F := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL a μ (reCLM.compLpL a μ F))
      (Complex.I • ofRealCLM.compLpL a μ (imCLM.compLpL a μ F)),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL a μ (imCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (reCLM.compLpL a μ F), ofRealCLM.coeFn_compLpL (imCLM.compLpL a μ F),
    reCLM.coeFn_compLpL F, imCLM.coeFn_compLpL F] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆, ofRealCLM_reCLM_add_I_smul]

/-- The complex-linear extension `S_ℂ (f + i g) = S f + i S g` of a real operator between
Lebesgue spaces of `ℝⁿ`- and `ℝᵐ`-valued functions. -/
def complexifyLp (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν) :
    Lp (EuclideanSpace ℂ ι) a μ →L[ℂ] Lp (EuclideanSpace ℂ κ) b ν where
  toFun F := ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)) +
    Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))
  map_add' F G := by
    simp only [map_add, smul_add]
    abel
  map_smul' c F := by
    rw [reCLM_compLpL_smul, imCLM_compLpL_smul]
    simp only [map_sub, map_add, map_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    match_scalars <;> simp only [Complex.coe_algebraMap]
    · ring
    · linear_combination (-(c.im : ℂ)) * Complex.I_sq
  cont := by fun_prop

/-- The complexification sends `F` to `S (Re F) + i S (Im F)`. -/
theorem complexifyLp_apply
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    S.complexifyLp F = ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)) +
      Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F)) :=
  (rfl)

/-- The complexification has norm at most `2 ‖S‖`. -/
theorem norm_complexifyLp_apply_le
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) : ‖S.complexifyLp F‖ ≤ 2 * ‖S‖ * ‖F‖ := by
  have hS (L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι) (hL : ‖L‖ ≤ 1) :
      ‖ofRealCLM.compLpL b ν (S (L.compLpL a μ F))‖ ≤ ‖S‖ * ‖F‖ := by
    have h₁ : ‖ofRealCLM.compLpL b ν (S (L.compLpL a μ F))‖ ≤ ‖S (L.compLpL a μ F)‖ :=
      ((ofRealCLM (ι := κ)).norm_compLp_le _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_ofRealCLM_le (ι := κ)))
    have h₂ := S.le_opNorm (L.compLpL a μ F)
    have h₃ : ‖L.compLpL a μ F‖ ≤ ‖F‖ :=
      (L.norm_compLp_le F).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)))
  rw [complexifyLp_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, two_mul, add_mul]
  exact add_le_add (hS _ opNorm_reCLM_le) (hS _ opNorm_imCLM_le)

/-- A real function, read as a complex one, has real part itself. -/
theorem reCLM_compLpL_ofRealCLM_compLpL (f : Lp (EuclideanSpace ℝ ι) a μ) :
    reCLM.compLpL a μ (ofRealCLM.compLpL a μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [reCLM.coeFn_compLpL (ofRealCLM.compLpL a μ f), ofRealCLM.coeFn_compLpL f]
    with x h₁ h₂
  rw [h₁, h₂, reCLM_ofRealCLM]

/-- A real function, read as a complex one, has imaginary part zero. -/
theorem imCLM_compLpL_ofRealCLM_compLpL (f : Lp (EuclideanSpace ℝ ι) a μ) :
    imCLM.compLpL a μ (ofRealCLM.compLpL a μ f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [imCLM.coeFn_compLpL (ofRealCLM.compLpL a μ f), ofRealCLM.coeFn_compLpL f,
    Lp.coeFn_zero (EuclideanSpace ℝ ι) a μ] with x h₁ h₂ h₃
  rw [h₁, h₂, imCLM_ofRealCLM, h₃, Pi.zero_apply]

/-- On real functions the complexification is the operator itself. -/
theorem complexifyLp_ofRealCLM_compLpL
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (f : Lp (EuclideanSpace ℝ ι) a μ) :
    S.complexifyLp (ofRealCLM.compLpL a μ f) = ofRealCLM.compLpL b ν (S f) := by
  rw [complexifyLp_apply, reCLM_compLpL_ofRealCLM_compLpL, imCLM_compLpL_ofRealCLM_compLpL,
    map_zero, map_zero, smul_zero, add_zero]

/-- The real part of the complexification is the operator applied to the real part. -/
theorem reCLM_compLpL_complexifyLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    reCLM.compLpL b ν (S.complexifyLp F) = S (reCLM.compLpL a μ F) := by
  rw [complexifyLp_apply, map_add, reCLM_compLpL_smul, reCLM_compLpL_ofRealCLM_compLpL,
    reCLM_compLpL_ofRealCLM_compLpL, imCLM_compLpL_ofRealCLM_compLpL, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, sub_zero, add_zero]

/-- The imaginary part of the complexification is the operator applied to the imaginary part. -/
theorem imCLM_compLpL_complexifyLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    imCLM.compLpL b ν (S.complexifyLp F) = S (imCLM.compLpL a μ F) := by
  rw [complexifyLp_apply, map_add, imCLM_compLpL_smul, reCLM_compLpL_ofRealCLM_compLpL,
    imCLM_compLpL_ofRealCLM_compLpL, imCLM_compLpL_ofRealCLM_compLpL, Complex.I_re, Complex.I_im,
    zero_smul, one_smul, add_zero, zero_add]

/-- Two real operators that agree on common elements have complexifications that agree on common
elements. -/
theorem complexifyLp_ae_eq {a' b' : ℝ≥0∞} [Fact (1 ≤ a')] [Fact (1 ≤ b')]
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (S' : Lp (EuclideanSpace ℝ ι) a' μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b' ν)
    (h : ∀ (f : Lp (EuclideanSpace ℝ ι) a μ) (f' : Lp (EuclideanSpace ℝ ι) a' μ),
      ⇑f =ᵐ[μ] ⇑f' → ⇑(S f) =ᵐ[ν] ⇑(S' f'))
    (F : Lp (EuclideanSpace ℂ ι) a μ) (F' : Lp (EuclideanSpace ℂ ι) a' μ) (hF : ⇑F =ᵐ[μ] ⇑F') :
    ⇑(S.complexifyLp F) =ᵐ[ν] ⇑(S'.complexifyLp F') := by
  have hpart (L : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι) :
      ⇑(L.compLpL a μ F) =ᵐ[μ] ⇑(L.compLpL a' μ F') := by
    filter_upwards [L.coeFn_compLpL F, L.coeFn_compLpL F', hF] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [complexifyLp_apply, complexifyLp_apply]
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL b ν (S (reCLM.compLpL a μ F)))
      (Complex.I • ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))),
    Lp.coeFn_add (ofRealCLM.compLpL b' ν (S' (reCLM.compLpL a' μ F')))
      (Complex.I • ofRealCLM.compLpL b' ν (S' (imCLM.compLpL a' μ F'))),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL b ν (S (imCLM.compLpL a μ F))),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL b' ν (S' (imCLM.compLpL a' μ F'))),
    ofRealCLM.coeFn_compLpL (S (reCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (S' (reCLM.compLpL a' μ F')),
    ofRealCLM.coeFn_compLpL (S (imCLM.compLpL a μ F)),
    ofRealCLM.coeFn_compLpL (S' (imCLM.compLpL a' μ F')),
    h _ _ (hpart reCLM), h _ _ (hpart imCLM)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  simp only [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅, h₆, h₇, h₈, h₉, h₁₀]

end Complexify

/-! ### The complexification on `L²` -/

section Two

variable {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}

/-- For real `A, B ∈ L²`, `‖A + i B‖₂² = ‖A‖₂² + ‖B‖₂²`. -/
private theorem norm_ofRealCLM_compLpL_add_I_smul_sq (A B : Lp (EuclideanSpace ℝ κ) 2 ν) :
    ‖ofRealCLM.compLpL 2 ν A + Complex.I • ofRealCLM.compLpL 2 ν B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_add
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).1 (Lp.memLp A))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable B)).1 (Lp.memLp B))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLpL 2 ν A) (Complex.I • ofRealCLM.compLpL 2 ν B),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLpL 2 ν B), ofRealCLM.coeFn_compLpL A,
    ofRealCLM.coeFn_compLpL B] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, norm_ofRealCLM_add_I_smul_sq]

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- On `L²` the complexification has the norm bound of the operator itself. -/
theorem norm_complexifyLp_apply_le_of_two
    (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : ‖S.complexifyLp F‖ ≤ ‖S‖ * ‖F‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [complexifyLp_apply, norm_ofRealCLM_compLpL_add_I_smul_sq, mul_pow,
    ← ofRealCLM_compLpL_reCLM_add_I_smul F, norm_ofRealCLM_compLpL_add_I_smul_sq,
    ofRealCLM_compLpL_reCLM_add_I_smul F, mul_add]
  have hle (G : Lp (EuclideanSpace ℝ ι) 2 μ) : ‖S G‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖G‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm G) 2
  exact add_le_add (hle _) (hle _)

end Two

end ContinuousLinearMap
