/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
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
  (`ContinuousLinearMap.complexifyLp_ofRealCLM_compLp`), its real and imaginary parts are `S`
  applied to those of its argument (`ContinuousLinearMap.reCLM_compLp_complexifyLp`,
  `ContinuousLinearMap.imCLM_compLp_complexifyLp`), and extensions of operators that agree on
  common elements agree on common elements (`ContinuousLinearMap.complexifyLp_ae_eq`). These are
  stated in simp normal form, with `compLp` rather than `compLpL`; together with
  `EuclideanSpace.reCLM_comp_ofRealCLM` and `EuclideanSpace.imCLM_comp_ofRealCLM`, `simp` reads off
  the real and imaginary parts of a real function read as a complex one.
* The extension has norm at most `2 ‖S‖` (`ContinuousLinearMap.norm_complexifyLp_apply_le`). On
  `L²` it has norm at most `‖S‖` (`ContinuousLinearMap.norm_complexifyLp_apply_le_of_two`), since
  `‖f + i g‖₂² = ‖f‖₂² + ‖g‖₂²` for real `f, g`
  (`ContinuousLinearMap.norm_ofRealCLM_compLp_add_I_smul_sq`).
* `L²(μ; ℂⁿ)` is the complexification of `L²(μ; ℝⁿ)`:
  `MeasureTheory.Lp.complexificationEuclideanEquiv` is the complex-linear isometric equivalence
  `f + i g ↦ f + i g` from `WithLp 2 (Complexification (L²(μ; ℝⁿ)))`, and its inverse takes the
  real and imaginary parts (`MeasureTheory.Lp.complexificationEuclideanEquiv_symm_apply`). It turns
  the complexification `ContinuousLinearMap.complexifyL2` on abstract real normed spaces into
  `ContinuousLinearMap.complexifyLp`
  (`ContinuousLinearMap.complexifyLp_complexificationEuclideanEquiv`), which gives the bound by
  `‖S‖`. For scalar functions and every `p`, see `MeasureTheory.Lp.complexificationEquiv`.

Reading a real function as a complex one preserves every `Lᵖ` norm
(`TauCeti.eLpNorm_ofRealCLM_comp`, and `ContinuousLinearMap.norm_ofRealCLM_compLp` for elements of
`Lᵖ`). Taking the real or the imaginary part does not increase it
(`ContinuousLinearMap.norm_reCLM_compLp_le`, `ContinuousLinearMap.norm_imCLM_compLp_le`).
-/

public section

noncomputable section

open MeasureTheory EuclideanSpace TauCeti WithLp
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

omit [Fact (1 ≤ a)] in
/-- Taking the componentwise real part does not increase the `Lᵃ` norm. -/
theorem norm_reCLM_compLp_le (F : Lp (EuclideanSpace ℂ ι) a μ) : ‖reCLM.compLp F‖ ≤ ‖F‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [reCLM.coeFn_compLp F] with x hx
  rw [hx]
  exact norm_reCLM_le (F x)

omit [Fact (1 ≤ a)] in
/-- Taking the componentwise imaginary part does not increase the `Lᵃ` norm. -/
theorem norm_imCLM_compLp_le (F : Lp (EuclideanSpace ℂ ι) a μ) : ‖imCLM.compLp F‖ ≤ ‖F‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [imCLM.coeFn_compLp F] with x hx
  rw [hx]
  exact norm_imCLM_le (F x)

omit [Fact (1 ≤ a)] in
/-- Reading a real `ℝⁿ`-valued function in `Lᵃ` as a complex one preserves its norm. -/
@[simp]
theorem norm_ofRealCLM_compLp (f : Lp (EuclideanSpace ℝ ι) a μ) : ‖ofRealCLM.compLp f‖ = ‖f‖ :=
  norm_compLp_of_isometry
    (AddMonoidHomClass.isometry_of_norm (ofRealCLM (ι := ι)) fun x ↦ norm_ofRealCLM x) f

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
  have hS (G : Lp (EuclideanSpace ℝ ι) a μ) (hG : ‖G‖ ≤ ‖F‖) :
      ‖ofRealCLM.compLp (S G)‖ ≤ ‖S‖ * ‖F‖ :=
    (norm_ofRealCLM_compLp (S G)).trans_le (S.le_opNorm_of_le hG)
  simp only [complexifyLp_apply, compLpL_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, two_mul, add_mul]
  exact add_le_add (hS _ (norm_reCLM_compLp_le F)) (hS _ (norm_imCLM_compLp_le F))

/-- On real functions the complexification is the operator itself. -/
@[simp]
theorem complexifyLp_ofRealCLM_compLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (f : Lp (EuclideanSpace ℝ ι) a μ) :
    S.complexifyLp (ofRealCLM.compLp f) = ofRealCLM.compLp (S f) := by
  simp [complexifyLp_apply]

/-- The real part of the complexification is the operator applied to the real part. -/
@[simp]
theorem reCLM_compLp_complexifyLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    reCLM.compLp (S.complexifyLp F) = S (reCLM.compLp F) := by
  rw [← compLpL_apply (p := b) (μ := ν), complexifyLp_apply, map_add, reCLM_compLpL_smul]
  simp

/-- The imaginary part of the complexification is the operator applied to the imaginary part. -/
@[simp]
theorem imCLM_compLp_complexifyLp
    (S : Lp (EuclideanSpace ℝ ι) a μ →L[ℝ] Lp (EuclideanSpace ℝ κ) b ν)
    (F : Lp (EuclideanSpace ℂ ι) a μ) :
    imCLM.compLp (S.complexifyLp F) = S (imCLM.compLp F) := by
  rw [← compLpL_apply (p := b) (μ := ν), complexifyLp_apply, map_add, imCLM_compLpL_smul]
  simp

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

/-- For real `ℝⁿ`-valued functions `A, B ∈ L²`, read as complex ones,
`‖A + i B‖₂² = ‖A‖₂² + ‖B‖₂²`. -/
theorem norm_ofRealCLM_compLp_add_I_smul_sq (A B : Lp (EuclideanSpace ℝ κ) 2 ν) :
    ‖ofRealCLM.compLp A + Complex.I • ofRealCLM.compLp B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_add
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).1 (Lp.memLp A))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable B)).1 (Lp.memLp B))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ofRealCLM.compLp A) (Complex.I • ofRealCLM.compLp B),
    Lp.coeFn_smul Complex.I (ofRealCLM.compLp B), ofRealCLM.coeFn_compLp A,
    ofRealCLM.coeFn_compLp B] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, norm_ofRealCLM_add_I_smul_sq]

end Two

end ContinuousLinearMap

namespace MeasureTheory.Lp

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The real and imaginary parts of a function in `L²(μ; ℂⁿ)`, as a complex-linear isometry into
the `L²` complexification of `L²(μ; ℝⁿ)`. -/
private def reImₗᵢ : Lp (EuclideanSpace ℂ ι) 2 μ →ₗᵢ[ℂ]
    WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ)) where
  toFun F := toLp 2
    ⟨EuclideanSpace.reCLM.compLpL 2 μ F, EuclideanSpace.imCLM.compLpL 2 μ F⟩
  map_add' F G := by
    apply ofLp_injective 2
    apply Complexification.ext <;> simp only [map_add, ofLp_add, Complexification.add_re,
      Complexification.add_im]
  map_smul' c F := by
    apply ofLp_injective 2
    apply Complexification.ext <;> simp only [ContinuousLinearMap.reCLM_compLpL_smul,
      ContinuousLinearMap.imCLM_compLpL_smul, ofLp_smul, Complexification.smul_re,
      Complexification.smul_im, RingHom.id_apply]
  norm_map' F := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq]
    conv_rhs => rw [← ContinuousLinearMap.ofRealCLM_compLpL_reCLM_add_I_smul F]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.compLpL_apply,
      ContinuousLinearMap.norm_ofRealCLM_compLp_add_I_smul_sq]

/-- The real and imaginary parts of `f + i g` are `f` and `g`. -/
private theorem reImₗᵢ_ofRealCLM_compLp_add_I_smul
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    reImₗᵢ (ofRealCLM.compLp z.ofLp.re + Complex.I • ofRealCLM.compLp z.ofLp.im) = z := by
  apply ofLp_injective 2
  apply Complexification.ext <;>
  · simp only [reImₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      ContinuousLinearMap.reCLM_compLpL_smul, ContinuousLinearMap.imCLM_compLpL_smul]
    simp

private theorem reImₗᵢ_surjective : Function.Surjective (reImₗᵢ (ι := ι) (μ := μ)) :=
  fun z ↦ ⟨_, reImₗᵢ_ofRealCLM_compLp_add_I_smul z⟩

variable (μ) in
/-- **`L²(μ; ℂⁿ)` is the complexification of `L²(μ; ℝⁿ)`**: the complex-linear isometric
equivalence from the `L²` complexification of `L²(μ; ℝⁿ)` to `L²(μ; ℂⁿ)` sending `f + i g` to the
complex function `f + i g`. Its inverse takes the componentwise real and imaginary parts. -/
def complexificationEuclideanEquiv :
    WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ)) ≃ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ ι) 2 μ :=
  (LinearIsometryEquiv.ofSurjective reImₗᵢ reImₗᵢ_surjective).symm

/-- `MeasureTheory.Lp.complexificationEuclideanEquiv` sends `f + i g` to `f + i g`. -/
theorem complexificationEuclideanEquiv_apply
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    complexificationEuclideanEquiv μ z =
      ofRealCLM.compLp z.ofLp.re + Complex.I • ofRealCLM.compLp z.ofLp.im := by
  rw [complexificationEuclideanEquiv, LinearIsometryEquiv.symm_apply_eq,
    LinearIsometryEquiv.coe_ofSurjective, reImₗᵢ_ofRealCLM_compLp_add_I_smul]

/-- The inverse of `MeasureTheory.Lp.complexificationEuclideanEquiv` takes the componentwise real
and imaginary parts. -/
@[simp]
theorem complexificationEuclideanEquiv_symm_apply (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    (complexificationEuclideanEquiv μ).symm F = toLp 2 ⟨reCLM.compLp F, imCLM.compLp F⟩ := by
  rw [complexificationEuclideanEquiv, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.coe_ofSurjective]
  simp only [reImₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.compLpL_apply]

end MeasureTheory.Lp

namespace ContinuousLinearMap

section Two

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β}

/-- On `L²` the extension `ContinuousLinearMap.complexifyLp` of a bounded real operator is its
complexification `ContinuousLinearMap.complexifyL2`, under the identification
`MeasureTheory.Lp.complexificationEuclideanEquiv` of `L²(μ; ℂⁿ)` with the complexification of
`L²(μ; ℝⁿ)`. -/
theorem complexifyLp_complexificationEuclideanEquiv
    (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (z : WithLp 2 (Complexification (Lp (EuclideanSpace ℝ ι) 2 μ))) :
    S.complexifyLp (Lp.complexificationEuclideanEquiv μ z) =
      Lp.complexificationEuclideanEquiv ν (S.complexifyL2 z) := by
  obtain ⟨F, rfl⟩ := (Lp.complexificationEuclideanEquiv μ).symm.surjective z
  rw [LinearIsometryEquiv.apply_symm_apply, Lp.complexificationEuclideanEquiv_symm_apply,
    Lp.complexificationEuclideanEquiv_apply, complexifyLp_apply]
  simp only [compLpL_apply, ofLp_complexifyL2_apply, complexify_apply]

/-- On `L²` the complexification has the norm bound of the operator itself. -/
theorem norm_complexifyLp_apply_le_of_two
    (S : Lp (EuclideanSpace ℝ ι) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ κ) 2 ν)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) : ‖S.complexifyLp F‖ ≤ ‖S‖ * ‖F‖ := by
  rw [← (Lp.complexificationEuclideanEquiv μ).apply_symm_apply F,
    complexifyLp_complexificationEuclideanEquiv, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  exact S.norm_complexifyL2_apply_le _

end Two

end ContinuousLinearMap
