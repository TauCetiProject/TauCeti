/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dilation scaling of the `Lᵖ` seminorm

Dilating the variable of a function on a finite-dimensional real normed space `E` by `r⁻¹`, for
`r ≠ 0`, multiplies its `Lᵖ` seminorm against an additive Haar measure by `|r| ^ (n / p)`, where
`n` is the dimension of `E`. Here `n / p` stands for `n / p.toReal`, which is `0` at `p = 0` and
`p = ∞` by Lean's conventions `ENNReal.toReal ∞ = 0` and `x / 0 = 0`, so at those two exponents
the factor is `1`. This is the `eLpNorm` counterpart of the lower Lebesgue integral law
`MeasureTheory.Measure.lintegral_comp_inv_smul`.

Normalizing by the inverse factor turns dilation into a linear isometric equivalence
`f ↦ r ^ (-n / p) • f (r⁻¹ • ·)` of `Lᵖ`, and these equivalences form an action of the positive
reals. They are linear over every normed field `𝕜` of scalars of the codomain that commute with
the real scalars, for instance `ℂ`-linear on complex-valued functions, and their underlying maps do
not depend on the choice of `𝕜`. They describe the dilations
of scale-invariant problems such as the sharp Sobolev inequality: dilating a homogeneous Sobolev
function acts by the normalized dilation at exponent `p` on its gradient and at the
Sobolev-conjugate exponent `p⋆` on the function itself, so both the `Lᵖ` norm of the gradient and
the critical `L^{p⋆}` norm are invariant.

More generally, composing with a linear automorphism `e` multiplies the `Lᵖ` seminorm by
`|det e|^(-1 / p)`, and the `Lᵖ` seminorm on a preimage `e ⁻¹' s` by the same factor relative to
the `Lᵖ` seminorm on `s`, for any set `s`. The codomain only needs a continuous extended norm.

## Main declarations

* `TauCeti.parabolicDilation`: the spatial scaling `f(x) ↦ l • f(l • x)` of an `Lᵖ` field.

* `MeasureTheory.MemLp.tendsto_eLpNorm_inv_pow_finrank_smul_comp_inv_smul_atTop`: the
  mass-preserving broad dilations of an `Lᵖ` function tend to zero in `Lᵖ` for `1 < p < ∞`.
* `MeasureTheory.Measure.eLpNorm_comp_inv_smul`: `‖u (r⁻¹ • ·)‖_p = |r| ^ (n / p) * ‖u‖_p`, and
  `MeasureTheory.Measure.eLpNorm_comp_inv_smul_restrict_smul`, the same law for the `Lᵖ` seminorms
  on `r • s` and on `s`.
* `MeasureTheory.Measure.eLpNorm_rpow_smul_comp_inv_smul_restrict_ball`: the dilation law for
  `ε ^ a • u (ε⁻¹ • ·)` on balls centred at the origin, and
  `MeasureTheory.Measure.exists_eLpNorm_rpow_smul_comp_inv_smul_restrict_ball_mem_Icc`: for a
  continuous `u ∈ Lᵖ` with `u 0 ≠ 0`, these seminorms on `B(0, ρ)` are comparable to
  `ε ^ (a + n / p)` uniformly in `0 < ε ≤ ρ`.
* `MeasureTheory.Measure.dilateLp`: the normalized dilation of `Lᵖ`, and
  `MeasureTheory.Measure.eLpNorm_dilateLp`, its effect `r ^ (n / q - n / p)` on every `Lᵠ`
  seminorm.
* `ContinuousLinearMap.compLp_dilateLp`: the normalized dilation commutes with postcomposition by
  a real-linear map, for instance with the complexification of a real vector field, and
  `LinearIsometry.compLpₗᵢ_dilateLp` is the same fact for postcomposition by a real-linear
  isometry.
* `MeasureTheory.Measure.eLpNorm_smul_comp_inv_smul_sub`:
  `‖(κ r ^ a) • u (r⁻¹ • (· - x₀))‖_q = κ r ^ (a + n / q) * ‖u‖_q`, the scaling law of translated
  and rescaled profiles.
* `MeasureTheory.Measure.eLpNorm_comp_continuousLinearEquiv`:
  `‖u ∘ e‖_p = |det e|^(-1 / p) * ‖u‖_p`.
* `MeasureTheory.Measure.lpNorm_comp_continuousLinearEquiv`: the same identity for the real
  `Lᵖ` norm, and `MeasureTheory.Measure.lpNorm_comp_continuousLinearEquiv_two_sq`, its squared
  `L²` form `‖u ∘ e‖₂² = |det e|⁻¹ * ‖u‖₂²`.
* `MeasureTheory.Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage`: the same identity
  for the `Lᵖ` seminorms on `e ⁻¹' s` and on `s`.
* `MeasureTheory.Measure.eLpNorm_comp_smul_restrict_preimage`: the dilation case,
  `‖u (c • ·)‖_{Lᵖ((c • ·)⁻¹' s)} = |c| ^ (-n / p) * ‖u‖_{Lᵖ(s)}`.
* `MeasureTheory.MemLp.comp_continuousLinearEquiv`: so composing with `e` preserves `Lᵖ`, and
  `MeasureTheory.MemLp.comp_continuousLinearEquiv_restrict_preimage` carries `Lᵖ` on `s` to `Lᵖ`
  on `e ⁻¹' s`.
* `MeasureTheory.IntegrableOn.comp_smul_preimage`: dilating by `c ≠ 0` carries integrability on
  `s` to integrability on `(c • ·) ⁻¹' s`.
* `MeasureTheory.MemLp.restrict_Ici_comp_mul`: the dilation `f(c ·)`, for `c > 0`, of a function
  in `Lᵖ` on `[0, ∞)` is again in `Lᵖ` on `[0, ∞)`.
-/

public section

namespace MeasureTheory.Measure

open Module
open scoped ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {G : Type*} [TopologicalSpace G] [ContinuousENorm G]

/-- **Dilation scaling of the `Lᵖ` seminorm on a set:**
`‖u (r⁻¹ • ·)‖_{Lᵖ(r • s)} = |r| ^ (n / p) * ‖u‖_{Lᵖ(s)}` for `r ≠ 0`, where `n` is the dimension
of the ambient space. The set `s` need not be measurable. The exponent `n / p` is `n / p.toReal`,
which is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_inv_smul_restrict_smul (u : E → G) {r : ℝ} (hr : r ≠ 0) (p : ℝ≥0∞)
    (s : Set E) :
    eLpNorm (fun x => u (r⁻¹ • x)) p (μ.restrict (r • s)) =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm u p (μ.restrict s) := by
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr
  have he := measurableEmbedding_const_smul₀ (α := E) hr'
  rw [← Function.comp_def, ← Set.preimage_smul_inv₀ hr, ← he.eLpNorm_map_measure, ← he.restrict_map,
    map_addHaar_smul μ hr', restrict_smul, eLpNorm_smul_measure_of_ne_zero (by positivity),
    smul_eq_mul]
  congr 1
  -- The measure factor is `|(r⁻¹ ^ n)⁻¹| = |r| ^ n`, raised to the power `1 / p`.
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  simp [div_eq_mul_inv, Real.rpow_natCast_mul (abs_nonneg r)]

/-- **Dilation scaling of the `Lᵖ` seminorm:** `‖u (r⁻¹ • ·)‖_p = |r| ^ (n / p) * ‖u‖_p` for
`r ≠ 0`, where `n` is the dimension of the ambient space. The exponent `n / p` is `n / p.toReal`,
which is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_inv_smul (u : E → G) {r : ℝ} (hr : r ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (fun x => u (r⁻¹ • x)) p μ =
      ENNReal.ofReal (|r| ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm u p μ := by
  simpa [Set.smul_set_univ₀ hr] using eLpNorm_comp_inv_smul_restrict_smul μ u hr p Set.univ

/-- **Linear change of variables in the `Lᵖ` seminorm on a set:** composing with a linear
automorphism `e` multiplies the `Lᵖ` seminorm on `e ⁻¹' s`, against an additive Haar measure, by
`|det e|^(-1 / p)` relative to the `Lᵖ` seminorm of the function on `s`. The set `s` need not be
measurable. -/
theorem eLpNorm_comp_continuousLinearEquiv_restrict_preimage
    (u : E → G) (e : E ≃L[ℝ] E) (p : ℝ≥0∞) {s : Set E} :
    eLpNorm (u ∘ e) p (μ.restrict (e ⁻¹' s)) =
      ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal *
        eLpNorm u p (μ.restrict s) := by
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hmap : map e μ = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • μ :=
    map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← he.eLpNorm_map_measure, ← he.restrict_map, hmap, restrict_smul,
    eLpNorm_smul_measure_of_ne_zero (by simpa using hdet), smul_eq_mul]

/-- **Linear change of variables in the `Lᵖ` seminorm:** composing with a linear automorphism `e`
multiplies the `Lᵖ` seminorm against an additive Haar measure by `|det e|^(-1 / p)`. The exponent
`1 / p` is `(1 / p).toReal`, which is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_continuousLinearEquiv (u : E → G) (e : E ≃L[ℝ] E) (p : ℝ≥0∞) :
    eLpNorm (u ∘ e) p μ = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal *
      eLpNorm u p μ := by
  simpa using eLpNorm_comp_continuousLinearEquiv_restrict_preimage μ u e p (s := Set.univ)

/-- **Linear change of variables in the real `Lᵖ` norm:** composing with a linear automorphism `e`
multiplies the `Lᵖ` norm against an additive Haar measure by `|det e|^(-1 / p)`. -/
theorem lpNorm_comp_continuousLinearEquiv {G' : Type*} [NormedAddCommGroup G'] (u : E → G')
    (e : E ≃L[ℝ] E) (p : ℝ≥0∞) :
    lpNorm (u ∘ e) p μ = |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal * lpNorm u p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_continuousLinearEquiv, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **Linear change of variables in the squared `L²` norm:** composing with a linear automorphism
`e` multiplies the squared `L²` norm against an additive Haar measure by `|det e|⁻¹`. -/
theorem lpNorm_comp_continuousLinearEquiv_two_sq {G' : Type*} [NormedAddCommGroup G']
    (u : E → G') (e : E ≃L[ℝ] E) :
    lpNorm (u ∘ e) 2 μ ^ 2 = |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| * lpNorm u 2 μ ^ 2 := by
  rw [lpNorm_comp_continuousLinearEquiv, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- **Dilation scaling of the `Lᵖ` seminorm on a set:** for `c ≠ 0` and any set `s`,
`‖u (c • ·)‖_{Lᵖ((c • ·)⁻¹' s)} = |c| ^ (-n / p) * ‖u‖_{Lᵖ(s)}`, where `n` is the dimension of the
ambient space. This is the dilation case of `eLpNorm_comp_continuousLinearEquiv_restrict_preimage`,
the restricted counterpart of `eLpNorm_comp_inv_smul`. The exponent `n / p` is `n / p.toReal`,
which is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_smul_restrict_preimage (u : E → G) {c : ℝ} (hc : c ≠ 0) (p : ℝ≥0∞)
    (s : Set E) :
    eLpNorm (fun x => u (c • x)) p (μ.restrict ((c • ·) ⁻¹' s)) =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ * eLpNorm u p (μ.restrict s) := by
  -- Scaling by `c` as a linear automorphism, whose determinant is `c ^ n`.
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he : ⇑e = (c • ·) := by ext; simp [e]
  have hlin : (e : E →ₗ[ℝ] E) = c • LinearMap.id := by ext; simp [e]
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) = c ^ finrank ℝ E := by
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  -- The Jacobian factor: `|c ^ n|⁻¹ ^ (1 / p) = (|c| ^ (n / p))⁻¹`.
  have hfac : ENNReal.ofReal |(c ^ finrank ℝ E)⁻¹| ^ (1 / p).toReal =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, abs_inv, abs_pow,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
    simp [div_eq_mul_inv]
  simpa only [Function.comp_def, he, hdet, hfac] using
    eLpNorm_comp_continuousLinearEquiv_restrict_preimage μ u e p (s := s)

variable {μ} in
/-- Precomposition with a linear automorphism `e` maps `Lᵖ` on a set `s` to `Lᵖ` on `e ⁻¹' s`, for
an additive Haar measure. -/
theorem _root_.MeasureTheory.MemLp.comp_continuousLinearEquiv_restrict_preimage {p : ℝ≥0∞}
    {u : E → G} {s : Set E} (hu : MemLp u p (μ.restrict s)) (e : E ≃L[ℝ] E) :
    MemLp (fun x ↦ u (e x)) p (μ.restrict (e ⁻¹' s)) := by
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hmap : map e μ = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • μ :=
    map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h : MemLp u p (map e (μ.restrict (e ⁻¹' s))) := by
    rw [← he.restrict_map, hmap, restrict_smul]
    exact hu.of_measure_le_smul ENNReal.ofReal_ne_top le_rfl
  exact (memLp_map_measure_iff h.aestronglyMeasurable he.measurable.aemeasurable).1 h

variable {μ} in
/-- Precomposition with a linear automorphism preserves `Lᵖ` for an additive Haar measure. -/
theorem _root_.MeasureTheory.MemLp.comp_continuousLinearEquiv {p : ℝ≥0∞} {u : E → G}
    (hu : MemLp u p μ) (e : E ≃L[ℝ] E) : MemLp (fun x ↦ u (e x)) p μ := by
  simpa using (hu.restrict Set.univ).comp_continuousLinearEquiv_restrict_preimage e

variable {μ} in
/-- Dilating the variable by `c ≠ 0` maps a function integrable on a set `s` to a function
integrable on the preimage `(c • ·) ⁻¹' s`, for an additive Haar measure. The set `s` need not be
measurable. This is the restricted counterpart of `MeasureTheory.Integrable.comp_smul`. -/
theorem _root_.MeasureTheory.IntegrableOn.comp_smul_preimage {u : E → G} {s : Set E}
    (hu : IntegrableOn u s μ) {c : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun x ↦ u (c • x)) ((c • ·) ⁻¹' s) μ :=
  memLp_one_iff_integrable.1 <|
    (memLp_one_iff_integrable.2 hu).comp_continuousLinearEquiv_restrict_preimage
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))

variable {μ} {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {r s : ℝ}

variable (𝕜 μ p) in
/-- **The normalized dilation of `Lᵖ`** by a factor `r > 0`, as a `𝕜`-linear isometric
equivalence: almost everywhere it sends `f` to `r ^ (-n / p) • f (r⁻¹ • ·)`, where `n` is the
dimension of `E` (`MeasureTheory.Measure.coeFn_dilateLp`), and its inverse is the dilation by
`r⁻¹` (`MeasureTheory.Measure.dilateLp_symm`). The exponent `n / p` is `n / p.toReal`, which is
`0` at `p = ∞`, where the dilation is plain precomposition. It is `𝕜`-linear because the real
normalizing factor `r ^ (-n / p)` commutes with the scalars `𝕜`, and its underlying map is the
same for every `𝕜` (`MeasureTheory.Measure.coe_dilateLp_eq_coe_dilateLp`). -/
noncomputable def dilateLp (r : ℝ) (hr : 0 < r) : Lp F p μ ≃ₗᵢ[𝕜] Lp F p μ :=
  let P : Lp F p μ ≃L[𝕜] Lp F p μ :=
    Lp.compEquivOfMapLeSmul 𝕜 (measurable_const_smul r⁻¹).aemeasurable ENNReal.ofReal_ne_top
      (map_addHaar_smul μ (inv_ne_zero hr.ne')).le (measurable_const_smul r).aemeasurable
      ENNReal.ofReal_ne_top (map_addHaar_smul μ hr.ne').le
      (fun x ↦ smul_inv_smul₀ hr.ne' x) (fun x ↦ inv_smul_smul₀ hr.ne' x)
  { (P.toLinearEquiv.trans (DistribMulAction.toLinearEquiv 𝕜 _
      (Units.mk0 _ (Real.rpow_pos_of_pos hr (-((finrank ℝ E : ℝ) / p.toReal))).ne'))) with
    norm_map' f := by
      have hae : (P f : E → F) =ᵐ[μ] fun x ↦ f (r⁻¹ • x) := by
        rw [Lp.compEquivOfMapLeSmul_apply]
        exact Lp.coeFn_compOfMapLeSmul _ _ _ f
      have hPf : ‖P f‖ = r ^ ((finrank ℝ E : ℝ) / p.toReal) * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_comp_inv_smul μ _ hr.ne',
          abs_of_pos hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        DistribMulAction.toLinearEquiv_apply, Units.smul_mk0, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _), hPf, ← mul_assoc,
        ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul] }

/-- The normalized dilation is almost everywhere `f ↦ r ^ (-n / p) • f (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp (hr : 0 < r) (f : Lp F p μ) :
    ⇑(dilateLp μ 𝕜 p r hr f) =ᵐ[μ]
      fun x ↦ r ^ (-((finrank ℝ E : ℝ) / p.toReal)) • f (r⁻¹ • x) := by
  -- The dilation is, by construction, the scalar multiple of the precomposition `g`.
  let g := Lp.compOfMapLeSmul 𝕜 (measurable_const_smul r⁻¹).aemeasurable ENNReal.ofReal_ne_top
    (map_addHaar_smul μ (inv_ne_zero hr.ne')).le f
  have h : dilateLp μ 𝕜 p r hr f = r ^ (-((finrank ℝ E : ℝ) / p.toReal)) • g := by
    simp only [dilateLp, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, Lp.compEquivOfMapLeSmul_apply,
      DistribMulAction.toLinearEquiv_apply, Units.smul_mk0, g]
  rw [h]
  filter_upwards [Lp.coeFn_smul (r ^ (-((finrank ℝ E : ℝ) / p.toReal))) g,
    Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) (measurable_const_smul r⁻¹).aemeasurable
      ENNReal.ofReal_ne_top
      (map_addHaar_smul μ (inv_ne_zero hr.ne')).le f] with x hx hy
  rw [hx, Pi.smul_apply, hy, Function.comp_apply]

variable (𝕜) in
/-- The normalized dilation does not depend on the field of scalars: its `𝕜`-linear and
`𝕜'`-linear versions have the same underlying map. For instance, the `ℂ`-linear dilation of
complex-valued functions is the `ℝ`-linear one. -/
theorem coe_dilateLp_eq_coe_dilateLp (𝕜' : Type*) [NormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass ℝ 𝕜' F] (hr : 0 < r) :
    ⇑(dilateLp (F := F) μ 𝕜 p r hr) = ⇑(dilateLp μ 𝕜' p r hr) := by
  ext1 f
  apply Lp.ext
  filter_upwards [coeFn_dilateLp (𝕜 := 𝕜) hr f, coeFn_dilateLp (𝕜 := 𝕜') hr f] with x hx hy
  rw [hx, hy]

/-- The normalized dilation of a class with representative `g` is almost everywhere
`r ^ (-n / p) • g (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp_of_ae_eq (hr : 0 < r) {f : Lp F p μ} {g : E → F} (hf : f =ᵐ[μ] g) :
    ⇑(dilateLp μ 𝕜 p r hr f) =ᵐ[μ]
      fun x ↦ r ^ (-((finrank ℝ E : ℝ) / p.toReal)) • g (r⁻¹ • x) := by
  filter_upwards [coeFn_dilateLp (𝕜 := 𝕜) hr f,
    (quasiMeasurePreserving_smul μ (inv_ne_zero hr.ne')).ae_eq_comp hf] with x hx hy
  simp only [Function.comp_apply] at hy
  rw [hx, hy]

/-- At `p = ∞` the normalized dilation carries no weight: it is almost everywhere the plain
precomposition `f (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp_top (hr : 0 < r) (f : Lp F ∞ μ) :
    ⇑(dilateLp μ 𝕜 ∞ r hr f) =ᵐ[μ] fun x ↦ f (r⁻¹ • x) := by
  simpa using coeFn_dilateLp (𝕜 := 𝕜) hr f

/-- At `p = ∞` the normalized dilation of a class with representative `g` is almost everywhere
`g (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp_top_of_ae_eq (hr : 0 < r) {f : Lp F ∞ μ} {g : E → F} (hf : f =ᵐ[μ] g) :
    ⇑(dilateLp μ 𝕜 ∞ r hr f) =ᵐ[μ] fun x ↦ g (r⁻¹ • x) := by
  simpa using coeFn_dilateLp_of_ae_eq (𝕜 := 𝕜) hr hf

variable (μ) in
/-- **`Lᵠ` seminorm of a dilate with an arbitrary normalization:**
`‖r ^ (-a) • u (r⁻¹ • ·)‖_q = r ^ (n / q - a) * ‖u‖_q` for `r > 0`. The exponent `n / q` is
`n / q.toReal`, which is `0` at `q = 0` and `q = ∞`. -/
theorem eLpNorm_rpow_neg_smul_comp_inv_smul (u : E → F) (hr : 0 < r) (a : ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ r ^ (-a) • u (r⁻¹ • x)) q μ =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - a)) * eLpNorm u q μ := by
  have h : (fun x ↦ r ^ (-a) • u (r⁻¹ • x)) = r ^ (-a) • fun x ↦ u (r⁻¹ • x) := rfl
  rw [h, eLpNorm_const_smul, eLpNorm_comp_inv_smul μ u hr.ne', ← mul_assoc, abs_of_pos hr,
    Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
    neg_add_eq_sub]

omit [Fact (1 ≤ p)] in
/-- The mass-preserving broad dilations of an `Lᵖ` function tend to zero in `Lᵖ`, for
`1 < p < ∞`, on a nonzero finite-dimensional real space. -/
theorem _root_.MeasureTheory.MemLp.tendsto_eLpNorm_inv_pow_finrank_smul_comp_inv_smul_atTop
    [Nontrivial E] {u : E → F} (hu : MemLp u p μ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    Filter.Tendsto (fun r : ℝ ↦
      eLpNorm (fun x ↦ (r ^ finrank ℝ E)⁻¹ • u (r⁻¹ • x)) p μ)
      Filter.atTop (nhds 0) := by
  have hp' : 1 < p.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  have hneg : (finrank ℝ E : ℝ) / p.toReal - finrank ℝ E < 0 := by
    have := (div_lt_self hd hp')
    linarith
  have hlim := _root_.tendsto_rpow_neg_atTop (neg_pos.2 hneg)
  simp only [neg_neg] at hlim
  have h := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp hlim)
    (Or.inr hu.eLpNorm_ne_top)
  simp only [ENNReal.ofReal_zero, zero_mul] at h
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [Function.comp_apply]
  rw [← Measure.eLpNorm_rpow_neg_smul_comp_inv_smul μ u hr (finrank ℝ E) p]
  congr 2
  rw [Real.rpow_neg hr.le, Real.rpow_natCast]

variable (μ) in
/-- **`Lᵠ` seminorm of a translated dilate:**
`‖(κ r ^ a) • u (r⁻¹ • (· - x₀))‖_q = κ r ^ (a + n / q) * ‖u‖_q` for `κ ≥ 0` and `r > 0`. The
exponent `n / q` is `n / q.toReal`, which is `0` at `q = 0` and `q = ∞`. -/
theorem eLpNorm_smul_comp_inv_smul_sub (u : E → F) {κ : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (a : ℝ)
    (x₀ : E) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ (κ * r ^ a) • u (r⁻¹ • (x - x₀))) q μ =
      ENNReal.ofReal (κ * r ^ (a + (finrank ℝ E : ℝ) / q.toReal)) * eLpNorm u q μ := by
  have hfun : (fun x ↦ (κ * r ^ a) • u (r⁻¹ • (x - x₀))) =
      κ • ((fun z ↦ r ^ (-(-a)) • u (r⁻¹ • z)) ∘ (· - x₀)) := by
    ext x
    rw [Pi.smul_apply, Function.comp_apply, neg_neg, mul_smul]
  rw [hfun, eLpNorm_const_smul, ← (measurableEmbedding_subRight x₀).eLpNorm_map_measure,
    (measurePreserving_sub_right μ x₀).map_eq, eLpNorm_rpow_neg_smul_comp_inv_smul μ u hr,
    Real.eNorm_eq_ofReal hκ, ← mul_assoc, ← ENNReal.ofReal_mul hκ]
  ring_nf

variable (μ) in
/-- **Dilation scaling of the `Lᵠ` seminorm on a ball:**
`‖ε ^ a • u (ε⁻¹ • ·)‖_{Lᵠ(B(0, ρ))} = ε ^ (a + n / q) * ‖u‖_{Lᵠ(B(0, ρ / ε))}` for `ε > 0`. The
exponent `n / q` is `n / q.toReal`, which is `0` at `q = 0` and `q = ∞`. -/
theorem eLpNorm_rpow_smul_comp_inv_smul_restrict_ball (u : E → F) {ε : ℝ} (hε : 0 < ε) (a ρ : ℝ)
    (q : ℝ≥0∞) :
    eLpNorm (ε ^ a • fun x ↦ u (ε⁻¹ • x)) q (μ.restrict (Metric.ball 0 ρ)) =
      ENNReal.ofReal (ε ^ (a + (finrank ℝ E : ℝ) / q.toReal)) *
        eLpNorm u q (μ.restrict (Metric.ball 0 (ρ / ε))) := by
  have hball : ε • Metric.ball (0 : E) (ρ / ε) = Metric.ball 0 ρ := by
    rw [smul_ball hε.ne', smul_zero, Real.norm_of_nonneg hε.le, mul_div_cancel₀ _ hε.ne']
  have hscalar : ‖ε ^ a‖ₑ * ENNReal.ofReal (|ε| ^ ((finrank ℝ E : ℝ) / q.toReal)) =
      ENNReal.ofReal (ε ^ (a + (finrank ℝ E : ℝ) / q.toReal)) := by
    rw [abs_of_pos hε, Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add hε]
  rw [eLpNorm_const_smul, ← hball, eLpNorm_comp_inv_smul_restrict_smul μ u hε.ne', ← mul_assoc,
    hscalar]

/-- **Two-sided scaling of dilates on balls.** If `u` is continuous with `u 0 ≠ 0` and lies in
`Lᵠ` for some `q ≠ 0`, then the `Lᵠ` seminorms of its dilates `ε ^ a • u (ε⁻¹ • ·)` on `B(0, ρ)`
lie between `c ε ^ (a + n / q)` and `C ε ^ (a + n / q)` for all `0 < ε ≤ ρ`, with `c ≠ 0` and
`C ≠ ∞` independent of `ε` and `ρ`. -/
theorem exists_eLpNorm_rpow_smul_comp_inv_smul_restrict_ball_mem_Icc {u : E → F}
    (hu : Continuous u) (hu0 : u 0 ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) (huq : MemLp u q μ) (a : ℝ) :
    ∃ c C : ℝ≥0∞, c ≠ 0 ∧ C ≠ ∞ ∧ ∀ ⦃ε ρ : ℝ⦄, 0 < ε → ε ≤ ρ →
      eLpNorm (ε ^ a • fun x ↦ u (ε⁻¹ • x)) q (μ.restrict (Metric.ball 0 ρ)) ∈
        Set.Icc (c * ENNReal.ofReal (ε ^ (a + (finrank ℝ E : ℝ) / q.toReal)))
          (C * ENNReal.ofReal (ε ^ (a + (finrank ℝ E : ℝ) / q.toReal))) := by
  refine ⟨eLpNorm u q (μ.restrict (Metric.ball 0 1)), eLpNorm u q μ, fun h ↦ hu0 ?_,
    huq.eLpNorm_ne_top, fun ε ρ hε hερ ↦ ?_⟩
  · exact eqOn_open_of_ae_eq ((eLpNorm_eq_zero_iff hq).1 h) Metric.isOpen_ball
      hu.continuousOn continuousOn_const (Metric.mem_ball_self one_pos)
  rw [eLpNorm_rpow_smul_comp_inv_smul_restrict_ball μ u hε]
  constructor <;> rw [mul_comm]
  · gcongr _ * ?_
    exact eLpNorm_mono_measure u
      (restrict_mono (Metric.ball_subset_ball ((one_le_div hε).2 hερ)) le_rfl)
  · gcongr ?_ * _
    exact eLpNorm_mono_measure u restrict_le_self

/-- **`Lᵠ` seminorm of a normalized dilate:** the normalized dilation of `Lᵖ` by `r > 0`
multiplies every `Lᵠ` seminorm by `r ^ (n / q - n / p)`, so it preserves the `Lᵖ` norm. -/
theorem eLpNorm_dilateLp (hr : 0 < r) (f : Lp F p μ) (q : ℝ≥0∞) :
    eLpNorm (dilateLp μ 𝕜 p r hr f) q μ =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - finrank ℝ E / p.toReal)) *
        eLpNorm f q μ := by
  rw [eLpNorm_congr_ae (coeFn_dilateLp (𝕜 := 𝕜) hr f), eLpNorm_rpow_neg_smul_comp_inv_smul μ _ hr]

/-- The dilation by `1` is the identity. -/
@[simp]
theorem dilateLp_one (f : Lp F p μ) : dilateLp μ 𝕜 p 1 one_pos f = f := by
  apply Lp.ext
  filter_upwards [coeFn_dilateLp (𝕜 := 𝕜) one_pos f] with x hx
  simp [hx]

/-- Dilating by `r * s` is dilating by `s` and then by `r`. -/
theorem dilateLp_mul (hr : 0 < r) (hs : 0 < s) :
    dilateLp (F := F) μ 𝕜 p (r * s) (mul_pos hr hs) =
      (dilateLp μ 𝕜 p s hs).trans (dilateLp μ 𝕜 p r hr) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_dilateLp (𝕜 := 𝕜) (mul_pos hr hs) f,
    coeFn_dilateLp (𝕜 := 𝕜) hr (dilateLp μ 𝕜 p s hs f),
    (quasiMeasurePreserving_smul μ (inv_ne_zero hr.ne')).ae_eq_comp
      (coeFn_dilateLp (𝕜 := 𝕜) hs f)] with x hx hy hz
  simp only [Function.comp_apply] at hz
  rw [hx, LinearIsometryEquiv.trans_apply, hy, hz]
  simp only [smul_smul, Real.mul_rpow hr.le hs.le, mul_inv_rev]

/-- The inverse of the dilation by `r` is the dilation by `r⁻¹`. -/
@[simp]
theorem dilateLp_symm (hr : 0 < r) :
    (dilateLp (F := F) μ 𝕜 p r hr).symm = dilateLp μ 𝕜 p r⁻¹ (inv_pos.2 hr) := by
  refine LinearIsometryEquiv.ext fun f ↦ (dilateLp μ 𝕜 p r hr).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply, ← dilateLp_mul]
  simp only [mul_inv_cancel₀ hr.ne', dilateLp_one]

/-- **Dilation commutes with postcomposition by a real-linear map:**
`L ∘ (r ^ (-n / p) • f (r⁻¹ • ·)) = r ^ (-n / p) • (L ∘ f) (r⁻¹ • ·)`. -/
theorem _root_.ContinuousLinearMap.compLp_dilateLp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G] (L : F →L[ℝ] G) (hr : 0 < r)
    (f : Lp F p μ) : L.compLp (dilateLp μ 𝕜 p r hr f) = dilateLp μ 𝕜 p r hr (L.compLp f) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp (dilateLp μ 𝕜 p r hr f), coeFn_dilateLp (𝕜 := 𝕜) hr f,
    coeFn_dilateLp_of_ae_eq (𝕜 := 𝕜) hr (L.coeFn_compLp' f)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, L.map_smul]

/-- **Dilation commutes with postcomposition by a real-linear isometry:**
`L ∘ (r ^ (-n / p) • f (r⁻¹ • ·)) = r ^ (-n / p) • (L ∘ f) (r⁻¹ • ·)`. -/
theorem _root_.LinearIsometry.compLpₗᵢ_dilateLp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G] (L : F →ₗᵢ[ℝ] G) (hr : 0 < r)
    (f : Lp F p μ) :
    L.compLpₗᵢ p μ (dilateLp μ 𝕜 p r hr f) = dilateLp μ 𝕜 p r hr (L.compLpₗᵢ p μ f) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpₗᵢ (dilateLp μ 𝕜 p r hr f), coeFn_dilateLp (𝕜 := 𝕜) hr f,
    coeFn_dilateLp_of_ae_eq (𝕜 := 𝕜) hr (L.coeFn_compLpₗᵢ f)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, L.map_smul]

end MeasureTheory.Measure

namespace MeasureTheory

open scoped ENNReal

/-- Dilating the argument and multiplying by the inverse scale preserves `Lᵖ` and sends a
function supported almost everywhere in `|x| ≤ t / c` to one supported in `|x| ≤ t`. -/
theorem MemLp.memLp_scaled_density_and_ae_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    {t c : ℝ} (hc : 0 < c) {g : ℝ → F} (hg : MemLp g p)
    (h : ∀ᵐ ξ ∂volume, t < c * |ξ| → g ξ = 0) :
    let φ : ℝ → F := fun s ↦ c⁻¹ • g (c⁻¹ * s)
    MemLp φ p ∧ ∀ᵐ s ∂volume, t < |s| → φ s = 0 := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc.ne')
  have hd : MemLp (fun s : ℝ ↦ g (c⁻¹ * s)) p := by
    have h : MemLp g p (Measure.map (c⁻¹ * ·) volume) := by
      rw [Real.map_volume_mul_left (inv_ne_zero hc.ne')]
      exact hg.of_measure_le_smul ENNReal.ofReal_ne_top le_rfl
    exact (memLp_map_measure_iff h.aestronglyMeasurable (measurable_const_mul _).aemeasurable).1 h
  refine ⟨hd.const_smul (c⁻¹ : ℝ), ?_⟩
  filter_upwards [hq.ae h] with s hs hst
  have habs : c * |c⁻¹ * s| = |s| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hs' : t < c * |c⁻¹ * s| := by rwa [habs]
  simp only [smul_eq_mul] at hs
  simp only [hs hs', smul_zero]

/-- If `f` is in `Lᵖ` on `[0, ∞)` and `c > 0`, then so is the dilated function `f(c ·)`. -/
theorem MemLp.restrict_Ici_comp_mul {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    {p : ℝ≥0∞} {f : ℝ → G} (hf : MemLp f p (volume.restrict (Set.Ici 0))) {c : ℝ} (hc : 0 < c) :
    MemLp (fun u ↦ f (c * u)) p (volume.restrict (Set.Ici 0)) := by
  have hpre : ⇑(ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') : ℝ ≃L[ℝ] ℝ) ⁻¹' Set.Ici 0 =
      Set.Ici 0 := by
    ext u
    simp [mul_nonneg_iff_of_pos_left hc]
  have h := hf.comp_continuousLinearEquiv_restrict_preimage
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))
  rw [hpre] at h
  simpa using h

/-- A nonzero spatial dilation and scalar amplitude preserve the zero representative a.e. -/
theorem Lp.coeFn_zero_ae_eq_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {q : ℝ≥0∞}
    {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    ⇑(0 : Lp F q μ) =ᵐ[μ] fun x ↦
      c • (0 : Lp F q μ) (r • x) := by
  have h := Lp.coeFn_zero F q μ
  filter_upwards [h, (Measure.quasiMeasurePreserving_smul μ hr).ae_eq_comp h] with x hx hy
  dsimp only [Function.comp_apply] at hy
  simpa only [hy, smul_zero, Pi.zero_apply] using hx

end MeasureTheory

namespace TauCeti

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℝ}

variable (E F p) in
/-- Spatial scaling of an `Lᵖ` field, represented almost everywhere by `x ↦ l • f (l • x)`. -/
noncomputable def parabolicDilation (hl : 0 < l) :
    Lp F p (volume : Measure E) →L[ℝ] Lp F p (volume : Measure E) :=
  l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) •
    (volume.dilateLp (F := F) ℝ p l⁻¹ (inv_pos.mpr hl)).toLinearIsometry.toContinuousLinearMap

/-- The parabolic dilation is the normalized spatial isometry times its amplitude factor. -/
theorem parabolicDilation_apply (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    parabolicDilation E p F hl f = l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) •
      volume.dilateLp ℝ p l⁻¹ (inv_pos.mpr hl) f := by
  simp only [parabolicDilation, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]

/-- The spatial scaling formula also holds with any representative of the field. -/
theorem coeFn_parabolicDilation_of_ae_eq (hl : 0 < l)
    {f : Lp F p (volume : Measure E)} {g : E → F} (hf : f =ᵐ[volume] g) :
    ⇑(parabolicDilation E p F hl f) =ᵐ[volume] fun x ↦ l • g (l • x) := by
  let d := (Module.finrank ℝ E : ℝ) / p.toReal
  have hfac : l ^ (1 - d) * (l⁻¹) ^ (-d) = l := by
    simp [Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
  have h := Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (inv_pos.mpr hl) hf
  filter_upwards [Lp.coeFn_smul (l ^ (1 - d)) (volume.dilateLp ℝ p l⁻¹ (inv_pos.mpr hl) f),
    h] with x hx hy
  rw [parabolicDilation_apply]
  rw [hx, Pi.smul_apply, hy, smul_smul, inv_inv, hfac]

/-- Parabolic dilation rescales both the argument and the value almost everywhere. -/
theorem coeFn_parabolicDilation (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    ⇑(parabolicDilation E p F hl f) =ᵐ[volume] fun x ↦ l • f (l • x) :=
  coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (f : E → F))

/-- Unit parabolic dilation fixes every field. -/
@[simp] theorem parabolicDilation_one (f : Lp F p (volume : Measure E)) :
    parabolicDilation E p F one_pos f = f := by
  apply Lp.ext
  simpa only [one_smul] using coeFn_parabolicDilation one_pos f

/-- Dilating successively by two positive factors dilates by their product. -/
theorem parabolicDilation_mul {k : ℝ} (hl : 0 < l) (hk : 0 < k)
    (f : Lp F p (volume : Measure E)) :
    parabolicDilation E p F (mul_pos hl hk) f =
      parabolicDilation E p F hl (parabolicDilation E p F hk f) := by
  apply Lp.ext
  refine (coeFn_parabolicDilation (mul_pos hl hk) f).trans ?_
  simpa only [smul_smul, mul_comm k l] using
    (coeFn_parabolicDilation_of_ae_eq hl (coeFn_parabolicDilation hk f)).symm

/-- A reciprocal dilation undoes a positive dilation. -/
@[simp] theorem parabolicDilation_inv_apply (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    parabolicDilation E p F (inv_pos.mpr hl) (parabolicDilation E p F hl f) = f := by
  simpa only [inv_mul_cancel₀ hl.ne', parabolicDilation_one] using
    (parabolicDilation_mul (inv_pos.mpr hl) hl f).symm

/-- Dilating after the reciprocal dilation also recovers the original field. -/
@[simp] theorem parabolicDilation_apply_inv (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    parabolicDilation E p F hl (parabolicDilation E p F (inv_pos.mpr hl) f) = f := by
  simpa only [mul_inv_cancel₀ hl.ne', parabolicDilation_one] using
    (parabolicDilation_mul hl (inv_pos.mpr hl) f).symm

/-- The norm scales by the amplitude factor of parabolic dilation. -/
@[simp] theorem norm_parabolicDilation (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    ‖parabolicDilation E p F hl f‖ = l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) * ‖f‖ := by
  simp [parabolicDilation_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hl.le _)]

/-- At the critical exponent, parabolic dilation preserves the norm. -/
@[simp high] theorem norm_parabolicDilation_of_finrank_eq (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    ‖parabolicDilation E p F hl f‖ = ‖f‖ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    intro h
    have h' : Module.finrank ℝ E = 0 := by exact_mod_cast h
    simp [← hd, h'] at hp
  have hreal : p.toReal = (Module.finrank ℝ E : ℝ) := by simp [← hd]
  rw [norm_parabolicDilation, hreal, div_self hn]
  simp

/-- The auxiliary path with time weight `(1 - d/r)/2` transforms by an isometry. -/
theorem rpow_smul_parabolicDilation (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp F r (volume : Measure E)) :
    t ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) • parabolicDilation E r F hl f =
      volume.dilateLp ℝ r l⁻¹ (inv_pos.mpr hl)
        ((l ^ 2 * t) ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) • f) := by
  let a := 1 - (Module.finrank ℝ E : ℝ) / r.toReal
  have hpow : (l ^ 2) ^ (a / 2) = l ^ a := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl.le]
    congr 1
    push_cast
    ring
  rw [parabolicDilation_apply]
  rw [map_smul, smul_smul, Real.mul_rpow (sq_nonneg l) ht, hpow, mul_comm]

/-- Continuity of the scale-invariant weighted path transfers to the rescaled time interval. -/
theorem continuousOn_rpow_smul_parabolicDilation (hl : 0 < l) {T : ℝ}
    {u : ℝ → Lp F r (volume : Measure E)} :
    ContinuousOn (fun t ↦ t ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) • u t) (Icc 0 T) →
    ContinuousOn (fun t ↦ t ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) •
      parabolicDilation E r F hl (u (l ^ 2 * t)))
      (Icc 0 (T / l ^ 2)) := by
  intro hu
  have hmap : MapsTo (fun t : ℝ ↦ l ^ 2 * t) (Icc 0 (T / l ^ 2)) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg (sq_nonneg l) ht.1, by
      simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hl)).mp ht.2⟩
  exact (((volume.dilateLp (F := F) ℝ r l⁻¹ (inv_pos.mpr hl)).continuous.comp_continuousOn
    (hu.comp (by fun_prop) hmap))).congr fun t ht ↦
      rpow_smul_parabolicDilation hl ht.1 _

/-- Parabolic dilation commutes with the interval integral, including when the totalized
integral is zero because the integrand is nonintegrable. -/
theorem intervalIntegral_parabolicDilation [CompleteSpace F] (hl : 0 < l) (a b : ℝ)
    (f : ℝ → Lp F r (volume : Measure E)) :
    (∫ s in a..b, parabolicDilation E r F hl (f s)) =
      parabolicDilation E r F hl (∫ s in a..b, f s) := by
  let D := ((volume : Measure E).dilateLp (F := F) ℝ r l⁻¹ (inv_pos.mpr hl)).toLinearIsometry
  simp only [parabolicDilation_apply]
  rw [intervalIntegral.integral_smul]
  congr 1
  exact D.intervalIntegral_comp_comm f

end TauCeti
