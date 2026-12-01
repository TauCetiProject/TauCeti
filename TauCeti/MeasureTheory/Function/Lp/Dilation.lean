/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Topology.Algebra.Module.Determinant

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

More generally, composing with a linear automorphism `e` or an affine automorphism `x ↦ e x + b`
multiplies the `Lᵖ` seminorm by `|det e|⁻¹ ^ (1 / p).toReal`, and the `Lᵖ` seminorm on the
preimage of `s` by the same factor relative to the `Lᵖ` seminorm on `s`, for any set `s`. Here
`(1 / p).toReal` is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. The codomain only
needs a continuous extended norm.

## Main declarations

* `ContinuousLinearEquiv.abs_det_smulLeft_inv_rpow`: determinant power simplification for
  `ContinuousLinearEquiv.smulLeft`.
* `MeasureTheory.Measure.eLpNorm_comp_inv_smul`: `‖u (r⁻¹ • ·)‖_p = |r| ^ (n / p) * ‖u‖_p`, and
  `MeasureTheory.Measure.eLpNorm_comp_inv_smul_restrict_smul`, the same law for the `Lᵖ` seminorms
  on `r • s` and on `s`.
* `MeasureTheory.Measure.dilateLp`: the normalized dilation of `Lᵖ`, and
  `MeasureTheory.Measure.eLpNorm_dilateLp`, its effect `r ^ (n / q - n / p)` on every `Lᵠ`
  seminorm.
* `MeasureTheory.Measure.eLpNorm_comp_continuousLinearEquiv`,
  `MeasureTheory.Measure.eLpNorm_comp_continuousLinearEquiv_add`:
  `‖u ∘ e‖_p = |det e|⁻¹ ^ (1 / p).toReal * ‖u‖_p` and
  `‖u (e · + b)‖_p = |det e|⁻¹ ^ (1 / p).toReal * ‖u‖_p`.
* Two-space and single-space restricted affine `Lᵖ` seminorm identities on preimages (in
  `MeasureTheory.Measure`):
  `eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage_of_isAddHaarMeasure`,
  `eLpNorm_comp_continuousLinearEquiv_restrict_preimage`, and
  `eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage`.
* `MeasureTheory.Measure.eLpNorm_comp_smul_restrict_preimage`: the dilation case,
  `‖u (c • ·)‖_{Lᵖ((c • ·)⁻¹' s)} = |c| ^ (-n / p) * ‖u‖_{Lᵖ(s)}`.
* `MeasureTheory.MemLp.comp_continuousLinearEquiv`: so composing with `e` preserves `Lᵖ`, and
  `MeasureTheory.MemLp.comp_continuousLinearEquiv_restrict_preimage` carries `Lᵖ` on `s` to `Lᵖ`
  on `e ⁻¹' s`.
* `MeasureTheory.Lp.compContinuousLinearEquivAddRestrict`,
  `MeasureTheory.Lp.coeFn_compContinuousLinearEquivAddRestrict`,
  `MeasureTheory.Lp.compContinuousLinearEquivAddRestrict_eq_iff`,
  `MeasureTheory.Lp.compContinuousLinearEquivAddRestrict_refl_zero`,
  `MeasureTheory.Lp.compContinuousLinearEquivAddRestrict_comp`,
  `MeasureTheory.Lp.ofExponentLEL_compContinuousLinearEquivAddRestrict`,
  `MeasureTheory.Lp.norm_compContinuousLinearEquivAddRestrict_le`,
  `MeasureTheory.Lp.norm_compContinuousLinearEquivAddRestrict`: restricted additive Haar `Lᵖ`
  precomposition (for `1 ≤ p ≤ ∞`) along an invertible affine map `x ↦ B x + b`, its a.e.
  characterization, its identity and functoriality laws, its commutation with `ofExponentLEL`,
  its `MapsTo` norm bound, and its exact norm identity on preimages.
* `MeasureTheory.Lp.norm_le_mul_addHaarScalarFactor_rpow_of_ae_le`,
  `MeasureTheory.Lp.norm_le_mul_abs_det_inv_rpow_of_ae_le`: affine `Lᵖ` norm comparison for
  `MapsTo` pairs `(s, t)`.
* `MeasureTheory.Lp.norm_eq_mul_addHaarScalarFactor_rpow_of_ae_eq`,
  `MeasureTheory.Lp.norm_eq_mul_abs_det_inv_rpow_of_ae_eq`: exact affine `Lᵖ` norm identity on
  full affine preimages `s = (fun x ↦ B x + b) ⁻¹' t` of arbitrary target sets `t`.
-/

public section

namespace ContinuousLinearEquiv

open scoped ENNReal

/-- For `r ≠ 0`, `|det (smulLeft (Units.mk0 r hr))|⁻¹ ^ (1 / p).toReal` simplifies to
`|r|⁻¹ ^ (dim E / p.toReal)`. -/
theorem abs_det_smulLeft_inv_rpow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) (p : ℝ≥0∞) :
    |LinearMap.det ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) : E ≃L[ℝ] E) :
      E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal =
      |r|⁻¹ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) := by
  rw [ContinuousLinearEquiv.det_smulLeft, Units.val_mk0, abs_pow, ← inv_pow,
    ← Real.rpow_natCast |r|⁻¹, ← Real.rpow_mul (by positivity), one_div,
    ENNReal.toReal_inv, div_eq_mul_inv]

end ContinuousLinearEquiv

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

/-- **Two-space affine change of variables in the `Lᵖ` seminorm on a set:** composing with
`x ↦ B x + b`, for a continuous linear equivalence `B : E' ≃L[ℝ] F`, multiplies the `Lᵖ` seminorm
on `(fun x ↦ B x + b) ⁻¹' s` against `μ` by
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) ^ (1 / p).toReal` relative to the `Lᵖ`
seminorm on `s` against `ν`. The set `s` need not be measurable. The exponent `(1 / p).toReal` is
`0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage_of_isAddHaarMeasure
    {E' F G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E') [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    [TopologicalSpace G'] [ContinuousENorm G']
    (u : F → G') (B : E' ≃L[ℝ] F) (b : F) (p : ℝ≥0∞) {s : Set F} :
    eLpNorm (fun x ↦ u (B x + b)) p (μ.restrict ((fun x ↦ B x + b) ⁻¹' s)) =
      (addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) ^ (1 / p).toReal *
        eLpNorm u p (ν.restrict s) := by
  have : LocallyCompactSpace E' := B.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology E' := B.toHomeomorph.isInducing.secondCountableTopology
  have : (μ.map B).IsAddHaarMeasure := B.isAddHaarMeasure_map μ
  have hC₀ : (addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map B) ν).ne'
  have he : MeasurableEmbedding (fun x ↦ B x + b) :=
    (B.toHomeomorph.trans (Homeomorph.addRight b)).measurableEmbedding
  have hcomp := (he.eLpNorm_map_measure (g := u) (p := p)
    (μ := μ.restrict ((fun x ↦ B x + b) ⁻¹' s))).symm
  rw [map_restrict_preimage_continuousLinearEquiv_add_eq_smul_restrict μ ν B b s,
    eLpNorm_smul_measure_of_ne_zero hC₀, smul_eq_mul] at hcomp
  simpa only [Function.comp_def] using hcomp

/-- **Affine change of variables in the `Lᵖ` seminorm on a set:** composing with `x ↦ e x + b`,
for a linear automorphism `e`, multiplies the `Lᵖ` seminorm on `(fun x ↦ e x + b) ⁻¹' s` by
`|det e|⁻¹ ^ (1 / p).toReal` relative to the `Lᵖ` seminorm on `s`. The set `s` need not be
measurable. The exponent `(1 / p).toReal` is `0` at `p = 0` and `p = ∞`, where the factor is thus
`1`. -/
theorem eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage
    (u : E → G) (e : E ≃L[ℝ] E) (b : E) (p : ℝ≥0∞) {s : Set E} :
    eLpNorm (fun x ↦ u (e x + b)) p (μ.restrict ((fun x ↦ e x + b) ⁻¹' s)) =
      ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal *
        eLpNorm u p (μ.restrict s) := by
  rw [eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage_of_isAddHaarMeasure μ μ u e b p,
    ← ENNReal.ofReal_coe_nnreal, addHaarScalarFactor_map_continuousLinearEquiv μ e, abs_inv]

/-- **Affine change of variables in the `Lᵖ` seminorm:** composing with `x ↦ e x + b`, for a
linear automorphism `e`, multiplies the `Lᵖ` seminorm against an additive Haar measure by
`|det e|⁻¹ ^ (1 / p).toReal`. The exponent `(1 / p).toReal` is `0` at `p = 0` and `p = ∞`, where
the factor is thus `1`. -/
theorem eLpNorm_comp_continuousLinearEquiv_add (u : E → G) (e : E ≃L[ℝ] E) (b : E) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ u (e x + b)) p μ =
      ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal * eLpNorm u p μ := by
  simpa using eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage μ u e b p (s := Set.univ)

/-- **Linear change of variables in the `Lᵖ` seminorm on a set:** composing with a linear
automorphism `e` multiplies the `Lᵖ` seminorm on `e ⁻¹' s`, against an additive Haar measure, by
`|det e|⁻¹ ^ (1 / p).toReal` relative to the `Lᵖ` seminorm of the function on `s`. The set `s` need
not be measurable. The exponent `(1 / p).toReal` is `0` at `p = 0` and `p = ∞`, where the factor is
thus `1`. -/
theorem eLpNorm_comp_continuousLinearEquiv_restrict_preimage
    (u : E → G) (e : E ≃L[ℝ] E) (p : ℝ≥0∞) {s : Set E} :
    eLpNorm (u ∘ e) p (μ.restrict (e ⁻¹' s)) =
      ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal *
        eLpNorm u p (μ.restrict s) := by
  simpa [Function.comp_def] using eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage μ u e 0 p

/-- **Linear change of variables in the `Lᵖ` seminorm:** composing with a linear automorphism `e`
multiplies the `Lᵖ` seminorm against an additive Haar measure by `|det e|⁻¹ ^ (1 / p).toReal`.
The exponent `(1 / p).toReal` is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_continuousLinearEquiv (u : E → G) (e : E ≃L[ℝ] E) (p : ℝ≥0∞) :
    eLpNorm (u ∘ e) p μ = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal *
      eLpNorm u p μ := by
  simpa using eLpNorm_comp_continuousLinearEquiv_restrict_preimage μ u e p (s := Set.univ)

/-- **Dilation scaling of the `Lᵖ` seminorm on a set:** for `c ≠ 0` and any set `s`,
`‖u (c • ·)‖_{Lᵖ((c • ·)⁻¹' s)} = |c| ^ (-n / p) * ‖u‖_{Lᵖ(s)}`, where `n` is the dimension of the
ambient space. This is the dilation case of `eLpNorm_comp_continuousLinearEquiv_restrict_preimage`,
the restricted counterpart of `eLpNorm_comp_inv_smul`. The exponent `n / p` is `n / p.toReal`,
which is `0` at `p = 0` and `p = ∞`, where the factor is thus `1`. -/
theorem eLpNorm_comp_smul_restrict_preimage (u : E → G) {c : ℝ} (hc : c ≠ 0) (p : ℝ≥0∞)
    (s : Set E) :
    eLpNorm (fun x => u (c • x)) p (μ.restrict ((c • ·) ⁻¹' s)) =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ * eLpNorm u p (μ.restrict s) := by
  -- Scaling by `c` as a linear automorphism.
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have he : ⇑e = (c • ·) := by ext; simp [e]
  have hfac : ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal))⁻¹ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, abs_inv,
      ContinuousLinearEquiv.abs_det_smulLeft_inv_rpow E hc p, Real.inv_rpow (abs_nonneg c)]
  simpa only [Function.comp_def, he, hfac] using
    eLpNorm_comp_continuousLinearEquiv_restrict_preimage μ u e p (s := s)

variable {μ} in
/-- Precomposition with a linear automorphism `e` maps `Lᵖ` on a set `s` to `Lᵖ` on `e ⁻¹' s`, for
an additive Haar measure. -/
theorem _root_.MeasureTheory.MemLp.comp_continuousLinearEquiv_restrict_preimage {p : ℝ≥0∞}
    {u : E → G} {s : Set E} (hu : MemLp u p (μ.restrict s)) (e : E ≃L[ℝ] E) :
    MemLp (fun x ↦ u (e x)) p (μ.restrict (e ⁻¹' s)) := by
  rw [memLp_iff, ← Function.comp_def, eLpNorm_comp_continuousLinearEquiv_restrict_preimage]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top) hu.eLpNorm_lt_top

variable {μ} in
/-- Precomposition with a linear automorphism preserves `Lᵖ` for an additive Haar measure. -/
theorem _root_.MeasureTheory.MemLp.comp_continuousLinearEquiv {p : ℝ≥0∞} {u : E → G}
    (hu : MemLp u p μ) (e : E ≃L[ℝ] E) : MemLp (fun x ↦ u (e x)) p μ := by
  simpa using (hu.restrict Set.univ).comp_continuousLinearEquiv_restrict_preimage e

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

end MeasureTheory.Measure

namespace MeasureTheory.Lp

open scoped ENNReal

/-- **Two-space affine `Lᵖ` norm comparison on `MapsTo` pairs.** If `f ∈ Lᵖ(μ.restrict s)` and
`g ∈ Lᵖ(ν.restrict t)` satisfy `‖f x‖ ≤ M * ‖g (B x + b)‖` for `μ.restrict s`-a.e. `x`, where
`x ↦ B x + b` maps `s` into `t` for `B : E' ≃L[ℝ] F` and `0 ≤ M`, then
`‖f‖ ≤ M * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖g‖` (where
`(1 / p).toReal = 0`, hence factor `1`, at `p = 0` and `p = ∞`). -/
theorem norm_le_mul_addHaarScalarFactor_rpow_of_ae_le {E' F G H : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E'} [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure]
    {p : ℝ≥0∞} {s : Set E'} {t : Set F} [NormedAddCommGroup G] [NormedAddCommGroup H]
    (f : Lp G p (μ.restrict s)) (B : E' ≃L[ℝ] F) (b : F)
    (hst : Set.MapsTo (fun x ↦ B x + b) s t) {g : Lp H p (ν.restrict t)} {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ M * ‖g (B x + b)‖) :
    ‖f‖ ≤ M * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖g‖ := by
  have he : eLpNorm f p (μ.restrict s) ≤ ENNReal.ofReal M *
      ((Measure.addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) ^ (1 / p).toReal *
        eLpNorm g p (ν.restrict t)) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hpt p).trans <|
      mul_le_mul_of_nonneg_left
        (eLpNorm_comp_le_of_map_le_smul
          (B.continuous.add (continuous_const (y := b))).measurable.aemeasurable
          (Measure.map_restrict_continuousLinearEquiv_add_le_smul_restrict μ ν B b hst) p)
        zero_le
  have hle := ENNReal.toReal_mono
    (Lp.mul_rpow_eLpNorm_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
      ENNReal.toReal_nonneg g) he
  rw [← Lp.norm_def, Lp.toReal_mul_rpow_eLpNorm, ENNReal.toReal_ofReal hM, ENNReal.coe_toReal]
    at hle
  exact hle

/-- **Two-space exact affine `Lᵖ` norm identity on preimages.** If `f ∈ Lᵖ(μ.restrict s)` and
`g ∈ Lᵖ(ν.restrict t)` satisfy `f =ᵐ c • g (B · + b)` on `s = (fun x ↦ B x + b) ⁻¹' t` for
`B : E' ≃L[ℝ] F` and scalar `c`, then
`‖f‖ = ‖c‖ * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖g‖` (where
`(1 / p).toReal = 0`, hence factor `1`, at `p = 0` and `p = ∞`). -/
theorem norm_eq_mul_addHaarScalarFactor_rpow_of_ae_eq {E' F G 𝕜 : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E'} [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure]
    {p : ℝ≥0∞} {s : Set E'} {t : Set F}
    [NormedAddCommGroup G] [NormedDivisionRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (f : Lp G p (μ.restrict s)) (B : E' ≃L[ℝ] F) (b : F)
    (hst : s = (fun x ↦ B x + b) ⁻¹' t) {g : Lp G p (ν.restrict t)} (c : 𝕜)
    (hpt : (f : E' → G) =ᵐ[μ.restrict s] fun x ↦ c • g (B x + b)) :
    ‖f‖ = ‖c‖ * (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖g‖ := by
  have hg : eLpNorm (fun x ↦ g (B x + b)) p (μ.restrict s) =
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) ^ (1 / p).toReal *
        eLpNorm g p (ν.restrict t) :=
    hst ▸ Measure.eLpNorm_comp_continuousLinearEquiv_add_restrict_preimage_of_isAddHaarMeasure
      μ ν g B b p
  have hsmul : (fun x ↦ c • g (B x + b)) = c • fun x ↦ g (B x + b) := rfl
  rw [Lp.norm_def, eLpNorm_congr_ae hpt, hsmul, eLpNorm_const_smul, hg,
    Lp.toReal_mul_rpow_eLpNorm, toReal_eNorm, ENNReal.coe_toReal]

/-- **Affine `Lᵖ` norm comparison on `MapsTo` pairs.** If `f ∈ Lᵖ(μ.restrict s)` and
`g ∈ Lᵖ(μ.restrict t)` satisfy `‖f x‖ ≤ M * ‖g (B x + b)‖` for `μ.restrict s`-a.e. `x`, where
`x ↦ B x + b` maps `s` into `t` for a linear automorphism `B : E ≃L[ℝ] E` and `0 ≤ M`, then
`‖f‖ ≤ M * |det B|⁻¹ ^ (1 / p).toReal * ‖g‖` (where `(1 / p).toReal = 0`, hence factor `1`, at
`p = 0` and `p = ∞`). -/
theorem norm_le_mul_abs_det_inv_rpow_of_ae_le {E G H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {s t : Set E}
    [NormedAddCommGroup G] [NormedAddCommGroup H]
    (f : Lp G p (μ.restrict s)) (B : E ≃L[ℝ] E) (b : E)
    (hst : Set.MapsTo (fun x ↦ B x + b) s t) {g : Lp H p (μ.restrict t)} {M : ℝ} (hM : 0 ≤ M)
    (hpt : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ M * ‖g (B x + b)‖) :
    ‖f‖ ≤ M * |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖g‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_le_mul_addHaarScalarFactor_rpow_of_ae_le (μ := μ) (ν := μ) f B b hst hM hpt

/-- **Exact affine `Lᵖ` norm identity on preimages.** If `f ∈ Lᵖ(μ.restrict s)` and
`g ∈ Lᵖ(μ.restrict t)` satisfy `f =ᵐ c • g (B · + b)` on `s = (fun x ↦ B x + b) ⁻¹' t` for a
linear automorphism `B : E ≃L[ℝ] E` and scalar `c`, then
`‖f‖ = ‖c‖ * |det B|⁻¹ ^ (1 / p).toReal * ‖g‖` (where `(1 / p).toReal = 0`, hence factor `1`, at
`p = 0` and `p = ∞`). -/
theorem norm_eq_mul_abs_det_inv_rpow_of_ae_eq {E G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} {s t : Set E}
    [NormedAddCommGroup G] [NormedDivisionRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (f : Lp G p (μ.restrict s)) (B : E ≃L[ℝ] E) (b : E)
    (hst : s = (fun x ↦ B x + b) ⁻¹' t) {g : Lp G p (μ.restrict t)} (c : 𝕜)
    (hpt : (f : E → G) =ᵐ[μ.restrict s] fun x ↦ c • g (B x + b)) :
    ‖f‖ = ‖c‖ * |LinearMap.det (B : E →ₗ[ℝ] E)|⁻¹ ^ (1 / p).toReal * ‖g‖ := by
  simpa only [Measure.addHaarScalarFactor_map_continuousLinearEquiv μ B] using
    norm_eq_mul_addHaarScalarFactor_rpow_of_ae_eq (μ := μ) (ν := μ) f B b hst c hpt

section Affine

variable {E' F G : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Affine precomposition on restricted `Lᵖ` spaces.** For `1 ≤ p ≤ ∞`, an invertible
continuous linear map `B : E' ≃L[ℝ] F`, translation `b : F`, target set `t`, and `s` mapped into
`t` by `x ↦ B x + b`, precomposition `f ↦ f (B · + b)` is a bounded `𝕜`-linear operator
`Lᵖ(ν.restrict t) →L[𝕜] Lᵖ(μ.restrict s)` for any additive Haar measures `μ` and `ν`, with no
measurability assumption on `s` or `t`. -/
noncomputable def compContinuousLinearEquivAddRestrict (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 G]
    (μ : Measure E') [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    {s : Set E'} {t : Set F} (B : E' ≃L[ℝ] F) (b : F)
    (hst : Set.MapsTo (fun x ↦ B x + b) s t) :
    Lp G p (ν.restrict t) →L[𝕜] Lp G p (μ.restrict s) :=
  compOfMapLeSmul 𝕜 (B.continuous.add (continuous_const (y := b))).measurable.aemeasurable
    (ENNReal.coe_ne_top (r := Measure.addHaarScalarFactor (μ.map B) ν))
    (Measure.map_restrict_continuousLinearEquiv_add_le_smul_restrict μ ν B b hst)

/-- Precomposing an `Lᵖ` function on `ν.restrict t` with `x ↦ B x + b` agrees almost everywhere
on `μ.restrict s` with `x ↦ f (B x + b)`. -/
theorem coeFn_compContinuousLinearEquivAddRestrict {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G]
    {μ : Measure E'} [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure]
    {s : Set E'} {t : Set F} (f : Lp G p (ν.restrict t)) (B : E' ≃L[ℝ] F) (b : F)
    (hst : Set.MapsTo (fun x ↦ B x + b) s t) :
    compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst f =ᵐ[μ.restrict s]
      fun x ↦ f (B x + b) :=
  coeFn_compOfMapLeSmul _ _ _ f

/-- An element `g ∈ Lᵖ(μ.restrict s)` equals `compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst f`
if and only if `g` agrees almost everywhere on `μ.restrict s` with `x ↦ f (B x + b)`. -/
theorem compContinuousLinearEquivAddRestrict_eq_iff {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 G] {μ : Measure E'} [μ.IsAddHaarMeasure] {ν : Measure F}
    [ν.IsAddHaarMeasure] {s : Set E'} {t : Set F} (f : Lp G p (ν.restrict t))
    (B : E' ≃L[ℝ] F) (b : F) (hst : Set.MapsTo (fun x ↦ B x + b) s t)
    (g : Lp G p (μ.restrict s)) :
    compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst f = g ↔
      (g : E' → G) =ᵐ[μ.restrict s] fun x ↦ f (B x + b) :=
  ⟨fun h ↦ h ▸ coeFn_compContinuousLinearEquivAddRestrict (𝕜 := 𝕜) f B b hst,
    fun h ↦ Lp.ext ((coeFn_compContinuousLinearEquivAddRestrict (𝕜 := 𝕜) f B b hst).trans h.symm)⟩

/-- **Norm bound for restricted affine `Lᵖ` precomposition under `MapsTo`.** When
`x ↦ B x + b` maps `s` into `t`, `‖compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst f‖` is
bounded by `(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖f‖` (where
`(1 / p).toReal = 0`, hence factor `1`, at `p = ∞`). -/
theorem norm_compContinuousLinearEquivAddRestrict_le {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 G] {μ : Measure E'} [μ.IsAddHaarMeasure] {ν : Measure F}
    [ν.IsAddHaarMeasure] {s : Set E'} {t : Set F} (f : Lp G p (ν.restrict t))
    (B : E' ≃L[ℝ] F) (b : F) (hst : Set.MapsTo (fun x ↦ B x + b) s t) :
    ‖compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst f‖ ≤
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖f‖ := by
  rw [compContinuousLinearEquivAddRestrict]
  simpa only [← ENNReal.toReal_rpow, ENNReal.coe_toReal] using
    norm_compOfMapLeSmul_le (𝕜 := 𝕜)
      (B.continuous.add (continuous_const (y := b))).measurable.aemeasurable
      (ENNReal.coe_ne_top (r := Measure.addHaarScalarFactor (μ.map B) ν))
      (Measure.map_restrict_continuousLinearEquiv_add_le_smul_restrict μ ν B b hst) f

/-- **Exact norm identity for restricted affine `Lᵖ` precomposition on preimages.** When
`s = (fun x ↦ B x + b) ⁻¹' t`, `compContinuousLinearEquivAddRestrict` scales the `Lᵖ` norm by
`(Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal` (where `(1 / p).toReal = 0`,
hence factor `1`, at `p = ∞`). -/
theorem norm_compContinuousLinearEquivAddRestrict {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G]
    {μ : Measure E'} [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure]
    {s : Set E'} {t : Set F} (f : Lp G p (ν.restrict t)) (B : E' ≃L[ℝ] F) (b : F)
    (hs : s = (fun x ↦ B x + b) ⁻¹' t) :
    ‖compContinuousLinearEquivAddRestrict 𝕜 μ ν B b (hs ▸ Set.mapsTo_preimage _ _) f‖ =
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ) ^ (1 / p).toReal * ‖f‖ := by
  have : LocallyCompactSpace E' := B.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology E' := B.toHomeomorph.isInducing.secondCountableTopology
  have : (μ.map B).IsAddHaarMeasure := B.isAddHaarMeasure_map μ
  have hC₀ : (Measure.addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map B) ν).ne'
  have hmap : (μ.restrict s).map (fun x ↦ B x + b) =
      (Measure.addHaarScalarFactor (μ.map B) ν : ℝ≥0∞) • ν.restrict t :=
    hs ▸ Measure.map_restrict_preimage_continuousLinearEquiv_add_eq_smul_restrict μ ν B b t
  rw [compContinuousLinearEquivAddRestrict]
  simpa only [← ENNReal.toReal_rpow, ENNReal.coe_toReal] using
    norm_compOfMapLeSmul (𝕜 := 𝕜)
      (B.continuous.add (continuous_const (y := b))).measurable.aemeasurable hC₀
      ENNReal.coe_ne_top hmap f

/-- Precomposing with the identity affine map `x ↦ x + 0` is the identity operator on
`Lᵖ(ν.restrict t)`. -/
@[simp]
theorem compContinuousLinearEquivAddRestrict_refl_zero (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 G] (ν : Measure F) [ν.IsAddHaarMeasure] {t : Set F}
    (ht : Set.MapsTo (fun x : F ↦ ContinuousLinearEquiv.refl ℝ F x + 0) t t) :
    compContinuousLinearEquivAddRestrict (G := G) (p := p) 𝕜 ν ν
        (ContinuousLinearEquiv.refl ℝ F) 0 ht =
      ContinuousLinearMap.id 𝕜 (Lp G p (ν.restrict t)) :=
  ContinuousLinearMap.ext fun f ↦
    (compContinuousLinearEquivAddRestrict_eq_iff (𝕜 := 𝕜) f _ 0 ht f).2 <|
      ae_of_all _ fun x ↦ by simp

/-- **Contravariant functoriality.** Precomposing with `y ↦ B₂ y + b₂` and then with
`x ↦ B₁ x + b₁` equals precomposing with `x ↦ (B₁.trans B₂) x + (B₂ b₁ + b₂)`. -/
theorem compContinuousLinearEquivAddRestrict_comp {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 G]
    (μ : Measure E') [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (ρ : Measure H) [ρ.IsAddHaarMeasure] {s : Set E'} {t : Set F} {u : Set H}
    (B₁ : E' ≃L[ℝ] F) (b₁ : F) (hst : Set.MapsTo (fun x ↦ B₁ x + b₁) s t)
    (B₂ : F ≃L[ℝ] H) (b₂ : H) (htu : Set.MapsTo (fun y ↦ B₂ y + b₂) t u) :
    (compContinuousLinearEquivAddRestrict (G := G) (p := p) 𝕜 μ ν B₁ b₁ hst).comp
        (compContinuousLinearEquivAddRestrict (G := G) (p := p) 𝕜 ν ρ B₂ b₂ htu) =
      compContinuousLinearEquivAddRestrict (G := G) (p := p) 𝕜 μ ρ (B₁.trans B₂) (B₂ b₁ + b₂)
        (by exact B₁.toLinearEquiv.mapsTo_trans_add b₁ hst B₂.toLinearEquiv b₂ htu) := by
  ext1 f
  symm
  refine (compContinuousLinearEquivAddRestrict_eq_iff (𝕜 := 𝕜) f (B₁.trans B₂) (B₂ b₁ + b₂)
    _ _).2 ?_
  have hqmp := Measure.quasiMeasurePreserving_continuousLinearEquiv_add_restrict μ ν B₁ b₁ hst
  filter_upwards
    [coeFn_compContinuousLinearEquivAddRestrict (𝕜 := 𝕜)
      (compContinuousLinearEquivAddRestrict 𝕜 ν ρ B₂ b₂ htu f) B₁ b₁ hst,
    hqmp.ae (coeFn_compContinuousLinearEquivAddRestrict (𝕜 := 𝕜) f B₂ b₂ htu)] with x h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, h2]
  exact congrArg f (B₁.toLinearEquiv.trans_add_apply b₁ B₂.toLinearEquiv b₂ x).symm

/-- On finite-measure domains, lowering the integrability exponent commutes with restricted affine
`Lᵖ` precomposition. -/
theorem ofExponentLEL_compContinuousLinearEquivAddRestrict {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 G]
    (μ : Measure E') [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    {s : Set E'} {t : Set F} [IsFiniteMeasure (μ.restrict s)] [IsFiniteMeasure (ν.restrict t)]
    (B : E' ≃L[ℝ] F) (b : F) (hst : Set.MapsTo (fun x ↦ B x + b) s t)
    (hpq : p ≤ q) (f : Lp G q (ν.restrict t)) :
    ofExponentLEL 𝕜 G hpq (compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst f) =
      compContinuousLinearEquivAddRestrict 𝕜 μ ν B b hst (ofExponentLEL 𝕜 G hpq f) := by
  refine ((compContinuousLinearEquivAddRestrict_eq_iff (𝕜 := 𝕜) _ B b hst _).2 ?_).symm
  filter_upwards [coeFn_compContinuousLinearEquivAddRestrict (𝕜 := 𝕜) f B b hst] with x hx
  rw [coeFn_ofExponentLEL, hx, coeFn_ofExponentLEL]

end Affine

end MeasureTheory.Lp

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
    have hnorm : eLpNorm (fun s : ℝ ↦ g (c⁻¹ • s)) p volume < ∞ := by
      rw [Measure.eLpNorm_comp_inv_smul volume g hc.ne' p]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top
    exact memLp_iff.mpr (by simpa only [smul_eq_mul] using hnorm)
  refine ⟨hd.const_smul (c⁻¹ : ℝ), ?_⟩
  filter_upwards [hq.ae h] with s hs hst
  have habs : c * |c⁻¹ * s| = |s| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hs' : t < c * |c⁻¹ * s| := by rwa [habs]
  simp only [smul_eq_mul] at hs
  simp only [hs hs', smul_zero]

end MeasureTheory
