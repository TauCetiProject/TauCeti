/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise products of `Lᵖ` functions on a product measure

For every exponent `p` and every continuous operation `op` with `‖op a b‖ ≤ C * ‖a‖ * ‖b‖`, such
as a bounded bilinear map or the multiplication of a nonunital seminormed ring, the function
`(x, y) ↦ op (f x) (g y)` built from two `Lᵖ` functions is `Lᵖ` for the product measure. The left
measure `μ` may be arbitrary. The statements also hold when the right measure `ν` is not
s-finite, but only trivially: Mathlib then defines `Measure.prod μ ν` to be the zero measure, so
`MeasureTheory.Lp.prodMul` and `MeasureTheory.Lp.prodMulL` are zero. They carry content for
s-finite `ν`.
`MeasureTheory.eLpNorm_op_fst_snd_le` bounds the seminorm for a.e.-strongly-measurable functions,
and `MeasureTheory.MemLp.op_fst_snd` gives membership; `MeasureTheory.eLpNorm_mul_prod_le` and
`MeasureTheory.MemLp.mul_prod` are the multiplicative cases. `MeasureTheory.Lp.prodMul` packages the
product as an `Lp` vector with its almost-everywhere representative and additive and scalar laws.
The norm is at most the product of the factor norms. For `1 ≤ p` and a normed algebra over a
nontrivially normed field whose scalars commute and associate with the multiplication,
`MeasureTheory.Lp.prodMulL` bundles this construction as a bounded bilinear map of norm at most one.

For s-finite measures and Hölder exponents `p` and `q` with `1 / p + 1 / q = 1`,
`MeasureTheory.Lp.integrable_mul_comp_swap` shows that `(x, y) ↦ K₁ (x, y) * K₂ (y, x)` is
integrable for `K₁ ∈ Lᵖ(μ ⊗ ν)` and `K₂ ∈ L^q(ν ⊗ μ)`.

The norm need only be submultiplicative. Scalars acting on the left factor must associate with the
multiplication, and scalars acting on the right factor must commute with it.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

variable {A α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

namespace MeasureTheory

section Op

variable {E F G : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F] [SeminormedAddGroup G]

/-- The `Lᵖ` seminorm of `(x, y) ↦ op (f x) (g y)` on a product measure is at most
`c * ‖f‖ₚ * ‖g‖ₚ` for a continuous operation `op` with `‖op a b‖ ≤ c * ‖a‖ * ‖b‖`, such as a
bounded bilinear map (with `c = ‖B‖₊`, by `ContinuousLinearMap.le_opNorm₂`). This holds for every
exponent and without finiteness assumptions on `μ`. When `ν` is not s-finite, `μ.prod ν` is the
zero measure and the left side vanishes. -/
theorem eLpNorm_op_fst_snd_le {op : E → F → G} (hop : Continuous op.uncurry) (c : ℝ≥0)
    (hop_norm : ∀ a b, ‖op a b‖ ≤ c * ‖a‖ * ‖b‖) {f : α → E} {g : β → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun z : α × β => op (f z.1) (g z.2)) p (μ.prod ν) ≤
      c * eLpNorm f p μ * eLpNorm g p ν := by
  have hmeas : AEStronglyMeasurable (fun z : α × β => op (f z.1) (g z.2)) (μ.prod ν) :=
    hop.comp_aestronglyMeasurable₂ hf.comp_fst hg.comp_snd
  have hmul (z : α × β) : ‖op (f z.1) (g z.2)‖ₑ ≤ c * ‖f z.1‖ₑ * ‖g z.2‖ₑ := by
    simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      NNReal.coe_mul, coe_nnNorm] using hop_norm (f z.1) (g z.2)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hmeas]
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hmeas, eLpNorm_exponent_top hf, eLpNorm_exponent_top hg]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        (ae_le_eLpNormEssSup (f := f)),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_le_eLpNormEssSup (f := g))] with z hz₁ hz₂
    exact (hmul z).trans (by gcongr)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hc : (c : ℝ≥0∞) = ((c : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
    rw [one_div, ENNReal.rpow_rpow_inv hr.ne']
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg, hc,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
  gcongr
  calc
    ∫⁻ z : α × β, ‖op (f z.1) (g z.2)‖ₑ ^ p.toReal ∂(μ.prod ν)
        ≤ ∫⁻ z : α × β, (c : ℝ≥0∞) ^ p.toReal * (‖f z.1‖ₑ ^ p.toReal * ‖g z.2‖ₑ ^ p.toReal)
          ∂(μ.prod ν) := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ← mul_assoc]
      exact ENNReal.rpow_le_rpow (hmul z) hr.le
    _ = (c : ℝ≥0∞) ^ p.toReal *
          ∫⁻ z : α × β, ‖f z.1‖ₑ ^ p.toReal * ‖g z.2‖ₑ ^ p.toReal ∂(μ.prod ν) :=
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.coe_ne_top)
    _ ≤ (c : ℝ≥0∞) ^ p.toReal * ∫⁻ x, ∫⁻ y, ‖f x‖ₑ ^ p.toReal * ‖g y‖ₑ ^ p.toReal ∂ν ∂μ := by
      gcongr
      exact lintegral_prod_le _
    _ = (c : ℝ≥0∞) ^ p.toReal * ((∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) * ∫⁻ y, ‖g y‖ₑ ^ p.toReal ∂ν) := by
      rw [lintegral_lintegral_mul (hf.eNorm.pow_const _) (hg.eNorm.pow_const _)]

/-- The function `(x, y) ↦ op (f x) (g y)` is `Lᵖ` for the product measure `μ ⊗ ν` when `f` is
`Lᵖ(μ)`, `g` is `Lᵖ(ν)`, and `op` is continuous with `‖op a b‖ ≤ C * ‖a‖ * ‖b‖` for some `C`,
such as a bounded bilinear map. This is the `Lᵖ` analogue of `Integrable.op_fst_snd`. -/
theorem MemLp.op_fst_snd {op : E → F → G} (hop : Continuous op.uncurry)
    (hop_norm : ∃ C, ∀ a b, ‖op a b‖ ≤ C * ‖a‖ * ‖b‖) {f : α → E} {g : β → F}
    (hf : MemLp f p μ) (hg : MemLp g p ν) :
    MemLp (fun z : α × β => op (f z.1) (g z.2)) p (μ.prod ν) := by
  obtain ⟨C, hC⟩ := hop_norm
  rw [memLp_iff]
  refine (eLpNorm_op_fst_snd_le hop C.toNNReal (fun a b => (hC a b).trans ?_)
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
      hg.eLpNorm_lt_top)
  gcongr
  exact C.le_coe_toNNReal

end Op

variable [NonUnitalSeminormedRing A]

/-- The `Lᵖ` seminorm of a product on a product measure is at most the product of the factor
seminorms, for every exponent and without finiteness assumptions on `μ`. When `ν` is not s-finite,
`μ.prod ν` is the zero measure and the left side vanishes. -/
theorem eLpNorm_mul_prod_le {f : α → A} {g : β → A}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun z : α × β => f z.1 * g z.2) p (μ.prod ν) ≤
      eLpNorm f p μ * eLpNorm g p ν := by
  simpa using eLpNorm_op_fst_snd_le continuous_mul 1
    (fun a b => by simpa only [NNReal.coe_one, one_mul] using norm_mul_le a b) hf hg

/-- The pointwise product `(x, y) ↦ f x * g y` of an `Lᵖ(μ)` and an `Lᵖ(ν)` function is `Lᵖ` for
the product measure `μ ⊗ ν`. -/
theorem MemLp.mul_prod {f : α → A} {g : β → A}
    (hf : MemLp f p μ) (hg : MemLp g p ν) :
    MemLp (fun z : α × β => f z.1 * g z.2) p (μ.prod ν) :=
  hf.op_fst_snd continuous_mul ⟨1, fun a b => by simpa only [one_mul] using norm_mul_le a b⟩ hg

end MeasureTheory

namespace MeasureTheory.Lp

section NonUnitalNormedRing

variable [NonUnitalNormedRing A]

/-- The pointwise product `(x, y) ↦ F x * G y` of `F : Lᵖ(μ)` and `G : Lᵖ(ν)`, as a vector of
`Lᵖ(μ ⊗ ν)`. When `ν` is not s-finite, `μ.prod ν` is the zero measure and this is the zero
vector. -/
noncomputable def prodMul (F : Lp A p μ) (G : Lp A p ν) :
    Lp A p (μ.prod ν) :=
  ((Lp.memLp F).mul_prod (Lp.memLp G)).toLp _

/-- The `Lp` representative of `prodMul F G` is the pointwise product of the representatives. -/
theorem coeFn_prodMul (F : Lp A p μ) (G : Lp A p ν) :
    ⇑(prodMul F G) =ᵐ[μ.prod ν] fun z : α × β => F z.1 * G z.2 :=
  MemLp.coeFn_toLp _

/-- The tensor norm is at most the product of the factor norms, for every exponent and without
finiteness assumptions on `μ`. When `ν` is not s-finite, the left side is zero. -/
theorem norm_prodMul_le (F : Lp A p μ) (G : Lp A p ν) : ‖prodMul F G‖ ≤ ‖F‖ * ‖G‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_prodMul F G)]
  have h := ENNReal.toReal_mono (by finiteness)
    (eLpNorm_mul_prod_le (Lp.aestronglyMeasurable F) (Lp.aestronglyMeasurable G))
  simpa only [ENNReal.toReal_mul, ← Lp.norm_def] using h

/-- The tensor is additive in its first argument. -/
@[simp]
theorem prodMul_add_left (F₁ F₂ : Lp A p μ) (G : Lp A p ν) :
    prodMul (F₁ + F₂) G = prodMul F₁ G + prodMul F₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul (F₁ + F₂) G, coeFn_prodMul F₁ G, coeFn_prodMul F₂ G,
    Lp.coeFn_add (prodMul F₁ G) (prodMul F₂ G),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_add F₁ F₂)] with q h h1 h2 hadd hf
  simp only [h, hadd, Pi.add_apply, h1, h2, hf, add_mul]

/-- The tensor is additive in its second argument. -/
@[simp]
theorem prodMul_add_right (F : Lp A p μ) (G₁ G₂ : Lp A p ν) :
    prodMul F (G₁ + G₂) = prodMul F G₁ + prodMul F G₂ := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul F (G₁ + G₂), coeFn_prodMul F G₁, coeFn_prodMul F G₂,
    Lp.coeFn_add (prodMul F G₁) (prodMul F G₂),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_add G₁ G₂)] with q h h1 h2 hadd hg
  simp only [h, hadd, Pi.add_apply, h1, h2, hg, mul_add]

/-- The tensor vanishes when its first argument does. -/
@[simp]
theorem prodMul_zero_left (G : Lp A p ν) :
    prodMul (0 : Lp A p μ) G = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul (0 : Lp A p μ) G, Lp.coeFn_zero A p (μ.prod ν),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_zero A p μ)] with q h hz hf
  simp only [h, hz, hf, Pi.zero_apply, zero_mul]

/-- The tensor vanishes when its second argument does. -/
@[simp]
theorem prodMul_zero_right (F : Lp A p μ) :
    prodMul F (0 : Lp A p ν) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul F (0 : Lp A p ν), Lp.coeFn_zero A p (μ.prod ν),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_zero A p ν)] with q h hz hg
  simp only [h, hz, hg, Pi.zero_apply, mul_zero]

section SMul

variable {R : Type*} [NormedRing R] [Module R A] [IsBoundedSMul R A]

/-- The tensor is homogeneous in its first argument, for scalars that associate with the
multiplication. -/
@[simp]
theorem prodMul_smul_left [IsScalarTower R A A] (c : R) (F : Lp A p μ) (G : Lp A p ν) :
    prodMul (c • F) G = c • prodMul F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul (c • F) G, coeFn_prodMul F G,
    Lp.coeFn_smul c (prodMul F G),
    (Measure.quasiMeasurePreserving_fst (β := β) (ν := ν)).tendsto_ae.eventually
      (Lp.coeFn_smul c F)] with q h h1 hsmul hf
  simp [h, hsmul, h1, hf, smul_mul_assoc]

/-- The tensor is homogeneous in its second argument, for scalars that commute with the
multiplication. -/
@[simp]
theorem prodMul_smul_right [SMulCommClass R A A] (c : R) (F : Lp A p μ) (G : Lp A p ν) :
    prodMul F (c • G) = c • prodMul F G := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_prodMul F (c • G), coeFn_prodMul F G,
    Lp.coeFn_smul c (prodMul F G),
    (Measure.quasiMeasurePreserving_snd (α := α) (μ := μ)).tendsto_ae.eventually
      (Lp.coeFn_smul c G)] with q h h1 hsmul hg
  simp [h, hsmul, h1, hg, mul_smul_comm]

end SMul

section Bilinear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A]
  [SMulCommClass 𝕜 A A] [Fact (1 ≤ p)]

variable (𝕜) in
/-- **The tensor as a bounded bilinear map.** `prodMulL 𝕜 F G = prodMul F G`, packaged so that
either operand can be fixed: `prodMulL 𝕜 F` fixes the left factor, `(prodMulL 𝕜).flip G` the
right. Its operator norm is at most `1`. The measure `μ` is arbitrary; when `ν` is not s-finite,
`μ.prod ν` is the zero measure and this map is zero. -/
noncomputable def prodMulL :
    Lp A p μ →L[𝕜] Lp A p ν →L[𝕜] Lp A p (μ.prod ν) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 prodMul
      (fun F₁ F₂ G => prodMul_add_left F₁ F₂ G)
      (fun c F G => prodMul_smul_left c F G)
      (fun F G₁ G₂ => prodMul_add_right F G₁ G₂)
      (fun c F G => prodMul_smul_right c F G))
    1 fun F G => by simpa using norm_prodMul_le F G

/-- Applying the bilinear tensor map gives the pointwise-product vector. -/
@[simp]
theorem prodMulL_apply (F : Lp A p μ) (G : Lp A p ν) :
    prodMulL 𝕜 F G = prodMul F G :=
  LinearMap.mkContinuous₂_apply _ _ _ _

/-- The bilinear tensor map has operator norm at most one. -/
theorem norm_prodMulL_le : ‖prodMulL 𝕜 (A := A) (p := p) (μ := μ) (ν := ν)‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

end Bilinear

section Swap

variable [SFinite μ] [SFinite ν] {q : ℝ≥0∞} [p.HolderTriple q 1]

/-- For Hölder exponents `p` and `q` with `1 / p + 1 / q = 1`, `K₁ ∈ Lᵖ(μ ⊗ ν)` and
`K₂ ∈ L^q(ν ⊗ μ)`, the function `(x, y) ↦ K₁ (x, y) * K₂ (y, x)` is integrable on `μ ⊗ ν`. -/
theorem integrable_mul_comp_swap (K₁ : Lp A p (μ.prod ν)) (K₂ : Lp A q (ν.prod μ)) :
    Integrable (fun z ↦ K₁ z * K₂ z.swap) (μ.prod ν) :=
  memLp_one_iff_integrable.1 <| (Lp.memLp K₁).of_bilin (· * ·) 1
    ((Lp.memLp K₂).comp_measurePreserving Measure.measurePreserving_swap) continuous_mul
    (.of_forall fun z => by simpa only [one_mul] using nnNorm_mul_le _ _)

end Swap

end NonUnitalNormedRing

end MeasureTheory.Lp
