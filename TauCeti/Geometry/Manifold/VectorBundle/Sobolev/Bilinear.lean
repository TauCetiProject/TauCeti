/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.Normed.Operator.Restrict
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionChartData.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bounded bilinear maps of Sobolev sections from pointwise products

Let `C₁`, `C₂` and `C₃` be chart data (`TauCeti.SectionChartData`) over the same space `E`, with
model fibres `F₁`, `F₂` and `F₃`, and let `b : F₁ →L[ℝ] F₂ →L[ℝ] F₃` be continuous bilinear. Suppose
that for all Sobolev sections `x` of `C₁` and `y` of `C₂` some Sobolev section of `C₃` has, in every
chart, chart data equal almost everywhere to the pointwise product `b (x t) (y t)` of the chart data
of `x` and `y`. Then this product is a bounded bilinear map
(`TauCeti.SectionChartData.bilinOfAeEq`).

No norm estimate is needed: when the Sobolev spaces are complete, continuity in each variable
follows from the closed graph theorem, because convergence of Sobolev sections gives almost
everywhere convergence of their chart data along a subsequence
(`TauCeti.SectionChartData.chartValueL_ae_eq_of_tendsto`). So the analytic content of a
multiplication theorem for Sobolev sections is only that the products lie in the target space.

The charts of `C₃` are matched with those of `C₁` and `C₂` by maps of indices `e₁` and `e₂`, with
the image of each chart of `C₃` inside the images of the matching charts.

More generally the factors and the product may lie in Banach spaces `X`, `Y` and `Z` mapped
continuously into the Sobolev sections, the map from `Z` being injective, as smaller Sobolev
spaces embed in larger ones (`TauCeti.SectionChartData.bilinOfAeEqOfInjective`). The
construction follows its Lᵖ version `ContinuousLinearMap.bilinOfAeEq`, with chart data in place of
the functions themselves.

## Main definitions

* `TauCeti.SectionChartData.bilinOfAeEqOfInjective`: the product of factors embedded in the
  Sobolev sections, as a continuous bilinear map.
* `TauCeti.SectionChartData.bilinOfAeEq`: the product of Sobolev sections, as a continuous bilinear
  map.

## Main results

* `TauCeti.SectionChartData.chartValueL_ae_eq_of_tendsto`: chart data of limits are limits of chart
  data, almost everywhere.
* `TauCeti.SectionChartData.chartValueL_bilinOfAeEqOfInjective_ae`,
  `TauCeti.SectionChartData.eq_bilinOfAeEqOfInjective_iff`,
  `TauCeti.SectionChartData.chartValueL_bilinOfAeEq_ae`,
  `TauCeti.SectionChartData.eq_bilinOfAeEq_iff`: the chart data of the product, which determine it.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set
open scoped ENNReal Topology

universe u

namespace TauCeti.SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F' F₁ F₂ F₃ : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {S' S₁ S₂ S₃ : Type*} [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S₂] [Module ℝ S₂] [AddCommGroup S₃] [Module ℝ S₃]
  {p' p₁ p₂ p₃ : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₃)]
  {k' k₁ k₂ k₃ : ℕ}

/-- **Chart data of limits.** Let `x n → x₀` be Sobolev sections of `C'` and `z n → z₀` Sobolev
sections of `C`, such that in chart `i` the chart data of `z n` are those of `x n` in chart `i'`
followed by pointwise continuous linear maps `Φ t`. Then the same holds for the limits `z₀` and
`x₀`, almost everywhere on the image of chart `i`. -/
theorem chartValueL_ae_eq_of_tendsto {C : SectionChartData E F₃ S₃} {C' : SectionChartData E F' S'}
    {i : Fin C.n} {i' : Fin C'.n} (hi : (C.image i : Set E) ⊆ C'.image i')
    (Φ : E → F' →L[ℝ] F₃) {x : ℕ → C'.sobolevSections μ p' k'} {x₀ : C'.sobolevSections μ p' k'}
    {z : ℕ → C.sobolevSections μ p₃ k₃} {z₀ : C.sobolevSections μ p₃ k₃}
    (hx : Tendsto x atTop (𝓝 x₀)) (hz : Tendsto z atTop (𝓝 z₀))
    (h : ∀ n, C.chartValueL μ p₃ k₃ i (z n) =ᵐ[μ.restrict (C.image i)]
      fun t ↦ Φ t (C'.chartValueL μ p' k' i' (x n) t)) :
    C.chartValueL μ p₃ k₃ i z₀ =ᵐ[μ.restrict (C.image i)]
      fun t ↦ Φ t (C'.chartValueL μ p' k' i' x₀ t) := by
  -- Almost everywhere convergence of the chart data of `z` along a subsequence, then of those of
  -- `x` along a further subsequence.
  obtain ⟨ns, hns, hz'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((C.chartValueL μ p₃ k₃ i).continuous.tendsto z₀).comp
      ((continuous_subtypeVal.tendsto z₀).comp hz))).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hx'⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((((C'.chartValueL μ p' k' i').continuous.tendsto x₀).comp
      ((continuous_subtypeVal.tendsto x₀).comp hx)).comp
      hns.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 h, hz', ae_restrict_of_ae_restrict_of_subset hi hx']
    with t ht hzt hxt
  refine tendsto_nhds_unique (hzt.comp hms.tendsto_atTop) ?_
  exact (((Φ t).continuous.tendsto _).comp hxt).congr fun m ↦ (ht (ns (ms m))).symm

variable (C₃ : SectionChartData E F₃ S₃) (C₁ : SectionChartData E F₁ S₁)
  (C₂ : SectionChartData E F₂ S₂) (b : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
  (e₁ : Fin C₃.n → Fin C₁.n) (e₂ : Fin C₃.n → Fin C₂.n)

/-- The pointwise product of the chart data of Sobolev sections of `C₁` and `C₂`, read in chart
`i` of `C₃` through the matching charts `e₁ i` and `e₂ i`. -/
def chartProduct (x : C₁.sobolevSections μ p₁ k₁) (y : C₂.sobolevSections μ p₂ k₂)
    (i : Fin C₃.n) (t : E) : F₃ :=
  b (C₁.chartValueL μ p₁ k₁ (e₁ i) x t) (C₂.chartValueL μ p₂ k₂ (e₂ i) y t)

/-- Products of Sobolev sections of `C₁` and `C₂` exist in the Sobolev sections of `C₃`: some
Sobolev section of `C₃` has chart data equal almost everywhere to the pointwise product. -/
def HasAeProducts (μ : Measure E) [μ.IsAddHaarMeasure] (p₁ p₂ p₃ : ℝ≥0∞) [Fact (1 ≤ p₁)]
    [Fact (1 ≤ p₂)] [Fact (1 ≤ p₃)] (k₁ k₂ k₃ : ℕ) : Prop :=
  ∀ (x : C₁.sobolevSections μ p₁ k₁) (y : C₂.sobolevSections μ p₂ k₂),
    ∃ z : C₃.sobolevSections μ p₃ k₃, ∀ i, C₃.chartValueL μ p₃ k₃ i z
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ x y i

variable {C₃ C₁ C₂ b e₁ e₂}
  (h₁ : ∀ i, (C₃.image i : Set E) ⊆ C₁.image (e₁ i))
  (h₂ : ∀ i, (C₃.image i : Set E) ⊆ C₂.image (e₂ i))

omit [FiniteDimensional ℝ F₃] in
@[simp]
theorem chartProduct_apply (x : C₁.sobolevSections μ p₁ k₁) (y : C₂.sobolevSections μ p₂ k₂)
    (i : Fin C₃.n) (t : E) : C₃.chartProduct C₁ C₂ b e₁ e₂ x y i t =
      b (C₁.chartValueL μ p₁ k₁ (e₁ i) x t) (C₂.chartValueL μ p₂ k₂ (e₂ i) y t) :=
  (rfl)

theorem hasAeProducts_iff : C₃.HasAeProducts C₁ C₂ b e₁ e₂ μ p₁ p₂ p₃ k₁ k₂ k₃ ↔
    ∀ (x : C₁.sobolevSections μ p₁ k₁) (y : C₂.sobolevSections μ p₂ k₂),
      ∃ z : C₃.sobolevSections μ p₃ k₃, ∀ i, C₃.chartValueL μ p₃ k₃ i z
        =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ x y i :=
  Iff.rfl


omit [FiniteDimensional ℝ F₃] in
include h₁ in
/-- The chart products are additive in the first factor, almost everywhere. -/
theorem chartProduct_add_left_ae (x x' : C₁.sobolevSections μ p₁ k₁)
    (y : C₂.sobolevSections μ p₂ k₂) (i : Fin C₃.n) :
    C₃.chartProduct C₁ C₂ b e₁ e₂ (x + x') y i =ᵐ[μ.restrict (C₃.image i)]
      C₃.chartProduct C₁ C₂ b e₁ e₂ x y i + C₃.chartProduct C₁ C₂ b e₁ e₂ x' y i := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (h₁ i) (Lp.coeFn_add
    (C₁.chartValueL μ p₁ k₁ (e₁ i) x) (C₁.chartValueL μ p₁ k₁ (e₁ i) x'))] with t ht
  simp only [chartProduct_apply, Submodule.coe_add, map_add, ht, Pi.add_apply, add_apply]

omit [FiniteDimensional ℝ F₃] in
include h₁ in
/-- The chart products are homogeneous in the first factor, almost everywhere. -/
theorem chartProduct_smul_left_ae (c : ℝ) (x : C₁.sobolevSections μ p₁ k₁)
    (y : C₂.sobolevSections μ p₂ k₂) (i : Fin C₃.n) :
    C₃.chartProduct C₁ C₂ b e₁ e₂ (c • x) y i =ᵐ[μ.restrict (C₃.image i)]
      c • C₃.chartProduct C₁ C₂ b e₁ e₂ x y i := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (h₁ i)
    (Lp.coeFn_smul c (C₁.chartValueL μ p₁ k₁ (e₁ i) x))] with t ht
  simp only [chartProduct_apply, Submodule.coe_smul, map_smul, ht, Pi.smul_apply, smul_apply]

omit [FiniteDimensional ℝ F₃] in
include h₂ in
/-- The chart products are additive in the second factor, almost everywhere. -/
theorem chartProduct_add_right_ae (x : C₁.sobolevSections μ p₁ k₁)
    (y y' : C₂.sobolevSections μ p₂ k₂) (i : Fin C₃.n) :
    C₃.chartProduct C₁ C₂ b e₁ e₂ x (y + y') i =ᵐ[μ.restrict (C₃.image i)]
      C₃.chartProduct C₁ C₂ b e₁ e₂ x y i + C₃.chartProduct C₁ C₂ b e₁ e₂ x y' i := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (h₂ i) (Lp.coeFn_add
    (C₂.chartValueL μ p₂ k₂ (e₂ i) y) (C₂.chartValueL μ p₂ k₂ (e₂ i) y'))] with t ht
  simp only [chartProduct_apply, Submodule.coe_add, map_add, ht, Pi.add_apply]

omit [FiniteDimensional ℝ F₃] in
include h₂ in
/-- The chart products are homogeneous in the second factor, almost everywhere. -/
theorem chartProduct_smul_right_ae (c : ℝ) (x : C₁.sobolevSections μ p₁ k₁)
    (y : C₂.sobolevSections μ p₂ k₂) (i : Fin C₃.n) :
    C₃.chartProduct C₁ C₂ b e₁ e₂ x (c • y) i =ᵐ[μ.restrict (C₃.image i)]
      c • C₃.chartProduct C₁ C₂ b e₁ e₂ x y i := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (h₂ i)
    (Lp.coeFn_smul c (C₂.chartValueL μ p₂ k₂ (e₂ i) y))] with t ht
  simp only [chartProduct_apply, Submodule.coe_smul, map_smul, ht, Pi.smul_apply]


/-! ### Factors embedded in the Sobolev sections -/

section Embedded

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {iX : X →L[ℝ] C₁.sobolevSections μ p₁ k₁} {iY : Y →L[ℝ] C₂.sobolevSections μ p₂ k₂}
  {iZ : Z →L[ℝ] C₃.sobolevSections μ p₃ k₃} (hiZ : Function.Injective iZ)
  (hm : ∀ x y, ∃ z, ∀ i, C₃.chartValueL μ p₃ k₃ i (iZ z)
    =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x) (iY y) i)

/-- The product chosen by the existence hypothesis `hm`. -/
private def mulAux (x : X) (y : Y) : Z :=
  (hm x y).choose

private theorem chartValueL_mulAux (x : X) (y : Y) (i : Fin C₃.n) :
    C₃.chartValueL μ p₃ k₃ i (iZ (mulAux hm x y))
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x) (iY y) i :=
  (hm x y).choose_spec i

include hiZ in
/-- The chosen product is the only `z` whose image under `iZ` has chart data the pointwise
product. -/
private theorem eq_mulAux_iff {x : X} {y : Y} {z : Z} :
    z = mulAux hm x y ↔ ∀ i, C₃.chartValueL μ p₃ k₃ i (iZ z)
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x) (iY y) i :=
  ⟨fun hz ↦ hz ▸ chartValueL_mulAux hm x y, fun hz ↦ hiZ <| eq_of_chartValueL_ae_eq fun i ↦
    (hz i).trans (chartValueL_mulAux hm x y i).symm⟩

include hiZ in
/-- **Linearity of the chosen product.** If the chart products of `x` and `y` are the combination
`c • (x₁ ⬝ y₁) + d • (x₂ ⬝ y₂)` of two chart products, the chosen products combine in the same
way. -/
private theorem mulAux_eq_smul_add_smul {x x₁ x₂ : X} {y y₁ y₂ : Y} (c d : ℝ)
    (h : ∀ i, C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x) (iY y) i =ᵐ[μ.restrict (C₃.image i)]
      c • C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x₁) (iY y₁) i +
        d • C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x₂) (iY y₂) i) :
    mulAux hm x y = c • mulAux hm x₁ y₁ + d • mulAux hm x₂ y₂ :=
  ((eq_mulAux_iff hiZ hm).2 fun i ↦ by
    filter_upwards [h i, chartValueL_mulAux hm x₁ y₁ i, chartValueL_mulAux hm x₂ y₂ i,
      Lp.coeFn_add (c • C₃.chartValueL μ p₃ k₃ i (iZ (mulAux hm x₁ y₁)))
        (d • C₃.chartValueL μ p₃ k₃ i (iZ (mulAux hm x₂ y₂))),
      Lp.coeFn_smul c (C₃.chartValueL μ p₃ k₃ i (iZ (mulAux hm x₁ y₁))),
      Lp.coeFn_smul d (C₃.chartValueL μ p₃ k₃ i (iZ (mulAux hm x₂ y₂)))]
      with t ht h₁ h₂ hadd hs₁ hs₂
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, hadd, Pi.add_apply, hs₁,
      hs₂, Pi.smul_apply, h₁, h₂, ht]).symm

include h₁ h₂

/-- The chosen product, as a bilinear map: each linearity law is `mulAux_eq_smul_add_smul` applied
to the corresponding law of the chart products. -/
private def mulₗ : X →ₗ[ℝ] Y →ₗ[ℝ] Z :=
  LinearMap.mk₂ ℝ (mulAux hm)
    (fun x x' y ↦ by
      simpa using mulAux_eq_smul_add_smul hiZ hm (x := x + x') (x₁ := x) (x₂ := x') (y := y)
        (y₁ := y) (y₂ := y) 1 1 fun i ↦ by
          simpa only [map_add, one_smul] using chartProduct_add_left_ae h₁ (iX x) (iX x') (iY y) i)
    (fun c x y ↦ by
      simpa using mulAux_eq_smul_add_smul hiZ hm (x := c • x) (x₁ := x) (x₂ := x) (y := y)
        (y₁ := y) (y₂ := y) c 0 fun i ↦ by
          simpa only [map_smul, zero_smul, add_zero] using
            chartProduct_smul_left_ae h₁ c (iX x) (iY y) i)
    (fun x y y' ↦ by
      simpa using mulAux_eq_smul_add_smul hiZ hm (x := x) (x₁ := x) (x₂ := x) (y := y + y')
        (y₁ := y) (y₂ := y') 1 1 fun i ↦ by
          simpa only [map_add, one_smul] using
            chartProduct_add_right_ae h₂ (iX x) (iY y) (iY y') i)
    (fun c x y ↦ by
      simpa using mulAux_eq_smul_add_smul hiZ hm (x := x) (x₁ := x) (x₂ := x) (y := c • y)
        (y₁ := y) (y₂ := y) c 0 fun i ↦ by
          simpa only [map_smul, zero_smul, add_zero] using
            chartProduct_smul_right_ae h₂ c (iX x) (iY y) i)

private theorem mulₗ_apply (x : X) (y : Y) : mulₗ h₁ h₂ hiZ hm x y = mulAux hm x y :=
  (rfl)

variable [CompleteSpace Y] [CompleteSpace Z]

/-- For fixed `x`, the product is continuous in `y`, by the closed graph theorem. -/
private def mulRightL (x : X) : Y →L[ℝ] Z :=
  ContinuousLinearMap.ofSeqClosedGraph (g := mulₗ h₁ h₂ hiZ hm x) fun u y z hu hz ↦
    (eq_mulAux_iff hiZ hm).2 fun i ↦
      chartValueL_ae_eq_of_tendsto (h₂ i) (fun t ↦ b (C₁.chartValueL μ p₁ k₁ (e₁ i) (iX x) t))
        ((iY.continuous.tendsto y).comp hu) ((iZ.continuous.tendsto z).comp hz)
        fun n ↦ chartValueL_mulAux hm x (u n) i

private theorem mulRightL_apply (x : X) (y : Y) :
    mulRightL h₁ h₂ hiZ hm x y = mulAux hm x y :=
  (congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph (g := mulₗ h₁ h₂ hiZ hm x) _) y).trans
    (mulₗ_apply h₁ h₂ hiZ hm x y)

/-- `x ↦ mulRightL x`, as a linear map into the continuous linear maps. -/
private def mulRightₗ : X →ₗ[ℝ] Y →L[ℝ] Z where
  toFun := mulRightL h₁ h₂ hiZ hm
  map_add' x x' := ContinuousLinearMap.ext fun y ↦ by
    simpa only [add_apply, mulRightL_apply, mulₗ_apply] using
      LinearMap.map_add₂ (mulₗ h₁ h₂ hiZ hm) x x' y
  map_smul' c x := ContinuousLinearMap.ext fun y ↦ by
    simpa only [smul_apply, mulRightL_apply, mulₗ_apply, RingHom.id_apply] using
      LinearMap.map_smul₂ (mulₗ h₁ h₂ hiZ hm) c x y

variable [CompleteSpace X]

/-- **Products of embedded Sobolev sections as a bounded bilinear map.** Let `iX`, `iY` and an
injective `iZ` be continuous linear maps of Banach spaces `X`, `Y`, `Z` into the Sobolev sections
of `C₁`, `C₂` and `C₃`, and suppose that for all `x` and `y` some `z` has, under `iZ`, chart data
equal almost everywhere to the pointwise products `b (iX x t) (iY y t)` of the chart data of
`iX x` and `iY y` (`hm`). This `z` is unique, and `x, y ↦ z` is a continuous bilinear map.
Continuity in each variable is the closed graph theorem: a limit of products is the product of
the limits, by `TauCeti.SectionChartData.chartValueL_ae_eq_of_tendsto`. This follows the Lᵖ
construction `ContinuousLinearMap.bilinOfAeEq`. -/
def bilinOfAeEqOfInjective : X →L[ℝ] Y →L[ℝ] Z :=
  ContinuousLinearMap.ofSeqClosedGraph (g := mulRightₗ h₁ h₂ hiZ hm) fun u x T hu hT ↦
    ContinuousLinearMap.ext fun y ↦ by
      refine ((eq_mulAux_iff hiZ hm).2 fun i ↦ ?_).trans (mulRightL_apply h₁ h₂ hiZ hm x y).symm
      refine (chartValueL_ae_eq_of_tendsto (h₁ i)
        (fun t ↦ b.flip (C₂.chartValueL μ p₂ k₂ (e₂ i) (iY y) t))
        ((iX.continuous.tendsto x).comp hu)
        ((iZ.continuous.tendsto (T y)).comp
          (((ContinuousLinearMap.apply ℝ Z y).continuous.tendsto T).comp hT)) fun n ↦ ?_).trans ?_
      · filter_upwards [chartValueL_mulAux hm (u n) y i] with t ht
        simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, mulRightₗ,
          LinearMap.coe_mk, AddHom.coe_mk, mulRightL_apply, ht, chartProduct_apply,
          ContinuousLinearMap.flip_apply]
      · exact Eventually.of_forall fun t ↦ by
          simp only [chartProduct_apply, ContinuousLinearMap.flip_apply]

private theorem bilinOfAeEqOfInjective_apply (x : X) (y : Y) :
    bilinOfAeEqOfInjective h₁ h₂ hiZ hm x y = mulAux hm x y := by
  rw [bilinOfAeEqOfInjective, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  exact mulRightL_apply h₁ h₂ hiZ hm x y

/-- The chart data of the image under `iZ` of the product are the pointwise products of the chart
data. -/
theorem chartValueL_bilinOfAeEqOfInjective_ae (x : X) (y : Y) (i : Fin C₃.n) :
    C₃.chartValueL μ p₃ k₃ i (iZ (bilinOfAeEqOfInjective h₁ h₂ hiZ hm x y))
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x) (iY y) i := by
  rw [bilinOfAeEqOfInjective_apply]
  exact chartValueL_mulAux hm x y i

/-- **Uniqueness.** The product is the only `z` whose image under `iZ` has chart data the
pointwise products of the chart data. -/
theorem eq_bilinOfAeEqOfInjective_iff {x : X} {y : Y} {z : Z} :
    z = bilinOfAeEqOfInjective h₁ h₂ hiZ hm x y ↔ ∀ i, C₃.chartValueL μ p₃ k₃ i (iZ z)
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ (iX x) (iY y) i := by
  rw [bilinOfAeEqOfInjective_apply]
  exact eq_mulAux_iff hiZ hm

end Embedded

/-! ### Products of Sobolev sections -/

variable (hb : C₃.HasAeProducts C₁ C₂ b e₁ e₂ μ p₁ p₂ p₃ k₁ k₂ k₃)

include hb in
/-- `TauCeti.SectionChartData.HasAeProducts`, for the identity embeddings. -/
private theorem hasAeProducts_id : ∀ (x : C₁.sobolevSections μ p₁ k₁)
    (y : C₂.sobolevSections μ p₂ k₂), ∃ z : C₃.sobolevSections μ p₃ k₃, ∀ i,
      C₃.chartValueL μ p₃ k₃ i (ContinuousLinearMap.id ℝ (C₃.sobolevSections μ p₃ k₃) z)
        =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂
          (ContinuousLinearMap.id ℝ (C₁.sobolevSections μ p₁ k₁) x)
          (ContinuousLinearMap.id ℝ (C₂.sobolevSections μ p₂ k₂) y) i := by
  simpa only [ContinuousLinearMap.id_apply] using hasAeProducts_iff.1 hb

variable [CompleteSpace (C₁.sobolevSections μ p₁ k₁)] [CompleteSpace (C₂.sobolevSections μ p₂ k₂)]
  [CompleteSpace (C₃.sobolevSections μ p₃ k₃)]

include h₁ h₂ hb

/-- **Products of Sobolev sections as a bounded bilinear map.** Under
`TauCeti.SectionChartData.HasAeProducts`, the product of Sobolev sections of `C₁` and `C₂`, whose
chart data are the pointwise products `b (x t) (y t)` of their chart data, is a continuous bilinear
map into the Sobolev sections of `C₃`. This is
`TauCeti.SectionChartData.bilinOfAeEqOfInjective` with the identity embeddings. -/
def bilinOfAeEq : C₁.sobolevSections μ p₁ k₁ →L[ℝ] C₂.sobolevSections μ p₂ k₂ →L[ℝ]
    C₃.sobolevSections μ p₃ k₃ :=
  bilinOfAeEqOfInjective h₁ h₂ Function.injective_id (hasAeProducts_id hb)

/-- The chart data of the product are the pointwise products of the chart data. -/
theorem chartValueL_bilinOfAeEq_ae (x : C₁.sobolevSections μ p₁ k₁)
    (y : C₂.sobolevSections μ p₂ k₂) (i : Fin C₃.n) :
    C₃.chartValueL μ p₃ k₃ i (bilinOfAeEq h₁ h₂ hb x y)
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ x y i := by
  have hm := hasAeProducts_id hb
  rw [bilinOfAeEq]
  exact chartValueL_bilinOfAeEqOfInjective_ae h₁ h₂ Function.injective_id hm x y i

/-- **Uniqueness.** The product is the only Sobolev section of `C₃` whose chart data are the
pointwise products of the chart data. -/
theorem eq_bilinOfAeEq_iff {x : C₁.sobolevSections μ p₁ k₁} {y : C₂.sobolevSections μ p₂ k₂}
    {z : C₃.sobolevSections μ p₃ k₃} :
    z = bilinOfAeEq h₁ h₂ hb x y ↔ ∀ i, C₃.chartValueL μ p₃ k₃ i z
      =ᵐ[μ.restrict (C₃.image i)] C₃.chartProduct C₁ C₂ b e₁ e₂ x y i := by
  have hm := hasAeProducts_id hb
  rw [bilinOfAeEq]
  exact eq_bilinOfAeEqOfInjective_iff h₁ h₂ Function.injective_id hm

end TauCeti.SectionChartData
