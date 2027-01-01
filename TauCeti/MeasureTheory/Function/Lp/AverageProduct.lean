/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Averaging on a probability product

Integrating along the probability factor maps `Lᵖ` on a product to `Lᵖ` on its first factor
for `1 ≤ p`. The formulas for `p = 1` and `p = ∞` identify both endpoint operators with
the same slice integral on their common domain. Averaging is dual to pullback along the first
projection: pairing `g` with a function of the first variable only sees the slice integral of `g`.

## Main declarations

* `MeasureTheory.eLpNorm_integral_prod_left_le'`: the weighted bound for a finite factor.
* `MeasureTheory.MemLp.integrable_fst_smul`, `MeasureTheory.MemLp.integral_fst_smul`: for `a` and
  `g` at conjugate exponents, `a(x) g(x, y)` is integrable and
  `∫ a(x) g(x, y) d(μ ⊗ ν) = ∫ a(x) (∫ g(x, y) dν) dμ`.
* `MeasureTheory.Lp.averageProduct`: the bounded linear averaging map.
* `MeasureTheory.Lp.coeFn_averageProduct`: its slice integral formula.
* `MeasureTheory.Lp.opNorm_averageProduct_le`: the averaging operator is a contraction.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 6.6.
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
  {p : ℝ≥0∞}

/-- Integrating along a finite second factor bounds the `Lᵖ` seminorm by the product
seminorm times the factor `ν Set.univ ^ (1 - p.toReal⁻¹)`. -/
theorem eLpNorm_integral_prod_left_le' [IsFiniteMeasure ν] (hp : 1 ≤ p) (f : α × β → E) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤
      ν Set.univ ^ (1 - p.toReal⁻¹) * eLpNorm f p (μ.prod ν) := by
  by_cases hf : AEStronglyMeasurable f (μ.prod ν)
  · rw [← eLpNorm_congr_ae (ae_integral_map_prodMk hf), Measure.prod_eq_of_sfinite]
    have hν := ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)
    simpa only [hν] using
      Measure.eLpNorm_integral_bind_le (f := f) (c := (ν Set.univ).toNNReal) hp
        Measurable.map_prodMk_left.aemeasurable (.of_forall fun x ↦ by
          rw [Measure.map_apply_univ measurable_prodMk_left.aemeasurable, hν])
  · rcases eq_or_ne ν 0 with rfl | hν
    · have hzero : (fun x ↦ ∫ y, f (x, y) ∂(0 : Measure β)) = (0 : α → E) :=
        funext fun x ↦ by rw [integral_zero_measure, Pi.zero_apply]
      rw [hzero, eLpNorm_zero]
      exact zero_le
    · have hmass : 0 < ν Set.univ := pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hν)
      rw [eLpNorm_of_not_aestronglyMeasurable hf,
        ENNReal.mul_top (ENNReal.rpow_pos hmass (measure_ne_top ν Set.univ)).ne']
      exact le_top

/-- Integrating along a finite second factor preserves membership in `Lᵖ` for `1 ≤ p`. -/
theorem MemLp.integral_prod_left [IsFiniteMeasure ν] (hp : 1 ≤ p)
    {f : α × β → E} (hf : MemLp f p (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, f (x, y) ∂ν) p μ := by
  have hfbind := hf
  rw [Measure.prod_eq_of_sfinite] at hfbind
  have havg := Measure.memLp_integral_bind (c := (ν Set.univ).toNNReal) hp
    Measurable.map_prodMk_left.aemeasurable (.of_forall fun x ↦ by
      rw [Measure.map_apply_univ measurable_prodMk_left.aemeasurable,
        ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]) hfbind
  exact (memLp_congr_ae (ae_integral_map_prodMk hf.aestronglyMeasurable)).1 havg

section Pairing

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [IsFiniteMeasure ν]
  {q : ℝ≥0∞} [p.HolderConjugate q] {a : α → 𝕜} {g : α × β → E}

omit [NormedSpace ℝ E] in
/-- The product of a function `a ∈ Lᵖ(μ)` of the first variable and a function `g ∈ L^q(μ ⊗ ν)` at
the conjugate exponent is integrable, if `ν` is finite. -/
theorem MemLp.integrable_fst_smul (ha : MemLp a p μ) (hg : MemLp g q (μ.prod ν)) :
    Integrable (fun z ↦ a z.1 • g z) (μ.prod ν) :=
  memLp_one_iff_integrable.1 ((ha.comp_fst ν).smul hg)

/-- **Averaging is dual to pullback along the first projection.** If `a ∈ Lᵖ(μ)` and
`g ∈ L^q(μ ⊗ ν)` at conjugate exponents, with `ν` finite, then
`∫ a(x) g(x, y) d(μ ⊗ ν) = ∫ a(x) (∫ g(x, y) dν) dμ`. -/
theorem MemLp.integral_fst_smul (ha : MemLp a p μ) (hg : MemLp g q (μ.prod ν)) :
    ∫ z, a z.1 • g z ∂μ.prod ν = ∫ x, a x • ∫ y, g (x, y) ∂ν ∂μ := by
  have : SMulCommClass ℝ 𝕜 E := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  rw [← TauCeti.integral_integral_eq_integral_prod (ha.integrable_fst_smul hg)]
  refine integral_congr_ae (hg.ae_memLp_prod_right.mono fun x hx ↦ ?_)
  exact (hx.integrable (ENNReal.HolderConjugate.one_le q p)).integral_smul (a x)

end Pairing

variable [IsProbabilityMeasure ν]

/-- Integrating the probability factor contracts the `Lᵖ` seminorm for `1 ≤ p`. -/
theorem eLpNorm_integral_prod_left_le (hp : 1 ≤ p) (f : α × β → E) :
    eLpNorm (fun x ↦ ∫ y, f (x, y) ∂ν) p μ ≤ eLpNorm f p (μ.prod ν) := by
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
    eLpNorm_integral_prod_left_le' (μ := μ) (ν := ν) hp f

variable [Fact (1 ≤ p)]

private theorem norm_toLp_integral_prod_left_le (f : Lp E p (μ.prod ν)) :
    ‖((Lp.memLp f).integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_integral_prod_left_le Fact.out f)

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- Integrating the probability factor defines a contractive averaging map on `Lᵖ`.
When the value space is complete, the map is a left inverse to pullback along the first
projection (`Lp.averageProduct_compMeasurePreserving_fst`). -/
def Lp.averageProduct : Lp E p (μ.prod ν) →L[𝕜] Lp E p μ := by
  let A (f : Lp E p (μ.prod ν)) : Lp E p μ :=
    ((Lp.memLp f).integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν)
  have hA (f : Lp E p (μ.prod ν)) : (⇑(A f)) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν :=
    ((Lp.memLp f).integral_prod_left Fact.out).coeFn_toLp
  let L : Lp E p (μ.prod ν) →ₗ[𝕜] Lp E p μ :=
    { toFun := A
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hA (f + g), hA f, hA g, Lp.coeFn_add (A f) (A g),
          (Lp.coeFn_add f g).integral_prod_left, (Lp.memLp f).ae_memLp_prod_right,
          (Lp.memLp g).ae_memLp_prod_right] with x hfg hf hg hadd hsum hfi hgi
        rw [hfg, hadd, Pi.add_apply, hf, hg, hsum]
        exact integral_add (hfi.integrable Fact.out) (hgi.integrable Fact.out)
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [hA (c • f), hA f, Lp.coeFn_smul c (A f),
          (Lp.coeFn_smul c f).integral_prod_left] with x hcf hf hsmul hsum
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hsum]
        exact integral_smul c (fun y ↦ f (x, y)) }
  exact L.mkContinuous 1 fun f ↦ by
    simpa only [one_mul, L, LinearMap.coe_mk, AddHom.coe_mk, A] using
      norm_toLp_integral_prod_left_le f

-- The continuous linear map retains the `toLp` application used in its construction.
private theorem averageProduct_apply (f : Lp E p (μ.prod ν)) :
    Lp.averageProduct 𝕜 f =
      ((Lp.memLp f).integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν) := rfl

/-- The averaged function is represented almost everywhere by the Bochner integral of the slice. -/
theorem Lp.coeFn_averageProduct (f : Lp E p (μ.prod ν)) :
    ⇑(averageProduct 𝕜 f) =ᵐ[μ] fun x ↦ ∫ y, f (x, y) ∂ν := by
  rw [averageProduct_apply]
  exact ((Lp.memLp f).integral_prod_left Fact.out).coeFn_toLp

/-- Averaging an element constructed from an `Lᵖ` function takes its slice integrals. -/
@[simp] theorem Lp.averageProduct_toLp {f : α × β → E} (hf : MemLp f p (μ.prod ν)) :
    averageProduct 𝕜 (hf.toLp f) =
      (hf.integral_prod_left Fact.out).toLp (fun x ↦ ∫ y, f (x, y) ∂ν) := by
  apply Lp.ext
  exact ((coeFn_averageProduct 𝕜 (hf.toLp f)).trans hf.coeFn_toLp.integral_prod_left).trans
    (hf.integral_prod_left Fact.out).coeFn_toLp.symm

/-- The probability-factor averaging map is contractive on each input. -/
theorem Lp.norm_averageProduct_le (f : Lp E p (μ.prod ν)) :
    ‖Lp.averageProduct 𝕜 f‖ ≤ ‖f‖ := by
  rw [averageProduct_apply]
  exact norm_toLp_integral_prod_left_le f

/-- The probability-factor averaging operator has norm at most one. -/
theorem Lp.opNorm_averageProduct_le :
    ‖(averageProduct 𝕜 : Lp E p (μ.prod ν) →L[𝕜] Lp E p μ)‖ ≤ 1 := by
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_averageProduct_le 𝕜 f

variable [CompleteSpace E] in
/-- Averaging is a left inverse of pullback along the first projection. -/
@[simp] theorem Lp.averageProduct_compMeasurePreserving_fst (f : Lp E p μ) :
    averageProduct 𝕜 (compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν)) f) = f := by
  apply Lp.ext
  exact ((coeFn_averageProduct 𝕜 _).trans
      (coeFn_compMeasurePreserving f (measurePreserving_fst (ν := ν))).integral_prod_left).trans
    (Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, integral_const, probReal_univ, one_smul])

/-- Averaging gives the same representative at different exponents for a common input. -/
theorem Lp.coeFn_averageProduct_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp E p (μ.prod ν)) (g : Lp E q (μ.prod ν)) (h : f =ᵐ[μ.prod ν] g) :
    (averageProduct 𝕜 f : α → E) =ᵐ[μ] (averageProduct 𝕜 g : α → E) :=
  (coeFn_averageProduct 𝕜 f).trans <|
    h.integral_prod_left.trans (coeFn_averageProduct 𝕜 g).symm

end MeasureTheory
