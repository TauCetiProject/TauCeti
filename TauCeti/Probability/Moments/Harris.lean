/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance

/-!
# Positive correlation under independent coordinates

Harris's correlation inequality states that two coordinatewise nondecreasing real observables of
independent ordered variables have nonnegative covariance. We use integrability of the sections
only almost everywhere and do not assume joint Borel measurability of a coordinatewise monotone
function.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Math. Proc. Cambridge Philos. Soc. **56** (1960), 13–20.
* J. D. Esary, F. Proschan and D. W. Walkup, *Association of random variables, with applications*,
  Ann. Math. Statist. **38** (1967), 1466–1474, Theorem 2.1.
* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 8, §8.2.
-/

public section

open MeasureTheory Measure Filter

namespace ProbabilityTheory

/-- Chebyshev's integral inequality under almost-everywhere comonotonicity of two copies. -/
theorem integral_mul_integral_le_of_comonotone_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ (f x - f y) * (g x - g y)) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hi : ∀ᵐ x ∂μ, f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x ≤
      f x * g x + ∫ y, f y * g y ∂μ := by
    filter_upwards [hc] with x hx
    have h := integral_mono_ae ((hg.const_mul (f x)).add (hf.mul_const (g x)))
      ((integrable_const (f x * g x)).add hfg)
      (by filter_upwards [hx] with y hy; nlinarith : ∀ᵐ y ∂μ,
        f x * g y + f y * g x ≤ f x * g x + f y * g y)
    simp only [Pi.add_apply] at h
    rw [integral_add (hg.const_mul _) (hf.mul_const _),
      integral_add (integrable_const _) hfg, integral_const_mul, integral_mul_const,
      integral_const] at h
    simpa using h
  have h := integral_mono_ae ((hf.mul_const _).add (hg.const_mul _))
    (hfg.add (integrable_const _)) hi
  simp only [Pi.add_apply] at h
  rw [integral_add (hf.mul_const _) (hg.const_mul _), integral_add hfg (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith

private theorem memLp_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) 2 ν := by
  filter_upwards [(hf.integrable (by norm_num)).prod_right_ae,
    hf.integrable_sq.prod_right_ae] with x hx hx₂
  exact (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).2 hx₂

private theorem memLp_integral_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : MemLp f 2 (μ.prod ν)) :
    MemLp (fun x ↦ ∫ y, f (x, y) ∂ν) 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.integral_prod_right').2
  apply hf.integrable_sq.integral_prod_left.mono'
  · exact hf.aestronglyMeasurable.integral_prod_right'.aemeasurable.pow_const 2
      |>.aestronglyMeasurable
  · filter_upwards [memLp_sections hf] with x hx
    have hv := variance_nonneg (fun y ↦ f (x, y)) ν
    rw [variance_eq_sub hx] at hv
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact sub_nonneg.mp hv

private def IntegralCorrelated {α : Type*} [MeasurableSpace α] [Preorder α] (μ : Measure α) :=
  ∀ (f g : α → ℝ), Monotone f → Monotone g → MemLp f 2 μ → MemLp g 2 μ →
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ

private theorem integralCorrelated_prod {α β : Type*} [LinearOrder α] [Preorder β]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : IntegralCorrelated ν) :
    IntegralCorrelated (μ.prod ν) := by
  intro f g hfm hgm hf hg
  let F := fun x ↦ ∫ y, f (x, y) ∂ν
  let G := fun x ↦ ∫ y, g (x, y) ∂ν
  have hF : MemLp F 2 μ := memLp_integral_sections hf
  have hG : MemLp G 2 μ := memLp_integral_sections hg
  have hinner : ∀ᵐ x ∂μ, F x * G x ≤ ∫ y, f (x, y) * g (x, y) ∂ν := by
    filter_upwards [memLp_sections hf, memLp_sections hg] with x hfx hgx
    exact hν _ _ (fun _ _ h ↦ hfm (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩))
      (fun _ _ h ↦ hgm (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)) hfx hgx
  have hmon {u : α × β → ℝ} (hu : Monotone u) {a b : α} (ha : MemLp (fun y ↦ u (a, y)) 2 ν)
      (hb : MemLp (fun y ↦ u (b, y)) 2 ν) (hab : a ≤ b) :
      ∫ y, u (a, y) ∂ν ≤ ∫ y, u (b, y) ∂ν :=
    integral_mono (ha.integrable (by norm_num)) (hb.integrable (by norm_num))
      (fun _ ↦ hu (Prod.mk_le_mk.mpr ⟨hab, le_rfl⟩))
  have hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ (F x - F y) * (G x - G y) := by
    filter_upwards [memLp_sections hf, memLp_sections hg] with x hfx hgx
    filter_upwards [memLp_sections hf, memLp_sections hg] with y hfy hgy
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmon hfm hfx hfy h))
        (sub_nonpos.mpr (hmon hgm hgx hgy h))
    · exact mul_nonneg (sub_nonneg.mpr (hmon hfm hfy hfx h)) (sub_nonneg.mpr (hmon hgm hgy hgx h))
  rw [integral_prod f (hf.integrable (by norm_num)), integral_prod g (hg.integrable (by norm_num)),
    integral_prod (fun z ↦ f z * g z) (hf.integrable_mul hg)]
  exact (integral_mul_integral_le_of_comonotone_ae (hF.integrable (by norm_num))
    (hG.integrable (by norm_num)) (hF.integrable_mul hG) hc).trans
    (integral_mono_ae (hF.integrable_mul hG) (hf.integrable_mul hg).integral_prod_left hinner)

private theorem IntegralCorrelated.of_equiv {α β : Type*} [Preorder α] [Preorder β]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (hμ : IntegralCorrelated μ) {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (hm : Monotone e) :
    IntegralCorrelated ν := by
  intro f g hfm hgm hf hg
  rw [← he.integral_comp' f, ← he.integral_comp' g, ← he.integral_comp' (fun x ↦ f x * g x)]
  exact hμ (f ∘ e) (g ∘ e) (hfm.comp hm) (hgm.comp hm) (hf.comp_measurePreserving he)
    (hg.comp_measurePreserving he)

private theorem integralCorrelated_fin {α : Type*} [LinearOrder α] [MeasurableSpace α]
    {n : ℕ} (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)] :
    IntegralCorrelated (Measure.pi ν) := by
  induction n with
  | zero =>
    intro f g _ _ _ _
    let p : Fin 0 → α := Fin.elim0
    have hc (u : (Fin 0 → α) → ℝ) : u = fun _ ↦ u p := by
      funext a
      exact congrArg u (Subsingleton.elim a p)
    rw [hc f, hc g]
    simp
  | succ n ih =>
    have he := (measurePreserving_piFinSuccAbove ν 0).symm
    have hp := integralCorrelated_prod (μ := ν 0) (ih (fun i ↦ ν ((0 : Fin (n + 1)).succAbove i)))
    apply hp.of_equiv he
    intro x y h i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using h.1
    · simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using h.2 j

/-- Harris's inequality for coordinatewise nondecreasing square-integrable observables on a
finite product of independent linearly ordered coordinates. -/
theorem covariance_nonneg_of_monotone {α ι : Type*} [LinearOrder α] [MeasurableSpace α]
    [Fintype ι] (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    {f g : (ι → α) → ℝ} (hfm : Monotone f) (hgm : Monotone g)
    (hf : MemLp f 2 (Measure.pi ν)) (hg : MemLp g 2 (Measure.pi ν)) :
    0 ≤ covariance f g (Measure.pi ν) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have he := measurePreserving_piCongrLeft (α := fun _ ↦ α) ν e
  have hm : Monotone (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e) := by
    intro x y h i
    obtain ⟨j, rfl⟩ := e.surjective i
    simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using h j
  rw [covariance_eq_sub hf hg, sub_nonneg]
  exact ((integralCorrelated_fin (fun i ↦ ν (e i))).of_equiv he hm) f g hfm hgm hf hg

/-- Pairing a monotone observable with a measure-preserving antitone transformation gives
nonpositive covariance and at most half the original variance. A coordinatewise transformation
preserves the product law when each coordinate transformation preserves its marginal. -/
theorem variance_antithetic_le {α ι : Type*} [LinearOrder α] [MeasurableSpace α] [Fintype ι]
    (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)] {f : (ι → α) → ℝ}
    (hfm : Monotone f) (hf : MemLp f 2 (Measure.pi ν)) {T : (ι → α) → (ι → α)} (hTm : Antitone T)
    (hT : MeasurePreserving T (Measure.pi ν) (Measure.pi ν)) :
    covariance f (f ∘ T) (Measure.pi ν) ≤ 0 ∧
      variance (fun x ↦ (f x + f (T x)) / 2) (Measure.pi ν) ≤ variance f (Measure.pi ν) / 2 := by
  have hc := covariance_nonneg_of_monotone ν hfm (hfm.comp_antitone hTm).neg
    hf (hf.comp_measurePreserving hT).neg
  change 0 ≤ covariance f (-(f ∘ T)) (Measure.pi ν) at hc
  rw [covariance_neg_right] at hc
  have hcov : covariance f (f ∘ T) (Measure.pi ν) ≤ 0 := neg_nonneg.mp hc
  refine ⟨hcov, ?_⟩
  have hvar : variance (f ∘ T) (Measure.pi ν) = variance f (Measure.pi ν) := by
    have hm : AEMeasurable f ((Measure.pi ν).map T) := by
      rw [hT.map_eq]
      exact hf.aemeasurable
    rw [← variance_map hm hT.measurable.aemeasurable, hT.map_eq]
  have he (x) : (f x + f (T x)) / 2 = (1 / 2 : ℝ) * (f + f ∘ T) x := by
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  simp_rw [he]
  rw [variance_const_mul, variance_add hf (hf.comp_measurePreserving hT), hvar]
  linarith

end ProbabilityTheory
