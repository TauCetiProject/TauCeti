/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Marginal

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Data.ENNReal.Mul
import TauCeti.Data.Finset.Update
import TauCeti.Data.Real.Truncation
import TauCeti.MeasureTheory.Integral.OuterIntegral.LIntegral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The four functions theorem and the FKG inequality for product measures

Mathlib's `four_functions_theorem` and `fkg` concern sums over a finite distributive lattice. This
file proves their analogues for integrals against a finite product `⨂ i, μ i` of σ-finite measures
on linearly ordered spaces, where the product space has the coordinatewise order.

The four functions theorem, also called the Ahlswede–Daykin inequality, says that if
`f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)` for all `x` and `y`, then the integrals satisfy
`(∫ f₁) (∫ f₂) ≤ (∫ f₃) (∫ f₄)`. It implies the FKG inequality: if the density `w` is
log-supermodular, `w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)`, then functions that are monotone in every
coordinate are positively correlated under the measure with density `w`.

## Main statements

* `TauCeti.lintegral_mul_lintegral_le_of_mul_le_inf_mul_sup`: the four functions theorem for a
  measure on a linear order.
* `TauCeti.lintegral_pi_mul_lintegral_pi_le_of_mul_le_inf_mul_sup`: the four functions theorem for
  a finite product of measures on linear orders.
* `TauCeti.lmarginal_mul_lmarginal_le_of_mul_le_inf_mul_sup`: the four functions theorem for the
  partial integrals over a finite set of coordinates of a product of linear orders.
* `TauCeti.lintegral_mul_lintegral_le_measure_univ_mul_lintegral_mul_withDensity_pi`:
  the FKG inequality for functions with values in `ℝ≥0∞`.
* `TauCeti.integral_mul_integral_le_measureReal_univ_mul_integral_mul_withDensity_pi`: the FKG
  inequality for integrable real functions.

## Implementation notes

The one-dimensional theorem follows by integrating a pointwise inequality over `μ.prod μ`. Since
integrating out one coordinate preserves the hypothesis, the theorem for products follows by
induction on the set of coordinates that have been integrated out. Nothing is assumed about the
compatibility of the order with the measurable structure.

This is the structure of the proof for finite sums in Mathlib's
`Mathlib/Combinatorics/SetFamily/FourFunctions.lean`, which treats a single coordinate first and
then inducts on the coordinates.

## References

* R. Ahlswede and D. E. Daykin, *An inequality for the weights of two families of sets, their unions
  and intersections*, Z. Wahrsch. Verw. Gebiete 43 (1978), 183–185, for the four functions theorem.
* C. M. Fortuin, P. W. Kasteleyn and J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971), 89–103, for the FKG inequality.
* S. Karlin and Y. Rinott, *Classes of orderings of measures and related correlation inequalities.
  I. Multivariate totally positive distributions*, J. Multivariate Anal. 10 (1980), 467–498, for
  log-supermodular densities on products of totally ordered spaces.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-! ### The four functions theorem -/

/-- **The four functions theorem (Ahlswede–Daykin inequality) on a linear order.** If
`f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)` for all `x` and `y`, then
`(∫ f₁) * ∫ f₂ ≤ (∫ f₃) * ∫ f₄`. The functions `f₁` and `f₂` need not be measurable. -/
theorem lintegral_mul_lintegral_le_of_mul_le_inf_mul_sup {α : Type*} [LinearOrder α]
    [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f₁ f₂ f₃ f₄ : α → ℝ≥0∞}
    (hf₃ : AEMeasurable f₃ μ) (hf₄ : AEMeasurable f₄ μ)
    (h : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)) :
    (∫⁻ x, f₁ x ∂μ) * ∫⁻ x, f₂ x ∂μ ≤ (∫⁻ x, f₃ x ∂μ) * ∫⁻ x, f₄ x ∂μ := by
  -- Replace `f₁` and `f₂` by measurable minorants with the same integrals.
  obtain ⟨g₁, hg₁, hle₁, heq₁⟩ := exists_measurable_le_lintegral_eq μ f₁
  obtain ⟨g₂, hg₂, hle₂, heq₂⟩ := exists_measurable_le_lintegral_eq μ f₂
  replace h (x y : α) : g₁ x * g₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y) :=
    (mul_le_mul' (hle₁ x) (hle₂ y)).trans (h x y)
  rw [heq₁, heq₂]
  -- Twice a product of integrals is the integral over `μ.prod μ` of the symmetrized product.
  have htwo {g k : α → ℝ≥0∞} (hg : AEMeasurable g μ) (hk : AEMeasurable k μ) :
      ∫⁻ z : α × α, (g z.1 * k z.2 + g z.2 * k z.1) ∂μ.prod μ =
        2 * ((∫⁻ x, g x ∂μ) * ∫⁻ x, k x ∂μ) := by
    rw [lintegral_add_left' (by fun_prop), lintegral_prod_mul hg hk]
    simp_rw [mul_comm (g _) (k _)]
    rw [lintegral_prod_mul hk hg, mul_comm (∫⁻ x, k x ∂μ), two_mul]
  -- For `x ≤ y`, both terms on the left are at most `f₃ x * f₄ y`.
  have key {x y : α} (hxy : x ≤ y) :
      g₁ x * g₂ y + g₁ y * g₂ x ≤ f₃ x * f₄ y + f₃ y * f₄ x := by
    have hx := h x x
    have hy := h y y
    simp only [inf_idem, sup_idem] at hx hy
    refine ENNReal.add_le_add_of_mul_le_mul (by simpa [hxy] using h x y)
      (by simpa [hxy] using h y x) ?_
    calc g₁ x * g₂ y * (g₁ y * g₂ x) = g₁ x * g₂ x * (g₁ y * g₂ y) := by ring
      _ ≤ f₃ x * f₄ x * (f₃ y * f₄ y) := mul_le_mul' hx hy
      _ = f₃ x * f₄ y * (f₃ y * f₄ x) := by ring
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    ← htwo hg₁.aemeasurable hg₂.aemeasurable, ← htwo hf₃ hf₄]
  refine lintegral_mono fun z ↦ ?_
  rcases le_total z.1 z.2 with hz | hz
  · exact key hz
  · simpa only [add_comm] using key hz

section Pi

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
  [∀ i, SigmaFinite (μ i)]

/-- The four functions theorem for the partial integrals of measurable functions, by induction on
the set of coordinates. The public version is `lmarginal_mul_lmarginal_le_of_mul_le_inf_mul_sup`. -/
private theorem lmarginal_mul_lmarginal_le [DecidableEq ι] [∀ i, LinearOrder (X i)] (s : Finset ι)
    {f₁ f₂ f₃ f₄ : (∀ i, X i) → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)) (x y : ∀ i, X i) :
    (∫⋯∫⁻_s, f₁ ∂μ) x * (∫⋯∫⁻_s, f₂ ∂μ) y ≤
      (∫⋯∫⁻_s, f₃ ∂μ) (x ⊓ y) * (∫⋯∫⁻_s, f₄ ∂μ) (x ⊔ y) := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa using h x y
  | insert i s hi ih =>
    simp only [lmarginal_insert _ hf₁ hi, lmarginal_insert _ hf₂ hi, lmarginal_insert _ hf₃ hi,
      lmarginal_insert _ hf₄ hi]
    have hm {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (z : ∀ i, X i) :
        AEMeasurable (fun t ↦ (∫⋯∫⁻_s, f ∂μ) (Function.update z i t)) (μ i) :=
      ((hf.lmarginal μ).comp (measurable_update z)).aemeasurable
    refine lintegral_mul_lintegral_le_of_mul_le_inf_mul_sup (hm hf₃ _) (hm hf₄ _) fun t u ↦ ?_
    have hinf : Function.update (x ⊓ y) i (t ⊓ u) =
        Function.update x i t ⊓ Function.update y i u :=
      funext fun j ↦ (Function.apply_update₂ (fun _ ↦ (· ⊓ ·)) x y i t u j).symm
    have hsup : Function.update (x ⊔ y) i (t ⊔ u) =
        Function.update x i t ⊔ Function.update y i u :=
      funext fun j ↦ (Function.apply_update₂ (fun _ ↦ (· ⊔ ·)) x y i t u j).symm
    rw [hinf, hsup]
    exact ih _ _

variable [Fintype ι] [∀ i, LinearOrder (X i)]

/-- **The four functions theorem (Ahlswede–Daykin inequality) for product measures.** On a finite
product of linear orders with the coordinatewise order, if
`f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)` for all `x` and `y`, then the integrals against a product of
σ-finite measures satisfy `(∫ f₁) * ∫ f₂ ≤ (∫ f₃) * ∫ f₄`. The functions `f₁` and `f₂` need not be
measurable. -/
theorem lintegral_pi_mul_lintegral_pi_le_of_mul_le_inf_mul_sup
    {f₁ f₂ f₃ f₄ : (∀ i, X i) → ℝ≥0∞} (hf₃ : AEMeasurable f₃ (Measure.pi μ))
    (hf₄ : AEMeasurable f₄ (Measure.pi μ))
    (h : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)) :
    (∫⁻ x, f₁ x ∂Measure.pi μ) * ∫⁻ x, f₂ x ∂Measure.pi μ ≤
      (∫⁻ x, f₃ x ∂Measure.pi μ) * ∫⁻ x, f₄ x ∂Measure.pi μ := by
  classical
  -- Replace `f₁` and `f₂` by measurable minorants, and `f₃` and `f₄` by measurable majorants, with
  -- the same integrals.
  obtain ⟨g₁, hg₁, hle₁, heq₁⟩ := exists_measurable_le_lintegral_eq (Measure.pi μ) f₁
  obtain ⟨g₂, hg₂, hle₂, heq₂⟩ := exists_measurable_le_lintegral_eq (Measure.pi μ) f₂
  obtain ⟨g₃, hg₃, hle₃, heq₃⟩ := exists_measurable_ge_outerLIntegral_eq (Measure.pi μ) f₃
  obtain ⟨g₄, hg₄, hle₄, heq₄⟩ := exists_measurable_ge_outerLIntegral_eq (Measure.pi μ) f₄
  rw [outerLIntegral_eq_lintegral hf₃] at heq₃
  rw [outerLIntegral_eq_lintegral hf₄] at heq₄
  rw [heq₁, heq₂, ← heq₃, ← heq₄]
  rcases isEmpty_or_nonempty (∀ i, X i) with _ | ⟨⟨x⟩⟩
  · simp
  · simpa using lmarginal_mul_lmarginal_le (μ := μ) Finset.univ hg₁ hg₂ hg₃ hg₄ (fun x y ↦
      ((mul_le_mul' (hle₁ x) (hle₂ y)).trans (h x y)).trans
        (mul_le_mul' (hle₃ _) (hle₄ _))) x x

omit [Fintype ι] in
/-- **The four functions theorem for partial integrals.** On a product of linear orders with the
coordinatewise order, if `f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)` for all `x` and `y`, then the
functions obtained by integrating out a finite set `s` of coordinates satisfy the same inequality.
The functions `f₁` and `f₂` need not be measurable. When all four functions are equal to `w`, this
says that the marginals of a log-supermodular density are log-supermodular. -/
theorem lmarginal_mul_lmarginal_le_of_mul_le_inf_mul_sup [DecidableEq ι] (s : Finset ι)
    {f₁ f₂ f₃ f₄ : (∀ i, X i) → ℝ≥0∞} (hf₃ : Measurable f₃) (hf₄ : Measurable f₄)
    (h : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊓ y) * f₄ (x ⊔ y)) (x y : ∀ i, X i) :
    (∫⋯∫⁻_s, f₁ ∂μ) x * (∫⋯∫⁻_s, f₂ ∂μ) y ≤
      (∫⋯∫⁻_s, f₃ ∂μ) (x ⊓ y) * (∫⋯∫⁻_s, f₄ ∂μ) (x ⊔ y) := by
  refine lintegral_pi_mul_lintegral_pi_le_of_mul_le_inf_mul_sup
    (hf₃.comp measurable_updateFinset).aemeasurable
    (hf₄.comp measurable_updateFinset).aemeasurable fun t u ↦ ?_
  simpa only [Function.updateFinset_inf, Function.updateFinset_sup] using
    h (Function.updateFinset x s t) (Function.updateFinset y s u)

/-! ### The FKG inequality -/

variable {w : (∀ i, X i) → ℝ≥0∞}

/-- **The FKG inequality for functions with values in `[0, ∞]`.** Let `ν` be the measure with a
log-supermodular density `w` against a finite product of σ-finite measures on linear orders. Then
`(∫ F dν) * ∫ G dν ≤ ν(univ) * ∫ F G dν` for functions `F` and `G` that are monotone in every
coordinate. -/
theorem lintegral_mul_lintegral_le_measure_univ_mul_lintegral_mul_withDensity_pi
    (hw : AEMeasurable w (Measure.pi μ)) (hw' : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
    {F G : (∀ i, X i) → ℝ≥0∞} (hF : Monotone F) (hG : Monotone G)
    (hFm : AEMeasurable F ((Measure.pi μ).withDensity w))
    (hGm : AEMeasurable G ((Measure.pi μ).withDensity w)) :
    (∫⁻ x, F x ∂(Measure.pi μ).withDensity w) * ∫⁻ x, G x ∂(Measure.pi μ).withDensity w ≤
      (Measure.pi μ).withDensity w Set.univ *
        ∫⁻ x, F x * G x ∂(Measure.pi μ).withDensity w := by
  have hwFG : AEMeasurable (w * fun x ↦ F x * G x) (Measure.pi μ) :=
    hw.mul_of_withDensity (hFm.mul hGm)
  rw [lintegral_withDensity_eq_lintegral_mul₀' hw hFm,
    lintegral_withDensity_eq_lintegral_mul₀' hw hGm,
    lintegral_withDensity_eq_lintegral_mul₀' hw (g := fun x ↦ F x * G x) (hFm.mul hGm),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lintegral_pi_mul_lintegral_pi_le_of_mul_le_inf_mul_sup hw hwFG fun x y ↦ ?_
  simp only [Pi.mul_apply]
  calc w x * F x * (w y * G y) = w x * w y * (F x * G y) := by ring
    _ ≤ w (x ⊓ y) * w (x ⊔ y) * (F (x ⊔ y) * G (x ⊔ y)) :=
      mul_le_mul' (hw' x y) (mul_le_mul' (hF le_sup_left) (hG le_sup_right))
    _ = w (x ⊓ y) * (w (x ⊔ y) * (F (x ⊔ y) * G (x ⊔ y))) := by ring

end Pi

section Association

variable {Ω : Type*} [MeasurableSpace Ω] [Preorder Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

/-- The passage from `[0, ∞]`-valued to real functions in an association inequality, for functions
bounded below. -/
private theorem
    integral_mul_integral_le_measureReal_univ_mul_integral_mul_of_forall_lintegral_of_bddBelow
    (h : ∀ F G : Ω → ℝ≥0∞, Monotone F → Monotone G → AEMeasurable F ν → AEMeasurable G ν →
      (∫⁻ x, F x ∂ν) * ∫⁻ x, G x ∂ν ≤ ν Set.univ * ∫⁻ x, F x * G x ∂ν)
    {F G : Ω → ℝ} (hF : Monotone F) (hG : Monotone G) (hFi : Integrable F ν)
    (hGi : Integrable G ν) (hFGi : Integrable (fun x ↦ F x * G x) ν)
    {c : ℝ} (hFc : ∀ x, -c ≤ F x) (hGc : ∀ x, -c ≤ G x) :
    (∫ x, F x ∂ν) * ∫ x, G x ∂ν ≤ ν.real Set.univ * ∫ x, F x * G x ∂ν := by
  -- Adding `c` makes both functions nonnegative and changes both sides by the same amount.
  have hF₀ (x : Ω) : 0 ≤ F x + c := by linarith [hFc x]
  have hG₀ (x : Ω) : 0 ≤ G x + c := by linarith [hGc x]
  have hc : Integrable (fun _ : Ω ↦ c) ν := integrable_const c
  have hmul (x : Ω) : (F x + c) * (G x + c) = F x * G x + c * F x + c * G x + c * c := by ring
  have hi₁ : Integrable (fun x ↦ F x * G x + c * F x) ν := hFGi.add (hFi.const_mul c)
  have hi₂ : Integrable (fun x ↦ F x * G x + c * F x + c * G x) ν := hi₁.add (hGi.const_mul c)
  have hi : Integrable (fun x ↦ (F x + c) * (G x + c)) ν := by
    simp_rw [hmul]
    exact hi₂.add (integrable_const _)
  have key := h (fun x ↦ ENNReal.ofReal (F x + c)) (fun x ↦ ENNReal.ofReal (G x + c))
    (fun x y hxy ↦ ENNReal.ofReal_le_ofReal (by linarith [hF hxy]))
    (fun x y hxy ↦ ENNReal.ofReal_le_ofReal (by linarith [hG hxy]))
    (hFi.add hc).aemeasurable.ennreal_ofReal (hGi.add hc).aemeasurable.ennreal_ofReal
  simp_rw [← ENNReal.ofReal_mul (hF₀ _)] at key
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ F x + c) (hFi.add hc) (ae_of_all _ hF₀),
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ G x + c) (hGi.add hc) (ae_of_all _ hG₀),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x ↦ mul_nonneg (hF₀ x) (hG₀ x)),
    ← ofReal_measureReal, ← ENNReal.ofReal_mul (integral_nonneg hF₀),
    ← ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg measureReal_nonneg
        (integral_nonneg fun x ↦ mul_nonneg (hF₀ x) (hG₀ x)))] at key
  simp_rw [hmul] at key
  rw [integral_add hFi hc, integral_add hGi hc, integral_add hi₂ (integrable_const _),
    integral_add hi₁ (hGi.const_mul c), integral_add hFGi (hFi.const_mul c)] at key
  simp only [integral_const_mul, integral_const, smul_eq_mul] at key
  linarith

/-- **Association inequalities pass from `[0, ∞]`-valued to real functions.** Let `ν` be a finite
measure such that `(∫ F) * ∫ G ≤ ν(univ) * ∫ F G` for all monotone a.e.-measurable `F` and `G` with
values in `[0, ∞]`. Then the same holds for monotone real `F` and `G` such that `F`, `G` and `F G`
are integrable. -/
theorem integral_mul_integral_le_measureReal_univ_mul_integral_mul_of_forall_lintegral
    (h : ∀ F G : Ω → ℝ≥0∞, Monotone F → Monotone G → AEMeasurable F ν → AEMeasurable G ν →
      (∫⁻ x, F x ∂ν) * ∫⁻ x, G x ∂ν ≤ ν Set.univ * ∫⁻ x, F x * G x ∂ν)
    {F G : Ω → ℝ} (hF : Monotone F) (hG : Monotone G) (hFi : Integrable F ν)
    (hGi : Integrable G ν) (hFGi : Integrable (fun x ↦ F x * G x) ν) :
    (∫ x, F x ∂ν) * ∫ x, G x ∂ν ≤ ν.real Set.univ * ∫ x, F x * G x ∂ν := by
  -- Truncate both functions from below at `-n` and let `n` tend to infinity.
  have hle (t : ℝ) (n : ℕ) : |max t (-n)| ≤ |t| := abs_max_neg_le_abs n.cast_nonneg t
  have hlim (t : ℝ) : Tendsto (fun n : ℕ ↦ max t (-n)) atTop (𝓝 t) :=
    tendsto_nhds_of_eventually_eq (Real.eventually_max_neg_eq t)
  have hmono {H : Ω → ℝ} (hH : Monotone H) (n : ℕ) : Monotone fun x ↦ max (H x) (-n) :=
    fun _ _ hxy ↦ max_le_max_right _ (hH hxy)
  have hFm := hFi.aestronglyMeasurable
  have hGm := hGi.aestronglyMeasurable
  have hmeas {H : Ω → ℝ} (hH : AEStronglyMeasurable H ν) (n : ℕ) :
      AEStronglyMeasurable (fun x ↦ max (H x) (-n)) ν := hH.sup aestronglyMeasurable_const
  have hlimF := tendsto_integral_of_dominated_convergence (fun x ↦ |F x|)
    (F := fun (n : ℕ) x ↦ max (F x) (-n)) (hmeas hFm) hFi.abs
    (fun n ↦ ae_of_all _ fun x ↦ hle (F x) n) (ae_of_all _ fun x ↦ hlim (F x))
  have hlimG := tendsto_integral_of_dominated_convergence (fun x ↦ |G x|)
    (F := fun (n : ℕ) x ↦ max (G x) (-n)) (hmeas hGm) hGi.abs
    (fun n ↦ ae_of_all _ fun x ↦ hle (G x) n) (ae_of_all _ fun x ↦ hlim (G x))
  have hleFG (n : ℕ) (x : Ω) : ‖max (F x) (-n) * max (G x) (-n)‖ ≤ |F x * G x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hle _ n) (hle _ n) (abs_nonneg _) (abs_nonneg _)
  have hlimFG := tendsto_integral_of_dominated_convergence (fun x ↦ |F x * G x|)
    (F := fun (n : ℕ) x ↦ max (F x) (-n) * max (G x) (-n))
    (fun n ↦ (hmeas hFm n).mul (hmeas hGm n)) hFGi.abs
    (fun n ↦ ae_of_all _ (hleFG n)) (ae_of_all _ fun x ↦ (hlim (F x)).mul (hlim (G x)))
  refine le_of_tendsto_of_tendsto' (hlimF.mul hlimG) (hlimFG.const_mul _) fun n ↦ ?_
  exact integral_mul_integral_le_measureReal_univ_mul_integral_mul_of_forall_lintegral_of_bddBelow
    h (hmono hF n) (hmono hG n)
    (hFi.mono (hmeas hFm n) (ae_of_all _ fun x ↦ hle (F x) n))
    (hGi.mono (hmeas hGm n) (ae_of_all _ fun x ↦ hle (G x) n))
    (hFGi.mono ((hmeas hFm n).mul (hmeas hGm n)) (ae_of_all _ (hleFG n)))
    (fun _ ↦ le_max_right _ _) fun _ ↦ le_max_right _ _

end Association

section Pi

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  [∀ i, LinearOrder (X i)] {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
  {w : (∀ i, X i) → ℝ≥0∞}

/-- **The FKG inequality.** Let `ν` be a finite measure with a log-supermodular density `w` against
a finite product of σ-finite measures on linear orders. If the real functions `F` and `G` are
monotone in every coordinate, and `F`, `G` and `F G` are integrable, then
`(∫ F dν) * ∫ G dν ≤ ν(univ) * ∫ F G dν`. Under a probability measure this says that `F` and `G` are
positively correlated. -/
theorem integral_mul_integral_le_measureReal_univ_mul_integral_mul_withDensity_pi
    [IsFiniteMeasure ((Measure.pi μ).withDensity w)]
    (hw : AEMeasurable w (Measure.pi μ)) (hw' : ∀ x y, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y))
    {F G : (∀ i, X i) → ℝ} (hF : Monotone F) (hG : Monotone G)
    (hFi : Integrable F ((Measure.pi μ).withDensity w))
    (hGi : Integrable G ((Measure.pi μ).withDensity w))
    (hFGi : Integrable (fun x ↦ F x * G x) ((Measure.pi μ).withDensity w)) :
    (∫ x, F x ∂(Measure.pi μ).withDensity w) * ∫ x, G x ∂(Measure.pi μ).withDensity w ≤
      ((Measure.pi μ).withDensity w).real Set.univ *
        ∫ x, F x * G x ∂(Measure.pi μ).withDensity w :=
  integral_mul_integral_le_measureReal_univ_mul_integral_mul_of_forall_lintegral
    (fun _ _ ↦ lintegral_mul_lintegral_le_measure_univ_mul_lintegral_mul_withDensity_pi hw hw')
    hF hG hFi hGi hFGi

end Pi

end TauCeti
