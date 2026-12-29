/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.ODE.Jost.Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Asymptotics.Volterra.Weighted
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The Volterra equation of the Jost solutions

Let `q : ℝ → ℂ` be a potential and `Im k ≥ 0`. A solution `f` of `-f'' + q f = k² f` with
`f(x) ~ e^{ikx}` at `+∞` is `f(x) = e^{ikx} m(x)`, where `m` solves the Volterra equation

  `m(x) = 1 + ∫_x^∞ D_k(y - x) q(y) m(y) dy`

with the kernel `D_k` of `TauCeti.jostKernel`. If `(1 + |x|) q(x)` is integrable on every half-line
`(a, ∞)`, this equation has exactly one solution that is bounded on every `[a, ∞)`.
No condition is imposed on `q` at `-∞`, where the solution may grow.

The mirror equation `m(x) = 1 + ∫_{-∞}^x D_k(x - y) q(y) m(y) dy` belongs to solutions with
`f(x) ~ e^{-ikx}` at `-∞`; reflecting the line exchanges the two.

## Main definitions and results

* `TauCeti.IsJostVolterra`, `TauCeti.IsJostVolterraLeft`: the two Volterra equations, and
  `TauCeti.isJostVolterraLeft_iff_comp_neg`, which relates them by reflection.
* `TauCeti.existsUnique_isJostVolterra`, `TauCeti.existsUnique_isJostVolterraLeft`: existence and
  uniqueness of the solution bounded on half-lines.
* `TauCeti.IsJostVolterra.norm_sub_one_le`: the estimate
  `‖m(x) - 1‖ ≤ (1 + max (-x) 0) (exp (σ(x) / (1 + ‖k‖)) - 1)`, `σ(x) = ∫_x^∞ (1 + |y|) ‖q(y)‖ dy`,
  uniform in `k`; `TauCeti.IsJostVolterra.norm_sub_one_le_div_mul` is the form linear in `σ(x)`.
* `TauCeti.IsJostVolterra.norm_sub_one_le_exp_div`: for `k ≠ 0` the estimate
  `‖m(x) - 1‖ ≤ exp (τ(x) / ‖k‖) - 1`, `τ(x) = ∫_x^∞ ‖q(y)‖ dy`.
* `TauCeti.isJostVolterra_of_hasDerivAt`: a criterion identifying explicit solutions.
* `TauCeti.IsJostVolterra.hasDerivAt`: `m'(x) = -∫_x^∞ e^{2ik(y - x)} q(y) m(y) dy`.

## Implementation notes

The functions `m` are not assumed measurable. The Bochner integral of a function that is not almost
everywhere strongly measurable is zero, so a solution could a priori exploit this convention;
`TauCeti.IsJostVolterra.aestronglyMeasurable_mul` shows that this does not happen, because the
kernel has only countably many zeros.

## References

* L. D. Faddeev, *Properties of the S-matrix of the one-dimensional Schrödinger equation*,
  Trudy Mat. Inst. Steklov 73 (1964), 314–336, (1.5)–(1.8).
* P. Deift and E. Trubowitz, *Inverse scattering on the line*, Comm. Pure Appl. Math. 32 (1979),
  121–251, Lemma 2.1, pp. 130–131.
* V. A. Marchenko, *Sturm–Liouville Operators and Applications*, Birkhäuser, 1986, Lemma 3.1.3,
  pp. 179–181.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 6, §10, for the
  general theory of Volterra equations.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace TauCeti

variable {q m m₁ m₂ : ℝ → ℂ} {k : ℂ}

/-! ### The two equations -/

/-- The Volterra equation `m(x) = 1 + ∫_x^∞ D_k(y - x) q(y) m(y) dy` for `m(x) = e^{-ikx} f(x)`,
where `f` solves `-f'' + q f = k² f` and behaves like `e^{ikx}` at `+∞`. -/
def IsJostVolterra (q : ℝ → ℂ) (k : ℂ) (m : ℝ → ℂ) : Prop :=
  ∀ x, m x = 1 + ∫ y in Ioi x, jostKernel k (y - x) * q y * m y

/-- The Volterra equation `m(x) = 1 + ∫_{-∞}^x D_k(x - y) q(y) m(y) dy` for `m(x) = e^{ikx} f(x)`,
where `f` solves `-f'' + q f = k² f` and behaves like `e^{-ikx}` at `-∞`. -/
def IsJostVolterraLeft (q : ℝ → ℂ) (k : ℂ) (m : ℝ → ℂ) : Prop :=
  ∀ x, m x = 1 + ∫ y in Iio x, jostKernel k (x - y) * q y * m y

/-- The defining equation of `TauCeti.IsJostVolterra`. -/
theorem isJostVolterra_iff :
    IsJostVolterra q k m ↔ ∀ x, m x = 1 + ∫ y in Ioi x, jostKernel k (y - x) * q y * m y :=
  Iff.rfl

/-- The defining equation of `TauCeti.IsJostVolterraLeft`. -/
theorem isJostVolterraLeft_iff :
    IsJostVolterraLeft q k m ↔ ∀ x, m x = 1 + ∫ y in Iio x, jostKernel k (x - y) * q y * m y :=
  Iff.rfl

/-- Reflecting the line turns the equation at `-∞` into the equation at `+∞` for the reflected
potential. -/
theorem isJostVolterraLeft_iff_comp_neg :
    IsJostVolterraLeft q k m ↔ IsJostVolterra (fun x ↦ q (-x)) k (fun x ↦ m (-x)) := by
  have h (x : ℝ) : ∫ y in Ioi x, jostKernel k (y - x) * q (-y) * m (-y) =
      ∫ y in Iio (-x), jostKernel k (-x - y) * q y * m y := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp [neg_add_eq_sub]
  simp only [IsJostVolterraLeft, IsJostVolterra, h]
  exact neg_surjective.forall

/-- Reflecting the line turns the equation at `+∞` into the equation at `-∞` for the reflected
potential. -/
theorem isJostVolterra_iff_left_comp_neg :
    IsJostVolterra q k m ↔ IsJostVolterraLeft (fun x ↦ q (-x)) k (fun x ↦ m (-x)) := by
  simp [isJostVolterraLeft_iff_comp_neg]

/-- For the zero potential the equation says that `m` is the constant one. -/
@[simp]
theorem isJostVolterra_zero : IsJostVolterra 0 k m ↔ m = 1 := by
  simp [IsJostVolterra, funext_iff]

/-- A twice differentiable function with `m'' = q m - 2ik m'` and `m → 1` at `+∞` solves the
Volterra equation, provided the integral in the equation converges and `D_k(y - x) m'(y) → 0` as
`y → ∞`.
This identifies explicit solutions. -/
theorem isJostVolterra_of_hasDerivAt {m' : ℝ → ℂ} (hm : ∀ x, HasDerivAt m (m' x) x)
    (hm' : ∀ x, HasDerivAt m' (q x * m x - 2 * Complex.I * k * m' x) x)
    (hint : ∀ x, IntegrableOn (fun y ↦ jostKernel k (y - x) * q y * m y) (Ioi x))
    (h₁ : Tendsto m atTop (𝓝 1))
    (h₀ : ∀ x, Tendsto (fun y ↦ jostKernel k (y - x) * m' y) atTop (𝓝 0)) :
    IsJostVolterra q k m := by
  intro x
  -- `D_k(y - x) m'(y) - m(y)` is a primitive of the integrand
  have hd (y : ℝ) : HasDerivAt (fun y ↦ jostKernel k (y - x) * m' y - m y)
      (jostKernel k (y - x) * q y * m y) y := by
    refine ((((hasDerivAt_jostKernel k (y - x)).comp_sub_const y x).mul (hm' y)).sub
      (hm y)).congr_deriv ?_
    linear_combination -m' y * two_mul_I_mul_jostKernel k (y - x)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ hd y) (hint x) ((h₀ x).sub h₁)]
  simp

/-! ### Measurability and boundedness -/

/-- If the product `q m` is not almost everywhere strongly measurable on `(x, ∞)`, then neither is
the integrand of the Volterra equation at `x`, so the equation reads `m(x) = 1`. -/
private theorem IsJostVolterra.eq_one_of_not_aestronglyMeasurable (hm : IsJostVolterra q k m)
    {x : ℝ} (hx : ¬AEStronglyMeasurable (fun y ↦ q y * m y) (volume.restrict (Ioi x))) :
    m x = 1 := by
  rw [hm x, integral_non_aestronglyMeasurable, add_zero]
  refine fun h ↦ hx ?_
  have hD : AEStronglyMeasurable (fun y ↦ (jostKernel k (y - x))⁻¹) (volume.restrict (Ioi x)) :=
    (((continuous_jostKernel k).comp (continuous_id.sub continuous_const)).measurable.inv
      ).aestronglyMeasurable
  refine (hD.mul h).congr ?_
  filter_upwards [ae_restrict_of_ae (ae_jostKernel_sub_ne_zero k x)] with y hy
  simp [mul_assoc, hy]

/-- For every solution `m` of the Volterra equation, measurable or not, the product `q m` is almost
everywhere strongly measurable, so that the integral in the equation is a genuine one. -/
theorem IsJostVolterra.aestronglyMeasurable_mul (hq : AEStronglyMeasurable q)
    (hm : IsJostVolterra q k m) : AEStronglyMeasurable (fun y ↦ q y * m y) := by
  -- `S` is the up-closed set of `x` for which `q m` is measurable on `(x, ∞)`; `m = 1` off `S`
  set S : Set ℝ := {x | AEStronglyMeasurable (fun y ↦ q y * m y) (volume.restrict (Ioi x))}
  obtain ⟨T, hTS, hTc, hT⟩ := TopologicalSpace.isOpen_biUnion_countable S Ioi fun _ _ ↦ isOpen_Ioi
  set U : Set ℝ := ⋃ x ∈ S, Ioi x
  have hU : AEStronglyMeasurable (fun y ↦ q y * m y) (volume.restrict U) := by
    have : Countable T := hTc.to_subtype
    rw [← hT, biUnion_eq_iUnion]
    exact aestronglyMeasurable_iUnion_iff.2 fun x ↦ hTS x.property
  have hUo : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_Ioi
  have hsub : (Uᶜ ∩ S).Subsingleton := by
    refine fun x hx y hy ↦ le_antisymm ?_ ?_
    · exact not_lt.1 fun h ↦ hx.1 (mem_biUnion hy.2 h)
    · exact not_lt.1 fun h ↦ hy.1 (mem_biUnion hx.2 h)
  have hUc : AEStronglyMeasurable (fun y ↦ q y * m y) (volume.restrict Uᶜ) := by
    refine hq.restrict.congr ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet.compl,
      ae_restrict_of_ae (hsub.countable.ae_notMem volume)] with x hx hxS
    rw [hm.eq_one_of_not_aestronglyMeasurable fun h ↦ hxS ⟨hx, h⟩, mul_one]
  simpa using (aestronglyMeasurable_union_iff (s := U) (t := Uᶜ)).2 ⟨hU, hUc⟩

/-- A function bounded on `[a, ∞)` stays essentially bounded on `(x, ∞)`, `x ≥ a`, after
subtracting one. -/
private theorem isBigO_sub_one_of_bddAbove {a : ℝ} (hb : BddAbove ((fun x ↦ ‖m x‖) '' Ici a))
    {x : ℝ} (hx : a ≤ x) {P : ℝ → ℝ} (hP : ∀ y, 1 ≤ P y) :
    (fun y ↦ m y - 1) =O[ae (volume.restrict (Ioi x))] P := by
  obtain ⟨C, hC⟩ := hb
  refine .of_bound (C + 1) (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
  have h : ‖m y‖ ≤ C := hC (mem_image_of_mem _ (hx.trans (mem_Ioi.1 hy).le))
  have h0 : 0 ≤ C := (norm_nonneg _).trans h
  calc ‖m y - 1‖ ≤ ‖m y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (C + 1) * 1 := by simpa using h
    _ ≤ (C + 1) * ‖P y‖ := by
      gcongr
      exact (hP y).trans (Real.le_norm_self _)

/-- The Volterra equation for `m` as an inhomogeneous one for `m - 1`, in the form of the general
theory. -/
private theorem IsJostVolterra.sub_one_eq (hm : IsJostVolterra q k m) (x : ℝ) :
    m x - 1 = ∫ y in Ioi x, jostKernel k (y - x) • (q y + q y • (m y - 1)) := by
  rw [hm x, add_sub_cancel_left]
  simp only [smul_eq_mul]
  congr! 2 with y
  ring

/-! ### Potentials with a finite first moment at infinity -/

/-- A potential with finite first moment on a right half-line is integrable there. -/
theorem integrableOn_Ioi_of_integrableOn_moment {a : ℝ}
    (hq : IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) : IntegrableOn q (Ioi a) := by
  have hc : Continuous fun x : ℝ ↦ (1 + |x|)⁻¹ :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 + |x|).inv₀ fun x ↦ by positivity
  have hqm : AEStronglyMeasurable q (volume.restrict (Ioi a)) :=
    (hc.aestronglyMeasurable.smul hq.aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ inv_smul_smul₀ (by positivity : 1 + |x| ≠ 0) (q x))
  refine Integrable.mono hq hqm (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg _) ((by simp : 1 ≤ 1 + |x|).trans (Real.le_norm_self _))

/-- A potential with finite first moment at `+∞` is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_of_integrableOn_moment
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) : AEStronglyMeasurable q :=
  LocallyIntegrable.aestronglyMeasurable fun x ↦
    ⟨Ioi (x - 1), Ioi_mem_nhds (sub_one_lt x), integrableOn_Ioi_of_integrableOn_moment (hq _)⟩

/-- The weighted norm `(1 + |x|) ‖q(x)‖` is integrable where `(1 + |x|) q(x)` is. -/
private theorem integrableOn_moment_norm {a : ℝ}
    (hq : IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    IntegrableOn (fun x ↦ (1 + |x|) * ‖q x‖) (Ioi a) := by
  refine hq.norm.congr (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Reflecting the line exchanges finite first moments at `+∞` and at `-∞`. -/
theorem integrableOn_moment_comp_neg_iff :
    (∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q (-x)) (Ioi a)) ↔
      ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a) := by
  refine neg_surjective.forall.trans (forall_congr' fun a ↦ ?_)
  simpa [Function.comp_def] using
    ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x ↦ (1 + |x|) • q x) (s := Iio a))

/-- Reflecting the line exchanges boundedness on `[a, ∞)` and on `(-∞, -a]`. -/
private theorem bddAbove_norm_comp_neg_Ici_iff {a : ℝ} :
    BddAbove ((fun x ↦ ‖m (-x)‖) '' Ici a) ↔ BddAbove ((fun x ↦ ‖m x‖) '' Iic (-a)) := by
  rw [← image_neg_Ici, image_image]

/-- Reflecting the line exchanges boundedness on right and on left half-lines. -/
theorem bddAbove_norm_comp_neg_iff :
    (∀ a, BddAbove ((fun x ↦ ‖m (-x)‖) '' Ici a)) ↔ ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Iic a) := by
  refine (forall_congr' fun _ ↦ bddAbove_norm_comp_neg_Ici_iff).trans ?_
  exact ⟨fun h a ↦ neg_neg a ▸ h (-a), fun h a ↦ h (-a)⟩

/-! ### Estimates and uniqueness -/

/-- For `Im k ≥ 0` a solution of the Volterra equation bounded on `[x, ∞)` satisfies
`‖m(x) - 1‖ ≤ (1 + max (-x) 0) (exp (σ(x) / (1 + ‖k‖)) - 1)` with
`σ(x) = ∫_x^∞ (1 + |y|) ‖q(y)‖ dy`. This contains the growth of `m` at `-∞`, its limit at `+∞` and
its decay to one for large `k`. -/
theorem IsJostVolterra.norm_sub_one_le (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    {x : ℝ} (hq : IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi x))
    (hb : BddAbove ((fun x ↦ ‖m x‖) '' Ici x)) :
    ‖m x - 1‖ ≤ (1 + max (-x) 0) *
      (Real.exp ((∫ y in Ioi x, (1 + |y|) * ‖q y‖) / (1 + ‖k‖)) - 1) := by
  -- the kernel is dominated by `P y * Q v` with `P y = 1 + max (-y) 0`
  have hKle (y v : ℝ) (hv : y < v) : ‖jostKernel k (v - y)‖ ≤
      (1 + max (-y) 0) * ((1 + |v|) / (1 + max (-v) 0) / (1 + ‖k‖)) := by
    refine (norm_jostKernel_le_div hk (sub_nonneg.2 hv.le)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    rcases le_total 0 v with h | h <;> rcases le_total 0 y with h' | h' <;>
      simp only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, h, h',
        neg_nonneg, neg_nonpos] <;> nlinarith
  have hJ (v : ℝ) : (1 + |v|) / (1 + max (-v) 0) / (1 + ‖k‖) * ‖q v‖ ≤
      1 * ((1 + |v|) * ‖q v‖ / (1 + ‖k‖)) := by
    rw [one_mul, div_right_comm, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_self (by positivity) (by simp)
  have key := norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae (x := x) (c := 1)
    (K := fun x y ↦ jostKernel k (y - x)) (J := q) (ψ := q) (h := fun y ↦ m y - 1)
    (P := fun y ↦ 1 + max (-y) 0) (Q := fun v ↦ (1 + |v|) / (1 + max (-v) 0) / (1 + ‖k‖))
    (G := fun v ↦ (1 + |v|) * ‖q v‖ / (1 + ‖k‖)) (fun y _ ↦ by positivity)
    (fun y _ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ hKle y v hv)
    (ae_of_all _ fun v ↦ le_of_eq (by field_simp)) (ae_of_all _ hJ)
    ((integrableOn_moment_norm hq).div_const _)
    (fun y _ ↦ hm.sub_one_eq y) (isBigO_sub_one_of_bddAbove hb le_rfl (by simp))
  simpa [integral_div] using key

/-- For `Im k ≥ 0` a solution of the Volterra equation bounded on `[x, ∞)` satisfies
`‖m(x) - 1‖ ≤ (1 + max (-x) 0) / (1 + ‖k‖) * (σ(x) * exp (σ(x)))` with
`σ(x) = ∫_x^∞ (1 + |y|) ‖q(y)‖ dy`: the form of `TauCeti.IsJostVolterra.norm_sub_one_le` that is
linear in the tail of the potential. -/
theorem IsJostVolterra.norm_sub_one_le_div_mul (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    {x : ℝ} (hq : IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi x))
    (hb : BddAbove ((fun x ↦ ‖m x‖) '' Ici x)) :
    ‖m x - 1‖ ≤ (1 + max (-x) 0) / (1 + ‖k‖) *
      ((∫ y in Ioi x, (1 + |y|) * ‖q y‖) * Real.exp (∫ y in Ioi x, (1 + |y|) * ‖q y‖)) := by
  refine (hm.norm_sub_one_le hk hq hb).trans ?_
  set σ := ∫ y in Ioi x, (1 + |y|) * ‖q y‖
  have hσ : 0 ≤ σ := integral_nonneg fun y ↦ by positivity
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  calc Real.exp (σ / (1 + ‖k‖)) - 1
      ≤ σ / (1 + ‖k‖) * Real.exp (σ / (1 + ‖k‖)) := by
        have h := abs_exp_sub_one_le_mul_exp_abs (σ / (1 + ‖k‖))
        rw [abs_of_nonneg (by positivity : 0 ≤ σ / (1 + ‖k‖))] at h
        exact (le_abs_self _).trans h
    _ ≤ σ / (1 + ‖k‖) * Real.exp σ := by
        gcongr
        exact div_le_self hσ (by simp)
    _ = σ * Real.exp σ / (1 + ‖k‖) := by ring

/-- For `Im k ≥ 0` and `k ≠ 0` a solution of the Volterra equation bounded on `[x, ∞)`
satisfies `‖m(x) - 1‖ ≤ exp (τ(x) / ‖k‖) - 1` with `τ(x) = ∫_x^∞ ‖q(y)‖ dy`. The potential only
needs to be integrable at `+∞`, and if it is integrable on the line the bound is uniform in
`x`. -/
theorem IsJostVolterra.norm_sub_one_le_exp_div (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    (hk₀ : k ≠ 0) {x : ℝ} (hq : IntegrableOn q (Ioi x))
    (hb : BddAbove ((fun x ↦ ‖m x‖) '' Ici x)) :
    ‖m x - 1‖ ≤ Real.exp ((∫ y in Ioi x, ‖q y‖) / ‖k‖) - 1 := by
  simpa [integral_const_mul, div_eq_inv_mul] using
    norm_volterra_solution_le_exp_sub_one_of_isBigO_ae (x := x)
      (K := fun x y ↦ jostKernel k (y - x)) (J := q) (ψ := q) (h := fun y ↦ m y - 1)
      (Q := fun _ ↦ ‖k‖⁻¹)
      (fun y _ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : y < v) ↦
        norm_jostKernel_le_inv_norm hk hk₀ (sub_nonneg.2 hv.le))
      (.of_forall fun _ ↦ le_rfl) (fun y _ ↦ hm.sub_one_eq y) (hq.norm.const_mul _)
      (isBigO_sub_one_of_bddAbove hb le_rfl fun _ ↦ le_rfl)

/-- The mirror image of `TauCeti.IsJostVolterra.norm_sub_one_le`: for `Im k ≥ 0` a solution of the
equation at `-∞` bounded on `(-∞, x]` satisfies
`‖m(x) - 1‖ ≤ (1 + max x 0) (exp (σ(x) / (1 + ‖k‖)) - 1)` with
`σ(x) = ∫_{-∞}^x (1 + |y|) ‖q(y)‖ dy`. -/
theorem IsJostVolterraLeft.norm_sub_one_le (hm : IsJostVolterraLeft q k m) (hk : 0 ≤ k.im)
    {x : ℝ} (hq : IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio x))
    (hb : BddAbove ((fun x ↦ ‖m x‖) '' Iic x)) :
    ‖m x - 1‖ ≤ (1 + max x 0) *
      (Real.exp ((∫ y in Iio x, (1 + |y|) * ‖q y‖) / (1 + ‖k‖)) - 1) := by
  have hq' := IntegrableOn.comp_neg_Ioi (c := -x) (f := fun y ↦ (1 + |y|) • q y)
    (by simpa only [neg_neg] using hq)
  have h := (isJostVolterraLeft_iff_comp_neg.1 hm).norm_sub_one_le hk (x := -x)
    (by simpa only [abs_neg] using hq')
    (bddAbove_norm_comp_neg_Ici_iff.2 (by simpa using hb))
  have hi := integral_comp_neg_Ioi (-x) fun y ↦ (1 + |y|) * ‖q y‖
  simp only [abs_neg, neg_neg, integral_Iic_eq_integral_Iio] at hi
  simpa only [neg_neg, hi] using h

/-- The mirror image of `TauCeti.IsJostVolterra.norm_sub_one_le_exp_div`: for `Im k ≥ 0` and `k ≠ 0`
a solution of the equation at `-∞` bounded on `(-∞, x]` satisfies
`‖m(x) - 1‖ ≤ exp (τ(x) / ‖k‖) - 1` with `τ(x) = ∫_{-∞}^x ‖q(y)‖ dy`. -/
theorem IsJostVolterraLeft.norm_sub_one_le_exp_div (hm : IsJostVolterraLeft q k m) (hk : 0 ≤ k.im)
    (hk₀ : k ≠ 0) {x : ℝ} (hq : IntegrableOn q (Iio x))
    (hb : BddAbove ((fun x ↦ ‖m x‖) '' Iic x)) :
    ‖m x - 1‖ ≤ Real.exp ((∫ y in Iio x, ‖q y‖) / ‖k‖) - 1 := by
  have h := (isJostVolterraLeft_iff_comp_neg.1 hm).norm_sub_one_le_exp_div hk hk₀ (x := -x)
    (IntegrableOn.comp_neg_Ioi (by simpa using hq))
    (bddAbove_norm_comp_neg_Ici_iff.2 (by simpa using hb))
  have hi := integral_comp_neg_Ioi (-x) fun y ↦ ‖q y‖
  simp only [neg_neg, integral_Iic_eq_integral_Iio] at hi
  simpa only [neg_neg, hi] using h

/-- The Volterra equation has at most one solution bounded on every right half-line. -/
theorem IsJostVolterra.unique (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (h₁ : IsJostVolterra q k m₁) (hb₁ : ∀ a, BddAbove ((fun x ↦ ‖m₁ x‖) '' Ici a))
    (h₂ : IsJostVolterra q k m₂) (hb₂ : ∀ a, BddAbove ((fun x ↦ ‖m₂ x‖) '' Ici a)) :
    m₁ = m₂ := by
  funext x
  set a := x - 1
  have hqm := aestronglyMeasurable_of_integrableOn_moment hq
  have hKle (y : ℝ) (hy : a < y) : ∀ᵐ v ∂volume.restrict (Ioi y),
      ‖jostKernel k (v - y)‖ ≤ (fun _ ↦ 1 + |a|) y * (1 + |v|) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
      norm_jostKernel_sub_le hk (le_of_lt hy) (le_of_lt hv)
  have hΦ (y : ℝ) : IntegrableOn (fun v ↦ (1 + |v|) * ‖q v‖) (Ioi y) :=
    integrableOn_moment_norm (hq y)
  have hΨ (y : ℝ) : IntegrableOn (fun v ↦ (fun _ ↦ 1 + |a|) v * (1 + |v|) * ‖q v‖) (Ioi y) := by
    simpa only [IntegrableOn, mul_assoc] using (hΦ y).const_mul (1 + |a|)
  have hO {m : ℝ → ℂ} (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) (y : ℝ) :
      (fun v ↦ m v - 1) =O[ae (volume.restrict (Ioi y))] fun _ ↦ 1 + |a| :=
    isBigO_sub_one_of_bddAbove (hb y) le_rfl (by simp)
  have hint {m : ℝ → ℂ} (h : IsJostVolterra q k m)
      (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) (y : ℝ) (hy : y ∈ Ioi a) :
      IntegrableOn (fun v ↦ jostKernel k (v - y) • (q v + q v • (m v - 1))) (Ioi y) := by
    refine integrableOn_volterra_of_isBigO (K := fun x y ↦ jostKernel k (y - x))
      (C := 1 + |a|) (hKle y hy) (hΦ y) (hΨ y) ?_ (hO hb y)
    have hc : Continuous fun v ↦ jostKernel k (v - y) := by fun_prop
    refine (hc.aestronglyMeasurable.mul (h.aestronglyMeasurable_mul hqm)).restrict.congr
      (ae_of_all _ fun v ↦ ?_)
    simp only [Pi.mul_apply, smul_eq_mul]
    ring
  have := volterra_solution_unique_of_integrableOn (a := a)
    (K := fun x y ↦ jostKernel k (y - x)) (J := q) (ψ := q) hKle (fun y _ ↦ hΨ y)
    (hint h₁ hb₁) (hint h₂ hb₂) (fun y _ ↦ h₁.sub_one_eq y) (fun y _ ↦ h₂.sub_one_eq y)
    (fun y _ ↦ hO hb₁ y) (fun y _ ↦ hO hb₂ y) (mem_Ioi.2 (sub_one_lt x))
  exact sub_left_injective this

/-! ### Existence -/

/-- The separable bound for the kernel `D_k(ξ - v) / (1 + |v|)` of the weighted equation. -/
private theorem sub_div_le_weight {ξ v : ℝ} (h : v < ξ) :
    (ξ - v) / (1 + |v|) ≤ (1 + max ξ 0) * (1 + max v 0)⁻¹ := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 v with hv | hv <;> rcases le_total 0 ξ with hξ | hξ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, max_eq_left, max_eq_right, hv, hξ] <;> nlinarith

/-- The bound on the kernel of the weighted equation. -/
private theorem norm_jostKernel_mul_inv_le (hk : 0 ≤ k.im) {ξ v : ℝ} (hv : v < ξ) :
    ‖jostKernel k (ξ - v) * ((1 + |v| : ℝ) : ℂ)⁻¹‖ ≤ (1 + max ξ 0) * (1 + max v 0)⁻¹ := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  refine le_trans ?_ (sub_div_le_weight hv)
  gcongr
  exact norm_jostKernel_le hk (sub_nonneg.2 hv.le)

/-- The bound on the derivative of the kernel of the weighted equation. -/
private theorem norm_exp_mul_inv_le (hk : 0 ≤ k.im) {ξ v : ℝ} (hv : v < ξ) :
    ‖Complex.exp (2 * Complex.I * k * (ξ - v : ℝ)) * ((1 + |v| : ℝ) : ℂ)⁻¹‖ ≤
      (1 + max ξ 0) * (1 + max v 0)⁻¹ := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  · exact (norm_exp_two_mul_I_mul_le_one hk (sub_nonneg.2 hv.le)).trans (by simp)
  · exact max_le (le_abs_self v) (abs_nonneg v)

/-- Existence of a continuous solution of the equation at `-∞`, bounded on left half-lines. This is
Olver's weighted Volterra theorem on the whole line with coefficient `(1 + |v|) q(v)`. -/
private theorem exists_isJostVolterraLeft (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) :
    ∃ m : ℝ → ℂ, IsJostVolterraLeft q k m ∧ Continuous m ∧
      ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Iic a) := by
  have hinv : Continuous fun v : ℝ ↦ ((1 + |v| : ℝ) : ℂ)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun v ↦ Complex.ofReal_ne_zero.2 (by positivity)
  obtain ⟨h, hc, heq, hle⟩ := exists_weightedVolterra_solution_of_eq (I := univ) isOpen_univ
    ordConnected_univ (K := fun ξ v ↦ jostKernel k (ξ - v) * ((1 + |v| : ℝ) : ℂ)⁻¹)
    (K₁ := fun ξ v ↦ Complex.exp (2 * Complex.I * k * (ξ - v : ℝ)) * ((1 + |v| : ℝ) : ℂ)⁻¹)
    (J := fun _ ↦ (1 : ℂ)) (ψ₀ := fun v ↦ (1 + |v|) • q v) (P₀ := fun ξ ↦ 1 + max ξ 0)
    (P₁ := fun ξ ↦ 1 + max ξ 0) (Q := fun v ↦ (1 + max v 0)⁻¹) (κ := 1) (κ₀ := 1)
    (fun ξ _ ↦ by fun_prop) (fun v _ ↦ by fun_prop)
    (fun ξ _ v _ ↦ ((hasDerivAt_jostKernel k (ξ - v)).comp_sub_const ξ v).mul_const _)
    (by simp) (by fun_prop) (by fun_prop) (by fun_prop)
    (Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun v ↦ by positivity))
    (fun ξ _ ↦ by positivity) (fun ξ _ ↦ by positivity)
    (fun ξ _ v hv ↦ norm_jostKernel_mul_inv_le hk hv.1)
    (fun ξ _ v hv ↦ norm_exp_mul_inv_le hk hv.1) (fun ξ _ ↦ by simpa using hq ξ)
    (fun v _ ↦ by simpa using inv_le_one_of_one_le₀ (by simp))
    (fun v _ ↦ (mul_inv_cancel₀ (by positivity)).le)
  simp only [inter_univ, mem_univ, forall_const, div_one, mul_one, one_mul] at heq hle
  refine ⟨fun x ↦ 1 + h x, fun x ↦ ?_, continuous_const.add (continuousOn_univ.1 hc.continuousOn),
    fun a ↦ ⟨1 + (1 + max a 0) * (Real.exp (∫ v in Iio a, ‖(1 + |v|) • q v‖) - 1), ?_⟩⟩
  · beta_reduce
    rw [heq x]
    congr! 3 with y
    simp only [smul_eq_mul, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.2 (by positivity : (1 + |y| : ℝ) ≠ 0)]
  · rintro _ ⟨x, hx, rfl⟩
    have hx : x ≤ a := hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    gcongr
    refine (hle x).1.trans ?_
    gcongr
    · exact sub_nonneg.2 (Real.one_le_exp (by positivity))
    · exact .of_forall fun v ↦ norm_nonneg _
    · exact (hq a).norm

/-- Existence of a continuous solution of the equation at `+∞`, bounded on right half-lines. -/
private theorem exists_isJostVolterra (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    ∃ m : ℝ → ℂ, IsJostVolterra q k m ∧ Continuous m ∧
      ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a) := by
  obtain ⟨m, hm, hc, hb⟩ := exists_isJostVolterraLeft (q := fun x ↦ q (-x)) hk
    (integrableOn_moment_comp_neg_iff.1 (by simpa using hq))
  exact ⟨fun x ↦ m (-x), by simpa using isJostVolterraLeft_iff_comp_neg.1 hm,
    hc.comp continuous_neg, bddAbove_norm_comp_neg_iff.2 hb⟩

/-- **Existence and uniqueness of the Jost solution at `+∞`.** If `(1 + |x|) q(x)` is integrable on
every right half-line and `Im k ≥ 0`, then the Volterra equation
`m(x) = 1 + ∫_x^∞ D_k(y - x) q(y) m(y) dy` has exactly one solution that is bounded on every right
half-line. -/
theorem existsUnique_isJostVolterra (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a)) :
    ∃! m : ℝ → ℂ, IsJostVolterra q k m ∧ ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a) := by
  obtain ⟨m, hm, -, hb⟩ := exists_isJostVolterra hk hq
  exact ⟨m, ⟨hm, hb⟩, fun m' hm' ↦ hm'.1.unique hk hq hm'.2 hm hb⟩

/-- **Existence and uniqueness of the Jost solution at `-∞`.** If `(1 + |x|) q(x)` is integrable on
every left half-line and `Im k ≥ 0`, then the Volterra equation
`m(x) = 1 + ∫_{-∞}^x D_k(x - y) q(y) m(y) dy` has exactly one solution that is bounded on every left
half-line. -/
theorem existsUnique_isJostVolterraLeft (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Iio a)) :
    ∃! m : ℝ → ℂ, IsJostVolterraLeft q k m ∧ ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Iic a) := by
  obtain ⟨m, ⟨hm, hb⟩, hu⟩ :=
    existsUnique_isJostVolterra hk (integrableOn_moment_comp_neg_iff.2 hq)
  refine ⟨fun x ↦ m (-x), ⟨isJostVolterraLeft_iff_comp_neg.2 (by simpa using hm),
    bddAbove_norm_comp_neg_iff.1 (by simpa using hb)⟩, fun m' hm' ↦ funext fun x ↦ ?_⟩
  simpa using congrFun (hu (fun x ↦ m' (-x))
    ⟨isJostVolterraLeft_iff_comp_neg.1 hm'.1, bddAbove_norm_comp_neg_iff.2 hm'.2⟩) (-x)

/-! ### Regularity and behaviour at infinity -/

/-- Conjugation maps solutions for `q` and `k` to solutions for `conj q` and `-conj k`. For a real
potential this relates the solutions at `k` and at `-conj k`. -/
theorem IsJostVolterra.conj (hm : IsJostVolterra q k m) :
    IsJostVolterra (fun x ↦ conj (q x)) (-conj k) (fun x ↦ conj (m x)) := by
  intro x
  beta_reduce
  rw [hm x, map_add, map_one, ← integral_conj]
  simp [jostKernel_neg_conj]

/-- The solution of the Volterra equation bounded on right half-lines is continuous. -/
theorem IsJostVolterra.continuous (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) : Continuous m := by
  obtain ⟨m', hm', hc, hb'⟩ := exists_isJostVolterra hk hq
  exact hm.unique hk hq hb hm' hb' ▸ hc

/-- The product of the potential with a bounded solution is integrable on right half-lines. -/
theorem IsJostVolterra.integrableOn_mul (hm : IsJostVolterra q k m)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) (a : ℝ) :
    IntegrableOn (fun y ↦ q y * m y) (Ioi a) := by
  obtain ⟨C, hC⟩ := hb a
  refine ((integrableOn_Ioi_of_integrableOn_moment (hq a)).norm.mul_const C).mono'
    (hm.aestronglyMeasurable_mul (aestronglyMeasurable_of_integrableOn_moment hq)).restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
  rw [norm_mul]
  gcongr
  exact hC (mem_image_of_mem _ (mem_Ioi.1 hy).le)

/-- The solution of the Volterra equation bounded on right half-lines is differentiable, with
`m'(x) = -∫_x^∞ e^{2ik(y - x)} q(y) m(y) dy`. -/
theorem IsJostVolterra.hasDerivAt (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) (x : ℝ) :
    HasDerivAt m (-∫ y in Ioi x, Complex.exp (2 * Complex.I * k * (y - x : ℝ)) * q y * m y) x := by
  set a := x - 1
  have hqm := aestronglyMeasurable_of_integrableOn_moment hq
  have hΦ (y : ℝ) := integrableOn_moment_norm (hq y)
  have hdiag (v : ℝ) : Tendsto (fun s ↦ jostKernel k (v - s)) (𝓝[<] v) (𝓝 0) := by
    have h : Continuous fun s ↦ jostKernel k (v - s) := by fun_prop
    simpa using (h.tendsto v).mono_left nhdsWithin_le_nhds
  have hK (v y : ℝ) : HasDerivAt (fun s ↦ jostKernel k (v - s))
      (-Complex.exp (2 * Complex.I * k * (v - y : ℝ))) y :=
    (hasDerivAt_jostKernel k (v - y)).comp_const_sub v y
  have hO : (fun y ↦ m y - 1) =O[atTop] fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := hb 0
    refine .of_bound (C + 1) ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    simpa using (norm_sub_le (m y) 1).trans (by simpa using hC (mem_image_of_mem _ hy))
  have key := hasDerivAt_volterra_solution (a := a) (K := fun x y ↦ jostKernel k (y - x)) (J := q)
    (ψ := q) (P := fun _ ↦ 1) (Q := fun v ↦ 1 + |v|) (P₁ := fun _ ↦ 1) (h := fun y ↦ m y - 1)
    (K₁ := fun x y ↦ -Complex.exp (2 * Complex.I * k * (y - x : ℝ)))
    (fun x _ ↦ (by fun_prop : Continuous fun y ↦ jostKernel k (y - x)).aestronglyMeasurable)
    hqm.restrict hqm.restrict (by fun_prop : Continuous fun v : ℝ ↦ 1 + |v|).aestronglyMeasurable
    (hΦ a).locallyIntegrableOn
    (fun x hx ↦ ⟨1 + |a|, ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
      norm_jostKernel_sub_le hk (le_of_lt hx) (le_of_lt hv)⟩)
    (fun x _ ↦ hΦ x) (fun x _ ↦ by simpa only [one_mul] using hΦ x)
    (ae_of_all _ fun v ↦ hdiag v) (ae_of_all _ fun v ↦ by fun_prop) (ae_of_all _ fun v y _ ↦ hK v y)
    (fun _ _ _ ↦ ⟨1, by simp⟩)
    (fun x _ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : x < v) ↦ by
      simpa using (norm_exp_two_mul_I_mul_le_one hk (sub_nonneg.2 hv.le)).trans
        (by simp : (1 : ℝ) ≤ 1 + |v|))
    ((hm.continuous hk hq hb).sub continuous_const).continuousOn (fun y _ ↦ hm.sub_one_eq y)
    hO (mem_Ioi.2 (sub_one_lt x))
  have hint : ∫ y in Ioi x, -Complex.exp (2 * Complex.I * k * (y - x : ℝ)) •
      (q y + q y • (m y - 1)) =
      -∫ y in Ioi x, Complex.exp (2 * Complex.I * k * (y - x : ℝ)) * q y * m y := by
    rw [← integral_neg]
    congr! 2 with y
    simp only [smul_eq_mul]
    ring
  exact (hasDerivAt_sub_const_iff 1).1 (hint ▸ key)

/-- The solution of the Volterra equation bounded on right half-lines tends to one at `+∞`. -/
theorem IsJostVolterra.tendsto_atTop (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) : Tendsto m atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun x ↦ 1 * (Real.exp ((∫ y in Ioi x, (1 + |y|) * ‖q y‖) / (1 + ‖k‖)) - 1))
      atTop (𝓝 (1 * (Real.exp (0 / (1 + ‖k‖)) - 1))) :=
    (((Real.continuous_exp.tendsto _).comp
      ((tendsto_integral_Ioi_zero tendsto_id).div_const _)).sub_const 1).const_mul 1
  rw [zero_div, Real.exp_zero, sub_self, mul_zero] at h
  refine squeeze_zero' (.of_forall fun x ↦ norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 0] with x hx
  simpa [hx] using hm.norm_sub_one_le hk (hq x) (hb x)

/-- The derivative of the solution of the Volterra equation tends to zero at `+∞`. -/
theorem IsJostVolterra.tendsto_deriv_atTop (hm : IsJostVolterra q k m) (hk : 0 ≤ k.im)
    (hq : ∀ a, IntegrableOn (fun x ↦ (1 + |x|) • q x) (Ioi a))
    (hb : ∀ a, BddAbove ((fun x ↦ ‖m x‖) '' Ici a)) : Tendsto (deriv m) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun x ↦ ?_) (tendsto_integral_Ioi_zero (μ := volume)
    (f := fun y ↦ ‖q y * m y‖) tendsto_id)
  rw [(hm.hasDerivAt hk hq hb x).deriv, norm_neg]
  refine norm_integral_le_of_norm_le (hm.integrableOn_mul hq hb x).norm
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : x < y) ↦ ?_)
  rw [mul_assoc, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (norm_exp_two_mul_I_mul_le_one hk (sub_nonneg.2 hy.le))

end TauCeti
