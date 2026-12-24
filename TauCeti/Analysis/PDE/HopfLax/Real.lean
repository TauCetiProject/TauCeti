/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Analysis.PDE.HopfLax.Minimizer
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Convex.Legendre.Basic
import TauCeti.Analysis.Convex.Legendre.Regularity
import TauCeti.Analysis.Convex.Subdifferential.Strong.Basic

/-!
# Ordered Hopf–Lax minimizers on the line

For a strictly convex cost, every choice of minimizing starting points is monotone
in the endpoint. At a continuity point of one such choice all choices agree.
Thus only countably many endpoints can admit several minimizers at a fixed positive time.

For a differentiable strictly convex superlinear flux, this gives the Lax–Oleinik
formula for the derivative of the Hopf–Lax potential on each time slice, with the
inverse derivative of the flux evaluated at the minimizing velocity. For a strongly
convex flux we also obtain Oleinik’s one-sided estimate for any two minimizers.

Reference: L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.4.2, Theorem 1,
and §3.4.3, Lemma.
-/

open Filter Set MeasureTheory TauCeti
open scoped Topology NNReal

public section

variable {L g : ℝ → ℝ} {t : ℝ}

/-- Minimizers cannot cross. The starting points for two ordered endpoints are
ordered even if the datum is discontinuous and the minimizers are nonunique. -/
theorem StrictConvexOn.le_of_isMinOn_hopfLax (hL : StrictConvexOn ℝ univ L)
    (ht : 0 < t) {x x' y y' : ℝ} (hx : x < x')
    (hy : IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y)
    (hy' : IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x' - a))) univ y') :
    y ≤ y' := by
  by_contra! h
  -- Swapping the starting points moves both velocities strictly inside the
  -- original interval and preserves their sum.
  let a := t⁻¹ • (x - y)
  let b := t⁻¹ • (x - y')
  let c := t⁻¹ • (x' - y)
  let d := t⁻¹ • (x' - y')
  have hab : a < b := mul_lt_mul_of_pos_left (sub_lt_sub_left h x) (inv_pos.mpr ht)
  have hbd : b < d := mul_lt_mul_of_pos_left (sub_lt_sub_right hx y') (inv_pos.mpr ht)
  have hac : a < c := mul_lt_mul_of_pos_left (sub_lt_sub_right hx y) (inv_pos.mpr ht)
  have hcd : c < d := mul_lt_mul_of_pos_left (sub_lt_sub_left h x') (inv_pos.mpr ht)
  have he : b - a = d - c := by
    simp only [a, b, c, d, smul_eq_mul]
    ring
  have hs := (hL.secant_strict_mono_aux2 (mem_univ _) (mem_univ _) hab hbd).trans
    (hL.secant_strict_mono_aux3 (mem_univ _) (mem_univ _) hac hcd)
  rw [← he, div_lt_div_iff_of_pos_right (sub_pos.mpr hab)] at hs
  have hcost : L b + L c < L a + L d := by linarith
  have h₁ : g y + t * L a ≤ g y' + t * L b := isMinOn_univ_iff.mp hy y'
  have h₂ : g y' + t * L d ≤ g y + t * L c := isMinOn_univ_iff.mp hy' y
  linarith [mul_lt_mul_of_pos_left hcost ht]

/-- Every selection of Hopf–Lax minimizers on a positive time slice is monotone. -/
theorem StrictConvexOn.monotone_of_isMinOn_hopfLax (hL : StrictConvexOn ℝ univ L)
    (ht : 0 < t) {Y : ℝ → ℝ}
    (hY : ∀ x, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ (Y x)) :
    Monotone Y :=
  monotone_iff_forall_lt.mpr fun x x' hx ↦ hL.le_of_isMinOn_hopfLax ht hx (hY x) (hY x')

/-- Given attainment, only countably many endpoints on the line can have
nonunique minimizing starting points at a fixed positive time. -/
theorem StrictConvexOn.countable_not_existsUnique_isMinOn_hopfLax
    (hL : StrictConvexOn ℝ univ L) (ht : 0 < t)
    (h : ∀ x, ∃ y, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y) :
    {x | ¬ ∃! y, IsMinOn (fun a ↦ g a + t * L (t⁻¹ • (x - a))) univ y}.Countable := by
  choose Y hY using h
  refine (hL.monotone_of_isMinOn_hopfLax ht hY).countable_not_continuousAt.mono ?_
  intro x hx (hc : ContinuousAt Y x)
  refine hx ⟨Y x, hY x, fun y hy ↦ le_antisymm ?_ ?_⟩
  · exact ge_of_tendsto (hc.continuousWithinAt (s := Ioi x))
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hL.le_of_isMinOn_hopfLax ht hz hy (hY z))
  · exact le_of_tendsto (hc.continuousWithinAt (s := Iio x))
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hL.le_of_isMinOn_hopfLax ht hz (hY z) hy)

variable {K : ℝ≥0} {f : ℝ → ℝ}

/-- The Lax–Oleinik derivative formula for any selection of minimizers.
At each positive time the formula holds almost everywhere in space for any measure
that vanishes on singletons. -/
theorem LipschitzWith.ae_hasDerivAt_hopfLax_legendreTransformToReal
    {μ : Measure ℝ} [NullSingletonClass μ]
    (hg : LipschitzWith K g) (hf : StrictConvexOn ℝ univ f)
    (hs : Tendsto (fun p ↦ f p / ‖p‖) (cocompact ℝ) atTop)
    (hd : Differentiable ℝ f) (ht : 0 < t) :
    ∀ᵐ x ∂μ, ∀ y, IsMinOn (fun a ↦ g a + t * legendreTransformToReal f (t⁻¹ • (x - a)))
      univ y → HasDerivAt (hopfLax (legendreTransformToReal f) g t)
        (Function.invFun (deriv f) ((x - y) / t)) x := by
  have hL := hd.strictConvexOn_legendreTransformToReal_of_superlinear hs
  have hfin := hd.continuous.lowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear hs
  have hLs :=
    hd.continuous.upperSemicontinuous.tendsto_legendreTransformToReal_div_norm_cocompact_atTop hfin
  have hcount := hL.countable_not_existsUnique_isMinOn_hopfLax ht (g := g) fun x ↦ by
    obtain ⟨y, hy, -⟩ := hg.exists_isMinOn_hopfLax
      (continuous_legendreTransformToReal hfin).lowerSemicontinuous hLs ht x
    exact ⟨y, hy⟩
  rw [ae_iff]
  refine measure_mono_null ?_ (hcount.measure_zero μ)
  intro x hx hu
  apply hx
  intro y hy
  rw [hf.invFun_deriv_eq_gradient_legendreTransformToReal hs hd, div_eq_inv_mul]
  exact (hg.hasGradientAt_hopfLax_legendreTransformToReal_of_unique hf hs ht hy
    (fun z hz ↦ hu.unique hz hy)).hasDerivAt'

/-- Oleinik's one-sided inequality for the Lax–Oleinik formula. At a shock either
endpoint may use any minimizer. No regularity of the initial potential is needed. -/
theorem StrongConvexOn.invFun_deriv_sub_le_of_isMinOn_hopfLax {θ : ℝ}
    (hf : StrongConvexOn univ θ f) (hθ : 0 < θ) (hd : Differentiable ℝ f)
    (ht : 0 < t) {x x' y y' : ℝ} (hx : x < x')
    (hy : IsMinOn (fun a ↦ g a + t * legendreTransformToReal f (t⁻¹ • (x - a))) univ y)
    (hy' : IsMinOn (fun a ↦ g a + t * legendreTransformToReal f (t⁻¹ • (x' - a))) univ y') :
    Function.invFun (deriv f) ((x' - y') / t) - Function.invFun (deriv f) ((x - y) / t) ≤
      (x' - x) / (θ * t) := by
  have hs := hf.tendsto_div_norm_cocompact_atTop hθ
  have hc := hf.strictConvexOn hθ
  have hyy := (hd.strictConvexOn_legendreTransformToReal_of_superlinear hs).le_of_isMinOn_hopfLax
    ht hx hy hy'
  rw [hc.invFun_deriv_eq_gradient_legendreTransformToReal hs hd]
  let G := gradient (legendreTransformToReal f)
  have hsub (v : ℝ) : v ∈ subdifferential (innerₗ ℝ) (fun z ↦ (f z : EReal)) (G v) :=
    (hc.mem_subdifferential_iff_eq_gradient_legendreTransformToReal_of_superlinear hs _ v).2 rfl
  let v := (x - y) / t
  let w := (x' - y') / t
  rcases le_or_gt (G w) (G v) with h | h
  · exact (sub_nonpos.mpr h).trans (div_nonneg (sub_nonneg.mpr hx.le) (mul_pos hθ ht).le)
  have hm := hf.le_apply_sub_of_mem_subdifferential (innerₗ ℝ) (hsub w) (hsub v)
  simp only [innerₗ_apply_apply, Real.inner_apply, Real.norm_eq_abs,
    sq_abs] at hm
  have hb : θ * (G w - G v) ≤ w - v := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr h)).mp
    linarith
  have hv : w - v ≤ (x' - x) / t := by
    dsimp only [v, w]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  rw [mul_comm θ, ← div_div, le_div_iff₀ hθ, mul_comm]
  exact hb.trans hv
