/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic actions and weak minimizers

The quadratic kinetic-plus-potential integral accepts a specified weak velocity. A minimizer
is itself an integral primitive with square-integrable velocity and values in the spatial
domain, on an ordered interval. The candidate and its endpoint-fixed competitors must have
interval-integrable action densities, independently of the integrability of their velocities.
Its named projections give the admissibility conditions, action inequality, and path continuity.

## References

* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic kinetic-plus-potential action with a specified weak velocity. The interval
integral is zero when its density is not interval integrable. -/
def quadraticAction (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (u w : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, G (t, u t) (w t) (w t) / 2 + V (t, u t)

/-- Admissibility and minimality of the actual quadratic integral among endpoint-fixed primitives
with square-integrable velocities and values in the specified spatial domain. Both the
candidate and the competitors must separately have interval-integrable action densities. -/
def IsQuadraticActionMinimizerOn (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (V : ℝ × E → ℝ) (U : Set E) (u w : ℝ → E) (a b : ℝ) : Prop :=
  a ≤ b ∧ MapsTo u (Icc a b) U ∧ MemLp w 2 (volume.restrict (Icc a b)) ∧
    (∀ t ∈ Icc a b, u t = u a + ∫ r in a..t, w r) ∧
    IntervalIntegrable (fun t ↦ G (t, u t) (w t) (w t) / 2 + V (t, u t)) volume a b ∧
    ∀ v z : ℝ → E, MemLp z 2 (volume.restrict (Icc a b)) →
      MapsTo v (Icc a b) U → v a = u a → v b = u b →
      (∀ t ∈ Icc a b, v t = v a + ∫ r in a..t, z r) →
      IntervalIntegrable (fun t ↦ G (t, v t) (z t) (z t) / 2 + V (t, v t)) volume a b →
      quadraticAction G V u w a b ≤ quadraticAction G V v z a b

/-- The defining integral of the quadratic action. -/
theorem quadraticAction_def (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (V : ℝ × E → ℝ) (u w : ℝ → E) (a b : ℝ) :
    quadraticAction G V u w a b = ∫ t in a..b,
      G (t, u t) (w t) (w t) / 2 + V (t, u t) := by
  rfl

/-- Continuous coefficients along a compact interval and a square-integrable velocity give an
interval-integrable quadratic action density. -/
theorem intervalIntegrable_quadraticDensity {a b : ℝ} (hab : a ≤ b)
    {G₀ : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {V₀ : ℝ → ℝ} {w : ℝ → E}
    (hG : ContinuousOn G₀ (Icc a b)) (hV : ContinuousOn V₀ (Icc a b))
    (hw : MemLp w 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun t ↦ G₀ t (w t) (w t) / 2 + V₀ t) volume a b := by
  have hGtop := hG.memLp_top_restrict_of_subset_isCompact (f := G₀) (μ := volume)
    isCompact_Icc measurableSet_Icc Subset.rfl
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact ((hGtop.integrable_bilinear_apply hw hw).div_const 2).add hV.integrableOn_Icc

/-- Continuous coefficients along a continuous path in the constraint, together with a
square-integrable velocity, give an interval-integrable quadratic action density. -/
theorem intervalIntegrable_quadraticDensity_of_mapsTo {a b : ℝ} (hab : a ≤ b)
    {K : Set E} {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {u w : ℝ → E}
    (hG : ContinuousOn G (Icc a b ×ˢ K)) (hV : ContinuousOn V (Icc a b ×ˢ K))
    (hu : ContinuousOn u (Icc a b)) (huK : MapsTo u (Icc a b) K)
    (hw : MemLp w 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun t ↦ G (t, u t) (w t) (w t) / 2 + V (t, u t)) volume a b := by
  have hpair := continuousOn_id.prodMk hu
  have hdom : MapsTo (fun t ↦ (t, u t)) (Icc a b) (Icc a b ×ˢ K) :=
    fun _ ht ↦ ⟨ht, huK ht⟩
  exact intervalIntegrable_quadraticDensity hab (hG.comp hpair hdom) (hV.comp hpair hdom) hw

/-- A uniform lower bound `c * ‖v‖²` on the kinetic form and `-B` on the potential
bound the quadratic action from below in terms of the squared `L²` velocity norm. -/
theorem mul_norm_sq_sub_le_quadraticAction
    {a b : ℝ} (hab : a ≤ b) {K : Set E}
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {c B : ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ K)) (hV : ContinuousOn V (Icc a b ×ˢ K))
    (hc : ∀ z ∈ Icc a b ×ˢ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ G z v v)
    (hB : ∀ z ∈ Icc a b ×ˢ K, -B ≤ V z)
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) (huK : MapsTo u (Icc a b) K)
    (w : Lp E 2 (volume.restrict (Icc a b))) :
    c / 2 * ‖w‖ ^ 2 - B * (b - a) ≤ quadraticAction G V u w a b := by
  have hA : IntervalIntegrable
      (fun t ↦ G (t, u t) (w t) (w t) / 2 + V (t, u t)) volume a b :=
    intervalIntegrable_quadraticDensity_of_mapsTo hab hG hV hu huK (Lp.memLp w)
  have hW : IntervalIntegrable (fun t ↦ c / 2 * ‖w t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (((Lp.memLp w).integrable_norm_pow (by norm_num)).const_mul (c / 2))
  have hle := intervalIntegral.integral_mono_on hab
    (hW.sub (intervalIntegrable_const (c := B))) hA fun t ht ↦ by
    specialize hc (t, u t) ⟨ht, huK ht⟩ (w t)
    specialize hB (t, u t) ⟨ht, huK ht⟩
    linarith
  rw [intervalIntegral.integral_sub hW intervalIntegrable_const] at hle
  -- Evaluate the comparison integral using the norm in the restricted L² space.
  rw [quadraticAction_def]
  have hnorm : (∫ t in a..b, ‖w t‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      Lp.integral_norm_sq_eq_norm_sq]
  simpa only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (b - a), hnorm] using hle

/-- On an ordered interval the quadratic action is the sum of its kinetic and potential
integrals when the coefficients are continuous along the path and the velocity is in `L²`. -/
theorem quadraticAction_eq_integral_add_integral
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {u w : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hG : ContinuousOn (fun t ↦ G (t, u t)) (Icc a b))
    (hV : ContinuousOn (fun t ↦ V (t, u t)) (Icc a b))
    (hw : MemLp w 2 (volume.restrict (Icc a b))) :
    quadraticAction G V u w a b =
      (∫ t in Icc a b, G (t, u t) (w t) (w t) / 2) + ∫ t in Icc a b, V (t, u t) := by
  have hcoeff : MemLp (fun t ↦ G (t, u t)) ∞ (volume.restrict (Icc a b)) :=
    hG.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc subset_rfl
  have hkin : IntervalIntegrable (fun t ↦ G (t, u t) (w t) (w t) / 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      ((hcoeff.integrable_bilinear_apply hw hw).div_const 2)
  rw [quadraticAction_def, intervalIntegral.integral_add hkin (hV.intervalIntegrable_of_Icc hab)]
  simp only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- The candidate admissibility and comparison properties of a quadratic action minimizer. -/
theorem isQuadraticActionMinimizerOn_iff (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (V : ℝ × E → ℝ) (U : Set E) (u w : ℝ → E) (a b : ℝ) :
    IsQuadraticActionMinimizerOn G V U u w a b ↔
      a ≤ b ∧ MapsTo u (Icc a b) U ∧ MemLp w 2 (volume.restrict (Icc a b)) ∧
        (∀ t ∈ Icc a b, u t = u a + ∫ r in a..t, w r) ∧
        IntervalIntegrable (fun t ↦ G (t, u t) (w t) (w t) / 2 + V (t, u t)) volume a b ∧
        ∀ v z : ℝ → E, MemLp z 2 (volume.restrict (Icc a b)) →
          MapsTo v (Icc a b) U → v a = u a → v b = u b →
          (∀ t ∈ Icc a b, v t = v a + ∫ r in a..t, z r) →
          IntervalIntegrable (fun t ↦ G (t, v t) (z t) (z t) / 2 + V (t, v t)) volume a b →
          quadraticAction G V u w a b ≤ quadraticAction G V v z a b := by
  rfl

namespace IsQuadraticActionMinimizerOn

variable {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {U : Set E}
  {u w : ℝ → E} {a b : ℝ} (hmin : IsQuadraticActionMinimizerOn G V U u w a b)

include hmin

/-- The endpoints of a quadratic action minimizer are ordered. -/
theorem le : a ≤ b := hmin.1

/-- A quadratic action minimizer stays in its spatial domain. -/
theorem mapsTo : MapsTo u (Icc a b) U := hmin.2.1

/-- The weak velocity of a quadratic action minimizer is square integrable. -/
theorem memLp : MemLp w 2 (volume.restrict (Icc a b)) := hmin.2.2.1

/-- A quadratic action minimizer is the integral primitive of its weak velocity. -/
theorem eq_add_integral {t : ℝ} (ht : t ∈ Icc a b) :
    u t = u a + ∫ r in a..t, w r :=
  hmin.2.2.2.1 t ht

/-- The density of a quadratic action minimizer is interval integrable. -/
theorem intervalIntegrable :
    IntervalIntegrable (fun t ↦ G (t, u t) (w t) (w t) / 2 + V (t, u t)) volume a b :=
  hmin.2.2.2.2.1

/-- The action of a minimizer is bounded by that of every admissible finite-action competitor. -/
theorem quadraticAction_le {v z : ℝ → E} (hz : MemLp z 2 (volume.restrict (Icc a b)))
    (hv : MapsTo v (Icc a b) U) (hva : v a = u a) (hvb : v b = u b)
    (hprimitive : ∀ t ∈ Icc a b, v t = v a + ∫ r in a..t, z r)
    (hint : IntervalIntegrable (fun t ↦ G (t, v t) (z t) (z t) / 2 + V (t, v t))
      volume a b) :
    quadraticAction G V u w a b ≤ quadraticAction G V v z a b :=
  hmin.2.2.2.2.2 v z hz hv hva hvb hprimitive hint

/-- The position path of a quadratic action minimizer is continuous on its interval. -/
theorem continuousOn : ContinuousOn u (Icc a b) :=
  intervalIntegral.continuousOn_of_forall_eq_add_integral hmin.le u
    (hmin.memLp.intervalIntegrable_of_Icc (by norm_num) hmin.le)
    (fun _ ht ↦ hmin.eq_add_integral ht)

end IsQuadraticActionMinimizerOn

/-- Pointwise equal position paths on the integration interval have equal quadratic actions. -/
theorem quadraticAction_congr_position
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {u v w : ℝ → E} {a b : ℝ} (huv : EqOn u v (uIcc a b)) :
    quadraticAction G V u w a b = quadraticAction G V v w a b := by
  simp only [quadraticAction_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [huv ht]

/-- Almost-everywhere equal velocities on the ordered interval give equal action values. -/
theorem quadraticAction_congr_velocity
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {u w q : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hwq : w =ᵐ[volume.restrict (Icc a b)] q) :
    quadraticAction G V u w a b = quadraticAction G V u q a b := by
  apply intervalIntegral.integral_eq_of_ae_eq_Icc (s := b) _ (right_mem_Icc.mpr hab)
  filter_upwards [hwq] with t ht
  rw [ht]

/-- Replacing the weak velocity almost everywhere preserves the minimizer predicate. -/
theorem isQuadraticActionMinimizerOn_congr_velocity
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ} {U : Set E}
    {u w q : ℝ → E} {a b : ℝ} (hwq : w =ᵐ[volume.restrict (Icc a b)] q) :
    IsQuadraticActionMinimizerOn G V U u w a b ↔
      IsQuadraticActionMinimizerOn G V U u q a b := by
  have transport {v z : ℝ → E} (heq : v =ᵐ[volume.restrict (Icc a b)] z)
      (h : IsQuadraticActionMinimizerOn G V U u v a b) :
      IsQuadraticActionMinimizerOn G V U u z a b := by
    refine ⟨h.le, h.mapsTo, MemLp.ae_eq heq h.memLp, ?_, ?_, ?_⟩
    · intro t ht
      rw [h.eq_add_integral ht, intervalIntegral.integral_eq_of_ae_eq_Icc heq ht]
    · apply (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr
      apply ((intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mp h.intervalIntegrable).congr
      filter_upwards [heq] with t ht
      rw [ht]
    · intro γ η hη hγ hγa hγb hprim hint
      rw [← quadraticAction_congr_velocity h.le heq]
      exact h.quadraticAction_le hη hγ hγa hγb hprim hint
  exact ⟨transport hwq, transport hwq.symm⟩

end TauCeti
