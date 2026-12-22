/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Standard automorphisms of the complex unit disc

This file adds the rotation factor in the standard disc-automorphism formula
`z ↦ u * (z - a) / (1 - conj a * z)`, with `u` on the unit circle and `a` in the
unit disc.  The previous Moebius file supplies the factor sending `a` to `0`; this file
composes it with Mathlib's `Circle` action on `Complex.UnitDisc`.

It reuses Mathlib's `Circle` action on `Complex.UnitDisc` and Tau Ceti's
`unitDiscMoebiusEquiv`.

The formula is continuous on the closed unit disc
(`TauCeti.continuousAt_unitDiscStandardAutomorphismFormula`), and a standard automorphism whose
boundary values fix `1` and `-1` has `u = 1` and real `a`
(`TauCeti.coe_eq_one_and_conj_eq_of_tendsto`).
-/

public section

namespace TauCeti

open _root_.Complex Filter Metric Set Topology
open scoped ComplexConjugate

/--
The standard automorphism of the complex unit disc
`z ↦ u * (z - a) / (1 - conj a * z)`.

The center-removing factor is `unitDiscMoebiusEquiv a`; the circle element `u` supplies the
rotation factor in the usual classification formula for disc automorphisms.
-/
noncomputable def unitDiscStandardAutomorphismEquiv (u : Circle) (a : Complex.UnitDisc) :
    Complex.UnitDisc ≃ Complex.UnitDisc :=
  (unitDiscMoebiusEquiv a).trans (MulAction.toPerm u : Equiv.Perm Complex.UnitDisc)

/-- The standard automorphism applies by first sending `a` to `0`, then rotating. -/
@[simp]
lemma unitDiscStandardAutomorphismEquiv_apply (u : Circle) (a z : Complex.UnitDisc) :
    unitDiscStandardAutomorphismEquiv u a z = u • unitDiscMoebius a z :=
  by simp [unitDiscStandardAutomorphismEquiv]

/-- The scalar formula for the standard disc automorphism. -/
@[norm_cast]
lemma coe_unitDiscStandardAutomorphismEquiv_apply (u : Circle) (a z : Complex.UnitDisc) :
    (unitDiscStandardAutomorphismEquiv u a z : ℂ) =
      (u : ℂ) *
        (((z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ))) := by
  simp [unitDiscStandardAutomorphismEquiv]

/-- With zero center, the standard automorphism is just rotation. -/
@[simp]
lemma unitDiscStandardAutomorphismEquiv_zero (u : Circle) :
    unitDiscStandardAutomorphismEquiv u 0 =
      (MulAction.toPerm u : Equiv.Perm Complex.UnitDisc) := by
  ext z
  simp [unitDiscStandardAutomorphismEquiv]

/-- With unit rotation factor, the standard automorphism is the Moebius equivalence. -/
@[simp]
lemma unitDiscStandardAutomorphismEquiv_one (a : Complex.UnitDisc) :
    unitDiscStandardAutomorphismEquiv 1 a = unitDiscMoebiusEquiv a := by
  ext z
  simp [unitDiscStandardAutomorphismEquiv]

/-- The standard automorphism sends its center to zero. -/
lemma unitDiscStandardAutomorphismEquiv_self (u : Circle) (a : Complex.UnitDisc) :
    unitDiscStandardAutomorphismEquiv u a a = 0 := by
  simp

/-- The standard automorphism sends zero to `-u * a`. -/
lemma unitDiscStandardAutomorphismEquiv_apply_zero (u : Circle) (a : Complex.UnitDisc) :
    unitDiscStandardAutomorphismEquiv u a 0 = u • (-a) := by
  simp [unitDiscStandardAutomorphismEquiv]

/-- The norm of a standard automorphism value is the pseudo-hyperbolic expression. -/
lemma norm_unitDiscStandardAutomorphismEquiv (u : Circle) (a z : Complex.UnitDisc) :
    ‖(unitDiscStandardAutomorphismEquiv u a z : ℂ)‖ = pseudoHyperbolicExpr (z : ℂ) (a : ℂ) := by
  rw [unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_circle_smul, norm_mul,
    Circle.norm_coe, one_mul, norm_unitDiscMoebius]

/-- A standard disc automorphism vanishes exactly at its center. -/
lemma unitDiscStandardAutomorphismEquiv_eq_zero_iff (u : Circle) (a z : Complex.UnitDisc) :
    unitDiscStandardAutomorphismEquiv u a z = 0 ↔ z = a := by
  simp

/-- The scalar formula of a standard automorphism is holomorphic on the unit disc. -/
lemma differentiableOn_unitDiscStandardAutomorphismFormula_of_norm_lt_one
    (u : ℂ) {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ
      (fun z : ℂ =>
        u * ((z - a) / (1 - (starRingEnd ℂ) a * z)))
      (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_const (c := u)).mul
    (differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha)

/-- The scalar formula of the standard automorphism is holomorphic on the unit disc. -/
lemma differentiableOn_unitDiscStandardAutomorphismFormula (u : Circle) (a : Complex.UnitDisc) :
    DifferentiableOn ℂ
      (fun z : ℂ =>
        (u : ℂ) *
          ((z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z)))
      (Metric.ball (0 : ℂ) 1) :=
  differentiableOn_unitDiscStandardAutomorphismFormula_of_norm_lt_one (u : ℂ) a.norm_lt_one

/-- A fixed point `w` of a standard disc-automorphism formula
`w ↦ u * (w - c) / (1 - conj c * w)` is a root of the quadratic
`conj c * w ^ 2 + (u - 1) * w - u * c`. The denominator cannot vanish at a fixed point: a vanishing
denominator makes the formula `0`, so the point is `0`, where the denominator is `1`. -/
private lemma conj_mul_sq_add_sub_one_mul_sub_mul_eq_zero {u c w : ℂ}
    (h : u * ((w - c) / (1 - (starRingEnd ℂ) c * w)) = w) :
    (starRingEnd ℂ) c * w ^ 2 + (u - 1) * w - u * c = 0 := by
  have hd : 1 - (starRingEnd ℂ) c * w ≠ 0 := fun hd => by
    rw [hd, div_zero, mul_zero] at h
    subst h
    simp at hd
  rw [mul_div_assoc', div_eq_iff hd] at h
  linear_combination h

/-- Two distinct fixed points `w₁`, `w₂` of a standard disc-automorphism formula
`w ↦ u * (w - c) / (1 - conj c * w)` satisfy `conj c * (w₁ + w₂) + (u - 1) = 0`. -/
private lemma conj_mul_add_add_sub_one_eq_zero {u c w₁ w₂ : ℂ} (h₁₂ : w₁ ≠ w₂)
    (h₁ : u * ((w₁ - c) / (1 - (starRingEnd ℂ) c * w₁)) = w₁)
    (h₂ : u * ((w₂ - c) / (1 - (starRingEnd ℂ) c * w₂)) = w₂) :
    (starRingEnd ℂ) c * (w₁ + w₂) + (u - 1) = 0 := by
  have h : ((starRingEnd ℂ) c * (w₁ + w₂) + (u - 1)) * (w₁ - w₂) = 0 := by
    linear_combination conj_mul_sq_add_sub_one_mul_sub_mul_eq_zero h₁ -
      conj_mul_sq_add_sub_one_mul_sub_mul_eq_zero h₂
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h₁₂)

/-- A standard disc-automorphism formula `w ↦ u * (w - c) / (1 - conj c * w)` that fixes three
distinct points is the identity: `c = 0` and `u = 1`. -/
lemma eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self {u c w₁ w₂ w₃ : ℂ}
    (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₂₃ : w₂ ≠ w₃)
    (h₁ : u * ((w₁ - c) / (1 - (starRingEnd ℂ) c * w₁)) = w₁)
    (h₂ : u * ((w₂ - c) / (1 - (starRingEnd ℂ) c * w₂)) = w₂)
    (h₃ : u * ((w₃ - c) / (1 - (starRingEnd ℂ) c * w₃)) = w₃) :
    c = 0 ∧ u = 1 := by
  have h₁₂ := conj_mul_add_add_sub_one_eq_zero h₁₂ h₁ h₂
  have h₁₃ := conj_mul_add_add_sub_one_eq_zero h₁₃ h₁ h₃
  have hc : (starRingEnd ℂ) c = 0 := by
    have h : (starRingEnd ℂ) c * (w₂ - w₃) = 0 := by
      linear_combination h₁₂ - h₁₃
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h₂₃)
  have hu : u - 1 = 0 := by simpa [hc] using h₁₂
  exact ⟨(map_eq_zero _).mp hc, sub_eq_zero.mp hu⟩

/-- A standard disc-automorphism formula `w ↦ u * (w - c) / (1 - conj c * w)` with `‖u‖ = 1` that
fixes two distinct points `w₁` and `w₂` with `‖w₁‖ * ‖w₂‖ ≠ 1` is the identity: `c = 0` and
`u = 1`. This applies to a point of the open unit disc together with a point of the unit circle. -/
lemma eq_zero_and_eq_one_of_unitDiscStandardAutomorphismFormula_eq_self_of_norm_mul_ne_one
    {u c w₁ w₂ : ℂ} (hu : ‖u‖ = 1) (h₁₂ : w₁ ≠ w₂) (hw : ‖w₁‖ * ‖w₂‖ ≠ 1)
    (h₁ : u * ((w₁ - c) / (1 - (starRingEnd ℂ) c * w₁)) = w₁)
    (h₂ : u * ((w₂ - c) / (1 - (starRingEnd ℂ) c * w₂)) = w₂) :
    c = 0 ∧ u = 1 := by
  have hsum := conj_mul_add_add_sub_one_eq_zero h₁₂ h₁ h₂
  -- Vieta: the two fixed points are the roots of `conj c * w ^ 2 + (u - 1) * w - u * c`, so for
  -- `c ≠ 0` their product `-u * c / conj c` has norm one.
  have hprod : (starRingEnd ℂ) c * (w₁ * w₂) = -(u * c) := by
    linear_combination w₁ * hsum - conj_mul_sq_add_sub_one_mul_sub_mul_eq_zero h₁
  have hc : c = 0 := by
    by_contra hc
    have hn := congrArg norm hprod
    rw [norm_mul, norm_mul, norm_neg, norm_mul, hu, one_mul, Complex.norm_conj] at hn
    exact hw ((mul_eq_left₀ (norm_ne_zero_iff.mpr hc)).mp hn)
  refine ⟨hc, sub_eq_zero.mp ?_⟩
  simpa [hc] using hsum

/-- The standard disc-automorphism formula `w ↦ u (w - a) / (1 - conj a w)` is continuous at every
point of the closed unit disc, where its denominator does not vanish. -/
lemma continuousAt_unitDiscStandardAutomorphismFormula (u : ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ContinuousAt (fun w : ℂ => u * ((w - a) / (1 - conj a * w))) ζ :=
  continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
    (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ ha))

/-- For an interior centre `a` and any complex factor `u`, the function
`z ↦ u * ((z - a) / (1 - conj a * z))` is holomorphic on the unit disc and continuous on its
closure. -/
lemma diffContOnCl_unitDiscStandardAutomorphismFormula (u : ℂ) {a : ℂ} (ha : ‖a‖ < 1) :
    DiffContOnCl ℂ (fun z : ℂ ↦ u * ((z - a) / (1 - conj a * z)))
      (Metric.ball 0 1) :=
  .mk_ball (differentiableOn_unitDiscStandardAutomorphismFormula_of_norm_lt_one u ha) fun _ hz ↦
    (continuousAt_unitDiscStandardAutomorphismFormula u ha
      (by simpa using hz)).continuousWithinAt

/-- A standard disc automorphism `ζ ↦ u (ζ - a) / (1 - conj a ζ)` which agrees on the disc with a
map tending to `1` at `1` and to `-1` at `-1` has `u = 1` and real `a`. The formula is continuous
at both boundary points, so it fixes them. -/
lemma coe_eq_one_and_conj_eq_of_tendsto {f : ℂ → ℂ} {u : Circle} {a : Complex.UnitDisc}
    (hf : EqOn f (fun ζ => (u : ℂ) * ((ζ - a) / (1 - conj (a : ℂ) * ζ))) (ball 0 1))
    (h₁ : Tendsto f (𝓝[ball 0 1] 1) (𝓝 1)) (h₂ : Tendsto f (𝓝[ball 0 1] (-1)) (𝓝 (-1))) :
    (u : ℂ) = 1 ∧ conj (a : ℂ) = a := by
  set M : ℂ → ℂ := fun ζ => (u : ℂ) * ((ζ - a) / (1 - conj (a : ℂ) * ζ))
  have hnorm : ‖conj (a : ℂ)‖ < 1 := by simpa using a.norm_lt_one
  -- At a point of the unit circle, `M` is continuous, so its value is the limit of `f`.
  have hfix (ζ₀ : ℂ) (hζ₀ : ‖ζ₀‖ = 1) (hf₀ : Tendsto f (𝓝[ball 0 1] ζ₀) (𝓝 ζ₀)) :
      M ζ₀ = ζ₀ := by
    have hM : ContinuousAt M ζ₀ :=
      continuousAt_unitDiscStandardAutomorphismFormula (u : ℂ) a.norm_lt_one hζ₀.le
    have : (𝓝[ball (0 : ℂ) 1] ζ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_ball _ one_ne_zero]; simp [hζ₀])
    exact tendsto_nhds_unique (hM.tendsto.mono_left nhdsWithin_le_nhds)
      (hf₀.congr' (eventually_nhdsWithin_of_forall hf))
  have e₁ := hfix 1 (by simp) h₁
  have e₂ := hfix (-1) (by simp) h₂
  have hd₁ : 1 - conj (a : ℂ) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hnorm
  have hd₂ : 1 + conj (a : ℂ) ≠ 0 := by
    simpa using one_sub_ne_zero_of_norm_lt_one (x := -conj (a : ℂ)) (by simpa using hnorm)
  simp only [M, mul_one, mul_neg] at e₁ e₂
  rw [sub_neg_eq_add] at e₂
  field_simp at e₁ e₂
  have hu : (u : ℂ) = 1 := by linear_combination (e₁ - e₂) / 2
  refine ⟨hu, ?_⟩
  rw [hu] at e₁
  linear_combination e₁

/-- The inverse of a standard automorphism as a composition of the inverse rotation and
the inverse Moebius factor. -/
@[simp]
lemma unitDiscStandardAutomorphismEquiv_symm (u : Circle) (a : Complex.UnitDisc) :
    (unitDiscStandardAutomorphismEquiv u a).symm =
      (MulAction.toPerm u⁻¹ : Equiv.Perm Complex.UnitDisc).trans (unitDiscMoebiusEquiv (-a)) :=
  by
    ext z
    simp [unitDiscStandardAutomorphismEquiv]

end TauCeti
