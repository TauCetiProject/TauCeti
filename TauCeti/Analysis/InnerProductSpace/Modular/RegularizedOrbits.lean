/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Regularized orbits on the modular strip

`HasRegularizedStripExtension U P T` relates three orbits of a family of linear isometries.
For each `x`, a single bounded continuous function on `-1 ≤ im z ≤ 0`, holomorphic inside,
takes the values `U t (P x)`, `U t (T x)` and `U t (x - P x)` at `t`, `t - i/2` and `t - i`,
respectively. This condition implies strong continuity of `U` without a group law.
It also forces the middle operator `T` to be injective. On a Hilbert space, normality
of `T` then implies that its range is dense.

The strip condition adapts Bora Basa’s `OperatorAlgebras.VectorStates.Orbits`.
The density argument adapts the proof of `lift` in Bora Basa’s
`ModularTheory.TomitaTakesaki.Commutation`.
-/

namespace TauCeti.Modular

/-- For every `x`, the orbit `t ↦ U t (P x)` extends to a bounded continuous function `F`
on `-1 ≤ im z ≤ 0`, holomorphic in the interior, with `F (t - i/2) = U t (T x)` on the
midline and `F (t - i) = U t (x - P x)` on the lower boundary. -/
public structure HasRegularizedStripExtension {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (P T : H →L[ℂ] H) : Prop where
  /-- A single extension realizes the orbits of `P x`, `T x` and `x - P x` at all real times. -/
  exists_extension : ∀ x, ∃ F : ℂ → H,
    ContinuousOn F {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0} ∧
    Bornology.IsBounded (F '' {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0}) ∧
    DifferentiableOn ℂ F {z : ℂ | -1 < z.im ∧ z.im < 0} ∧
    (∀ t : ℝ, F t = U t (P x)) ∧
    (∀ t : ℝ, F ((t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) = U t (T x)) ∧
    (∀ t : ℝ, F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I) = U t (x - P x))

/-- The family `U` is strongly continuous, so `t ↦ U t x` is continuous for every `x`.
No group law is assumed. -/
public theorem HasRegularizedStripExtension.continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : ℝ → E ≃ₗᵢ[ℂ] E} {P T : E →L[ℂ] E} (hw : HasRegularizedStripExtension U P T) (x : E) :
    Continuous (fun t => U t x) := by
  obtain ⟨F, c, _, _, top, _, bot⟩ := hw.exists_extension x
  have c₁ : Continuous (fun t : ℝ => F t) :=
    c.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have c₂ : Continuous (fun t : ℝ => F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I)) :=
    c.comp_continuous (by fun_prop) (fun t => by simp)
  -- The two boundary values sum to U t x.
  have c : Continuous (fun t : ℝ => F ((t : ℂ) - ((1 : ℝ) : ℂ) * Complex.I) + F t) :=
    c₂.add c₁
  simpa only [top, bot, map_sub, sub_add_cancel] using c

open Filter Set

/-- The middle operator of a regularized strip extension has trivial kernel,
even on an incomplete complex normed space. No group law is required. -/
public theorem HasRegularizedStripExtension.injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : ℝ → E ≃ₗᵢ[ℂ] E} {P T : E →L[ℂ] E}
    (hw : HasRegularizedStripExtension U P T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨F, hc, _, hd, top, mid, bot⟩ := hw.exists_extension x
  let S := Complex.im ⁻¹' Ioo (-1) 0
  -- Translate the midline to the real axis to apply the identity theorem.
  let c := ((1 / 2 : ℝ) : ℂ) * Complex.I
  let D := {w : ℂ | |w.im| < 1 / 2}
  have hg : DifferentiableOn ℂ (fun w => F (w - c)) D := by
    have hs : MapsTo (fun w : ℂ => w - c) D S := by
      intro w hw
      simp only [D, mem_ofPred_eq, abs_lt] at hw
      simp only [S, mem_preimage, mem_Ioo, c, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
      constructor <;> linarith [hw.1, hw.2]
    exact hd.comp (by fun_prop) hs
  have hzero := hg.eqOn_of_frequently_ofReal_eq (differentiableOn_const 0)
    (isOpen_setOf_abs_im_lt _) (convex_setOf_abs_im_lt _).isPreconnected
    (t₀ := 0) (by norm_num [D]) (Frequently.of_forall fun t => by
      unfold c
      rw [mid, hx, map_zero])
  have eq : EqOn F 0 S := by
    intro z hz
    have hz' : z + c ∈ D := by
      simp only [D, mem_ofPred_eq, abs_lt, c, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      constructor <;> linarith [hz.1, hz.2]
    simpa only [add_sub_cancel_right, Pi.zero_apply] using hzero hz'
  have cl : closure S = Complex.im ⁻¹' Icc (-1) 0 := by
    unfold S
    rw [Complex.closure_preimage_im, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
  have eq' := eq.of_subset_closure hc continuousOn_const
    (fun _ h => ⟨h.1.le, h.2.le⟩) (by rw [cl]; exact Subset.rfl)
  have h₁ : U 0 (P x) = 0 := (top 0).symm.trans (eq' (by norm_num))
  have h₂ : U 0 (x - P x) = 0 := (bot 0).symm.trans (eq' (by norm_num))
  have h₃ := (U 0).injective (h₁.trans (map_zero _).symm)
  have h₄ := (U 0).injective (h₂.trans (map_zero _).symm)
  simpa [h₃] using h₄

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A normal regularizer in a strip extension has dense range. -/
public theorem HasRegularizedStripExtension.denseRange {U : ℝ → H ≃ₗᵢ[ℂ] H} {P T : H →L[ℂ] H}
    (hw : HasRegularizedStripExtension U P T) (hT : IsStarNormal T) : DenseRange T := by
  rw [← ContinuousLinearMap.adjoint_injective_iff_denseRange, injective_iff_map_eq_zero]
  intro x hx
  have ht := (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hT x).mp hx
  exact hw.injective (ht.trans (map_zero T).symm)

end TauCeti.Modular
