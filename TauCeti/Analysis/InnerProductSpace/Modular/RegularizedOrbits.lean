/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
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

open Filter Topology Set

/-- The middle operator of a regularized strip extension has trivial kernel,
even on an incomplete complex normed space. No group law is required. -/
public theorem HasRegularizedStripExtension.injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : ℝ → E ≃ₗᵢ[ℂ] E} {P T : E →L[ℂ] E}
    (hw : HasRegularizedStripExtension U P T) : Function.Injective T := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨F, hc, _, hd, top, mid, bot⟩ := hw.exists_extension x
  let S := Complex.im ⁻¹' Ioo (-1) 0
  have op : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
  have conn : IsPreconnected S :=
    ((convex_halfSpace_im_gt (-1)).inter
      (convex_halfSpace_im_lt 0)).isPreconnected
  let m (t : ℝ) := (t : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I
  have hm : Tendsto m (𝓝[≠] 0) (𝓝[≠] m 0) := by
    refine (show Continuous m by unfold m; fun_prop).continuousWithinAt.tendsto_nhdsWithin ?_
    intro t ht
    simpa [m] using ht
  have eq : EqOn F 0 S := by
    intro z hz
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => ?_
    have hd' : DifferentiableOn ℂ (ℓ ∘ F) S := ℓ.differentiable.comp_differentiableOn hd
    simp only [Pi.zero_apply, map_zero]
    suffices h : EqOn (ℓ ∘ F) 0 S from h hz
    apply (hd'.analyticOnNhd op).eqOn_zero_of_preconnected_of_frequently_eq_zero conn
      (z₀ := m 0) (by norm_num [m, S])
    apply hm.frequently
    exact Frequently.of_forall fun t => by
      unfold m
      rw [Function.comp_apply, mid, hx, map_zero, map_zero]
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
