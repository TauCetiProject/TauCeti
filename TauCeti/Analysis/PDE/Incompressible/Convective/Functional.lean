/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Holder

/-!
# The convective functional of a bounded field

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`. For a
bounded field `a` and `b ∈ L²(E; E)`, the functional `TauCeti.SolenoidalW1p.convectiveL μ a b`
on `H¹_σ(E)` is the weak form `v ↦ -∫ ⟪b, (a · ∇) v⟫` of `div (b ⊗ a)`, where `(b ⊗ a)ⱼₖ = bⱼ aₖ`.
If `a` is solenoidal and `b ∈ H¹_σ(E)`, then it is `v ↦ ∫ ⟪(a · ∇) b, v⟫`, the weak form of
`ℙ (a · ∇) b`. It is `TauCeti.SolenoidalW1p.divergenceL` applied to the matrix field `b ⊗ a`, so
an equation whose convective term is transported by a bounded field is a linear Stokes system of
`TauCeti.IsLinearStokesSolution` with a matrix force. This is the case of Leray's regularized
equations, `TauCeti.SolenoidalW1p.lerayConvectiveL`.

## Main declarations

* `TauCeti.SolenoidalW1p.convectiveL`: the functional `div (b ⊗ a)` on `H¹_σ(E)`, bilinear in
  `a ∈ L^∞` and `b ∈ L²`, with norm at most `‖a‖_∞ ‖b‖₂`
  (`TauCeti.SolenoidalW1p.norm_convectiveL_apply_le`). If `a` and `b` also lie in `L⁴`, its norm
  is at most `‖a‖₄ ‖b‖₄` (`TauCeti.SolenoidalW1p.norm_convectiveL_apply_le_of_memLp`), a bound
  that does not see `‖a‖_∞`.
* `TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply`: for solenoidal `a` and `b ∈ H¹_σ(E)` it is
  the weak form of `(a · ∇) b`, and `TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply_self` is
  the cancellation `∫ ⟪(a · ∇) v, v⟫ = 0`.

The cancellation is the antisymmetry of the convective form for a bounded velocity,
`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero_of_memLp_top`.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter II, §1 (the trilinear form and its antisymmetry).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

variable (μ) in
/-- The **convective functional** of a bounded field `a` acting on `b ∈ L²(E; E)`: the functional
`v ↦ -∫ ⟪b, (a · ∇) v⟫` on `H¹_σ(E)` (`TauCeti.SolenoidalW1p.convectiveL_apply_apply_apply`). It is
the weak form of `div (b ⊗ a)`, where `(b ⊗ a)ⱼₖ = bⱼ aₖ`
(`TauCeti.SolenoidalW1p.convectiveL_apply_apply`). If `a` is solenoidal and `b ∈ H¹_σ(E)`, it is
the weak form of the convective term `(a · ∇) b`
(`TauCeti.SolenoidalW1p.convectiveL_apply_toLpL_apply`). -/
def convectiveL : Lp E ∞ μ →L[ℝ] Lp E 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  compL ℝ (Lp E 2 μ) (Lp (E →L[ℝ] E) 2 μ) (StrongDual ℝ (SolenoidalW1p E 2 μ)) (divergenceL μ) ∘L
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2).flip

/-- The convective functional of `a` on `b` is the divergence of the matrix field `b ⊗ a`, with
`(b ⊗ a)(x) = rankOne ℝ (b x) (a x)`. -/
theorem convectiveL_apply_apply (a : Lp E ∞ μ) (b : Lp E 2 μ) :
    convectiveL μ a b =
      divergenceL μ ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2 b a) :=
  (rfl)

/-- The convective functional of `a` on `b` sends `v` to `-∫ ⟪b, (a · ∇) v⟫`. -/
theorem convectiveL_apply_apply_apply (a : Lp E ∞ μ) (b : Lp E 2 μ) (v : SolenoidalW1p E 2 μ) :
    convectiveL μ a b v = -∫ x, ⟪b x, weakFDerivL E 2 μ v x (a x)⟫_ℝ ∂μ := by
  rw [convectiveL_apply_apply, divergenceL_apply_apply]
  have hT : ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL μ 2 ∞ 2 b a : E → E →L[ℝ] E)
      =ᵐ[μ] fun x ↦ rankOne ℝ (b x) (a x) :=
    (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder b a
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hT] with x hx
  rw [hx, hilbertSchmidtInner_rankOne_left]

/-- The convective functional of `a` on `b` has norm at most `‖a‖_∞ ‖b‖₂`. -/
theorem norm_convectiveL_apply_le (a : Lp E ∞ μ) (b : Lp E 2 μ) :
    ‖convectiveL μ a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The field `(a · ∇) v` lies in `L²`, with norm at most `‖∇v‖₂ ‖a‖_∞ ≤ ‖v‖ ‖a‖_∞`.
  set G := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ 2 ∞ 2 (weakFDerivL E 2 μ v) a
  have hG : ‖G‖ ≤ ‖v‖ * ‖a‖ := by
    refine ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).norm_holder_apply_apply_le _ _).trans ?_
    calc _ ≤ 1 * ‖weakFDerivL E 2 μ v‖ * ‖a‖ := by gcongr; exact norm_id_le
      _ ≤ ‖v‖ * ‖a‖ := by rw [one_mul]; gcongr; exact norm_weakFDerivL_apply_le v
  have hform : convectiveL μ a b v = -⟪b, G⟫_ℝ := by
    rw [convectiveL_apply_apply_apply, L2.inner_def]
    have hG : (G : E → E) =ᵐ[μ] fun x ↦ weakFDerivL E 2 μ v x (a x) :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder _ a
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hG] with x hx
    rw [hx]
  rw [hform, norm_neg]
  calc ‖⟪b, G⟫_ℝ‖ ≤ ‖b‖ * ‖G‖ := norm_inner_le_norm _ _
    _ ≤ ‖b‖ * (‖v‖ * ‖a‖) := by gcongr
    _ = ‖a‖ * ‖b‖ * ‖v‖ := by ring

/-- **The convective functional in `L⁴`.** If the bounded field `a` and the field `b` also lie in
`L⁴`, then the convective functional of `a` on `b` has norm at most `‖a‖₄ ‖b‖₄`, by Hölder's
inequality `|∫ ⟪b, (a · ∇) v⟫| ≤ ‖b‖₄ ‖∇v‖₂ ‖a‖₄`. -/
theorem norm_convectiveL_apply_le_of_memLp {a : Lp E ∞ μ} {b : Lp E 2 μ} (ha : MemLp a 4 μ)
    (hb : MemLp b 4 μ) :
    ‖convectiveL μ a b‖ ≤ (eLpNorm a 4 μ).toReal * (eLpNorm b 4 μ).toReal := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hV : MemLp (weakFDerivL E 2 μ v) 2 μ := Lp.memLp _
  rw [convectiveL_apply_apply_apply, norm_neg]
  calc ‖∫ x, ⟪b x, weakFDerivL E 2 μ v x (a x)⟫_ℝ ∂μ‖
      ≤ ∫ x, ‖b x‖ * (‖weakFDerivL E 2 μ v x‖ * ‖a x‖) ∂μ :=
        norm_integral_le_of_norm_le (hb.integrable_norm_mul_norm_mul_norm (s := 2) hV ha)
          (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)))
    _ ≤ (eLpNorm b 4 μ).toReal *
          ((eLpNorm (weakFDerivL E 2 μ v) 2 μ).toReal * (eLpNorm a 4 μ).toReal) :=
        integral_norm_mul_norm_mul_norm_le (s := 2) hb hV ha
    _ ≤ (eLpNorm b 4 μ).toReal * (‖v‖ * (eLpNorm a 4 μ).toReal) := by
        gcongr
        rw [← Lp.norm_def]
        exact norm_weakFDerivL_apply_le v
    _ = (eLpNorm a 4 μ).toReal * (eLpNorm b 4 μ).toReal * ‖v‖ := by ring

/-- **The convective functional is the convective term.** If `a ∈ L^∞` is solenoidal and
`w ∈ H¹_σ(E)`, then the convective functional of `a` on `w` sends `v` to `∫ ⟪(a · ∇) w, v⟫`. -/
theorem convectiveL_apply_toLpL_apply {a : Lp E ∞ μ} (ha : a ∈ solenoidalLp E ∞ μ)
    (w v : SolenoidalW1p E 2 μ) :
    convectiveL μ a (toLpL E 2 μ w) v =
      ∫ x, ⟪weakFDerivL E 2 μ w x (a x), (toLpL E 2 μ v : Lp E 2 μ) x⟫_ℝ ∂μ := by
  rw [convectiveL_apply_apply_apply,
    (mem_solenoidalLp_iff.1 ha).integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top
      (hasWeakFDerivOn w) (hasWeakFDerivOn v) (Lp.memLp a) (Lp.memLp _) (Lp.memLp _)
      (Lp.memLp _) (Lp.memLp _)]

/-- **Cancellation of the convective term.** If `a ∈ L^∞` is solenoidal, then
`∫ ⟪(a · ∇) v, v⟫ = 0` for every `v ∈ H¹_σ(E)`. -/
theorem convectiveL_apply_toLpL_apply_self {a : Lp E ∞ μ} (ha : a ∈ solenoidalLp E ∞ μ)
    (v : SolenoidalW1p E 2 μ) : convectiveL μ a (toLpL E 2 μ v) v = 0 := by
  rw [convectiveL_apply_toLpL_apply ha]
  exact (mem_solenoidalLp_iff.1 ha).integral_inner_apply_self_eq_zero_of_memLp_top
    (hasWeakFDerivOn v) (Lp.memLp a) (Lp.memLp _) (Lp.memLp _)

end SolenoidalW1p

end TauCeti
