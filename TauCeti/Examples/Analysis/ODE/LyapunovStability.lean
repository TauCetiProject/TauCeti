/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod

/-!
# Examples of Lyapunov stability and instability

The harmonic oscillator `x′ = y`, `y′ = -x` on `ℝ × ℝ` has the origin as an equilibrium. The
energy `V (x, y) = x ^ 2 + y ^ 2` vanishes there, is positive elsewhere, and is constant along the
field: its derivative along it is `2 x y - 2 y x = 0`. Lyapunov's stability theorem
`TauCeti.isLyapunovStable_of_lyapunov` therefore makes the origin Lyapunov stable
(`TauCeti.LyapunovStabilityExample.isLyapunovStable_harmonicOscillator`). This is an instance
where the derivative of `V` along the field vanishes identically rather than being negative away
from the equilibrium; the solutions are rotations about the origin.

The scalar field `x′ = x ^ 2` shows why each stability notion asks for forward solutions to
exist. From `a ≤ 0` the unique forward solution is `t ↦ a / (1 - a t)`, which stays in `[a, 0]`
and tends to `0` (`TauCeti.LyapunovStabilityExample.mem_Icc_of_mem_forwardSolutions_sq`). From
`a > 0` there is none, because `a / (1 - a t)` leaves every bounded set before time `1 / a`
(`TauCeti.LyapunovStabilityExample.forwardSolutions_sq_eq_empty`). So every forward solution from
every point tends to `0` (`TauCeti.LyapunovStabilityExample.tendsto_of_mem_forwardSolutions_sq`),
and a definition of stability that only bounded the solutions that exist would call `0`
asymptotically stable; with the existence clause, `0` is not Lyapunov stable
(`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_sq`).

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, the example on p. 202.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.LyapunovStabilityExample

/-- The origin is a Lyapunov stable equilibrium of the harmonic oscillator `x′ = y`, `y′ = -x`. -/
theorem isLyapunovStable_harmonicOscillator :
    IsLyapunovStable (fun p : ℝ × ℝ ↦ (p.2, -p.1)) 0 := by
  refine isLyapunovStable_of_lyapunov (V := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (r := 1)
    (by fun_prop) one_pos (by fun_prop) (by simp) ?_ fun p _ ↦ ?_
  · rintro ⟨a, b⟩ - hne
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : b ≠ 0 := fun hb ↦ hne (by simp [hb])
      positivity
    · positivity
  · have hV : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) _ p :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).fun_add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
    refine le_of_eq ?_
    simp [hV.fderiv]
    ring

/-- Where `1 - a t ≠ 0`, the curve `t ↦ a / (1 - a t)` solves `x′ = x ^ 2`. -/
private theorem hasDerivAt_div_one_sub_mul {a t : ℝ} (ht : 1 - a * t ≠ 0) :
    HasDerivAt (fun s ↦ a / (1 - a * s)) ((a / (1 - a * t)) ^ 2) t := by
  have h : HasDerivAt (fun s ↦ 1 - a * s) (-a) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).const_sub 1
  convert (h.inv ht).const_mul a using 1
  · ext s
    simp [div_eq_mul_inv]
  · field_simp

/-- For `a ≤ 0`, the curve `t ↦ a / (1 - a t)` is a forward solution of `x′ = x ^ 2` from `a`. -/
theorem div_one_sub_mul_mem_forwardSolutions_sq {a : ℝ} (ha : a ≤ 0) :
    (fun t ↦ a / (1 - a * t)) ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a := by
  refine mem_forwardSolutions_iff.mpr ⟨by simp, fun t ht ↦ ?_⟩
  have : 0 < 1 - a * t := by nlinarith [mem_Ici.mp ht]
  exact (hasDerivAt_div_one_sub_mul this.ne').hasDerivWithinAt

/-- For `a ≤ 0`, every forward solution of `x′ = x ^ 2` from `a` is `t ↦ a / (1 - a t)` at
nonnegative times. -/
theorem eqOn_div_one_sub_mul_of_mem_forwardSolutions_sq {a : ℝ} {γ : ℝ → ℝ} (ha : a ≤ 0)
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a) :
    EqOn γ (fun t ↦ a / (1 - a * t)) (Ici 0) :=
  eqOn_of_mem_forwardSolutions_of_contDiffAt hγ (div_one_sub_mul_mem_forwardSolutions_sq ha)
    fun _ _ ↦ contDiffAt_id.pow 2

/-- For `a ≤ 0`, every forward solution of `x′ = x ^ 2` from `a` stays in `[a, 0]`. -/
theorem mem_Icc_of_mem_forwardSolutions_sq {a : ℝ} {γ : ℝ → ℝ} (ha : a ≤ 0)
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ Icc a 0 := by
  rw [eqOn_div_one_sub_mul_of_mem_forwardSolutions_sq ha hγ (mem_Ici.mpr ht)]
  have hd : 1 ≤ 1 - a * t := by nlinarith
  refine ⟨(le_div_iff₀ (by linarith)).mpr (by nlinarith), div_nonpos_of_nonpos_of_nonneg ha
    (by linarith)⟩

/-- For `a > 0` there is no forward solution of `x′ = x ^ 2` from `a`: on `[0, 1 / a)` a solution
would be `t ↦ a / (1 - a t)`, which tends to `+∞` as `t` increases to `1 / a`, while a forward
solution is continuous at `1 / a`. -/
theorem forwardSolutions_sq_eq_empty {a : ℝ} (ha : 0 < a) :
    forwardSolutions (fun x : ℝ ↦ x ^ 2) a = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ ?_
  obtain ⟨hγ₀, hγc⟩ := mem_forwardSolutions_iff.mp hγ
  have hpos : ∀ t < a⁻¹, 0 < 1 - a * t := fun t ht ↦ by
    have := mul_lt_mul_of_pos_left ht ha
    rw [mul_inv_cancel₀ ha.ne'] at this
    linarith
  -- On `[0, 1 / a)` the solution `γ` is `t ↦ a / (1 - a t)`, by uniqueness.
  have heq : EqOn γ (fun t ↦ a / (1 - a * t)) (Ico 0 a⁻¹) :=
    (hγc.mono Ico_subset_Ici_self).eqOn_of_contDiffAt
      (fun t ht ↦ (hasDerivAt_div_one_sub_mul (hpos t ht.2).ne').hasDerivWithinAt)
      isPreconnected_Ico (fun _ _ ↦ contDiffAt_id.pow 2) (left_mem_Ico.mpr (inv_pos.mpr ha))
      (by simp [hγ₀])
  -- That curve tends to `+∞` as `t` increases to `1 / a` ...
  have hlim : Tendsto (fun t ↦ 1 - a * t) (𝓝[<] a⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ hpos t ht⟩
    have hc : Continuous fun t : ℝ ↦ 1 - a * t := by fun_prop
    have h := (hc.tendsto a⁻¹).mono_left (nhdsWithin_le_nhds (s := Iio a⁻¹))
    simpa [mul_inv_cancel₀ ha.ne'] using h
  have htop : Tendsto γ (𝓝[<] a⁻¹) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp hlim).const_mul_atTop ha).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.mpr ha)] with t ht
    simp [heq ⟨ht.1.le, ht.2⟩, div_eq_mul_inv]
  -- ... while `γ` is continuous at `1 / a`.
  have hcont : Tendsto γ (𝓝[<] a⁻¹) (𝓝 (γ a⁻¹)) :=
    ((hγc a⁻¹ (inv_pos.mpr ha).le).hasDerivAt (Ici_mem_nhds (inv_pos.mpr ha))).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hcont

/-- Every forward solution of `x′ = x ^ 2`, from any initial point, tends to `0`: from `a ≤ 0`
it is `t ↦ a / (1 - a t)`, and from `a > 0` there is none. -/
theorem tendsto_of_mem_forwardSolutions_sq {a : ℝ} {γ : ℝ → ℝ}
    (hγ : γ ∈ forwardSolutions (fun x : ℝ ↦ x ^ 2) a) : Tendsto γ atTop (𝓝 0) := by
  rcases le_or_gt a 0 with ha | ha
  · refine Tendsto.congr' (f₁ := fun t ↦ a / (1 - a * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact (eqOn_div_one_sub_mul_of_mem_forwardSolutions_sq ha hγ (mem_Ici.mpr ht)).symm
    rcases ha.eq_or_lt with rfl | ha
    · simp
    · refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 ?_)
      simpa [neg_mul] using tendsto_id.const_mul_atTop (neg_pos.mpr ha)
  · rw [forwardSolutions_sq_eq_empty ha] at hγ
    exact hγ.elim

/-- The origin is not a Lyapunov stable equilibrium of `x′ = x ^ 2`: arbitrarily close to it,
at every `a > 0`, there is no forward solution. -/
theorem not_isLyapunovStable_sq : ¬ IsLyapunovStable (fun x : ℝ ↦ x ^ 2) 0 :=
  not_isLyapunovStable_iff.mpr ⟨1, one_pos, fun δ hδ ↦ ⟨δ / 2, by
    simpa [abs_of_pos hδ] using half_lt_self hδ,
    .inl (forwardSolutions_sq_eq_empty (half_pos hδ))⟩⟩

end TauCeti.LyapunovStabilityExample
