/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.MeasureTheory.Function.AEEqFun
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Increasing approximations in real `Lᵖ`

An increasing sequence converging almost everywhere to an upper bound need not converge in
`Lᵖ` on an infinite measure space. Its minimum with any `Lᵖ` function below that bound does
converge in `Lᵖ`, for finite `p`. This allows comparison of different exhaustions without
requiring the limiting constant to belong to `Lᵖ`.

Conversely, an increasing sequence converging in `Lᵖ` converges almost everywhere along the
whole sequence, rather than only along a subsequence.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Truncating an increasing approximation to `b` by an `Lᵖ` function below `b` converges in
`Lᵖ`, for finite `p`, even when `b` itself is not in `Lᵖ`. -/
theorem tendsto_inf_of_ae_monotone_tendsto (hp : p ≠ ∞) (u : Lp ℝ p μ)
    (v : ℕ → Lp ℝ p μ) {b : α → ℝ}
    (hv : ∀ᵐ x ∂μ, Monotone (fun n ↦ v n x) ∧
      Tendsto (fun n ↦ v n x) atTop (𝓝 (b x)))
    (hu : ∀ᵐ x ∂μ, u x ≤ b x) :
    Tendsto (fun n ↦ u ⊓ v n) atTop (𝓝 u) := by
  rw [tendsto_Lp_iff_tendsto_eLpNorm']
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ min (u x) (v n x)) atTop (𝓝 (u x)) := by
    filter_upwards [hv, hu] with x hx hux
    simpa only [min_eq_left hux] using (tendsto_const_nhds (x := u x)).min hx.2
  refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
    (.of_forall fun n ↦ (Lp.aestronglyMeasurable u).inf (Lp.aestronglyMeasurable (v n)))
    ((Lp.memLp u).sub (Lp.memLp (v 0))) (C := 1) (.of_forall fun n ↦ ?_) hlim).congr
      fun n ↦ (eLpNorm_congr_ae ((coeFn_inf u (v n)).sub .rfl)).symm
  filter_upwards [hv] with x hx
  simp only [ENNReal.coe_one, one_mul, ← ofReal_norm, Real.norm_eq_abs, Pi.sub_apply,
    Pi.inf_apply]
  apply ENNReal.ofReal_le_ofReal
  have h0 := hx.1 (Nat.zero_le n)
  rw [abs_sub_comm (min (u x) (v n x))]
  rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
  have := le_abs_self (u x - v 0 x)
  grind

end MeasureTheory.Lp

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An increasing sequence converging almost everywhere to an `Lᵖ` function converges in
`Lᵖ`, for finite `p`. -/
theorem tendsto_Lp_of_ae_monotone_tendsto (hp : p ≠ ∞) {u : ℕ → Lp ℝ p μ} {f : Lp ℝ p μ}
    (hu : ∀ᵐ x ∂μ, Monotone (fun n ↦ u n x) ∧
      Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) : Tendsto u atTop (𝓝 f) := by
  have hle : ∀ n, u n ≤ f := fun n ↦ (Lp.coeFn_le _ _).1
    (hu.mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 n)
  simpa only [inf_eq_right.2 (hle _)] using
    Lp.tendsto_inf_of_ae_monotone_tendsto hp f u hu (.of_forall fun _ ↦ le_rfl)

/-- For an almost everywhere increasing sequence, convergence in `Lᵖ` implies almost
everywhere convergence of the entire sequence. -/
theorem ae_tendsto_of_ae_monotone_of_tendsto_Lp {u : ℕ → Lp ℝ p μ} {f : Lp ℝ p μ}
    (hu : ∀ᵐ x ∂μ, Monotone (fun n ↦ u n x)) (h : Tendsto u atTop (𝓝 f)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hu, hlim] with x hx hlimx
  exact (tendsto_iff_tendsto_subseq_of_monotone hx hs.tendsto_atTop).2 hlimx

/-- **Independence of an exhaustion.** A continuous monotone map between real `Lᵖ` spaces,
with finite source exponent, transfers almost everywhere convergence of its images from a
sequence bounded above by `b` to any increasing approximation to `b`, provided the latter
images are bounded above by the desired limit `c`. Neither limit needs to be integrable. -/
theorem ae_tendsto_of_Lp_exhaustion {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hp : p ≠ ∞) {P : Lp ℝ p μ → Lp ℝ q ν}
    (hPc : Continuous P) (hPm : Monotone P) {u v : ℕ → Lp ℝ p μ}
    {b : α → ℝ} {c : β → ℝ} (hu : ∀ n, ∀ᵐ x ∂μ, u n x ≤ b x)
    (hv : ∀ᵐ x ∂μ, Monotone (fun n ↦ v n x) ∧
      Tendsto (fun n ↦ v n x) atTop (𝓝 (b x)))
    (hPv : ∀ n, ∀ᵐ x ∂ν, P (v n) x ≤ c x)
    (hPu : ∀ᵐ x ∂ν, Tendsto (fun n ↦ P (u n) x) atTop (𝓝 (c x))) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ P (v n) x) atTop (𝓝 (c x)) := by
  have hvm : Monotone v := fun i j hij ↦ (Lp.coeFn_le _ _).1
    (hv.mono fun x hx ↦ hx.1 hij)
  have hmono : ∀ᵐ x ∂ν, Monotone (fun n ↦ P (v n) x) :=
    AEEqFun.ae_monotone_coeFn (f := fun n ↦ (P (v n)).val)
      (fun _ _ hij ↦ hPm (hvm hij))
  let g : β → ℝ := fun x ↦ ⨆ n, P (v n) x
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ P (v n) x) atTop (𝓝 (g x)) := by
    filter_upwards [hmono, ae_all_iff.2 hPv] with x hx hxb
    exact tendsto_atTop_ciSup hx ⟨c x, Set.forall_mem_range.2 hxb⟩
  have hle : ∀ k, ∀ᵐ x ∂ν, P (u k) x ≤ g x := by
    intro k
    have ht := hPc.tendsto (u k) |>.comp
      (Lp.tendsto_inf_of_ae_monotone_tendsto hp (u k) v hv (hu k))
    obtain ⟨s, hs, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    have hcomp : ∀ n, P (u k ⊓ v n) ≤ᵐ[ν] P (v n) :=
      fun n ↦ (Lp.coeFn_le _ _).2 (hPm inf_le_right)
    filter_upwards [hsub, hlim, ae_all_iff.2 hcomp] with x hx hxg hxc
    exact le_of_tendsto_of_tendsto hx (hxg.comp hs.tendsto_atTop)
      (.of_forall fun n ↦ hxc (s n))
  filter_upwards [hlim, hPu, ae_all_iff.2 hle, ae_all_iff.2 hPv] with x hx hxu hxle hxb
  have hgc : g x = c x := le_antisymm (le_of_tendsto' hx hxb) (le_of_tendsto' hxu hxle)
  rwa [hgc] at hx

end TauCeti
