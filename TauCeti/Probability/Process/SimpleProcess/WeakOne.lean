/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.QuadraticSums
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Martingale.Transform.WeakOne
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.SimpleProcess.FiniteGrid

/-!
# The weak `L¹` bound for elementary integrals against martingales

Let `M` be a martingale with values in a Hilbert space, `B` a continuous bilinear map into an inner
product space and `V` a simple process with `‖V‖ ≤ c`. This file proves Burkholder's weak-type
`(1, 1)` inequality for the elementary integral:

`‖(V ●[B] M) t‖_{1, ∞} ≤ 26 ‖B‖ c ‖M t - M ⊥‖₁`.

No square integrability of `M`, no regularity of its paths and no condition on the time index
beyond a linear order with a least element is needed.

## Main results

* `TauCeti.SimpleProcess.eLorentzNorm_integral_apply_le`: the weak `L¹` bound.

## Implementation notes

At a time `t` the elementary integral is a discrete martingale transform of `M`, sampled at the
end points of the intervals of `V`
(`TauCeti.SimpleProcess.exists_monotone_integral_apply_eq_sum`). Orthogonality of martingale
increments bounds such transforms in `L²`, and Gundy's decomposition
(`MeasureTheory.Martingale.eLorentzNorm_transform_le`) turns the `L²` bound into the weak `L¹`
bound.

## References

* D. L. Burkholder, *Martingale transforms*, Ann. Math. Statist. 37 (1966), 1494–1504.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {M : ι → Ω → F}

/-- The weak-type `(2, 2)` bound for the transform of a Hilbert-valued martingale on `ℕ` by
predictable heights bounded by `c`, in terms of the terminal value. -/
private theorem eLorentzNorm_sum_bilin_sub_le {𝓖 : Filtration ℕ mΩ} {g : ℕ → Ω → F}
    (hg : Martingale g 𝓖 P) {n : ℕ} (hgn : MemLp (g n) 2 P) {v : ℕ → Ω → E} {c : ℝ≥0}
    (hv : ∀ k < n, AEStronglyMeasurable[𝓖 k] (v k) P) (hvc : ∀ k < n, ∀ᵐ ω ∂P, ‖v k ω‖ ≤ c) :
    eLorentzNorm (fun ω ↦ ∑ k ∈ range n, B (v k ω) (g (k + 1) ω - g k ω)) 2 ∞ P ≤
      (‖B‖₊ * c : ℝ≥0) * eLpNorm (g n) 2 P := by
  have hg0 : MemLp (g 0) 2 P := hg.memLp_of_le n.zero_le one_le_two hgn
  -- the increment from time `0` has a smaller `L²` norm than the terminal value
  have hle : eLpNorm (g n - g 0) 2 P ≤ eLpNorm (g n) 2 P := by
    have h := hg.setIntegral_norm_sub_sq n.zero_le hgn MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    rw [(hgn.sub hg0).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      hgn.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, h]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (h ▸ integral_nonneg fun _ ↦ sq_nonneg _) ?_ (by positivity))
    exact integral_mono (hgn.norm.integrable_sq.sub hg0.norm.integrable_sq)
      hgn.norm.integrable_sq fun ω ↦ sub_le_self _ (sq_nonneg _)
  refine eLorentzNorm_top_le_eLpNorm.trans ?_
  exact (hg.eLpNorm_sum_bilin_sub_le B (τ := id) monotoneOn_id (hgn.sub hg0) hv hvc).trans
    (mul_le_mul_right hle _)

/-- **Burkholder's weak-type `(1, 1)` inequality for elementary integrals.** Let `M` be a
martingale with values in a Hilbert space and `V` a simple process with `‖V‖ ≤ c` almost surely.
Then `‖(V ●[B] M) t‖_{1, ∞} ≤ 26 ‖B‖ c ‖M t - M ⊥‖₁` at every time `t`. -/
theorem eLorentzNorm_integral_apply_le [SigmaFiniteFiltration P 𝓕] (V : SimpleProcess E 𝓕)
    (hM : Martingale M 𝓕 P) {c : ℝ≥0} (hV : ∀ᵐ ω ∂P, ∀ s, ‖V s ω‖ ≤ c) (t : ι) :
    eLorentzNorm ((V ●[B] M) t) 1 ∞ P ≤ 26 * ‖B‖ₑ * c * eLpNorm (M t - M ⊥) 1 P := by
  obtain ⟨τ, n, hτ, hτn, hmeas, hsum⟩ :=
    V.exists_monotone_integral_apply_eq_sum (F := F) (G' := G) t
  -- the increments of `M` from `⊥`, sampled at `τ`
  set f : ℕ → Ω → F := fun k ↦ M (τ k) - M ⊥
  have hf : Martingale f (𝓕.comp hτ) P := by
    refine (hM.comp hτ).sub (martingale_const_fun _ _ ?_ (hM.integrable ⊥))
    rw [Filtration.comp_apply]
    exact (hM.stronglyMeasurable ⊥).mono (𝓕.mono bot_le)
  set v : ℕ → Ω → F →L[ℝ] G := fun k ω ↦ B (V (τ k) ω)
  have hint : (V ●[B] M) t = fun ω ↦
      (0 : F →L[ℝ] G) (f 0 ω) + ∑ k ∈ range n, v (k + 1) ω (f (k + 1) ω - f k ω) := by
    funext ω
    simp only [hsum B M ω, f, v, Pi.sub_apply, sub_sub_sub_cancel_right,
      _root_.zero_apply, zero_add]
  have hvm (k : ℕ) (hk : k < n) (x : F) : AEStronglyMeasurable (fun ω ↦ v (k + 1) ω x) P :=
    ((B.flip x).continuous.comp_stronglyMeasurable
      ((hmeas k hk).mono (𝓕.le _))).aestronglyMeasurable
  have hvL (k : ℕ) (_ : k < n) (x : F) :
      ∀ᵐ ω ∂P, ‖v (k + 1) ω x‖ₑ ≤ (‖B‖₊ * c : ℝ≥0) * ‖x‖ₑ := by
    filter_upwards [hV] with ω hω
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      NNReal.coe_mul, coe_nnNorm]
    exact (B.le_opNorm₂ (V (τ (k + 1)) ω) x).trans (by gcongr; exact hω _)
  have h := hf.eLorentzNorm_transform_le (m₀ := (𝓕.comp hτ) 0) (z := 0) (v := v) (n := n) (q := 2)
    (K := ‖B‖₊ * c) (L := ‖B‖₊ * c) (hf.stronglyMeasurable 0)
    (fun x ↦ aestronglyMeasurable_const) hvm hvL one_le_two fun g hg _ hgn ↦ by
      rw [ENNReal.ofReal_ofNat] at hgn ⊢
      simpa only [Pi.zero_apply, _root_.zero_apply, zero_add, v] using
        eLorentzNorm_sum_bilin_sub_le (B := B) (v := fun k ↦ V (τ (k + 1))) (c := c) hg hgn
          (fun k hk ↦ by rw [Filtration.comp_apply]; exact (hmeas k hk).aestronglyMeasurable)
          (fun k _ ↦ hV.mono fun ω hω ↦ hω _)
  simp only [Pi.zero_apply] at h
  rw [← hint, show f n = M t - M ⊥ by simp only [f, hτn]] at h
  refine h.trans_eq ?_
  rw [eNorm_eq_nnNorm]
  push_cast
  ring

end TauCeti.SimpleProcess
