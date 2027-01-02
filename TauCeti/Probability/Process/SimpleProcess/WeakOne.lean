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
import TauCeti.Probability.Martingale.Transform.WeakOne
import TauCeti.Probability.Martingale.Transform.WeakOne.Hilbert
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# The weak `L¹` bound for elementary integrals against martingales

Let `M` be a martingale with values in a Hilbert space, on a filtration with σ-finite levels, `B` a
continuous bilinear map into an inner product space and `V` a simple process with `‖V‖ ≤ c` on
`(⊥, t]`. This file proves Burkholder's weak-type `(1, 1)` inequality for the elementary
integral:

`‖(V ●[B] M) t‖_{1, ∞} ≤ 26 ‖B‖ c ‖M t - M ⊥‖₁`.

No square integrability of `M`, no regularity of its paths and no condition on the time index
beyond a linear order with a least element is needed.

## Main results

* `TauCeti.SimpleProcess.eLorentzNorm_integral_apply_le`: the weak `L¹` bound.

## Implementation notes

At a time `t` the elementary integral is a discrete martingale transform of `M`, sampled at the
end points of the intervals of `V`
(`TauCeti.SimpleProcess.exists_monotone_integral_apply_eq_sum`). Orthogonality of martingale
increments bounds such transforms in `L²`
(`MeasureTheory.Martingale.eLorentzNorm_sum_bilin_sub_le`), and Gundy's decomposition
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

/-- **Burkholder's weak-type `(1, 1)` inequality for elementary integrals.** Let `M` be a
martingale with values in a Hilbert space, on a filtration with σ-finite levels, `t` a time and `V`
a simple process with `‖V s‖ ≤ c` almost surely for every `s` in `(⊥, t]`. Then
`‖(V ●[B] M) t‖_{1, ∞} ≤ 26 ‖B‖ c ‖M t - M ⊥‖₁`. -/
theorem eLorentzNorm_integral_apply_le [SigmaFiniteFiltration P 𝓕] (V : SimpleProcess E 𝓕)
    (hM : Martingale M 𝓕 P) {c : ℝ≥0} (t : ι) (hV : ∀ s ∈ Set.Ioc ⊥ t, ∀ᵐ ω ∂P, ‖V s ω‖ ≤ c) :
    eLorentzNorm ((V ●[B] M) t) 1 ∞ P ≤ 26 * ‖B‖ₑ * c * eLpNorm (M t - M ⊥) 1 P := by
  obtain ⟨τ, n, hτ, hstrict, hτ0, hτn, hmeas, hsum⟩ :=
    V.exists_monotone_integral_apply_eq_sum (F := F) (G := G) t
  -- the right endpoints of the sampling grid lie in `(⊥, t]`
  have hVc (k : ℕ) (hk : k < n) : ∀ᵐ ω ∂P, ‖V (τ (k + 1)) ω‖ ≤ c :=
    hV _ ⟨hτ0 ▸ hstrict (Set.mem_Iic.2 n.zero_le) (Set.mem_Iic.2 hk) k.succ_pos, hτn ▸ hτ hk⟩
  -- the increments of `M` from `⊥`, sampled at `τ`
  set f : ℕ → Ω → F := fun k ↦ M (τ k) - M ⊥
  have hf : Martingale f (𝓕.comp hτ) P := hM.sub_bot.comp hτ
  set v : ℕ → Ω → F →L[ℝ] G := fun k ω ↦ B (V (τ k) ω)
  have hint : (V ●[B] M) t = fun ω ↦
      (0 : F →L[ℝ] G) (f 0 ω) + ∑ k ∈ range n, v (k + 1) ω (f (k + 1) ω - f k ω) := by
    funext ω
    simp only [hsum B M ω, f, v, Pi.sub_apply, sub_sub_sub_cancel_right,
      _root_.zero_apply, zero_add]
  have hvm (k : ℕ) (hk : k < n) (x : F) : AEStronglyMeasurable (fun ω ↦ v (k + 1) ω x) P :=
    ((B.flip x).continuous.comp_stronglyMeasurable
      ((hmeas k hk).mono (𝓕.le _))).aestronglyMeasurable
  have hvL (k : ℕ) (hk : k < n) (x : F) :
      ∀ᵐ ω ∂P, ‖v (k + 1) ω x‖ₑ ≤ (‖B‖₊ * c : ℝ≥0) * ‖x‖ₑ := by
    filter_upwards [hVc k hk] with ω hω
    simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      NNReal.coe_mul, coe_nnNorm]
    exact (B.le_opNorm₂ (V (τ (k + 1)) ω) x).trans (by gcongr)
  have h := hf.eLorentzNorm_transform_le (m₀ := (𝓕.comp hτ) 0) (z := 0) (v := v) (n := n) (q := 2)
    (K := ‖B‖₊ * c) (L := ‖B‖₊ * c) (hf.stronglyMeasurable 0)
    (fun x ↦ aestronglyMeasurable_const) hvm hvL one_le_two fun g hg _ hgn ↦ by
      rw [ENNReal.ofReal_ofNat] at hgn ⊢
      rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm]
      simpa only [Pi.zero_apply, _root_.zero_apply, zero_add, v, id_eq] using
        hg.eLorentzNorm_sum_bilin_sub_le B (τ := id) (v := fun k ↦ V (τ (k + 1))) (c := c)
          monotoneOn_id hgn
          (fun k hk ↦ by
            rw [Filtration.comp_apply, id_eq]
            exact (hmeas k hk).aestronglyMeasurable)
          hVc
  simp only [Pi.zero_apply] at h
  rw [← hint, show f n = M t - M ⊥ by simp only [f, hτn]] at h
  refine h.trans_eq ?_
  rw [eNorm_eq_nnNorm]
  push_cast
  ring

end TauCeti.SimpleProcess
