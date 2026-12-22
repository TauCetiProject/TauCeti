/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.BarnesG.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The normalized holomorphic logarithm of the Barnes `G`-function

`TauCeti.barnesG` has no zeros on the slit plane `ℂ ∖ (-∞, 0]`, which is simply connected, so it
has a holomorphic logarithm there. `TauCeti.logBarnesG` is the one normalized by
`logBarnesG 1 = 0`. It is the logarithm `Ln G` in which the asymptotic expansion of `G(z + 1)` on
the slit plane is stated: it is real on the positive real axis, where it equals the real logarithm
of `G`, and it satisfies the logarithmic form `Ln G(z + 1) = Ln Γ(z) + Ln G(z)` of the Gamma
recurrence, with `TauCeti.logGamma` the normalized logarithm of Gamma. Its derivative is the
logarithmic derivative of `G`, computed in `TauCeti.logDeriv_barnesG_add_one_of_ne_neg_succ`.

This is not the principal logarithm `Complex.log ∘ barnesG`: the values of `G` on the slit plane
wind around `0`, so `Complex.log (barnesG z)` jumps across the negative real axis.

## Main declarations

* `TauCeti.logBarnesG`: the holomorphic logarithm of `barnesG` on `slitPlane` with value `0` at `1`.
* `TauCeti.exp_logBarnesG`, `TauCeti.eqOn_logBarnesG`: it is a logarithm of `barnesG`, and the only
  continuous one on `slitPlane` vanishing at `1`.
* `TauCeti.logBarnesG_ofReal`: on `(0, ∞)` it is the real logarithm of `G`.
* `TauCeti.logBarnesG_add_one`: `logBarnesG (z + 1) = logGamma z + logBarnesG z`.
* `TauCeti.hasDerivAt_logBarnesG_add_one`: the derivative of `z ↦ logBarnesG (z + 1)` is
  `log (2π) / 2 - 1 / 2 - z + z ψ(z + 1)`.

## References

* [NIST DLMF, §5.17](https://dlmf.nist.gov/5.17).
-/

public section

open Complex Set

namespace TauCeti

private theorem exists_normalized_logBarnesG :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
      EqOn (Complex.exp ∘ L) barnesG slitPlane ∧ L 1 = 0 := by
  have hsc : IsSimplyConnected slitPlane := by
    let : ContractibleSpace slitPlane :=
      starConvex_one_slitPlane.contractibleSpace ⟨1, one_mem_slitPlane⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, he⟩ := exists_differentiableOn_eqOn_exp_comp hsc isOpen_slitPlane
    differentiable_barnesG.differentiableOn
    (by rintro ⟨z, hz, hzero⟩; exact barnesG_ne_zero_of_mem_slitPlane hz hzero)
  have hone : Complex.exp (L 1) = 1 := by simpa [barnesG_one] using he one_mem_slitPlane
  refine ⟨fun z => L z - L 1, hL.sub_const _, fun z hz => ?_, sub_self _⟩
  simpa [Complex.exp_sub, hone] using he hz

/-- The holomorphic logarithm of the Barnes `G`-function on the slit plane, normalized by
`logBarnesG 1 = 0`. Outside the slit plane its values are unspecified. -/
noncomputable def logBarnesG : ℂ → ℂ := Classical.choose exists_normalized_logBarnesG

/-- The normalized logarithm of `G` is holomorphic on the slit plane. -/
theorem differentiableOn_logBarnesG : DifferentiableOn ℂ logBarnesG slitPlane :=
  (Classical.choose_spec exists_normalized_logBarnesG).1

/-- Exponentiating the normalized logarithm recovers `G`. -/
@[simp]
theorem exp_logBarnesG {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.exp (logBarnesG z) = barnesG z :=
  (Classical.choose_spec exists_normalized_logBarnesG).2.1 hz

/-- The normalization of the logarithm of `G`. -/
@[simp]
theorem logBarnesG_one : logBarnesG 1 = 0 :=
  (Classical.choose_spec exists_normalized_logBarnesG).2.2

/-- The normalized logarithm of `G` is analytic on the slit plane. -/
theorem analyticOnNhd_logBarnesG : AnalyticOnNhd ℂ logBarnesG slitPlane :=
  differentiableOn_logBarnesG.analyticOnNhd isOpen_slitPlane

/-- A continuous logarithm of `G` on the slit plane vanishing at `1` is `logBarnesG`. -/
theorem eqOn_logBarnesG {L : ℂ → ℂ} (hL : ContinuousOn L slitPlane)
    (he : ∀ z ∈ slitPlane, Complex.exp (L z) = barnesG z) (h1 : L 1 = 0) :
    EqOn L logBarnesG slitPlane := by
  have hd : ContinuousOn (fun z => L z - logBarnesG z) slitPlane :=
    hL.sub differentiableOn_logBarnesG.continuousOn
  have hexp : ∀ z ∈ (fun z => L z - logBarnesG z) '' slitPlane, Complex.exp z = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Complex.exp_sub, he z hz, exp_logBarnesG hz,
      div_self (barnesG_ne_zero_of_mem_slitPlane hz)]
  intro z hz
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
  have h := eq_of_isPreconnected_of_forall_exp_eq_one (hpre.image _ hd) hexp
    ⟨z, hz, rfl⟩ ⟨1, one_mem_slitPlane, rfl⟩
  simpa [h1, sub_eq_zero] using h

/-- The real part of the normalized logarithm of `G` is the logarithm of `‖G‖`. -/
theorem logBarnesG_re {z : ℂ} (hz : z ∈ slitPlane) :
    (logBarnesG z).re = Real.log ‖barnesG z‖ := by
  rw [← exp_logBarnesG hz, Complex.norm_exp, Real.log_exp]

/-- On the positive real axis the normalized logarithm of `G` is the real logarithm of `G`. -/
@[simp]
theorem logBarnesG_ofReal {x : ℝ} (hx : 0 < x) :
    logBarnesG x = (Real.log (barnesG x).re : ℂ) := by
  let d : ℝ → ℂ := fun t => logBarnesG t - (Real.log (barnesG t).re : ℂ)
  have hc : ContinuousOn d (Ioi 0) :=
    (differentiableOn_logBarnesG.continuousOn.comp continuous_ofReal.continuousOn
      (fun t ht => ofReal_mem_slitPlane.mpr ht)).sub
      (continuous_ofReal.comp_continuousOn
        ((continuous_re.comp (continuous_barnesG.comp continuous_ofReal)).continuousOn.log
          (fun t ht => (barnesG_ofReal_re_pos ht).ne')))
  have he : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (d t) = 1 := by
    intro t ht
    have hpos := barnesG_ofReal_re_pos ht
    simp only [d, Complex.exp_sub, exp_logBarnesG (ofReal_mem_slitPlane.mpr ht),
      ← Complex.ofReal_exp, Real.exp_log hpos]
    rw [← barnesG_ofReal_eq_re, div_self (barnesG_ne_zero_of_re_pos (by simpa using ht))]
  have hd : d x = d 1 :=
    eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_Ioi.image d hc)
      (by rintro _ ⟨t, ht, rfl⟩; exact he t ht) ⟨x, hx, rfl⟩ ⟨1, one_pos, rfl⟩
  have hd1 : d 1 = 0 := by simp [d, barnesG_one]
  exact sub_eq_zero.mp (hd.trans hd1)

/-- The logarithmic form of the Gamma recurrence: `Ln G(z + 1) = Ln Γ(z) + Ln G(z)` on the slit
plane, for the normalized logarithms of `G` and of `Γ`. -/
theorem logBarnesG_add_one {z : ℂ} (hz : z ∈ slitPlane) :
    logBarnesG (z + 1) = logGamma z + logBarnesG z := by
  have hadd {w : ℂ} (hw : w ∈ slitPlane) : w + 1 ∈ slitPlane := by
    simpa using add_ofReal_mem_slitPlane hw zero_le_one
  let L : ℂ → ℂ := fun w ↦ logBarnesG (w + 1) - logGamma w
  have hL : ContinuousOn L slitPlane :=
    (differentiableOn_logBarnesG.continuousOn.comp (continuousOn_id.add continuousOn_const)
      fun _ hw ↦ hadd hw).sub differentiableOn_logGamma.continuousOn
  have he : ∀ w ∈ slitPlane, Complex.exp (L w) = barnesG w := fun w hw ↦ by
    have hΓ : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero (ne_neg_natCast_of_mem_slitPlane hw)
    dsimp [L]
    rw [Complex.exp_sub, exp_logBarnesG (hadd hw), exp_logGamma hw,
      barnesG_add_one (slitPlane_ne_zero hw), mul_div_cancel_left₀ _ hΓ]
  have h1 : L 1 = 0 := by
    have h2 : logBarnesG 2 = 0 := by
      simpa [barnesG_two] using logBarnesG_ofReal (x := 2) two_pos
    simp only [L, logGamma_one, sub_zero]
    norm_num [h2]
  rw [add_comm (logGamma z)]
  exact sub_eq_iff_eq_add.mp (eqOn_logBarnesG hL he h1 hz)

/-- The derivative of the normalized logarithm of `G` is the logarithmic derivative of `G`. -/
theorem hasDerivAt_logBarnesG {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt logBarnesG (logDeriv barnesG z) z := by
  have h := deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_slitPlane differentiableOn_logBarnesG
    (fun _ hw => exp_logBarnesG hw) hz
  exact h ▸ (differentiableOn_logBarnesG.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

/-- The derivative of `z ↦ Ln G(z + 1)` on the slit plane is
`log (2π) / 2 - 1 / 2 - z + z ψ(z + 1)`. -/
theorem hasDerivAt_logBarnesG_add_one {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w ↦ logBarnesG (w + 1))
      ((Real.log (2 * Real.pi) : ℂ) / 2 - 1 / 2 - z + z * Complex.digamma (z + 1)) z := by
  have hz1 : z + 1 ∈ slitPlane := by simpa using add_ofReal_mem_slitPlane hz zero_le_one
  have hne : ∀ n : ℕ, z ≠ -((n : ℂ) + 1) := fun n hn ↦
    ne_neg_natCast_of_mem_slitPlane hz (n + 1) (by push_cast; exact hn)
  rw [← logDeriv_barnesG_add_one_of_ne_neg_succ hne]
  exact (hasDerivAt_logBarnesG hz1).comp_add_const z 1

end TauCeti
