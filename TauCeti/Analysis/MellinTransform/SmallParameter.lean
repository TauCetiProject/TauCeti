/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.MellinTransform.Continued
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.ContinuedTruncation
import TauCeti.Analysis.MellinTransform.Laplace
import TauCeti.Analysis.MellinTransform.StripBounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.Residue
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Laplace transforms at a small parameter (DLMF 2.5.37–2.5.44)

Let `h` be locally integrable on `(0, ∞)`, with `h(t) = O(t^c)` as `t → 0+` for some `c > -1` and
with an expansion `h(t) ∼ ∑ b_k t^{-β_k}` as `t → +∞`. The behaviour of the Laplace transform
`𝓛h(ζ) = ∫₀^∞ e^{-ζt} h(t) dt` as `ζ → 0+` is read off from the poles of `Γ(1 - z) 𝓜h(z)`, where
`𝓜h(z)` is the Mellin transform continued through `n` terms of the expansion,
`TauCeti.mellinContAtTop h b β n z`.

Put `h₁ = (Ioc 0 1).indicator h` and `h₂ = (Ioi 1).indicator h`. Each `𝓛h_j(ζ)` is
`(2πi)⁻¹ ∫ ζ^{z-1} Γ(1 - z) 𝓜h_j(z) dz` on a line `Re z = p < 1` on which `𝓜h_j` converges
absolutely (DLMF 2.5.40). Shifting that line to the right to `Re z = q` crosses the poles
`1, 2, …` of `Γ(1 - z)`, and for `h₂` also the poles `β_k` of the continued transform. The integral
on the line `Re z = q` is written here as `ζ⁻¹ * mellinInv q (Γ(1 - ·) 𝓜h) ζ⁻¹`, which is
`(2πi)⁻¹ ∫ ζ^{z-1} Γ(1 - z) 𝓜h(z) dz`, and is `o(ζ^{q-1})` as `ζ → 0+` by the Riemann–Lebesgue
lemma.

## Main results

* `MellinConvergent.integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue`: the shift of the line for
  the Laplace transform of a function whose Mellin transform has a continuation bounded at large
  heights (DLMF 2.5.40–2.5.42).
* `TauCeti.integral_cexp_neg_mul_eq_sum_residue_add_mellinInv`: the exact residue identity (DLMF
  2.5.43), on any line `Re z = q > 1` free of poles.
* `TauCeti.integral_cexp_neg_mul_eq_sum_add_mellinInv`: the same identity with the residues
  evaluated, when no `β_k` is a positive integer.
* `TauCeti.isLittleO_inv_mul_mellinInv_inv`: the remainder integral in these identities is
  `o(ζ^{q-1})` as `ζ → 0+`. For `q = l - δ` this is `o(ζ^{l-δ-1})`.
* `TauCeti.isBigO_integral_cexp_neg_mul_sub_sum`: for `Re β_k → ∞` and no `β_k` a positive integer,
  `𝓛h(ζ) = ∑_{Re β_k < L + 1} b_k Γ(1 - β_k) ζ^{β_k - 1} + ∑_{m < L} (-ζ)^m/m! 𝓜h(m + 1) + O(ζ^L)`
  as `ζ → 0+`, for every real `L` (DLMF 2.5.44).

The two exact identities use only the bound for the remainder of the expansion of `h` after `n`
terms, and assume no order of the `Re β_k`.

The statements are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
files `DLMF/AsymptoticApproximations/Mellin/SmallParameter.lean` (`laplace_expansion_residues`,
`laplace_small_parameter`, `laplace_small_parameter_isBigO_rpow`) and
`DLMF/AsymptoticApproximations/Mellin/LaplaceResidueExpansion.lean`. The proofs are written on Tau
Ceti's Mellin–Barnes integral of a Laplace transform, line shift and continued Mellin transform.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.5(iii),
  <https://dlmf.nist.gov/2.5.iii>.
* R. A. Handelsman and J. S. Lew, Asymptotic expansion of Laplace transforms near the origin,
  *SIAM J. Math. Anal.* 1 (1970), 118–130.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Real

/-! ### Shifting the line in the Mellin–Barnes integral of a Laplace transform -/

section Shift

/-- If `F` is continuous on the line `Re z = σ`, bounded there at large heights, and `1 - σ` is
not a pole of `Γ`, then `Γ(1 - z) F(z)` is integrable on that line. -/
private theorem verticalIntegrable_Gamma_one_sub_mul {F : ℂ → ℂ} {σ C T : ℝ}
    (hσ : ∀ m : ℕ, σ ≠ m + 1) (hF : Continuous fun y : ℝ ↦ F (σ + y * I))
    (hb : ∀ y : ℝ, T ≤ |y| → ‖F (σ + y * I)‖ ≤ C) :
    VerticalIntegrable (fun z ↦ Gamma (1 - z) * F z) σ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hF.continuousOn
  have hΓ : VerticalIntegrable Gamma (1 - σ) :=
    verticalIntegrable_Gamma fun n hn ↦ hσ n (by linear_combination -hn)
  have hΓ' : Integrable fun y : ℝ ↦ Gamma (1 - (σ + y * I)) :=
    hΓ.comp_neg.congr (.of_forall fun y ↦ by push_cast; ring_nf)
  refine hΓ'.mul_bdd (c := max K C) hF.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rcases le_total T |y| with hy | hy
  · exact (hb y hy).trans (le_max_right _ _)
  · exact (hK y (abs_le.mp hy)).trans (le_max_left _ _)

/-- If `S` contains the poles `m + 1 ≤ q` of `Γ(1 - z)`, then `Γ(1 - z) F(z)` is analytic at every
point `z ∉ S` with `Re z ≤ q` at which `F` is analytic. -/
private theorem analyticAt_Gamma_one_sub_mul {F : ℂ → ℂ} {q : ℝ} {S : Finset ℂ} {z : ℂ}
    (hSΓ : ∀ m : ℕ, (m : ℝ) + 1 ≤ q → (m : ℂ) + 1 ∈ S) (hz : z.re ≤ q) (hzS : z ∉ S)
    (hF : AnalyticAt ℂ F z) : AnalyticAt ℂ (fun z ↦ Gamma (1 - z) * F z) z := by
  refine AnalyticAt.fun_mul ((Complex.analyticAt_Gamma fun m hm ↦ hzS ?_).comp (by fun_prop)) hF
  obtain rfl : z = m + 1 := by linear_combination -hm
  exact hSΓ m (by simpa using hz)

/-- For `ζ > 0`, `ζ⁻¹ (ζ⁻¹)^{-z} = ζ^{z-1}`. -/
private theorem ofReal_inv_mul_inv_cpow_neg {ζ : ℝ} (hζ : 0 < ζ) (z : ℂ) :
    (ζ : ℂ)⁻¹ * ((ζ⁻¹ : ℝ) : ℂ) ^ (-z) = (ζ : ℂ) ^ (z - 1) := by
  rw [ofReal_inv, inv_cpow_ofReal_nonneg hζ.le, cpow_neg, inv_inv,
    cpow_sub _ _ (ofReal_ne_zero.mpr hζ.ne'), cpow_one, div_eq_inv_mul]

/-- The Laplace transform as a Mellin inversion integral on a line `Re z = p < 1` on which the
Mellin transform converges absolutely (DLMF 2.5.40). -/
private theorem integral_cexp_neg_mul_eq_inv_mul_mellinInv {φ : ℝ → ℂ} {p ζ : ℝ}
    (hφ : MellinConvergent φ p) (hp : p < 1) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * φ t =
      (ζ : ℂ)⁻¹ * mellinInv p (fun z ↦ Gamma (1 - z) * mellin φ z) ζ⁻¹ := by
  have h := (MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes (φ := φ) (c := 1 - p)
    (by simpa using hφ) (by linarith) (z := ζ) (by simpa using hζ)).2
  simp only [smul_eq_mul] at h
  rw [h, ← integral_neg_eq_self (fun y : ℝ ↦ Gamma ((1 - p : ℝ) + y * I) *
    (ζ : ℂ) ^ (-(((1 - p : ℝ) : ℂ) + y * I)) * mellin φ (1 - (((1 - p : ℝ) : ℂ) + y * I))) volume,
    mellinInv, Complex.real_smul, mul_left_comm]
  push_cast
  rw [one_div]
  refine congrArg _ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have e : (1 : ℂ) - p + -y * I = 1 - (p + y * I) := by ring
  have e' : -((1 : ℂ) - (p + y * I)) = (p + y * I) - 1 := by ring
  simp only [smul_eq_mul]
  rw [e, e', sub_sub_cancel, ← ofReal_inv_mul_inv_cpow_neg hζ, ofReal_inv]
  ring

/-- **Shifting the line in the Mellin–Barnes integral of a Laplace transform** (DLMF
2.5.40–2.5.42). Let the Mellin transform of `φ` converge absolutely on the line `Re z = p`,
and let `F` agree with it on that line, be analytic at the points of the closed strip
`p ≤ Re z ≤ q` off a finite set `S`, and be bounded on the strip for large `|Im z|`. Let `S` lie in
the open strip and contain every positive integer `m + 1 ≤ q`; in particular `p < 1`. Then, for
`ζ > 0`,
`Γ(1 - z) F(z)` is integrable on the line `Re z = q` and
`∫₀^∞ e^{-ζt} φ(t) dt = (2πi)⁻¹ ∫_{Re z = q} ζ^{z-1} Γ(1 - z) F(z) dz - ∑_{s ∈ S} Res_s`, with the
residues of `ζ^{z-1} Γ(1 - z) F(z)`; the integral is written as `ζ⁻¹ * mellinInv q _ ζ⁻¹`. -/
theorem MellinConvergent.integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue {φ : ℝ → ℂ}
    {F : ℂ → ℂ} {p q C T ζ : ℝ} {S : Finset ℂ} (hφ : MellinConvergent φ p) (hpq : p ≤ q)
    (hζ : 0 < ζ) (hF : ∀ y : ℝ, F (p + y * I) = mellin φ (p + y * I))
    (hFa : ∀ z : ℂ, z.re ∈ Icc p q → z ∉ S → AnalyticAt ℂ F z)
    (hFb : ∀ z : ℂ, z.re ∈ Icc p q → T ≤ |z.im| → ‖F z‖ ≤ C)
    (hS : ∀ s ∈ S, s.re ∈ Ioo p q) (hSΓ : ∀ m : ℕ, (m : ℝ) + 1 ≤ q → (m : ℂ) + 1 ∈ S) :
    VerticalIntegrable (fun z ↦ Gamma (1 - z) * F z) q ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * φ t =
        (ζ : ℂ)⁻¹ * mellinInv q (fun z ↦ Gamma (1 - z) * F z) ζ⁻¹ -
          ∑ s ∈ S, TauCeti.Contour.residue
            (fun z ↦ (ζ : ℂ) ^ (z - 1) * (Gamma (1 - z) * F z)) s := by
  have hp : p < 1 := by
    by_contra! h
    simpa using h.trans_lt (hS _ (hSΓ 0 (by simpa using h.trans hpq))).1
  have hline {σ : ℝ} (hσ : σ ∈ Icc p q) (hσS : ∀ s ∈ S, s.re ≠ σ) :
      VerticalIntegrable (fun z ↦ Gamma (1 - z) * F z) σ := by
    refine verticalIntegrable_Gamma_one_sub_mul (T := T) (C := C) (fun m hm ↦ ?_) ?_ fun y hy ↦ ?_
    · exact hσS _ (hSΓ m (hm ▸ hσ.2)) (by simp [hm])
    · refine continuous_iff_continuousAt.mpr fun y ↦ ?_
      have hy : AnalyticAt ℂ F (σ + y * I) :=
        hFa _ (by simpa using hσ) fun h ↦ hσS _ h (by simp)
      exact hy.continuousAt.comp (f := fun y : ℝ ↦ (σ : ℂ) + y * I) (by fun_prop)
    · exact hFb _ (by simpa using hσ) (by simpa using hy)
  have hvq := hline ⟨hpq, le_rfl⟩ fun s hs ↦ (hS s hs).2.ne
  have hvp := hline ⟨le_rfl, hpq⟩ fun s hs ↦ (hS s hs).1.ne'
  refine ⟨hvq, ?_⟩
  -- `Γ(1 - z) F(z) = O(1/|Im z|)` uniformly on the strip
  obtain ⟨K, hK0, hK⟩ := exists_norm_Gamma_le_div_pow_of_re_mem_Icc (1 - q) (1 - p) 1
  have hbound (z : ℂ) (hz : z.re ∈ Icc p q) (hT : max T 1 ≤ |z.im|) :
      ‖Gamma (1 - z) * F z‖ ≤ K * C / |z.im| := by
    have hΓ := hK (1 - z) ⟨sub_le_sub_left hz.2 1, sub_le_sub_left hz.1 1⟩
      (by simpa using (le_max_right _ _).trans hT)
    rw [norm_mul, mul_div_right_comm]
    exact mul_le_mul (by simpa using hΓ) (hFb z hz ((le_max_left _ _).trans hT))
      (norm_nonneg _) (by positivity)
  have hshift := TauCeti.mellinInv_eq_mellinInv_add_sum_residue_of_norm_le
    (f := fun z ↦ Gamma (1 - z) * F z) (S := S) (B := fun t ↦ K * C / t) hpq (inv_pos.mpr hζ).le
    (fun z hz hzS ↦ analyticAt_Gamma_one_sub_mul hSΓ hz.2 hzS (hFa z hz hzS))
    hS hvp hvq (tendsto_const_nhds.div_atTop tendsto_id) ?_
  · rw [integral_cexp_neg_mul_eq_inv_mul_mellinInv hφ hp hζ, hshift, mul_add, Finset.mul_sum]
    simp only [← TauCeti.Contour.residue_const_mul, ← mul_assoc, ofReal_inv_mul_inv_cpow_neg hζ]
    rw [add_sub_cancel_right]
    congr 1
    exact TauCeti.mellinInv_congr_ae (.of_forall fun y ↦ by simp only [hF y])
  · filter_upwards [eventually_ge_atTop (max T 1)] with t ht u hu
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T 1).trans ht)
    constructor
    · simpa [abs_of_nonneg ht0] using
        hbound (u + t * I) (by simpa using hu) (by simpa [abs_of_nonneg ht0] using ht)
    · simpa [abs_of_nonneg ht0] using
        hbound (u - t * I) (by simpa using hu) (by simpa [abs_of_nonneg ht0] using ht)

end Shift

namespace TauCeti

/-! ### The expansion of the Laplace transform -/

section Expansion

variable {h : ℝ → ℂ} {b β : ℕ → ℂ} {c q ζ : ℝ} {n : ℕ} {S : Finset ℂ}

/-- The bound for the remainder after `n` terms, with a real power on the right. -/
private theorem isBigO_rpow_of_sub_sum
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) :
    (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      (· ^ (-(β n).re)) :=
  hn.trans_ofReal_cpow_rpow (eventually_gt_atTop 0) (neg_re _)

/-- Subtracting principal parts at the `β_k` keeps a function analytic off the `β_k`. -/
private theorem analyticAt_sub_sum {G : ℂ → ℂ} {z : ℂ} (hG : AnalyticAt ℂ G z)
    (hz : ∀ k < n, z ≠ β k) :
    AnalyticAt ℂ (fun z ↦ G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k) z := by
  refine hG.sub (Finset.analyticAt_fun_sum _ fun k hk ↦ ?_)
  have hks : z - β k ≠ 0 := sub_ne_zero.mpr (hz k (Finset.mem_range.mp hk))
  fun_prop (disch := exact hks)

/-- Subtracting principal parts from a function bounded on `U` keeps it bounded on the points of
`U` of large `|Im z|`. -/
private theorem exists_norm_sub_sum_le {G : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
    (hG : ∀ z ∈ U, ‖G z‖ ≤ C) (b β : ℕ → ℂ) (n : ℕ) :
    ∃ C' T : ℝ, ∀ z ∈ U, T ≤ |z.im| →
      ‖G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k‖ ≤ C' := by
  refine ⟨C + ∑ k ∈ Finset.range n, ‖b k‖, ∑ k ∈ Finset.range n, |(β k).im| + 1,
    fun z hz hT ↦ (norm_sub_le _ _).trans (add_le_add (hG z hz) ?_)⟩
  refine norm_sum_le_of_le _ fun k hk ↦ ?_
  have h1 : 1 ≤ ‖z - β k‖ := by
    have hk' := Finset.single_le_sum (f := fun k ↦ |(β k).im|) (fun _ _ ↦ abs_nonneg _) hk
    have hi := abs_im_le_norm (z - β k)
    rw [sub_im] at hi
    linarith [abs_sub_abs_le_abs_sub z.im (β k).im]
  rw [norm_smul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

/-- For `G` and `W` analytic at `s`, the residue at `s` of `W(z) (G(z) - ∑_{k<n} b_k/(z - β_k))` is
`-∑ b_k W(β_k)`, summed over the `k < n` with `β_k = s`. -/
private theorem residue_mul_sub_sum {G W : ℂ → ℂ} (b β : ℕ → ℂ) (n : ℕ) {s : ℂ}
    (hG : AnalyticAt ℂ G s) (hW : AnalyticAt ℂ W s) :
    Contour.residue (fun z ↦ W z * (G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k)) s =
      -∑ k ∈ Finset.range n with β k = s, b k * W (β k) := by
  have hH : AnalyticAt ℂ
      (fun z ↦ G z - ∑ k ∈ Finset.range n with β k ≠ s, (z - β k)⁻¹ • b k) s := by
    refine hG.sub (Finset.analyticAt_fun_sum _ fun k hk ↦ ?_)
    have hks : s - β k ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hk).2.symm
    fun_prop (disch := exact hks)
  have h := Contour.residue_add_div_sub_mul_of_analyticAt
    (r := -∑ k ∈ Finset.range n with β k = s, b k) hH hW
  rw [neg_mul, Finset.sum_mul] at h
  refine Eq.trans ?_ (h.trans (congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦ by
    rw [(Finset.mem_filter.mp hk).2])))
  congr 1
  funext z
  have hk : ∑ k ∈ Finset.range n with β k = s, (z - β k)⁻¹ • b k =
      (z - s)⁻¹ * ∑ k ∈ Finset.range n with β k = s, b k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ β k = s), hk]
  ring

/-- For `ζ > 0` the function `z ↦ ζ^{z-1}` is entire. -/
private theorem analyticAt_ofReal_cpow_sub_one (hζ : 0 < ζ) (z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (ζ : ℂ) ^ (z - 1)) z :=
  analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hζ)

/-- The residue of `ζ^{z-1} Γ(1 - z) F(z)` at the pole `m + 1` of `Γ(1 - z)`. -/
private theorem residue_natCast_add_one {F : ℂ → ℂ} (hζ : 0 < ζ) {m : ℕ}
    (hF : AnalyticAt ℂ F (m + 1)) :
    Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) * (Gamma (1 - z) * F z)) (m + 1) =
      -((-(ζ : ℂ)) ^ m / m.factorial * F (m + 1)) := by
  simp only [mul_left_comm _ (Gamma _)]
  rw [residue_Gamma_one_sub_mul_natCast_add_one m
    ((analyticAt_ofReal_cpow_sub_one hζ _).fun_mul hF), add_sub_cancel_right, cpow_natCast, neg_pow]
  ring

/-- The residues of `ζ^{z-1} Γ(1 - z) (G(z) - ∑_{k<n} b_k/(z - β_k))` at the points `β_k` with
`Re β_k < q`, none a positive integer, add up to `-∑ b_k Γ(1 - β_k) ζ^{β_k-1}`. -/
private theorem sum_residue_image_exponents {G : ℂ → ℂ} (b : ℕ → ℂ) (hζ : 0 < ζ)
    (hG : ∀ k < n, (β k).re < q → AnalyticAt ℂ G (β k)) (hβ : ∀ k < n, ∀ m : ℕ, β k ≠ m + 1) :
    ∑ s ∈ ({k ∈ Finset.range n | (β k).re < q} : Finset ℕ).image β,
        Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) * (Gamma (1 - z) *
          (G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k))) s =
      -∑ k ∈ Finset.range n with (β k).re < q, b k * Gamma (1 - β k) * (ζ : ℂ) ^ (β k - 1) := by
  rw [← Finset.sum_fiberwise_of_maps_to fun k hk ↦ Finset.mem_image_of_mem β hk,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hjn, hjq⟩ : j < n ∧ (β j).re < q := by simpa using hj
  have hΓ : AnalyticAt ℂ (fun z ↦ Gamma (1 - z)) (β j) :=
    (Complex.analyticAt_Gamma fun m hm ↦
      hβ j hjn m (by linear_combination -hm)).comp (by fun_prop)
  simp only [← mul_assoc]
  rw [residue_mul_sub_sum b β n (hG j hjn hjq) ((analyticAt_ofReal_cpow_sub_one hζ _).fun_mul hΓ)]
  congr 1
  refine Finset.sum_congr ?_ fun k _ ↦ by ring
  ext k
  simp only [Finset.mem_filter, and_assoc, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h ↦ ⟨h ▸ hjq, h⟩, And.right⟩

/-- The Mellin transform of `(Ioc 0 1).indicator h` is analytic on `Re z > -c`. -/
private theorem analyticAt_head (hh : LocallyIntegrableOn h (Ioi 0))
    (h0 : h =O[𝓝[>] 0] (· ^ c)) {z : ℂ} (hz : -c < z.re) :
    AnalyticAt ℂ (mellin ((Ioc 0 1).indicator h)) z := by
  have ho : IsOpen {z : ℂ | -c < z.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticAt (s := {z : ℂ | -c < z.re}) (fun w hw ↦ ?_) (ho.mem_nhds hz)
  rw [funext (mellin_indicator_of_subset_Ioi h measurableSet_Ioc Ioc_subset_Ioi_self)]
  exact (differentiableAt_integral_Ioc_cpow_smul_of_isBigO hh (by simpa only [neg_neg] using h0)
    hw).differentiableWithinAt

/-- The Mellin integral over `(1, ∞)` of the remainder after `n` terms is analytic on
`Re z < Re β_n`. -/
private theorem analyticAt_tail (hh : LocallyIntegrableOn h (Ioi 0))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) {z : ℂ} (hz : z.re < (β n).re) :
    AnalyticAt ℂ (fun z ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) •
      (h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k)) z := by
  have ho : IsOpen {z : ℂ | z.re < (β n).re} := isOpen_lt continuous_re continuous_const
  exact DifferentiableOn.analyticAt (s := {z : ℂ | z.re < (β n).re}) (fun w hw ↦
    (differentiableAt_integral_Ioi_cpow_smul_of_isBigO
      (hh.sub (locallyIntegrableOn_sum_cpow_smul _ b n)) (isBigO_rpow_of_sub_sum hn)
        hw).differentiableWithinAt) (ho.mem_nhds hz)

/-- The Mellin integral over `(1, ∞)` of the remainder after `n` terms is bounded on every closed
strip `p ≤ Re z ≤ q` with `q < Re β_n`. -/
private theorem exists_norm_tail_le (hh : LocallyIntegrableOn h (Ioi 0))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) {p : ℝ} (hpq : p ≤ q) (hqn : q < (β n).re) :
    ∃ C : ℝ, ∀ z ∈ {z : ℂ | z.re ∈ Icc p q}, ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) •
      (h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k)‖ ≤ C := by
  have hconv {σ : ℝ} (hσ : σ < (β n).re) :=
    mellinConvergent_indicator_Ioi_of_isBigO
      (hh.sub (locallyIntegrableOn_sum_cpow_smul (fun k ↦ -β k) b n)) (isBigO_rpow_of_sub_sum hn)
      (z := σ) (by simpa using hσ)
  obtain ⟨C, hC⟩ := (hconv (hpq.trans_lt hqn)).exists_norm_mellin_le_on_strip (hconv hqn)
  exact ⟨C, fun z hz ↦ by
    simpa only [mellin_indicator_Ioi _ zero_le_one, Pi.sub_apply] using hC z hz⟩

/-- To the left of `β_0, …, β_n`, the continued transform of `(Ioi 1).indicator h` is its Mellin
transform. -/
private theorem hasMellin_tail (hh : LocallyIntegrableOn h (Ioi 0))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) {z : ℂ} (hz : ∀ k ≤ n, z.re < (β k).re) :
    HasMellin ((Ioi 1).indicator h) z (mellinContAtTop ((Ioi 1).indicator h) b β n z) :=
  hasMellin_indicator_Ioi_mellinContAtTop (integrableOn_Ioi_cpow_smul_of_isBigO
    (hh.sub (locallyIntegrableOn_sum_cpow_smul _ b n)) (isBigO_rpow_of_sub_sum hn) (hz n le_rfl))
    fun k hk ↦ hz k hk.le

/-- The Laplace transform of `h` is the sum of those of its truncations to `(0, 1]` and `(1, ∞)`
(DLMF 2.5.38). -/
private theorem integral_cexp_neg_mul_eq_add (hh : LocallyIntegrableOn h (Ioi 0)) (hc : -1 < c)
    (h0 : h =O[𝓝[>] 0] (· ^ c))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) (hζ : 0 < ζ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * h t =
      (∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * (Ioc 0 1).indicator h t) +
        ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * (Ioi 1).indicator h t := by
  have hζ' : 0 < (ζ : ℂ).re := by simpa using hζ
  obtain ⟨p, hp1, hp⟩ := ((eventually_le_atBot (1 : ℝ)).and ((eventually_all_finite
    (finite_Iic n)).mpr fun k _ ↦ eventually_lt_atBot (β k).re)).exists
  have h1 := (mellinConvergent_indicator_Ioc_of_isBigO hh h0 (z := 1)
    (by simpa using by linarith)).integrableOn_cexp_neg_mul_smul (by simp) hζ'
  have h2 := (hasMellin_tail hh hn (z := p) hp).1.integrableOn_cexp_neg_mul_smul (by simpa) hζ'
  simp only [smul_eq_mul] at h1 h2
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [← mul_add]
  by_cases h1t : t ≤ 1
  · simp [ht, h1t, h1t.not_gt]
  · simp [ht, h1t, not_le.mp h1t]

/-- The integrals on the line `Re z = q` for the two truncations add up to that for `h`. -/
private theorem verticalIntegrable_and_mellinInv_add {x : ℝ}
    (h₁ : VerticalIntegrable (fun z ↦ Gamma (1 - z) * mellin ((Ioc 0 1).indicator h) z) q)
    (h₂ : VerticalIntegrable
      (fun z ↦ Gamma (1 - z) * mellinContAtTop ((Ioi 1).indicator h) b β n z) q) (hx : 0 < x) :
    VerticalIntegrable (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) q ∧
      mellinInv q (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) x =
        mellinInv q (fun z ↦ Gamma (1 - z) * mellin ((Ioc 0 1).indicator h) z) x +
          mellinInv q
            (fun z ↦ Gamma (1 - z) * mellinContAtTop ((Ioi 1).indicator h) b β n z) x := by
  rw [← mellinInv_add h₁ h₂ hx]
  simp only [← mul_add, mellin_indicator_Ioc_add_mellinContAtTop_indicator_Ioi, and_true]
  exact (h₁.add h₂).congr (.of_forall fun y ↦ by
    simp only [Pi.add_apply, ← mul_add, mellin_indicator_Ioc_add_mellinContAtTop_indicator_Ioi])

/-- The continued transform of `(Ioi 1).indicator h` is analytic on `Re z < Re β_n` off the points
`β_k`, `k < n`. -/
private theorem analyticAt_mellinContAtTop_tail (hh : LocallyIntegrableOn h (Ioi 0))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) {z : ℂ} (hz : z.re < (β n).re) (hzβ : ∀ k < n, z ≠ β k) :
    AnalyticAt ℂ (mellinContAtTop ((Ioi 1).indicator h) b β n) z := by
  rw [funext (mellinContAtTop_indicator_Ioi_eq_integral_sub_sum h b β n)]
  exact analyticAt_sub_sum (analyticAt_tail hh hn hz) hzβ

/-- The line shifted to `Re z = q` separately for the two truncations of `h`, with sets `S₁` and
`S` of possible poles for the parts of `h` on `(0, 1]` and on `(1, ∞)`. -/
private theorem integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue_sub_sum_residue {S₁ : Finset ℂ}
    (hh : LocallyIntegrableOn h (Ioi 0)) (hc : -1 < c) (h0 : h =O[𝓝[>] 0] (· ^ c))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n))
    (hcq : -c < q) (hqn : q < (β n).re) (hS₁ : ∀ s ∈ S₁, s.re ∈ Ioo (-c) q)
    (hSΓ₁ : ∀ m : ℕ, (m : ℝ) + 1 ≤ q → (m : ℂ) + 1 ∈ S₁) (hS : ∀ s ∈ S, s.re < q)
    (hSΓ : ∀ m : ℕ, (m : ℝ) + 1 ≤ q → (m : ℂ) + 1 ∈ S)
    (hSβ : ∀ k < n, (β k).re ≤ q → β k ∈ S) (hζ : 0 < ζ) :
    VerticalIntegrable (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) q ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * h t =
        (ζ : ℂ)⁻¹ * mellinInv q (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) ζ⁻¹ -
          ∑ s ∈ S₁, Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
            (Gamma (1 - z) * mellin ((Ioc 0 1).indicator h) z)) s -
          ∑ s ∈ S, Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
            (Gamma (1 - z) * mellinContAtTop ((Ioi 1).indicator h) b β n z)) s := by
  have hlt {a : ℝ} (ha : -c < a) : ∀ᶠ p in 𝓝[>] (-c), p < a :=
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨p₁, ⟨hcp₁, hp₁q⟩, hp₁S⟩ := ((eventually_mem_nhdsWithin.and (hlt hcq)).and
    ((Finset.eventually_all S₁).mpr fun s hs ↦ hlt (hS₁ s hs).1)).exists
  obtain ⟨p₂, ⟨hp₂q, hp₂⟩, hp₂S⟩ := (((eventually_le_atBot q).and ((eventually_all_finite
    (finite_Iic n)).mpr fun k _ ↦ eventually_lt_atBot (β k).re)).and
      ((Finset.eventually_all S).mpr fun s _ ↦ eventually_lt_atBot s.re)).exists
  have hconv {σ : ℝ} (hσ : -c < σ) : MellinConvergent ((Ioc 0 1).indicator h) σ :=
    mellinConvergent_indicator_Ioc_of_isBigO hh h0 (by simpa using hσ)
  obtain ⟨C₁, hC₁⟩ := (hconv hcp₁).exists_norm_mellin_le_on_strip (hconv hcq)
  obtain ⟨C, hC⟩ := exists_norm_tail_le hh hn hp₂q hqn
  obtain ⟨C₂, T, hC₂⟩ := exists_norm_sub_sum_le hC b β n
  obtain ⟨hv₁, h₁⟩ := (hconv hcp₁).integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue hp₁q.le hζ
    (T := 0) (fun _ ↦ rfl) (fun z hz _ ↦ analyticAt_head hh h0 (hcp₁.trans_le hz.1))
    (fun z hz _ ↦ hC₁ z hz) (fun s hs ↦ ⟨hp₁S s hs, (hS₁ s hs).2⟩) hSΓ₁
  obtain ⟨hv₂, h₂⟩ := MellinConvergent.integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue
    (hasMellin_tail hh hn (z := p₂) hp₂).1 hp₂q hζ
    (fun y ↦ (hasMellin_tail hh hn (by simpa using hp₂)).2.symm)
    (fun z hz hzS ↦ analyticAt_mellinContAtTop_tail hh hn (hz.2.trans_lt hqn)
      fun k hk hzk ↦ hzS (hzk ▸ hSβ k hk (hzk ▸ hz.2)))
    (fun z hz hzT ↦ by
      rw [mellinContAtTop_indicator_Ioi_eq_integral_sub_sum]
      exact hC₂ z hz hzT) (fun s hs ↦ ⟨hp₂S s hs, hS s hs⟩) hSΓ
  obtain ⟨hv, hadd⟩ := verticalIntegrable_and_mellinInv_add hv₁ hv₂ (inv_pos.mpr hζ)
  refine ⟨hv, ?_⟩
  rw [integral_cexp_neg_mul_eq_add hh hc h0 hn hζ, h₁, h₂, hadd]
  ring

/-- **DLMF 2.5.43.** Let `h` be locally integrable on `(0, ∞)`, with `h(t) = O(t^c)` as `t → 0+`,
`c > -1`, and `h(t) = ∑_{k<n} b_k t^{-β_k} + O(t^{-β_n})` as `t → +∞`. Let `1 < q < Re β_n`, and let
the finite set `S` lie in `Re z < q` and contain every positive integer `m + 1 ≤ q` and every `β_k`,
`k < n`, with `Re β_k ≤ q`; in particular none of these points is on the line `Re z = q`. With
`h₁ = (Ioc 0 1).indicator h`, `h₂ = (Ioi 1).indicator h` and the continued transforms through `n`
terms, for `ζ > 0`
`𝓛h(ζ) = 𝓜h₁(1) - ∑_{Re s ≤ 1} Res_s ζ^{z-1} Γ(1 - z) 𝓜h₂(z)
  - ∑_{Re s > 1} Res_s ζ^{z-1} Γ(1 - z) 𝓜h(z) + (2πi)⁻¹ ∫_{Re z = q} ζ^{z-1} Γ(1 - z) 𝓜h(z) dz`,
where `s` runs over `S`. The last integral converges absolutely and is written as
`ζ⁻¹ * mellinInv q _ ζ⁻¹`. -/
theorem integral_cexp_neg_mul_eq_sum_residue_add_mellinInv (hh : LocallyIntegrableOn h (Ioi 0))
    (hc : -1 < c) (h0 : h =O[𝓝[>] 0] (· ^ c))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n))
    (hq : 1 < q) (hqn : q < (β n).re) (hS : ∀ s ∈ S, s.re < q)
    (hSΓ : ∀ m : ℕ, (m : ℝ) + 1 ≤ q → (m : ℂ) + 1 ∈ S)
    (hSβ : ∀ k < n, (β k).re ≤ q → β k ∈ S) (hζ : 0 < ζ) :
    VerticalIntegrable (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) q ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * h t =
        mellin ((Ioc 0 1).indicator h) 1 -
          ∑ s ∈ S with s.re ≤ 1, Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
            (Gamma (1 - z) * mellinContAtTop ((Ioi 1).indicator h) b β n z)) s -
          ∑ s ∈ S with 1 < s.re, Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
            (Gamma (1 - z) * mellinContAtTop h b β n z)) s +
          (ζ : ℂ)⁻¹ * mellinInv q (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) ζ⁻¹ := by
  classical
  set S₁ : Finset ℂ := insert 1 {s ∈ S | 1 < s.re} with hS₁
  have hSΓ₁ (m : ℕ) (hm : (m : ℝ) + 1 ≤ q) : (m : ℂ) + 1 ∈ S₁ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [hS₁]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hSΓ m hm, by simpa using hm0⟩)
  have hS₁re : ∀ s ∈ S₁, s.re ∈ Ioo (-c) q := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨by simpa using by linarith, by simpa using hq⟩
    · obtain ⟨hs, hs1⟩ := Finset.mem_filter.mp hs
      exact ⟨by linarith, hS s hs⟩
  obtain ⟨hv, hhalf⟩ := integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue_sub_sum_residue hh hc h0
    hn (by linarith) hqn hS₁re hSΓ₁ hS hSΓ hSβ hζ
  refine ⟨hv, ?_⟩
  -- the residue at `1` of the part with `𝓜h₁`
  have hres1 := residue_natCast_add_one hζ (m := 0) (F := mellin ((Ioc 0 1).indicator h))
    (analyticAt_head hh h0 (by simpa using by linarith))
  simp only [Nat.cast_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul] at hres1
  -- for `Re s > 1` the residues of the two parts add
  have hres (s : ℂ) (hs : s ∈ ({s ∈ S | 1 < s.re} : Finset ℂ)) :
      Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
        (Gamma (1 - z) * mellinContAtTop h b β n z)) s =
      Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
        (Gamma (1 - z) * mellin ((Ioc 0 1).indicator h) z)) s +
      Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) *
        (Gamma (1 - z) * mellinContAtTop ((Ioi 1).indicator h) b β n z)) s := by
    obtain ⟨hsS, hs1⟩ := Finset.mem_filter.mp hs
    have hev : ∀ᶠ z in 𝓝[≠] s, z.re ∈ Ioo 1 q ∧ z ∉ S :=
      ((continuous_re.continuousAt.eventually_mem
        (Ioo_mem_nhds hs1 (hS s hsS))).filter_mono nhdsWithin_le_nhds).and
        (S.finite_toSet.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite s))
    have hd {F : ℂ → ℂ} (hF : ∀ z : ℂ, z.re ∈ Ioo 1 q → z ∉ S → AnalyticAt ℂ F z) :
        ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ
          (fun z ↦ (ζ : ℂ) ^ (z - 1) * (Gamma (1 - z) * F z)) z :=
      hev.mono fun z hz ↦ ((analyticAt_ofReal_cpow_sub_one hζ z).fun_mul
        (analyticAt_Gamma_one_sub_mul hSΓ hz.1.2.le hz.2 (hF z hz.1 hz.2))).differentiableAt
    rw [← Contour.residue_add
      (hd fun z hz _ ↦ analyticAt_head hh h0 (by linarith [hz.1]))
      (hd fun z hz hzS ↦ analyticAt_mellinContAtTop_tail hh hn (hz.2.trans hqn)
        fun k hk hzk ↦ hzS (hzk ▸ hSβ k hk (hzk ▸ hz.2.le)))]
    congr 1
    funext z
    simp only [Pi.add_apply, ← mul_add, mellin_indicator_Ioc_add_mellinContAtTop_indicator_Ioi]
  rw [hhalf, hS₁, Finset.sum_insert (by simp), hres1, Finset.sum_congr rfl hres,
    Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not S (fun s ↦ 1 < s.re)]
  simp only [not_lt]
  ring

/-- **The residues in DLMF 2.5.43 evaluated.** Let `h` be locally integrable on `(0, ∞)`, with
`h(t) = O(t^c)` as `t → 0+`, `c > -1`, and `h(t) = ∑_{k<n} b_k t^{-β_k} + O(t^{-β_n})` as
`t → +∞`, where no `β_k`, `k < n`, is a positive integer. Let `-c < q < Re β_n`, where `q` is not a
positive integer and not one of the `Re β_k`, `k < n`. Then for `ζ > 0`, with the transform `𝓜h`
continued through `n` terms,
`𝓛h(ζ) = ∑_{Re β_k < q} b_k Γ(1 - β_k) ζ^{β_k-1} + ∑_{m < q-1} (-ζ)^m/m! 𝓜h(m + 1)
  + (2πi)⁻¹ ∫_{Re z = q} ζ^{z-1} Γ(1 - z) 𝓜h(z) dz`.
The last integral converges absolutely and is written as `ζ⁻¹ * mellinInv q _ ζ⁻¹`. -/
theorem integral_cexp_neg_mul_eq_sum_add_mellinInv (hh : LocallyIntegrableOn h (Ioi 0))
    (hc : -1 < c) (h0 : h =O[𝓝[>] 0] (· ^ c))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n))
    (hcq : -c < q) (hqn : q < (β n).re) (hq : ∀ m : ℕ, q ≠ m + 1) (hβq : ∀ k < n, (β k).re ≠ q)
    (hβ : ∀ k < n, ∀ m : ℕ, β k ≠ m + 1) (hζ : 0 < ζ) :
    VerticalIntegrable (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) q ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * h t =
        ∑ k ∈ Finset.range n with (β k).re < q, b k * Gamma (1 - β k) * (ζ : ℂ) ^ (β k - 1) +
          ∑ m ∈ Finset.range ⌈q - 1⌉₊,
            (-(ζ : ℂ)) ^ m / m.factorial * mellinContAtTop h b β n (m + 1) +
          (ζ : ℂ)⁻¹ * mellinInv q (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β n z) ζ⁻¹ := by
  classical
  set P : Finset ℂ := (Finset.range ⌈q - 1⌉₊).image fun m : ℕ ↦ (m : ℂ) + 1 with hP
  set K : Finset ℕ := {k ∈ Finset.range n | (β k).re < q} with hK
  have hPq {m : ℕ} (hm : m ∈ Finset.range ⌈q - 1⌉₊) : (m : ℝ) + 1 < q := by
    linarith [Nat.lt_ceil.mp (Finset.mem_range.mp hm)]
  have hPΓ (m : ℕ) (hm : (m : ℝ) + 1 ≤ q) : (m : ℂ) + 1 ∈ P := by
    refine Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_ceil.mpr ?_))
    linarith [lt_of_le_of_ne hm (hq m).symm]
  have hPre : ∀ s ∈ P, s.re ∈ Ioo (-c) q := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨?_, by simpa using hPq hm⟩
    rw [add_re, natCast_re, one_re]
    linarith [m.cast_nonneg (α := ℝ)]
  have hKn {k : ℕ} (hk : k ∈ K) : k < n ∧ (β k).re < q := by simpa [hK] using hk
  have hdisj : Disjoint (K.image β) P := by
    simp only [hP, Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨k, hk, rfl⟩ m _ hm
    exact hβ k (hKn hk).1 m hm.symm
  -- the residues at the poles of `Γ(1 - z)`
  have hres {F : ℂ → ℂ} (hF : ∀ m ∈ Finset.range ⌈q - 1⌉₊, AnalyticAt ℂ F (m + 1)) :
      ∑ s ∈ P, Contour.residue (fun z ↦ (ζ : ℂ) ^ (z - 1) * (Gamma (1 - z) * F z)) s =
        -∑ m ∈ Finset.range ⌈q - 1⌉₊, (-(ζ : ℂ)) ^ m / m.factorial * F (m + 1) := by
    rw [hP, Finset.sum_image fun _ _ _ _ h ↦ by simpa using h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ residue_natCast_add_one hζ (hF m hm)
  have hSq : ∀ s ∈ K.image β ∪ P, s.re < q := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      exact (hKn hk).2
    · exact (hPre s hs).2
  obtain ⟨hv, hhalf⟩ := integral_cexp_neg_mul_eq_mellinInv_sub_sum_residue_sub_sum_residue
    (S := K.image β ∪ P) hh hc h0 hn hcq hqn hPre hPΓ hSq
    (fun m hm ↦ Finset.mem_union_right _ (hPΓ m hm)) (fun k hk hkq ↦ Finset.mem_union_left _
      (Finset.mem_image_of_mem β (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hk, lt_of_le_of_ne hkq (hβq k hk)⟩))) hζ
  refine ⟨hv, ?_⟩
  have hexp := sum_residue_image_exponents (q := q) b hζ
    (fun k _ hkq ↦ analyticAt_tail hh hn (hkq.trans hqn)) hβ
  simp only [← mellinContAtTop_indicator_Ioi_eq_integral_sub_sum] at hexp
  rw [hhalf, Finset.sum_union hdisj, hexp,
    hres fun m hm ↦ analyticAt_head hh h0 (hPre _ (Finset.mem_image_of_mem _ hm)).1,
    hres fun m hm ↦ analyticAt_mellinContAtTop_tail hh hn
      ((hPre _ (Finset.mem_image_of_mem _ hm)).2.trans hqn) fun k hk ↦ (hβ k hk m).symm]
  simp only [← mellin_indicator_Ioc_add_mellinContAtTop_indicator_Ioi h b β n, mul_add,
    Finset.sum_add_distrib]
  ring

/-- **The remainder in DLMF 2.5.43 and 2.5.44.** For every function `G` and every real `q`, the
integral `(2πi)⁻¹ ∫_{Re z = q} ζ^{z-1} G(z) dz`, written as `ζ⁻¹ * mellinInv q G ζ⁻¹`, is
`o(ζ^{q-1})` as `ζ → 0+`, by the Riemann–Lebesgue lemma. -/
theorem isLittleO_inv_mul_mellinInv_inv (G : ℂ → ℂ) (q : ℝ) :
    (fun ζ : ℝ ↦ (ζ : ℂ)⁻¹ * mellinInv q G ζ⁻¹) =o[𝓝[>] 0] (· ^ (q - 1)) := by
  have h1 : (fun ζ : ℝ ↦ (ζ : ℂ)⁻¹) =O[𝓝[>] 0] fun ζ : ℝ ↦ ζ⁻¹ :=
    IsBigO.of_norm_right (isBigO_of_le _ fun ζ ↦ by simp)
  refine (h1.mul_isLittleO ((mellinInv_isLittleO_atTop G q).comp_tendsto
    tendsto_inv_nhdsGT_zero)).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
  rw [Function.comp_apply, Real.inv_rpow hζ.le, Real.rpow_neg hζ.le, inv_inv, Real.rpow_sub hζ,
    Real.rpow_one, div_eq_inv_mul]

/-- A finite sum of powers `ζ^{β_k-1}` with `Re β_k ≥ L + 1` is `O(ζ^L)` as `ζ → 0+`. -/
private theorem isBigO_sum_mul_cpow_sub_one {L : ℝ} {s : Finset ℕ} (a : ℕ → ℂ)
    (hs : ∀ k ∈ s, L + 1 ≤ (β k).re) :
    (fun ζ : ℝ ↦ ∑ k ∈ s, a k * (ζ : ℂ) ^ (β k - 1)) =O[𝓝[>] 0] (· ^ L) := by
  refine IsBigO.fun_sum fun k hk ↦ IsBigO.const_mul_left ?_ _
  refine (isTheta_ofReal_cpow_rpow self_mem_nhdsWithin _).isBigO.nhdsGT_zero_rpow_of_le ?_
  rw [sub_re, one_re]
  linarith [hs k hk]

/-- A finite sum of terms `(-ζ)^m/m! a_m` with `m ≥ L` is `O(ζ^L)` as `ζ → 0+`. -/
private theorem isBigO_sum_neg_pow_div_factorial {L : ℝ} {s : Finset ℕ} (a : ℕ → ℂ)
    (hs : ∀ m ∈ s, L ≤ m) :
    (fun ζ : ℝ ↦ ∑ m ∈ s, (-(ζ : ℂ)) ^ m / m.factorial * a m) =O[𝓝[>] 0] (· ^ L) := by
  refine IsBigO.fun_sum fun m hm ↦ ?_
  have hpow : (fun ζ : ℝ ↦ (-(ζ : ℂ)) ^ m) =O[𝓝[>] 0] fun ζ : ℝ ↦ ζ ^ (m : ℝ) :=
    isBigO_of_le _ fun ζ ↦ by simp
  simp only [div_mul_eq_mul_div, mul_div_assoc]
  exact ((hpow.nhdsGT_zero_rpow_of_le (hs m hm)).const_mul_left _).congr_left fun ζ ↦ mul_comm _ _

/-- **DLMF 2.5.44.** Let `h` be locally integrable on `(0, ∞)`, with `h(t) = O(t^c)` as `t → 0+`,
`c > -1`, and `h(t) ∼ ∑ b_k t^{-β_k}` as `t → +∞`, where `Re β_k → ∞` and no `β_k` is a positive
integer. For real `L` let `n` be such that `L + 1 ≤ Re β_k` for all `k ≥ n`. Then as `ζ → 0+`
`𝓛h(ζ) - ∑_{Re β_k < L + 1} b_k Γ(1 - β_k) ζ^{β_k-1} - ∑_{m < L} (-ζ)^m/m! 𝓜h(m + 1) = O(ζ^L)`,
with the transform `𝓜h` continued through `n` terms. -/
theorem isBigO_integral_cexp_neg_mul_sub_sum (hh : LocallyIntegrableOn h (Ioi 0))
    (hc : -1 < c) (h0 : h =O[𝓝[>] 0] (· ^ c))
    (hexp : HasAsymptoticExpansion atTop (fun k (t : ℝ) ↦ (t : ℂ) ^ (-β k)) b h)
    (hβtop : Tendsto (fun k ↦ (β k).re) atTop atTop) (hβ : ∀ k m : ℕ, β k ≠ m + 1) (L : ℝ)
    (hL : ∀ k, n ≤ k → L + 1 ≤ (β k).re) :
    (fun ζ : ℝ ↦ (∫ t in Ioi (0 : ℝ), cexp (-(ζ * t)) * h t) -
        ∑ k ∈ Finset.range n with (β k).re < L + 1,
          b k * Gamma (1 - β k) * (ζ : ℂ) ^ (β k - 1) -
        ∑ m ∈ Finset.range ⌈L⌉₊, (-(ζ : ℂ)) ^ m / m.factorial * mellinContAtTop h b β n (m + 1))
      =O[𝓝[>] 0] (· ^ L) := by
  -- go through `N ≥ n` terms and shift to a line `Re z = q` with `q > max L 0 + 1`
  obtain ⟨N, hnN, hN⟩ := ((eventually_ge_atTop n).and
    (hβtop.eventually_gt_atTop (max L 0 + 1))).exists
  have hcount : (((fun k ↦ (β k).re) '' Iio N) ∪ range fun m : ℕ ↦ (m : ℝ) + 1).Countable :=
    ((finite_Iio N).image _).countable.union (countable_range _)
  obtain ⟨q, hq, hqL, hqN⟩ := (hcount.dense_compl ℝ).exists_between hN
  simp only [mem_compl_iff, mem_union, mem_image, mem_range, not_or, not_exists, not_and] at hq
  obtain ⟨hqβ, hqΓ⟩ := hq
  have hLq : L + 1 < q := (by gcongr; exact le_max_left _ _ : L + 1 ≤ max L 0 + 1).trans_lt hqL
  have hq1 : 1 < q := by linarith [le_max_right L 0]
  have hsubK : ({k ∈ Finset.range n | (β k).re < L + 1} : Finset ℕ) ⊆
      {k ∈ Finset.range N | (β k).re < q} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1.trans_le hnN, hk.2.trans hLq⟩
  have hsubM : Finset.range ⌈L⌉₊ ⊆ Finset.range ⌈q - 1⌉₊ :=
    Finset.range_mono (Nat.ceil_mono (by linarith))
  -- the exact identity on the line `Re z = q`
  have hmain := (isLittleO_inv_mul_mellinInv_inv
    (fun z ↦ Gamma (1 - z) * mellinContAtTop h b β N z) q).isBigO.nhdsGT_zero_rpow_of_le
      (by linarith : L ≤ q - 1)
  -- the terms of it that are absent from the claim are `O(ζ^L)`
  have hK := isBigO_sum_mul_cpow_sub_one (fun k ↦ b k * Gamma (1 - β k)) (β := β) (L := L)
    (s := {k ∈ Finset.range N | (β k).re < q} \ {k ∈ Finset.range n | (β k).re < L + 1})
    fun k hk ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hk
      rcases lt_or_ge k n with hkn | hkn
      exacts [hk.2 hkn, hL k hkn]
  have hM := isBigO_sum_neg_pow_div_factorial (fun m ↦ mellinContAtTop h b β N (m + 1)) (L := L)
    (s := Finset.range ⌈q - 1⌉₊ \ Finset.range ⌈L⌉₊) fun m hm ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
      exact Nat.ceil_le.mp hm.2
  refine ((hmain.add hK).add hM).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
  have hmellin : ∀ m ∈ Finset.range ⌈L⌉₊,
      (-(ζ : ℂ)) ^ m / m.factorial * mellinContAtTop h b β n (m + 1) =
        (-(ζ : ℂ)) ^ m / m.factorial * mellinContAtTop h b β N (m + 1) := fun m hm ↦ by
    have hmL : (m : ℝ) < L := Nat.lt_ceil.mp (Finset.mem_range.mp hm)
    rw [mellinContAtTop_eq_of_le_of_isBigO hh hnN (fun k _ _ ↦ hexp.isBigO k)
      fun k hk _ ↦ by simpa using by linarith [hL k hk]]
  rw [(integral_cexp_neg_mul_eq_sum_add_mellinInv hh hc h0 (hexp.isBigO N) (by linarith) hqN
    (fun m hm ↦ hqΓ m hm.symm) hqβ (fun k _ m ↦ hβ k m) hζ).2, Finset.sum_congr rfl hmellin,
    ← Finset.sum_sdiff hsubK, ← Finset.sum_sdiff hsubM]
  ring

end Expansion

end TauCeti
