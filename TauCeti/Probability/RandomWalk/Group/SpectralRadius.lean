/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Analysis.Subadditive

/-!
# The spectral radius as a limit of even return probabilities

For a random walk on a group `G` whose step law `μ : G → ℝ` is nonnegative, summable and
symmetric (`μ g⁻¹ = μ g`), the spectral radius `ρ(μ) = limsup p_n^(1/n)` is a limit along the
even times: `p_{2n}^(1/(2n)) → ρ(μ)`. Along all times the roots need not converge, since a
periodic walk has `p_n = 0` at every odd `n`. No total mass `1` and no generation of `G` by the
support of `μ` are assumed.

## Main results

* `TauCeti.tendsto_returnProb_two_mul_rpow`: `p_{2n}^(1/(2n)) → ρ(μ)`.
* `TauCeti.le_walkSpectralRadius_of_pow_le_mul_returnProb`: for nonnegative summable `μ` on a
  monoid, a bound `r^(2n) ≤ K p_{2n}` for all large `n` gives `r ≤ ρ(μ)`; no symmetry is needed.

The even return probabilities `q_n = p_{2n}` are supermultiplicative
(`TauCeti.returnProb_mul_returnProb_le`), positive unless `μ = 0`
(`TauCeti.returnProb_two_mul_pos`), and at most `m^{2n}` for the
total mass `m`, so by Fekete's lemma `q_n^(1/n)` converges
(`TauCeti.exists_tendsto_rpow_inv_of_supermultiplicative`). Since `p_n² ≤ p_{2n}`,
`p_n^(1/n) ≤ p_{2n}^(1/(2n))` (`TauCeti.returnProb_rpow_inv_le_returnProb_two_mul_rpow_inv`), so
the `limsup` of all roots is
at most the limit along the even times, and at least it since the even times are a subsequence.
For `μ = 0` both sides vanish.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 6.6 and its proof, pp. 184–185.
-/

public section

open Filter Topology DiscreteConvolution

namespace TauCeti

/-- **Lower bounds on the spectral radius.** For nonnegative summable `μ` on a monoid, if
`r^(2n) ≤ K p_{2n}` for all large `n`, then `r ≤ ρ(μ)`. -/
theorem le_walkSpectralRadius_of_pow_le_mul_returnProb {M : Type*} [Monoid M] {μ : M → ℝ}
    (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ) {r K : ℝ}
    (h : ∀ᶠ n in atTop, r ^ (2 * n) ≤ K * returnProb μ (2 * n)) :
    r ≤ walkSpectralRadius μ := by
  rcases lt_or_ge r 0 with hr | hr
  · exact hr.le.trans (walkSpectralRadius_nonneg h0)
  set u : ℕ → ℝ := fun n ↦ returnProb μ n ^ (n : ℝ)⁻¹
  -- with `K' = max K 1 > 0`, `K'^(-1/(2n)) r ≤ p_{2n}^(1/(2n))` for large `n`, and the left side
  -- tends to `r`
  set K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  have hv : Tendsto (fun n : ℕ ↦ K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r) atTop (𝓝 r) := by
    have h2 : Tendsto (fun n : ℕ ↦ (((2 * n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_id.const_mul_atTop' two_pos))
    have hc := (Real.continuousAt_const_rpow (a := K'⁻¹) (b := 0) (by positivity)).tendsto.comp h2
    simpa only [Real.rpow_zero, one_mul, Function.comp_def] using hc.mul_const r
  have hle : ∀ᶠ n in atTop, K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r ≤ u (2 * n) :=
    (h.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ by
      have hp := returnProb_nonneg h0 (2 * n)
      rw [Real.inv_rpow hK'.le, inv_mul_le_iff₀ (by positivity)]
      calc r = (r ^ (2 * n)) ^ (((2 * n : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hr (by omega)).symm
        _ ≤ (K' * returnProb μ (2 * n)) ^ (((2 * n : ℕ) : ℝ)⁻¹) := by
            gcongr
            exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
        _ = _ := Real.mul_rpow hK'.le hp
  -- `r` is at most the `limsup` along the even times, which is at most `ρ(μ)`
  have hb : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_returnProb_rpow h0 hμ
  have hcb (l : Filter ℕ) [l.NeBot] : IsCoboundedUnder (· ≤ ·) l u :=
    isCoboundedUnder_le_of_le l fun n ↦ Real.rpow_nonneg (returnProb_nonneg h0 n) _
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  calc r = limsup (fun n : ℕ ↦ K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r) atTop := hv.limsup_eq.symm
    _ ≤ limsup (fun n ↦ u (2 * n)) atTop :=
        limsup_le_limsup hle hv.isCoboundedUnder_le (h2.isBoundedUnder_comp hb)
    _ ≤ walkSpectralRadius μ := by
        rw [walkSpectralRadius_def]
        exact h2.limsup_comp_le_limsup (hcb _) hb

variable {G : Type*} [Group G]

/-- **Even return probabilities.** If the step law `μ` of a random walk on a group is
nonnegative, summable and symmetric, then `p_{2n}^(1/(2n))` converges to the spectral radius
`ρ(μ) = limsup p_n^(1/n)`. No total mass `1` and no generation of the group by the support of `μ`
are needed. -/
theorem tendsto_returnProb_two_mul_rpow (μ : G → ℝ) (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) :
    Tendsto (fun n : ℕ ↦ returnProb μ (2 * n) ^ (((2 * n : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (walkSpectralRadius μ)) := by
  set u : ℕ → ℝ := fun n ↦ returnProb μ n ^ (n : ℝ)⁻¹
  -- First the limit `ℓ` along the even times.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto (fun n : ℕ ↦ u (2 * n)) atTop (𝓝 ℓ) := by
    rcases eq_or_ne μ 0 with rfl | hμ0
    · refine ⟨0, tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn ↦ ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
      simp only [u, hk, returnProb_def, convPow_succ', zero_ringConvolution, Pi.zero_apply]
      exact (Real.zero_rpow (by positivity)).symm
    obtain ⟨L, -, hL⟩ := exists_tendsto_rpow_inv_of_supermultiplicative
      (q := fun n ↦ returnProb μ (2 * n)) (returnProb_two_mul_pos h0 hμ hs hμ0)
      (fun m n ↦ by simpa [mul_add] using returnProb_mul_returnProb_le h0 hμ (2 * m) (2 * n))
      (C := (∑' g, μ g) ^ 2) fun n ↦ by
        simpa [← pow_mul] using returnProb_le_pow h0 hμ.hasSum (2 * n)
    refine ⟨L ^ (2 : ℝ)⁻¹, (hL.rpow_const (Or.inr (by norm_num))).congr fun n ↦ ?_⟩
    rw [← Real.rpow_mul (returnProb_nonneg h0 _)]
    simp only [u]
    push_cast
    rw [mul_inv, mul_comm ((2 : ℝ)⁻¹)]
  have hb : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_returnProb_rpow h0 hμ
  have hcb (l : Filter ℕ) [l.NeBot] : IsCoboundedUnder (· ≤ ·) l u :=
    isCoboundedUnder_le_of_le l fun n ↦ Real.rpow_nonneg (returnProb_nonneg h0 n) _
  -- The `limsup` of all roots is squeezed between the even roots and their limit.
  have hρ : walkSpectralRadius μ = ℓ := by
    refine le_antisymm ?_ ?_
    · rw [walkSpectralRadius_def, ← hℓ.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall
        (returnProb_rpow_inv_le_returnProb_two_mul_rpow_inv h0 hμ)) (hcb atTop)
        hℓ.isBoundedUnder_le
    · rw [walkSpectralRadius_def, ← hℓ.limsup_eq]
      exact (tendsto_id.const_mul_atTop' two_pos).limsup_comp_le_limsup (hcb _) hb
  rw [hρ]
  exact hℓ

end TauCeti
