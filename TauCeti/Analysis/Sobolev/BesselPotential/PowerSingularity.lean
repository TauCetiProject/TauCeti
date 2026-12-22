/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.SpecialFunctions.Integrals.PowerSingularityTranslate
import TauCeti.Analysis.Sobolev.BesselPotential.PrescribedFourier
import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding

/-!
# Power singularities in the Sobolev spaces `H^s`, and `H^s(ℝ)` for `s < 1 / 2`

Let `E` be a real inner product space of dimension `n` and `χ` a cutoff equal to `1` near the
origin. The function `‖x‖ ^ (-b) χ(x)` lies in `L^q` only when `b q < n`
(`TauCeti.not_memLp_norm_rpow_neg_smul`). Since the Sobolev embedding puts `H^s` inside `L^q`
for `0 ≤ s < n / 2` and `1 / q = 1 / 2 - s / n`, the tempered distribution of
`‖x‖ ^ (-b) χ(x)` does not lie in `H^s` once `s ≥ 0` and `s ≥ n / 2 - b`
(`TemperedDistribution.not_memSobolev_toL1_norm_rpow_neg_smul`).

On the line this threshold is sharp. For `0 ≤ a < 1` and a Lipschitz cutoff `χ` with compact
support, translating `|x| ^ (-a) χ(x)` by `h` changes it by `O(|h| ^ (1 - a))` in `L¹`
(`TauCeti.exists_integral_norm_rpow_neg_smul_add_sub_le`), so its
Fourier transform decays like `|ξ| ^ (a - 1)` and it lies in `H^s(ℝ)` for every `s < 1 / 2 - a`
(`TemperedDistribution.memSobolev_toL1_norm_rpow_neg_smul`). Together, for `0 < a < 1`, `s ≥ 0`
and `χ = 1` near `0`,

`|x| ^ (-a) χ ∈ H^s(ℝ) ↔ s < 1 / 2 - a`

(`TemperedDistribution.memSobolev_toL1_norm_rpow_neg_smul_iff`).

Consequently `H^s(ℝ)` is not closed under pointwise products for `0 ≤ s < 1 / 2`: for
`(1 / 2 - s) / 2 ≤ a < 1 / 2 - s`, the function `|x| ^ (-a) χ` lies in `H^s(ℝ)` but its square
`|x| ^ (-2a) χ²` does not
(`TemperedDistribution.memSobolev_toL1_norm_rpow_neg_smul_and_not_memSobolev_toL1_sq`,
`TemperedDistribution.exists_memSobolev_toL1_and_not_memSobolev_toL1_sq`). This is the
counterpart, below the threshold `1 / 2`, of the algebra property of `H^s(E)` for `s > n / 2`
(`TemperedDistribution.MemSobolev.mul`).

Here a function `f ∈ L¹` is regarded as a tempered distribution through its class in `L¹`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §2.2 (the Sobolev embedding of the Bessel-potential spaces).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module
open scoped Topology SchwartzMap ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

open TauCeti

/-- **A power singularity outside `H^s`.** Let `n ≥ 1` be the dimension of `E`, `b > 0`, `s ≥ 0`
with `s ≥ n / 2 - b`, and `χ = 1` near `0`. If `‖x‖ ^ (-b) χ(x)` is integrable, its tempered
distribution does not lie in `H^s`. -/
theorem not_memSobolev_toL1_norm_rpow_neg_smul [Nontrivial E] {b s : ℝ} (hb : 0 < b)
    (hs₀ : 0 ≤ s) (hs : finrank ℝ E / 2 - b ≤ s) {χ : E → ℂ} (hχ : χ =ᶠ[𝓝 0] 1)
    (hf : Integrable fun x : E ↦ ‖x‖ ^ (-b) • χ x) :
    ¬ MemSobolev s 2 ((hf.toL1 _ : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  intro hmem
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  -- Lower the order to `σ = max 0 (d / 2 - b) < d / 2`, then embed `H^σ` in `L^q`.
  set σ := max 0 (d / 2 - b)
  have hσ0 : 0 ≤ σ := le_max_left _ _
  have hpos : 0 < 2⁻¹ - σ / d := by
    have : σ / d < 2⁻¹ := by
      rw [div_lt_iff₀ hd]
      exact (max_lt (by positivity) (by linarith) : σ < d / 2).trans_eq (by ring)
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, (q : ℝ)⁻¹ = 2⁻¹ - σ / d :=
    ⟨⟨(2⁻¹ - σ / d)⁻¹, (inv_pos.2 hpos).le⟩, inv_inv _⟩
  have hq0 : (0 : ℝ) < q := inv_pos.1 (hq ▸ hpos)
  have hq2 : 2 ≤ q := by
    have : (q : ℝ)⁻¹ ≤ 2⁻¹ := by
      rw [hq]
      linarith [div_nonneg hσ0 hd.le]
    exact_mod_cast (inv_le_inv₀ hq0 two_pos).1 this
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast one_le_two.trans hq2⟩
  have hmemσ : MemSobolev σ 2 ((hf.toL1 _ : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) :=
    hmem.mono (max_le hs₀ hs)
  have hmemq : MemSobolev 0 q ((hf.toL1 _ : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rcases hσ0.eq_or_lt with h0 | h0
    · have hq2' : q = 2 := by
        rw [← NNReal.coe_inj, ← inv_inj, hq, ← h0]
        norm_num
      subst hq2'
      rw [← h0] at hmemσ
      exact hmemσ
    · have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
      exact MemSobolev.of_add_of_inv_eq h0 (p := 2) (by norm_num) (by simpa using hq)
        (by simpa using hmemσ)
  -- The `L^q` function of `H^0_q = L^q` is `f` itself.
  obtain ⟨g, hg⟩ := memSobolev_zero_iff.1 hmemq
  have hfg : hf.toL1 _ =ᵐ[volume] g := Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 hg
  refine not_memLp_norm_rpow_neg_smul (E := E) (q := q) ?_
    (by filter_upwards [hχ] with x hx; simp [hx])
    ((Lp.memLp g).ae_eq ((hf.coeFn_toL1.symm.trans hfg).symm))
  -- `d / q = d / 2 - σ ≤ b`.
  have hdq : d / q = d / 2 - σ := by
    rw [div_eq_mul_inv, hq]
    field_simp
  have : d / 2 - σ ≤ b := by
    have := le_max_right 0 (d / 2 - b)
    linarith
  rw [ENNReal.coe_toReal, ← div_le_iff₀ hq0]
  linarith

/-- **A power singularity in `H^s(ℝ)`.** For `0 ≤ a < 1`, `s < 1 / 2 - a` and a Lipschitz
compactly supported cutoff `χ`, the tempered distribution of the integrable function
`|x| ^ (-a) χ(x)` lies in `H^s(ℝ)`. -/
theorem memSobolev_toL1_norm_rpow_neg_smul {a s : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (hs : s < 1 / 2 - a) {χ : ℝ → ℂ} {K : ℝ≥0} (hχ : LipschitzWith K χ)
    (hχc : HasCompactSupport χ) :
    MemSobolev s 2 (((integrable_norm_rpow_smul (s := -a) (by simpa using ha) hχ.continuous
      hχc).toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  obtain ⟨C, hC⟩ := exists_integral_norm_rpow_neg_smul_add_sub_le ha0 ha hχ hχc
  refine memSobolev_toL1_of_integral_norm_sub_le _ (α := 1 - a) hC ?_
  rw [Module.finrank_self, Nat.cast_one]
  linarith

/-- **The Sobolev regularity of a power singularity on the line.** For `0 < a < 1`, `s ≥ 0` and a
Lipschitz compactly supported cutoff `χ` equal to `1` near `0`,
`|x| ^ (-a) χ ∈ H^s(ℝ)` exactly when `s < 1 / 2 - a`. -/
theorem memSobolev_toL1_norm_rpow_neg_smul_iff {a s : ℝ} (ha0 : 0 < a) (ha : a < 1)
    (hs₀ : 0 ≤ s) {χ : ℝ → ℂ} {K : ℝ≥0} (hχ : LipschitzWith K χ) (hχc : HasCompactSupport χ)
    (hχ1 : χ =ᶠ[𝓝 0] 1) :
    MemSobolev s 2 (((integrable_norm_rpow_smul (s := -a) (by simpa using ha) hχ.continuous
      hχc).toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ↔ s < 1 / 2 - a := by
  refine ⟨fun hmem ↦ ?_, fun hs ↦ memSobolev_toL1_norm_rpow_neg_smul ha0.le ha hs hχ hχc⟩
  by_contra hs
  refine not_memSobolev_toL1_norm_rpow_neg_smul ha0 hs₀ ?_ hχ1 _ hmem
  rw [Module.finrank_self, Nat.cast_one]
  linarith

/-- **`H^s(ℝ)` is not an algebra for `0 ≤ s < 1 / 2`.** For `(1 / 2 - s) / 2 ≤ a < 1 / 2 - s` and
a Lipschitz compactly supported cutoff `χ` equal to `1` near `0`, the function `|x| ^ (-a) χ` lies
in `H^s(ℝ)` while its square `|x| ^ (-2a) χ²` does not. -/
theorem memSobolev_toL1_norm_rpow_neg_smul_and_not_memSobolev_toL1_sq {a s : ℝ} (hs₀ : 0 ≤ s)
    (ha₁ : (1 / 2 - s) / 2 ≤ a) (ha₂ : a < 1 / 2 - s) {χ : ℝ → ℂ} {K : ℝ≥0}
    (hχ : LipschitzWith K χ) (hχc : HasCompactSupport χ) (hχ1 : χ =ᶠ[𝓝 0] 1) :
    MemSobolev s 2 (((integrable_norm_rpow_smul (s := -a)
      (by rw [finrank_self, Nat.cast_one]; linarith) hχ.continuous hχc).toL1 _ :
        Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ∧
      ¬ MemSobolev s 2 (((integrable_norm_rpow_smul (s := -(2 * a)) (ψ := fun x ↦ χ x ^ 2)
        (by rw [finrank_self, Nat.cast_one]; linarith) (hχ.continuous.pow 2)
        (hχc.comp_left (zero_pow two_ne_zero))).toL1 _ :
          Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  have ha0 : 0 < a := by linarith
  refine ⟨memSobolev_toL1_norm_rpow_neg_smul ha0.le (by linarith) (by linarith) hχ hχc,
    not_memSobolev_toL1_norm_rpow_neg_smul (by linarith) hs₀ ?_ ?_ _⟩
  · rw [Module.finrank_self, Nat.cast_one]
    linarith
  · filter_upwards [hχ1] with x hx
    simp [hx]

/-- **`H^s(ℝ)` is not closed under pointwise products for `0 ≤ s < 1 / 2`.** Some integrable `f`
has its tempered distribution in `H^s(ℝ)` while that of `f²` is not in `H^s(ℝ)`. -/
theorem exists_memSobolev_toL1_and_not_memSobolev_toL1_sq {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s < 1 / 2) :
    ∃ (f : ℝ → ℂ) (hf : Integrable f) (hf₂ : Integrable fun x ↦ f x ^ 2),
      MemSobolev s 2 ((hf.toL1 f : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ∧
        ¬ MemSobolev s 2 ((hf₂.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  -- The cutoff is a smooth bump equal to `1` on `[-1, 1]`, and `a = (1 / 2 - s) / 2`.
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set χ : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hχs : ContDiff ℝ 1 χ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hχc : HasCompactSupport χ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨K, hχ⟩ := hχs.lipschitzWith_of_hasCompactSupport hχc one_ne_zero
  have hχ1 : χ =ᶠ[𝓝 0] 1 := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
    simp [χ, φ.one_of_mem_closedBall hx]
  set a := (1 / 2 - s) / 2 with ha
  have hf := integrable_norm_rpow_smul (mu := volume) (s := -a)
    (by rw [finrank_self, Nat.cast_one]; linarith) hχs.continuous hχc
  have hf₂ := integrable_norm_rpow_smul (mu := volume) (s := -(2 * a)) (ψ := fun x ↦ χ x ^ 2)
    (by rw [finrank_self, Nat.cast_one]; linarith) (hχs.continuous.pow 2)
    (hχc.comp_left (zero_pow two_ne_zero))
  have hsq : (fun x : ℝ ↦ (‖x‖ ^ (-a) • χ x) ^ 2) = fun x ↦ ‖x‖ ^ (-(2 * a)) • χ x ^ 2 := by
    funext x
    rw [smul_pow, ← Real.rpow_mul_natCast (norm_nonneg x)]
    congr 2
    push_cast
    ring
  obtain ⟨h₁, h₂⟩ := memSobolev_toL1_norm_rpow_neg_smul_and_not_memSobolev_toL1_sq hs₀ le_rfl
    (by linarith) hχ hχc hχ1
  refine ⟨_, hf, hsq ▸ hf₂, h₁, ?_⟩
  -- By `hsq`, the `L¹` class of the square is the class of `‖x‖ ^ (-(2 * a)) • χ x ^ 2` in `h₂`.
  rwa [(Integrable.toL1_eq_toL1_iff _ _ _ hf₂).2 (.of_forall (congrFun hsq))]

end TemperedDistribution
