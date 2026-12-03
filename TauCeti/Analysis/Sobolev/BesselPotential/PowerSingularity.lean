/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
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
support, translating `|x| ^ (-a) χ(x)` by `h` changes it by `O(|h| ^ (1 - a))` in `L¹`, so its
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

namespace TauCeti

/-- A power singularity `‖x‖ ^ (-b)` with `b q ≥ n` is not in `L^q` near the origin: if `χ = 1`
near `0`, the function `‖x‖ ^ (-b) χ(x)` is not in `L^q`. -/
theorem not_memLp_norm_rpow_neg_smul [Nontrivial E] {b : ℝ} {q : ℝ≥0∞}
    (hbq : finrank ℝ E ≤ b * q.toReal) {χ : E → ℂ} (hχ : χ =ᶠ[𝓝 0] 1) :
    ¬ MemLp (fun x : E ↦ ‖x‖ ^ (-b) • χ x) q := by
  intro hmem
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  -- `q = ∞` would force `n ≤ 0`.
  have hq : q ≠ ∞ := by
    rintro rfl
    rw [ENNReal.toReal_top, mul_zero] at hbq
    linarith
  obtain ⟨r, hr, hχr⟩ := Metric.eventually_nhds_iff_ball.1 hχ
  -- On the ball where `χ = 1`, `‖f x‖ = ‖x‖ ^ (-b)`, which is `L^q` there only if `-n < -b q`.
  have h := (isBounded_ball.memLp_norm_rpow_restrict_iff (ball_mem_nhds (0 : E) hr) hq
    (mu := volume) (s := -b)).1 <| (hmem.norm.restrict (ball 0 r)).ae_eq <|
      (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        rw [hχr x hx, Pi.one_apply, norm_smul, norm_one, mul_one, Real.norm_of_nonneg
          (Real.rpow_nonneg (norm_nonneg x) _)]
  linarith

/-- For a cutoff `χ` bounded by `M`, `K`-Lipschitz and vanishing outside `[-R, R]`, a nonnegative
`g` and a shift `|h| ≤ 1`, `‖g (x + h) χ (x + h) - g x χ x‖` is at most
`M |g (x + h) - g x| + K |h| g x` on `(-L, L]` for `L = |R| + 2`, and vanishes outside it. -/
private theorem norm_smul_comp_add_sub_le_indicator {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    {χ : ℝ → ℂ} {K : ℝ≥0} (hχ : LipschitzWith K χ) {M R : ℝ} (hM : ∀ x, ‖χ x‖ ≤ M)
    (hzero : ∀ y, R < |y| → χ y = 0) {h : ℝ} (hh : |h| ≤ 1) (x : ℝ) :
    ‖g (x + h) • χ (x + h) - g x • χ x‖ ≤ (Ioc (-(|R| + 2)) (|R| + 2)).indicator
      (fun x ↦ M * |g (x + h) - g x| + K * |h| * g x) x := by
  by_cases hx : x ∈ Ioc (-(|R| + 2)) (|R| + 2)
  · rw [indicator_of_mem hx, show g (x + h) • χ (x + h) - g x • χ x =
      (g (x + h) - g x) • χ (x + h) + g x • (χ (x + h) - χ x) by rw [sub_smul, smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hg x), mul_comm M,
      mul_comm (K * |h| : ℝ)]
    gcongr
    · exact hM _
    · exact hg x
    · simpa [dist_eq_norm, Real.norm_eq_abs] using hχ.dist_le_mul (x + h) x
  · -- Outside `(-L, L]`, `|x| ≥ L` and `|x + h| ≥ L - 1`, both beyond `R`.
    have hxL : |R| + 2 ≤ |x| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (a := x) (by linarith [abs_nonneg R])]; linarith
      · rw [abs_of_pos (a := x) (by linarith [abs_nonneg R])]; linarith
    have hxh : |x| - |h| ≤ |x + h| := by
      have := abs_sub_abs_le_abs_sub x (-h)
      rwa [abs_neg, sub_neg_eq_add] at this
    rw [indicator_of_notMem hx, hzero x (by linarith [le_abs_self R]),
      hzero (x + h) (by linarith [le_abs_self R]), smul_zero, smul_zero, sub_zero, norm_zero]

/-- **The `L¹` modulus of continuity of a cut-off power singularity on the line.** For `0 ≤ a < 1`
and a Lipschitz compactly supported `χ`, translating `|x| ^ (-a) χ(x)` by `h`, `|h| ≤ 1`, changes
it by at most `C |h| ^ (1 - a)` in `L¹`. -/
private theorem exists_integral_norm_rpow_neg_smul_add_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    {χ : ℝ → ℂ} {K : ℝ≥0} (hχ : LipschitzWith K χ) (hχc : HasCompactSupport χ) :
    ∃ C, ∀ h : ℝ, ‖h‖ ≤ 1 →
      ∫ x, ‖‖x + h‖ ^ (-a) • χ (x + h) - ‖x‖ ^ (-a) • χ x‖ ≤ C * ‖h‖ ^ (1 - a) := by
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero (y : ℝ) (hy : R < |y|) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have := hR hmem
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
  -- Both `χ (x + h)` and `χ x` vanish outside `(-L, L]`.
  set L := |R| + 2
  have hL : 0 < L := by positivity
  have hg := intervalIntegrable_abs_rpow (by linarith : -1 < -a)
  have hint : ∫ x in -L..L, |x| ^ (-a) = 2 * L ^ (1 - a) / (1 - a) := by
    have := integral_abs_sub_rpow_of_le (r := -a) (c := 0) (a := -L) (b := L) (by linarith)
      (by linarith) hL.le
    simp only [sub_zero] at this
    rw [this]
    simp only [zero_sub, neg_neg, neg_add_eq_sub]
    ring
  refine ⟨M * 4 / (1 - a) + K * (2 * L ^ (1 - a) / (1 - a)), fun h hh ↦ ?_⟩
  simp only [Real.norm_eq_abs] at hh ⊢
  have hA : IntervalIntegrable (fun x ↦ |(|x + h| ^ (-a) - |x| ^ (-a))|) volume (-L) L := by
    have hgs : IntervalIntegrable (fun x ↦ |x + h| ^ (-a)) volume (-L) L := by
      simpa using (hg (-L + h) (L + h)).comp_add_right h
    exact (hgs.sub (hg _ _)).abs
  have hB : IntervalIntegrable (fun x ↦ M * |(|x + h| ^ (-a) - |x| ^ (-a))| + K * |h| * |x| ^ (-a))
      volume (-L) L :=
    (hA.const_mul M).add ((hg _ _).const_mul _)
  have hpt := norm_smul_comp_add_sub_le_indicator (g := fun x ↦ |x| ^ (-a))
    (fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) hχ hM hzero hh
  have hh1 : |h| ≤ |h| ^ (1 - a) := Real.self_le_rpow_of_le_one (abs_nonneg h) hh (by linarith)
  calc ∫ x, ‖|x + h| ^ (-a) • χ (x + h) - |x| ^ (-a) • χ x‖
      ≤ ∫ x, (Ioc (-L) L).indicator
          (fun x ↦ M * |(|x + h| ^ (-a) - |x| ^ (-a))| + K * |h| * |x| ^ (-a)) x :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_indicator_iff measurableSet_Ioc).2 hB.1) (.of_forall fun x ↦ hpt x)
    _ = M * (∫ x in -L..L, |(|x + h| ^ (-a) - |x| ^ (-a))|) +
          K * |h| * ∫ x in -L..L, |x| ^ (-a) := by
        rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_add (hA.const_mul M) ((hg _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ M * (4 * |h| ^ (1 - a) / (1 - a)) + K * |h| ^ (1 - a) * (2 * L ^ (1 - a) / (1 - a)) := by
        rw [hint]
        have : 0 ≤ 2 * L ^ (1 - a) / (1 - a) := div_nonneg (by positivity) (by linarith)
        gcongr
        exact integral_abs_abs_add_rpow_neg_sub_le ha0 ha h (by linarith)
    _ = (M * 4 / (1 - a) + K * (2 * L ^ (1 - a) / (1 - a))) * |h| ^ (1 - a) := by ring

end TauCeti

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
  refine not_memLp_norm_rpow_neg_smul (E := E) (q := q) ?_ hχ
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
compactly supported cutoff `χ`, the tempered distribution of `|x| ^ (-a) χ(x)` lies in `H^s(ℝ)`. -/
theorem memSobolev_toL1_norm_rpow_neg_smul {a s : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (hs : s < 1 / 2 - a) {χ : ℝ → ℂ} {K : ℝ≥0} (hχ : LipschitzWith K χ)
    (hχc : HasCompactSupport χ) (hf : Integrable fun x : ℝ ↦ ‖x‖ ^ (-a) • χ x) :
    MemSobolev s 2 ((hf.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  obtain ⟨C, hC⟩ := exists_integral_norm_rpow_neg_smul_add_sub_le ha0 ha hχ hχc
  refine memSobolev_toL1_of_integral_norm_sub_le hf (α := 1 - a) hC ?_
  rw [Module.finrank_self, Nat.cast_one]
  linarith

/-- **The Sobolev regularity of a power singularity on the line.** For `0 < a < 1`, `s ≥ 0` and a
Lipschitz compactly supported cutoff `χ` equal to `1` near `0`,
`|x| ^ (-a) χ ∈ H^s(ℝ)` exactly when `s < 1 / 2 - a`. -/
theorem memSobolev_toL1_norm_rpow_neg_smul_iff {a s : ℝ} (ha0 : 0 < a) (ha : a < 1)
    (hs₀ : 0 ≤ s) {χ : ℝ → ℂ} {K : ℝ≥0} (hχ : LipschitzWith K χ) (hχc : HasCompactSupport χ)
    (hχ1 : χ =ᶠ[𝓝 0] 1) (hf : Integrable fun x : ℝ ↦ ‖x‖ ^ (-a) • χ x) :
    MemSobolev s 2 ((hf.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ↔ s < 1 / 2 - a := by
  refine ⟨fun hmem ↦ ?_, fun hs ↦ memSobolev_toL1_norm_rpow_neg_smul ha0.le ha hs hχ hχc hf⟩
  by_contra hs
  refine not_memSobolev_toL1_norm_rpow_neg_smul ha0 hs₀ ?_ hχ1 hf hmem
  rw [Module.finrank_self, Nat.cast_one]
  linarith

/-- **`H^s(ℝ)` is not an algebra for `0 ≤ s < 1 / 2`.** For `(1 / 2 - s) / 2 ≤ a < 1 / 2 - s` and
a Lipschitz compactly supported cutoff `χ` equal to `1` near `0`, the function `|x| ^ (-a) χ` lies
in `H^s(ℝ)` while its square `|x| ^ (-2a) χ²` does not. -/
theorem memSobolev_toL1_norm_rpow_neg_smul_and_not_memSobolev_toL1_sq {a s : ℝ} (hs₀ : 0 ≤ s)
    (ha₁ : (1 / 2 - s) / 2 ≤ a) (ha₂ : a < 1 / 2 - s) {χ : ℝ → ℂ} {K : ℝ≥0}
    (hχ : LipschitzWith K χ) (hχc : HasCompactSupport χ) (hχ1 : χ =ᶠ[𝓝 0] 1)
    (hf : Integrable fun x : ℝ ↦ ‖x‖ ^ (-a) • χ x)
    (hf₂ : Integrable fun x : ℝ ↦ ‖x‖ ^ (-(2 * a)) • χ x ^ 2) :
    MemSobolev s 2 ((hf.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ∧
      ¬ MemSobolev s 2 ((hf₂.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  have ha0 : 0 < a := by linarith
  refine ⟨memSobolev_toL1_norm_rpow_neg_smul ha0.le (by linarith) (by linarith) hχ hχc hf,
    not_memSobolev_toL1_norm_rpow_neg_smul (by linarith) hs₀ ?_ ?_ hf₂⟩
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
  -- `|x| ^ (-b)` is locally integrable for `b < 1`, and the cutoffs have compact support.
  have hint {b : ℝ} (hb : b < 1) {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
      Integrable fun x : ℝ ↦ ‖x‖ ^ (-b) • ψ x := by
    have := locallyIntegrable_norm_sub_rpow (mu := volume) (s := -b)
      (by rw [finrank_self, Nat.cast_one]; linarith) (0 : ℝ)
    simp only [zero_sub, norm_neg] at this
    exact this.integrable_smul_right_of_hasCompactSupport hψ hψc
  have hf := hint (b := a) (by linarith) hχs.continuous hχc
  have hf₂ := hint (b := 2 * a) (by linarith) (hχs.continuous.pow 2)
    (hχc.comp_left (zero_pow two_ne_zero))
  have hsq : (fun x : ℝ ↦ (‖x‖ ^ (-a) • χ x) ^ 2) = fun x ↦ ‖x‖ ^ (-(2 * a)) • χ x ^ 2 := by
    funext x
    rw [smul_pow, ← Real.rpow_mul_natCast (norm_nonneg x)]
    congr 2
    push_cast
    ring
  obtain ⟨h₁, h₂⟩ := memSobolev_toL1_norm_rpow_neg_smul_and_not_memSobolev_toL1_sq hs₀ le_rfl
    (by linarith) hχ hχc hχ1 hf hf₂
  refine ⟨_, hf, hsq ▸ hf₂, h₁, ?_⟩
  convert h₂ using 4

end TemperedDistribution
