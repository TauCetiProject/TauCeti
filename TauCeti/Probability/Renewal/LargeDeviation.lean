/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.MeasureTheory.Group.Convolution.IntervalBound
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.RestrictedSum
import TauCeti.Probability.LocalLimit.UniformBound
import TauCeti.Probability.Moments.FukNagaev
import TauCeti.Probability.Renewal.StableLimit

/-!
# The local large deviation bound for a regularly varying tail

Let `F` be a probability measure on `ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with
index `-α`, `0 < α < 1`, and let `a` be a quantile norming, that is `n G(a n) → 1`. The `n`-th
convolution power `F^{∗n}` is the law of the `n`-th arrival time `S n` of the renewal process with
gaps of law `F`, and `S n` is of the order of `a n`. The local large deviation bound says that for
every `h ≥ 0` there is `C` with

  `F^{∗n}([x, x + h]) ≤ C n G(x) / a n`      for every `n` and every `x > 0`.

For `x` of the order of `a n` the right side is of the order `1 / a n`, the uniform bound of the
local limit theorem; far beyond `a n` it is `n G(x)`, the probability that one of the `n` gaps
exceeds `x`, times the uniform bound. This is the estimate that controls the contribution of the
small indices `n` to the renewal measure `∑ n, F^{∗n}` near `x`, which is what strong renewal
theorems with infinite mean need. The bound fails at `x = 0`, where `F^{∗0} = δ₀` charges `[0, h]`.

If moreover every gap is at most `γ x`, then at least `1 / γ` gaps are needed to reach the level
`x`, and the bound improves to

  `P(S n ∈ [x, x + h], every gap ≤ γ x) ≤ C (n G(x)) ^ ⌈1 / γ⌉ / a n`.

For tail index `α ≤ 1/2` the bound without truncation is too weak to control the small indices. The
truncated bound treats the sums in which no gap is large compared with `x`.

## Main results

* `MeasureTheory.Measure.exists_measureReal_convolutionPower_Icc_le`: the local large deviation
  bound.
* `MeasureTheory.Measure.exists_mul_measureReal_convolutionPower_Icc_le`: the uniform window
  bound `a k F^{∗k}([z, z + h]) ≤ C` for every `k` and every `z`, from the local limit theorem.
* `ProbabilityTheory.iIndepFun.exists_measureReal_sum_mem_Icc_max_le`: the truncated local large
  deviation bound for independent identically distributed gaps, and
  `MeasureTheory.Measure.exists_measureReal_convolutionPower_restrict_Iic_Icc_le`, the same bound
  for the convolution powers of the restriction of `F` to `[0, γ x]`.

## Proof

Write `y = x / 2`, `F_≤` for the restriction of `F` to `[0, y]` and `F_>` for the restriction to
`(y, ∞)`. By the uniform bound of the local limit theorem
(`ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_Icc_le`), applied to the arrival times,
which converge in distribution after division by `a n` to a positive stable law
(`TauCeti.Probability.tendstoInDistribution_arrival_div`), every window of length `h` has
`F^{∗k}`-mass at most `C₁ / a k`.

* *A gap above `y`.* By the binomial bound
  `(F_≤ + F_>)^{∗n} ≤ F_≤^{∗n} + n F^{∗(n-1)} ∗ F_>`
  (`MeasureTheory.Measure.add_convolutionPower_succ_le`), it remains to bound
  `(F^{∗(n-1)} ∗ F_>)([x, x + h]) ≤ G(y) C₁ / a (n - 1)`.
* *No gap above `y`.* Split `F_≤^{∗n} = F_≤^{∗m} ∗ F_≤^{∗(n-m)}` with `m = ⌈n / 2⌉`. A sum of two
  terms in `[x, x + h]` has a term at least `y`, so the mass of `[x, x + h]` is at most
  `F_≤^{∗m}([y, ∞)) C₁ / a (n - m) + F_≤^{∗(n-m)}([y, ∞)) C₁ / a m`. By the Fuk–Nagaev inequality
  (`ProbabilityTheory.iIndepFun.exists_measureReal_sum_range_ge_le_tailFn`),
  `F_≤^{∗j}([y, ∞))` is at most a multiple of `j G(y)`; when the gaps are truncated at `γ y`
  instead, it is at most a multiple of `(j G(y)) ^ (1 / γ)`.

Finally `G(y) ≤ K G(x)` by regular variation, and the norming constants at `n - 1`, `m` and
`n - m` are at least a fixed multiple of `a n`, since `a` is regularly varying with index `1 / α`.

The truncated bound follows by induction on `k = ⌈1 / γ⌉`, from the case `k = 1` above. For the step
from `k` to `k + 1`, the sums without a gap above `x / (2 (k + 1))` are treated as in the second
case, with exponent `k + 1`. In the others, a gap `p ≤ γ x` leaves the level
`x - p ≥ (1 - γ) x` to the remaining gaps, which are truncated at
`γ x ≤ γ / (1 - γ) (x - p)`; since `⌈(1 - γ) / γ⌉ = ⌈1 / γ⌉ - 1`, the bound with exponent `k`
applies to them, and the gap above `x / (2 (k + 1))` contributes one more factor `n G(x)`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, Theorem 1.1, (1.4)–(1.6), and §3, Steps 1–4.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- **The Fuk–Nagaev inequality for a truncated convolution power.** If the tail of `F` is regularly
varying with index `-α`, `α < 1`, then for every `γ ≥ 0` there is `C > 0` such that for every
`y > 0` and every `j`, the `j`-th convolution power of the restriction of `F` to `[0, γ y]` gives
`[y, ∞)` a mass at most `C (j F((y, ∞))) ^ (1 / γ)`, where `1 / 0 = 0`. -/
private theorem exists_measureReal_convolutionPower_restrict_Iic_Ici_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    (γ : ℝ≥0) :
    ∃ C > 0, ∀ y : ℝ≥0, 0 < y → ∀ j : ℕ,
      ((F.restrict (Iic (γ * y))).convolutionPower j).real (Ici y) ≤
        C * (j * tailFn F y) ^ (γ⁻¹ : ℝ) := by
  -- Realize `F` as the law of the coordinates of a product space.
  have hindep : iIndepFun (fun i (ω : ℕ → ℝ≥0) ↦ ω i) (Measure.infinitePi fun _ ↦ F) :=
    iIndepFun_eval_infinitePi _
  have hmap (i : ℕ) : (Measure.infinitePi fun _ ↦ F).map (fun ω ↦ ω i) = F :=
    infinitePi_map_eval _ i
  obtain ⟨K, hK, hle⟩ := hindep.exists_measureReal_sum_range_ge_le_tailFn
    (fun n ↦ F.identDistrib_eval_infinitePi n 0) hα ((hmap 0).symm ▸ hF) γ
  rw [hmap 0] at hle
  refine ⟨Real.exp (γ : ℝ)⁻¹ * K ^ (γ⁻¹ : ℝ), by positivity, fun y hy j ↦ ?_⟩
  have h := hindep.measure_sum_mem_and_forall_mem
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, hmap i⟩) (Finset.range j)
    (measurableSet_Ici (a := y)) (measurableSet_Iic (a := γ * y))
  rw [Finset.card_range] at h
  rw [measureReal_def, ← h, mul_assoc,
    ← Real.mul_rpow hK.le (mul_nonneg j.cast_nonneg (tailFn_nonneg F _)), ← mul_assoc K]
  simpa [measureReal_def, ← NNReal.coe_le_coe] using hle j y (NNReal.coe_pos.2 hy)

/-- **The uniform window bound for the convolution powers.** Let `F` be a probability measure on
`ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, and let `a`
be a quantile norming, `n G(a n) → 1`. Then for every `h ≥ 0` there is `C` with
`a k F^{∗k}([z, z + h]) ≤ C` for every `k` and every `z`. -/
theorem exists_mul_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) (h : ℝ≥0) :
    ∃ C, ∀ (k : ℕ) (z : ℝ≥0), a k * (F.convolutionPower k).real (Icc z (z + h)) ≤ C := by
  -- Realize `F` as the law of the coordinates of a product space.
  set P := Measure.infinitePi fun _ : ℕ ↦ F
  set T : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun i ω ↦ ω i
  have hindep : iIndepFun T P := iIndepFun_eval_infinitePi _
  have hid (n : ℕ) : IdentDistrib (T n) (T 0) P P := F.identDistrib_eval_infinitePi n 0
  have hmap : P.map (T 0) = F := infinitePi_map_eval _ 0
  have := isProbabilityMeasure_positiveStableMeasure hα (Real.Gamma (1 - α))
  have hconv := tendstoInDistribution_arrival_div hindep hid hα (hmap ▸ hF) (hmap ▸ han)
  have hν : ¬ IsDegenerate (positiveStableMeasure α (Real.Gamma (1 - α))) := by
    rw [positiveStableMeasure_def]
    exact not_isDegenerate_stableMeasure
      (positiveStableScale_pos hα (Real.Gamma_pos_of_pos (sub_pos.2 hα.2))) _
  obtain ⟨C, hC⟩ := iIndepFun.exists_abs_mul_measureReal_Icc_le (b := fun _ ↦ 0)
    (hindep.comp (fun _ ↦ ((↑) : ℝ≥0 → ℝ)) fun _ ↦ measurable_coe_nnreal_real)
    (fun i ↦ (hid i).comp measurable_coe_nnreal_real) hν
    (by simpa [arrival_def, T] using hconv)
  refine ⟨C * (1 + h), fun k z ↦ ?_⟩
  have hlaw := (hasLaw_arrival hindep hid k).map_eq
  rw [hmap] at hlaw
  have hset : arrival T k ⁻¹' Icc z (z + h) =
      {ω | ∑ i ∈ Finset.range k, (T i ω : ℝ) ∈ Icc (z : ℝ) (z + h)} := by
    ext ω
    simp [arrival_def, ← NNReal.coe_le_coe]
  rw [← hlaw, map_measureReal_apply_of_aemeasurable
    (aemeasurable_arrival (fun i ↦ (measurable_pi_apply i).aemeasurable) k) measurableSet_Icc,
    hset]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
    (hC k z h h.coe_nonneg)

/-- The norming constants are comparable on ranges `k ≤ n ≤ 2 k + 1`: there is `c > 0` with
`c a n ≤ a k` for all such `n` and `k`. -/
private theorem exists_pos_mul_le_of_le_two_mul_add_one (F : Measure ℝ≥0) [IsFiniteMeasure F]
    {α : ℝ} (hα : 0 < α) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1)) :
    ∃ c > 0, ∀ n k : ℕ, k ≤ n → n ≤ 2 * k + 1 → c * a n ≤ a k := by
  have h := hF.isRegularlyVarying_natCeil_of_tendsto_mul (antitone_tailFn F) (neg_lt_zero.2 hα)
    one_ne_zero han
  obtain ⟨C, hC, hle⟩ := h.exists_pos_forall_mem_Icc_le_mul_of_natCeil (fun n _ ↦ ha n)
    (b := 1) (c := 3) one_pos
  refine ⟨min C⁻¹ (a 0 / a 1), lt_min (inv_pos.2 hC) (div_pos (ha 0) (ha 1)),
    fun n k hkn hnk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · -- Taking `m = n = 1` shows `C ≥ 1`.
      have hC1 : 1 ≤ C := le_of_mul_le_mul_right (by simpa using hle 1 1 (by norm_num)) (ha 1)
      exact mul_le_of_le_one_left (ha 0).le ((min_le_left _ _).trans (inv_le_one_of_one_le₀ hC1))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (ha 1).le).trans_eq
        (div_mul_cancel₀ _ (ha 1).ne')
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hnk' := hle n k ⟨(one_le_div hk0).2 (by exact_mod_cast hkn),
    (div_le_iff₀ hk0).2 (by exact_mod_cast (by omega : n ≤ 3 * k))⟩
  calc min C⁻¹ (a 0 / a 1) * a n ≤ C⁻¹ * (C * a k) :=
        mul_le_mul (min_le_left _ _) hnk' (ha n).le (inv_pos.2 hC).le
    _ = a k := by field_simp

/-- **Splitting a convolution power into two halves.** Let `G` be a finite measure on `ℝ≥0`. If the
powers of `G` with `j ≤ n ≤ 2 j + 1` factors give every window of length `h` a mass at most `w`, and
those with `j ≤ n` factors give `[x / 2, ∞)` a mass at most `M`, then the `n`-th power gives
`[x, x + h]` a mass at most `2 M w`. -/
private theorem measureReal_convolutionPower_Icc_le_two_mul (G : Measure ℝ≥0) [IsFiniteMeasure G]
    {h x : ℝ≥0} {w M : ℝ} {n : ℕ}
    (hw : ∀ j ≤ n, n ≤ 2 * j + 1 → ∀ z, (G.convolutionPower j).real (Icc z (z + h)) ≤ w)
    (hM : ∀ j ≤ n, (G.convolutionPower j).real (Ici (x / 2)) ≤ M) :
    (G.convolutionPower n).real (Icc x (x + h)) ≤ 2 * (M * w) := by
  have hw0 : 0 ≤ w := measureReal_nonneg.trans (hw n le_rfl (by omega) 0)
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM n le_rfl)
  have hwe (j : ℕ) (hj : j ≤ n) (hj' : n ≤ 2 * j + 1) (z : ℝ≥0) :
      G.convolutionPower j (Icc z (z + h)) ≤ ENNReal.ofReal w := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hw j hj hj' z)
  have hMe (j : ℕ) (hj : j ≤ n) : G.convolutionPower j (Ici (x / 2)) ≤ ENNReal.ofReal M := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hM j hj)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [show n = (n - n / 2) + n / 2 from (Nat.sub_add_cancel (Nat.div_le_self _ 2)).symm,
    convolutionPower_add, two_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hM0]
  refine (conv_Icc_le_add_of_forall_measure_Icc_le _ _ (hwe _ (by omega) (by omega))
    (hwe _ (by omega) (by omega)) x).trans ?_
  gcongr <;> exact hMe _ (by omega)

/-- **No gap above a fixed fraction of half the level.** Let the tail `G(x) = F((x, ∞))` be
regularly varying with index `-α`, `0 < α < 1`, let `a` be a quantile norming and let `γ ≥ 0`. Then
there is `C > 0` such that the `n`-th convolution power of the restriction of `F` to `[0, γ x / 2]`
gives `[x, x + h]` a mass at most `C (n G(x)) ^ (1 / γ) / a n`, for every `n` and `x > 0`. -/
private theorem exists_convolutionPower_restrict_Iic_half_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (h γ : ℝ≥0) :
    ∃ C > 0, ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      ((F.restrict (Iic (γ * (x / 2)))).convolutionPower n).real (Icc x (x + h)) ≤
        C * (n * tailFn F x) ^ (γ⁻¹ : ℝ) / a n := by
  obtain ⟨C₁, hC₁⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han h
  have hC₁0 : 0 ≤ C₁ := (mul_nonneg (ha 0).le measureReal_nonneg).trans (hC₁ 0 0)
  obtain ⟨C₂, hC₂, hfn⟩ :=
    exists_measureReal_convolutionPower_restrict_Iic_Ici_le F hα.2 hF γ
  obtain ⟨K, hK, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF (c := 1 / 2) one_half_pos
  obtain ⟨c, hc, hca⟩ := exists_pos_mul_le_of_le_two_mul_add_one F hα.1 hF ha han
  refine ⟨2 * C₂ * K ^ (γ⁻¹ : ℝ) * (C₁ + 1) / c, by positivity, fun n x hx ↦ ?_⟩
  set G := F.restrict (Iic (γ * (x / 2)))
  have hTx := tailFn_nonneg F x
  have hn := ha n
  have hsplit := measureReal_convolutionPower_Icc_le_two_mul G (h := h) (x := x) (n := n)
    (w := C₁ / (c * a n)) (M := C₂ * (n * (K * tailFn F x)) ^ (γ⁻¹ : ℝ))
    (fun j hj hj' z ↦ ?_) fun j hj ↦ ?_
  · refine hsplit.trans ?_
    rw [mul_left_comm (n : ℝ), Real.mul_rpow hK.le (by positivity)]
    calc _ = 2 * C₂ * K ^ (γ⁻¹ : ℝ) * C₁ / c * (n * tailFn F x) ^ (γ⁻¹ : ℝ) / a n := by field_simp
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  · refine (ENNReal.toReal_mono (by finiteness)
      (convolutionPower_mono restrict_le_self j _)).trans ?_
    exact ((le_div_iff₀' (ha j)).2 (hC₁ j z)).trans
      (div_le_div_of_nonneg_left hC₁0 (mul_pos hc hn) (hca n j hj hj'))
  · refine (hfn (x / 2) (half_pos hx) j).trans ?_
    have hT : tailFn F ((x / 2 : ℝ≥0) : ℝ) ≤ K * tailFn F x := by
      simpa [div_eq_inv_mul] using htail x
    have hT0 := tailFn_nonneg F ((x / 2 : ℝ≥0) : ℝ)
    gcongr

/-- **Splitting off a gap above `u`.** Let `G` be a finite measure on `ℝ≥0`. If the `k`-th
convolution power of `G` gives `[x - p, x - p + h]` a mass at most `B` for `G`-almost every `p > u`,
then the `(k + 1)`-st gives `[x, x + h]` at most the mass which the power of the restriction of `G`
to `[0, u]` gives it, plus `(k + 1) G((u, ∞)) B`. -/
private theorem measureReal_convolutionPower_succ_Icc_le (G : Measure ℝ≥0) [IsFiniteMeasure G]
    {h x u : ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (k : ℕ)
    (hB : ∀ᵐ p ∂G, u < p → (G.convolutionPower k).real (Icc (x - p) (x - p + h)) ≤ B) :
    (G.convolutionPower (k + 1)).real (Icc x (x + h)) ≤
      ((G.restrict (Iic u)).convolutionPower (k + 1)).real (Icc x (x + h)) +
        ((k + 1 : ℕ) : ℝ) * (tailFn G u * B) := by
  have hbin := le_iff'.1
    (add_convolutionPower_succ_le (G.restrict (Iic u)) (G.restrict (Iic u)ᶜ) k) (Icc x (x + h))
  rw [restrict_add_restrict_compl measurableSet_Iic, add_apply, smul_apply, smul_eq_mul] at hbin
  have hgap : (G.convolutionPower k ∗ G.restrict (Iic u)ᶜ) (Icc x (x + h)) ≤
      ENNReal.ofReal (tailFn G u * B) := by
    rw [conv_comm]
    refine (conv_Icc_le_mul_of_ae_measure_Icc_le _ _ (B := ENNReal.ofReal B)
      ((ae_restrict_iff' measurableSet_Iic.compl).2 (hB.mono fun p hp hup ↦ ?_))).trans_eq ?_
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hp (not_le.1 hup))
    · rw [ENNReal.ofReal_mul (tailFn_nonneg G u), tailFn_coe, ofReal_measureReal,
        restrict_apply_univ, compl_Iic]
  have hT := tailFn_nonneg G u
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((hbin.trans (add_le_add le_rfl (mul_le_mul_right hgap _))).trans_eq ?_)
  rw [ENNReal.ofReal_add measureReal_nonneg (by positivity), ofReal_measureReal,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_succ]

/-- **The local large deviation bound.** Let `F` be a probability measure on `ℝ≥0` whose tail
`G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`, and let `a` be a quantile
norming, `a n > 0` with `n G(a n) → 1`. Then for every `h ≥ 0` there is `C` with
`F^{∗n}([x, x + h]) ≤ C n G(x) / a n` for every `n` and every `x > 0`. -/
theorem exists_measureReal_convolutionPower_Icc_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F)) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (h : ℝ≥0) :
    ∃ C, ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      (F.convolutionPower n).real (Icc x (x + h)) ≤ C * n * tailFn F x / a n := by
  obtain ⟨C₁, hC₁⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han h
  have hC₁0 : 0 ≤ C₁ := (mul_nonneg (ha 0).le measureReal_nonneg).trans (hC₁ 0 0)
  obtain ⟨C₂, -, hhalf⟩ := exists_convolutionPower_restrict_Iic_half_Icc_le F hα hF ha han h 1
  obtain ⟨K, hK, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF (c := 1 / 2) one_half_pos
  obtain ⟨c, hc, hca⟩ := exists_pos_mul_le_of_le_two_mul_add_one F hα.1 hF ha han
  refine ⟨C₂ + K * C₁ / c, fun n x hx ↦ ?_⟩
  rcases n with _ | k
  · simp [not_le.2 hx]
  have hdec := measureReal_convolutionPower_succ_Icc_le F (h := h) (x := x) (u := x / 2)
    (div_nonneg hC₁0 (ha k).le) k (.of_forall fun p _ ↦ (le_div_iff₀' (ha k)).2 (hC₁ k (x - p)))
  have hhalf := hhalf (k + 1) x hx
  simp only [one_mul, NNReal.coe_one, inv_one, Real.rpow_one] at hhalf
  -- The tail at `x / 2` and the norming constant at `k` are comparable with those at `x` and
  -- `k + 1`.
  have hTy : tailFn F ((x / 2 : ℝ≥0) : ℝ) ≤ K * tailFn F x := by
    simpa [div_eq_inv_mul] using htail x
  have hw : C₁ / a k ≤ C₁ / (c * a (k + 1)) :=
    div_le_div_of_nonneg_left hC₁0 (mul_pos hc (ha _)) (hca _ k (by omega) (by omega))
  have hT := tailFn_nonneg F x
  have han' := ha (k + 1)
  refine hdec.trans ((add_le_add hhalf (mul_le_mul_of_nonneg_left
    (mul_le_mul hTy hw (div_nonneg hC₁0 (ha k).le) (by positivity)) (Nat.cast_nonneg _))).trans_eq
      ?_)
  field_simp

/-- **The window left by an admissible gap.** After a gap `p ≤ γ x`, `γ < 1`, the remaining level is
`x - p ≥ (1 - γ) x`, and `γ x ≤ γ / (1 - γ) (x - p)`. So a bound of order `(n F((x, ∞))) ^ k / a n`
for gaps truncated at `γ / (1 - γ) x` bounds the windows at `x - p` for gaps truncated at `γ x`. -/
private theorem exists_ae_measureReal_convolutionPower_restrict_Iic_Icc_sub_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : 0 < α) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    {h γ : ℝ≥0} (hγ : γ < 1) {k : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      ((F.restrict (Iic (γ / (1 - γ) * x))).convolutionPower n).real (Icc x (x + h)) ≤
        C * (n * tailFn F x) ^ k / a n) :
    ∃ C' ≥ 0, ∀ (n : ℕ) (x : ℝ≥0), 0 < x → ∀ᵐ p ∂F.restrict (Iic (γ * x)),
      ((F.restrict (Iic (γ * x))).convolutionPower n).real (Icc (x - p) (x - p + h)) ≤
        C' * (((n + 1 : ℕ) : ℝ) * tailFn F x) ^ k / a (n + 1) := by
  have hγ' : 0 < 1 - γ := tsub_pos_of_lt hγ
  obtain ⟨K, hK, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF
    (c := ((1 - γ : ℝ≥0) : ℝ)) (NNReal.coe_pos.2 hγ')
  obtain ⟨c, hc, hca⟩ := exists_pos_mul_le_of_le_two_mul_add_one F hα hF ha han
  refine ⟨C * K ^ k / c, by positivity, fun n x hx ↦ ?_⟩
  refine (ae_restrict_mem measurableSet_Iic).mono fun p (hp : p ≤ γ * x) ↦ ?_
  have hxp : (1 - γ) * x ≤ x - p := by
    rw [tsub_mul, one_mul]
    exact tsub_le_tsub_left hp x
  have hle : F.restrict (Iic (γ * x)) ≤ F.restrict (Iic (γ / (1 - γ) * (x - p))) := by
    refine restrict_mono (Iic_subset_Iic.2 ?_) le_rfl
    calc γ * x = γ / (1 - γ) * ((1 - γ) * x) := by field_simp
      _ ≤ _ := by gcongr
  have hTp : tailFn F ((x - p : ℝ≥0) : ℝ) ≤ K * tailFn F x :=
    (antitone_tailFn F (by exact_mod_cast hxp)).trans (htail x)
  have hTp0 := tailFn_nonneg F ((x - p : ℝ≥0) : ℝ)
  have hT := tailFn_nonneg F x
  have hn := ha (n + 1)
  refine (ENNReal.toReal_mono (by finiteness) (convolutionPower_mono hle n _)).trans
    ((hC n (x - p) ((mul_pos hγ' hx).trans_le hxp)).trans ?_)
  calc _ ≤ C * (((n + 1 : ℕ) : ℝ) * (K * tailFn F x)) ^ k / (c * a (n + 1)) := by
        have := hca (n + 1) n (by omega) (by omega)
        gcongr
        omega
    _ = _ := by
        rw [mul_left_comm ((n + 1 : ℕ) : ℝ), mul_pow]
        field_simp

/-- The truncated local large deviation bound, by induction on the exponent `k + 1`: it is available
as soon as the truncation level `γ x` satisfies `γ k < 1`. -/
private theorem exists_measureReal_convolutionPower_restrict_Iic_Icc_le_pow_succ (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (h : ℝ≥0) (k : ℕ) (γ : ℝ≥0) (hγ : γ * k < 1) :
    ∃ C ≥ 0, ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      ((F.restrict (Iic (γ * x))).convolutionPower n).real (Icc x (x + h)) ≤
        C * (n * tailFn F x) ^ (k + 1) / a n := by
  induction k generalizing γ with
  | zero =>
    obtain ⟨C, hC⟩ := exists_measureReal_convolutionPower_Icc_le F hα hF ha han h
    refine ⟨|C|, abs_nonneg C, fun n x hx ↦ ?_⟩
    have := ha n
    have := tailFn_nonneg F x
    refine (ENNReal.toReal_mono (by finiteness)
      (convolutionPower_mono restrict_le_self n _)).trans ((hC n x hx).trans ?_)
    rw [zero_add, pow_one, mul_assoc]
    gcongr
    exact le_abs_self C
  | succ k ih =>
    have hγ1 : γ < 1 := (le_mul_of_one_le_right' (by simp)).trans_lt hγ
    obtain ⟨C₀, hC₀, hih⟩ := ih (γ / (1 - γ)) (by
      rw [div_mul_eq_mul_div, div_lt_one (tsub_pos_of_lt hγ1), lt_tsub_iff_right]
      simpa [mul_add] using hγ)
    obtain ⟨C₁, hC₁, hgap⟩ := exists_ae_measureReal_convolutionPower_restrict_Iic_Icc_sub_le F hα.1
      hF ha han hγ1 hC₀ hih
    -- Either all gaps are at most `ε x`, with `ε = 1 / (2 (k + 2))`, or one of them is larger.
    obtain ⟨C₂, hC₂, hhalf⟩ :=
      exists_convolutionPower_restrict_Iic_half_Icc_le F hα hF ha han h ((k + 2 : ℕ) : ℝ≥0)⁻¹
    obtain ⟨K, hK, htail⟩ := exists_tailFn_mul_le_mul_tailFn F hF
      (c := ((k + 2 : ℕ) : ℝ)⁻¹ * 2⁻¹) (by positivity)
    refine ⟨C₂ + K * C₁, by positivity, fun n x hx ↦ ?_⟩
    rcases n with _ | m
    · simp [not_le.2 hx]
    have hT := tailFn_nonneg F x
    have ham := ha (m + 1)
    set G := F.restrict (Iic (γ * x))
    set u := ((k + 2 : ℕ) : ℝ≥0)⁻¹ * (x / 2)
    have hsmall : ((G.restrict (Iic u)).convolutionPower (m + 1)).real (Icc x (x + h)) ≤
        C₂ * (((m + 1 : ℕ) : ℝ) * tailFn F x) ^ (k + 2) / a (m + 1) := by
      refine (ENNReal.toReal_mono (by finiteness) (convolutionPower_mono
        (restrict_mono_measure restrict_le_self _) (m + 1) _)).trans ((hhalf (m + 1) x hx).trans_eq
          ?_)
      rw [NNReal.coe_inv, inv_inv, NNReal.coe_natCast, Real.rpow_natCast]
    have hTu : tailFn G u ≤ K * tailFn F x := by
      have hGF : tailFn G u ≤ tailFn F u := by
        rw [tailFn_def, tailFn_def]
        exact ENNReal.toReal_mono (by finiteness) (restrict_le_self _)
      refine hGF.trans ?_
      simpa [u, div_eq_inv_mul, mul_assoc] using htail x
    have hB0 : 0 ≤ C₁ * (((m + 1 : ℕ) : ℝ) * tailFn F x) ^ (k + 1) / a (m + 1) := by positivity
    refine (measureReal_convolutionPower_succ_Icc_le G hB0 m
      ((hgap m x hx).mono fun p hp _ ↦ hp)).trans ((add_le_add hsmall (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hTu hB0) (Nat.cast_nonneg _))).trans_eq ?_)
    field_simp
    ring

/-- **The truncated local large deviation bound**, for convolution powers. Let `F` be a probability
measure on `ℝ≥0` whose tail `G(x) = F((x, ∞))` is regularly varying with index `-α`, `0 < α < 1`,
and let `a` be a quantile norming, `a n > 0` with `n G(a n) → 1`. Then for all `γ, h ≥ 0` there is
`C > 0` such that the `n`-th convolution power of the restriction of `F` to `[0, γ x]` gives
`[x, x + h]` a mass at most `C (n G(x)) ^ ⌈1 / γ⌉ / a n`, for every `n` and every `x > 0`. -/
theorem exists_measureReal_convolutionPower_restrict_Iic_Icc_le (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {α : ℝ} (hα : α ∈ Ioo 0 1) (hF : IsRegularlyVarying (-α) (tailFn F))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (han : Tendsto (fun n : ℕ ↦ n * tailFn F (a n)) atTop (𝓝 1))
    (γ h : ℝ≥0) :
    ∃ C > 0, ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      ((F.restrict (Iic (γ * x))).convolutionPower n).real (Icc x (x + h)) ≤
        C * (n * tailFn F x) ^ ⌈γ⁻¹⌉₊ / a n := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ (n : ℕ) (x : ℝ≥0), 0 < x →
      ((F.restrict (Iic (γ * x))).convolutionPower n).real (Icc x (x + h)) ≤
        C * (n * tailFn F x) ^ ⌈γ⁻¹⌉₊ / a n := by
    rcases hk : ⌈γ⁻¹⌉₊ with _ | k
    · -- Here `γ = 0`, and the uniform window bound applies.
      obtain ⟨C, hC⟩ := exists_mul_measureReal_convolutionPower_Icc_le F hα hF han h
      refine ⟨C, fun n x _ ↦ ?_⟩
      rw [pow_zero, mul_one, le_div_iff₀' (ha n)]
      exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by finiteness)
        (convolutionPower_mono restrict_le_self n _)) (ha n).le).trans (hC n x)
    · have hkγ : (k : ℝ≥0) < γ⁻¹ := Nat.lt_ceil.1 (by omega)
      obtain ⟨C, -, hC⟩ := exists_measureReal_convolutionPower_restrict_Iic_Icc_le_pow_succ F hα hF
        ha han h k γ (by
          have hγ : 0 < γ := inv_pos.1 (hkγ.trans_le' zero_le)
          calc γ * k < γ * γ⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ hγ.ne')
      exact ⟨C, hC⟩
  refine ⟨|C| + 1, by positivity, fun n x hx ↦ (hC n x hx).trans ?_⟩
  have := ha n
  have := tailFn_nonneg F x
  gcongr
  exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)

end MeasureTheory.Measure

/-- The probability that a sum of `n` independent nonnegative variables of law `F` lies in
`[x, x + w]`, while each is at most `u ≤ g`, is at most the mass of a window at `y = max x 0` under
the `n`-th convolution power of the restriction of `F` to `[0, g]`. -/
private theorem measureReal_sum_mem_Icc_and_forall_le_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ≥0} {F : Measure ℝ≥0} [IsFiniteMeasure F] (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) F P) (n : ℕ) {g y : ℝ≥0} {x u : ℝ} (hy : (y : ℝ) = max x 0)
    (hu : u ≤ g) (w : ℝ) :
    P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + w) ∧ ∀ i < n, (X i ω : ℝ) ≤ u} ≤
      ((F.restrict (Iic g)).convolutionPower n).real (Icc y (y + w.toNNReal)) := by
  have h := hindep.measure_sum_mem_and_forall_mem hX (Finset.range n)
    (measurableSet_Icc (a := y) (b := y + w.toNNReal)) (measurableSet_Iic (a := g))
  rw [Finset.card_range] at h
  rw [measureReal_def, measureReal_def, ← h]
  refine ENNReal.toReal_mono (h ▸ by finiteness) (measure_mono fun ω ⟨hS, hmax⟩ ↦ ?_)
  refine ⟨⟨?_, ?_⟩, fun i hi ↦ NNReal.coe_le_coe.1 ((hmax i (Finset.mem_range.1 hi)).trans hu)⟩
  · rw [← NNReal.coe_le_coe, hy, NNReal.coe_sum]
    exact max_le hS.1 (Finset.sum_nonneg fun i _ ↦ (X i ω).coe_nonneg)
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, hy, NNReal.coe_sum]
    exact hS.2.trans (add_le_add (le_max_left _ _) (Real.le_coe_toNNReal w))

/-- **The truncated local large deviation bound.** Let `X 0, X 1, …` be independent identically
distributed nonnegative random variables whose tail `G(x) = F((x, ∞))` is regularly varying with
index `-α`, `0 < α < 1`, and let `a` be a quantile norming, `a n > 0` with `n G(a n) → 1`. Then for
all real `γ` and `w` there is `C > 0` with

`P(X 0 + ⋯ + X (n - 1) ∈ [x, x + w], X i ≤ γ x for all i < n) ≤ C (n G(x)) ^ ⌈1 / γ⌉ / a n`

for every `n ≥ 1` and every real `x`. The case of interest is `γ > 0`, `w ≥ 0` and `x ≥ 0`. For
`n = 0` and `x = 0` the bound then fails, since the empty sum is `0`. -/
theorem ProbabilityTheory.iIndepFun.exists_measureReal_sum_mem_Icc_max_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hF : IsRegularlyVarying (-α) (tailFn (P.map (X 0)))) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (han : Tendsto (fun n : ℕ ↦ n * tailFn (P.map (X 0)) (a n)) atTop (𝓝 1)) (γ w : ℝ) :
    ∃ C > 0, ∀ n : ℕ, n ≠ 0 → ∀ x : ℝ,
      P.real {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) ∈ Icc x (x + w) ∧
        ∀ i < n, (X i ω : ℝ) ≤ γ * x} ≤
        C * (n * tailFn (P.map (X 0)) x) ^ ⌈γ⁻¹⌉₊ / a n := by
  have := hindep.isProbabilityMeasure
  have hX (i : ℕ) : HasLaw (X i) (P.map (X 0)) P := ⟨(hid i).aemeasurable_fst, (hid i).map_eq⟩
  have := (hX 0).isProbabilityMeasure_iff.1 ‹_›
  set F := P.map (X 0)
  have hF0 := hF.pos_of_antitone (antitone_tailFn F) 0
  obtain ⟨C₁, hC₁0, hC₁⟩ := F.exists_measureReal_convolutionPower_restrict_Iic_Icc_le hα hF ha han
    γ.toNNReal w.toNNReal
  obtain ⟨C₂, hC₂⟩ := F.exists_mul_measureReal_convolutionPower_Icc_le hα hF han w.toNNReal
  have hceil : ⌈γ.toNNReal⁻¹⌉₊ = ⌈γ⁻¹⌉₊ := eq_of_forall_ge_iff fun k ↦ by
    rw [← Real.toNNReal_inv, Nat.ceil_le, Nat.ceil_le, Real.toNNReal_le_iff_le_coe,
      NNReal.coe_natCast]
  rw [hceil] at hC₁
  refine ⟨C₁ + |C₂| / tailFn F 0 ^ ⌈γ⁻¹⌉₊, by positivity, fun n hn x ↦ ?_⟩
  have han0 := ha n
  have hTx := tailFn_nonneg F x
  rcases le_or_gt x 0 with hx | hx
  · -- For `x ≤ 0` the tail at `x` is at least `G(0) > 0`, and the uniform window bound applies.
    refine (measureReal_sum_mem_Icc_and_forall_le_le hindep hX n (y := 0) (by simp [hx])
      (Real.le_coe_toNNReal _) w).trans ?_
    refine (ENNReal.toReal_mono (by finiteness)
      (Measure.convolutionPower_mono Measure.restrict_le_self n _)).trans ?_
    refine ((le_div_iff₀' han0).2 (hC₂ n 0)).trans ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hle : tailFn F 0 ≤ n * tailFn F x :=
      (antitone_tailFn F hx).trans (le_mul_of_one_le_left hTx hn1)
    gcongr
    calc C₂ ≤ |C₂| / tailFn F 0 ^ ⌈γ⁻¹⌉₊ * tailFn F 0 ^ ⌈γ⁻¹⌉₊ := by
          rw [div_mul_cancel₀ _ (pow_pos hF0 _).ne']
          exact le_abs_self C₂
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left hC₁0.le
  · have hxc : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx.le
    refine (measureReal_sum_mem_Icc_and_forall_le_le hindep hX n (g := γ.toNNReal * x.toNNReal)
      (Real.coe_toNNReal' x) ?_ w).trans
      ((hC₁ n x.toNNReal (Real.toNNReal_pos.2 hx)).trans ?_)
    · rw [NNReal.coe_mul, hxc]
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal γ) hx.le
    · rw [hxc]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
