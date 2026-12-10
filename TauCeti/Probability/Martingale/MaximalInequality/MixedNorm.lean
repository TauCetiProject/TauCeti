/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.Basic

/-!
# Doob's inequality in mixed norms `Lᵖ(ℓ^q)`

Let `(u i)` be a countable family of nonnegative processes on a σ-finite filtration indexed by a
countable linear order, each dominated by its value at a time `n` in the sense of set integrals
on every conditioning level: nonnegative submartingales, and the norms of Banach-valued
martingales, are the main examples. Write `u i★ = ⨆ j ≤ n, u i j` for the running maxima. For
`1 < q ≤ p < ∞` this file proves the vector-valued Doob inequality

`‖(∑ᵢ (u i★) ^ q) ^ (1 / q)‖ₚ ≤ q / (q - 1) · (p / q) ^ (1 / q) · ‖(∑ᵢ (u i n) ^ q) ^ (1 / q)‖ₚ`,

with a constant independent of the family, the filtration and the measure. The measure may be
infinite, the past before `n` unbounded, and no integrability is assumed.

At `p = q` the estimate is the sum over `i` of the scalar Doob inequalities. For `p > q` put
`r = p / q` and let `r'` be its conjugate exponent. Applying the weighted Doob inequality of
`TauCeti.Probability.Martingale.MaximalInequality.Weighted` to each coordinate at the exponent
`q` and summing gives, for every weight `w`,

`∫ ∑ᵢ (u i★) ^ q · w ≤ (q / (q - 1)) ^ q ∫ ∑ᵢ (u i n) ^ q · ⨆ j ≤ n, E[w | ℱ j]`.

Hölder's inequality at the exponents `r, r'` and Doob's inequality in `L^{r'}`, with constant
`r' / (r' - 1) = r`, for the conditional expectations of `w` then bound the right side by
`(q / (q - 1)) ^ q r ‖∑ᵢ (u i n) ^ q‖ᵣ ‖w‖_{r'}`. Testing with `w = g ^ (r - 1)` for functions
`g ≤ ∑ᵢ (u i★) ^ q` of finite `Lʳ` seminorm and cancelling gives the bound in `Lʳ` for the sum of
the `q`-th powers, which is the stated inequality.

The complementary range `1 < p < q` of the same inequality needs a different argument and is not
treated here.

## Main results

* `TauCeti.lintegral_tsum_biSup_rpow_withDensity_le`: the weighted inequality above, between the
  output measure `w dμ` and the input measure `(⨆ j ≤ n, v j) dμ` for a weight `v j` dominating
  `w` on each conditioning level.
* `TauCeti.eLpNorm_biSup_condLExp_le`: Doob's inequality for the conditional expectations
  `μ⁻[w | ℱ j]` of a nonnegative function `w` measurable at time `n`.
* `TauCeti.eLpNorm_tsum_biSup_rpow_rpow_inv_le`: Doob's inequality in `Lᵖ(ℓ^q)` for
  `1 < q ≤ p`.
* `TauCeti.eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le`: the same for countable families
  of real submartingales, through their positive parts.
* `TauCeti.eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le`: the same for the norms
  of countable families of Banach-valued martingales on a cover.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 3.2, pp. 176–181.
* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), 107–115.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι κ : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m0} {n : ι}

/-- The running supremum up to `n` of a process measurable up to time `n` is measurable. -/
private theorem measurable_biSup_le_of_le [Countable ι] {u : ι → Ω → ℝ≥0∞}
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j)) :
    Measurable fun ω ↦ ⨆ j ≤ n, u j ω :=
  Measurable.biSup (Iic n) (to_countable _) fun j hj ↦ (hu j hj).mono (ℱ.le j) le_rfl

/-- The constant weight one, lifted to its supremum over the times up to `n`, is still one. -/
private theorem withDensity_biSup_le_one :
    μ.withDensity (fun _ ↦ ⨆ j, ⨆ (_ : j ≤ n), (1 : ℝ≥0∞)) = μ := by
  have hone : (fun _ : Ω ↦ ⨆ j, ⨆ (_ : j ≤ n), (1 : ℝ≥0∞)) = 1 := funext fun _ ↦
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_iSup₂_of_le n le_rfl le_rfl)
  rw [hone, withDensity_one]

/-- For `0 < q`, the integral of the `q`-th power of a function with values in `[0, ∞]` is the
`q`-th power of its `L^q` seminorm. -/
private theorem lintegral_rpow_eq_eLpNorm_ofReal_rpow {ν : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f ν) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, f ω ^ q ∂ν = eLpNorm f (ENNReal.ofReal q) ν ^ q := by
  have h := eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hq.le] at h
  exact h.symm

/-- **Weighted Doob inequality for families at the diagonal exponent.** For `1 < q`, the sum over
a countable family of the `q`-th powers of the running maxima up to `n` integrates against the
weight `w` to at most `(q / (q - 1)) ^ q` times the integral of the sum of the `q`-th powers of the
values at `n` against `⨆ j ≤ n, v j`, where each `v j` is measurable at time `j` and dominates `w`
in set integrals over the conditioning sets of time `j`. -/
theorem lintegral_tsum_biSup_rpow_withDensity_le [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {u : κ → ι → Ω → ℝ≥0∞}
    (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {v : ι → Ω → ℝ≥0∞} {w : Ω → ℝ≥0∞} (hv : ∀ j ≤ n, Measurable[ℱ j] (v j))
    (hw : ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s → ∫⁻ ω in s, w ω ∂μ ≤ ∫⁻ ω in s, v j ω ∂μ)
    {q : ℝ} (hq : 1 < q) :
    ∫⁻ ω, ∑' i, (⨆ j ≤ n, u i j ω) ^ q ∂μ.withDensity w ≤
      ENNReal.ofReal (q / (q - 1)) ^ q *
        ∫⁻ ω, ∑' i, u i n ω ^ q ∂μ.withDensity fun ω ↦ ⨆ j ≤ n, v j ω := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hU (i : κ) : Measurable fun ω ↦ ⨆ j ≤ n, u i j ω :=
    measurable_biSup_le_of_le (hu i)
  have hun (i : κ) : Measurable (u i n) := (hu i n le_rfl).mono (ℱ.le n) le_rfl
  rw [lintegral_tsum fun i ↦ ((hU i).pow_const q).aemeasurable,
    lintegral_tsum fun i ↦ ((hun i).pow_const q).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [lintegral_rpow_eq_eLpNorm_ofReal_rpow (hU i).aemeasurable hq0,
    lintegral_rpow_eq_eLpNorm_ofReal_rpow (hun i).aemeasurable hq0,
    ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  exact ENNReal.rpow_le_rpow (eLpNorm_biSup_withDensity_le (hu i) (hsub i) hv hw hq) hq0.le

/-- **Doob's inequality for conditional expectations of a nonnegative function.** For `1 < p < ∞`
and an a.e. measurable function `w` with values in `[0, ∞]`, the running supremum up to `n` of its
conditional expectations `μ⁻[w | ℱ j]` has `Lᵖ` seminorm at most `p / (p - 1)` times that of `w`,
on a σ-finite filtration. -/
theorem eLpNorm_biSup_condLExp_le [Countable ι] [SigmaFiniteFiltration μ ℱ] {w : Ω → ℝ≥0∞}
    (hw : AEMeasurable w μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, μ⁻[w | ℱ j] ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm w (ENNReal.ofReal p) μ := by
  have h := eLpNorm_biSup_withDensity_le (μ := μ) (ℱ := ℱ) (n := n)
    (u := fun j ↦ μ⁻[w | ℱ j]) (v := fun _ _ ↦ 1) (w := 1)
    (fun j _ ↦ measurable_condLExp _ _ _)
    (fun j hj s hs ↦ by
      rw [setLIntegral_condLExp (ℱ.le j) μ w hs,
        setLIntegral_condLExp (ℱ.le n) μ w (ℱ.mono hj _ hs)])
    (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) hp
  rw [withDensity_one, withDensity_biSup_le_one] at h
  exact h.trans (mul_le_mul_right (MeasureTheory.eLpNorm_condLExp_le (ℱ.le n) hw
    (ENNReal.one_le_ofReal.2 hp.le)) _)

/-- Testing the weighted inequality against `g ^ (r - 1)` for a function `g ≤ ∑ᵢ (u i★) ^ q`. -/
private theorem lintegral_rpow_le_lintegral_tsum_mul_biSup_condLExp [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {u : κ → ι → Ω → ℝ≥0∞}
    (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : 1 ≤ r) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hgF : ∀ ω, g ω ≤ ∑' i, (⨆ j ≤ n, u i j ω) ^ q) :
    ∫⁻ ω, g ω ^ r ∂μ ≤ ENNReal.ofReal (q / (q - 1)) ^ q *
      ∫⁻ ω, (∑' i, u i n ω ^ q) * ⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω ∂μ := by
  set W : Ω → ℝ≥0∞ := fun ω ↦ g ω ^ (r - 1)
  have hW : Measurable W := hg.pow_const _
  have hF : Measurable fun ω ↦ ∑' i, (⨆ j ≤ n, u i j ω) ^ q := Measurable.tsum fun i ↦
    (measurable_biSup_le_of_le (hu i)).pow_const q
  have hG : Measurable fun ω ↦ ∑' i, u i n ω ^ q := Measurable.tsum fun i ↦
    ((hu i n le_rfl).mono (ℱ.le n) le_rfl).pow_const q
  have hM : Measurable fun ω ↦ ⨆ j ≤ n, μ⁻[W | ℱ j] ω :=
    Measurable.biSup (Iic n) (to_countable _) fun j _ ↦ measurable_condLExp' _ _ _
  calc ∫⁻ ω, g ω ^ r ∂μ = ∫⁻ ω, g ω * W ω ∂μ := lintegral_congr fun ω ↦ by
        have h := ENNReal.rpow_add_of_nonneg (x := g ω) 1 (r - 1) zero_le_one (by linarith)
        rwa [add_sub_cancel, ENNReal.rpow_one] at h
    _ ≤ ∫⁻ ω, W ω * ∑' i, (⨆ j ≤ n, u i j ω) ^ q ∂μ := lintegral_mono fun ω ↦ by
        rw [mul_comm]
        gcongr
        exact hgF ω
    _ = ∫⁻ ω, ∑' i, (⨆ j ≤ n, u i j ω) ^ q ∂μ.withDensity W :=
        (lintegral_withDensity_eq_lintegral_mul μ hW hF).symm
    _ ≤ ENNReal.ofReal (q / (q - 1)) ^ q *
          ∫⁻ ω, ∑' i, u i n ω ^ q ∂μ.withDensity fun ω ↦ ⨆ j ≤ n, μ⁻[W | ℱ j] ω :=
        lintegral_tsum_biSup_rpow_withDensity_le hu hsub (fun j _ ↦ measurable_condLExp _ _ _)
          (fun j _ s hs ↦ (setLIntegral_condLExp (ℱ.le j) μ W hs).ge) hq
    _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul μ hM hG]
        simp only [Pi.mul_apply, mul_comm]

/-- Doob's inequality at the conjugate exponent `r / (r - 1)` for the conditional expectations of
`g ^ (r - 1)`, where `1 < r`. -/
private theorem lintegral_biSup_condLExp_rpow_le [Countable ι] [SigmaFiniteFiltration μ ℱ]
    {r : ℝ} (hr : 1 < r) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, (⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω) ^ (r / (r - 1)) ∂μ) ^
        ((r - 1) / r) ≤ ENNReal.ofReal r * (∫⁻ ω, g ω ^ r ∂μ) ^ ((r - 1) / r) := by
  have hr1 : r - 1 ≠ 0 := by linarith
  have hr' : 1 < r / (r - 1) := (Real.HolderConjugate.conjExponent hr).symm.lt
  have hp0 : ENNReal.ofReal (r / (r - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hW : Measurable fun ω ↦ g ω ^ (r - 1) := hg.pow_const _
  have hM : Measurable fun ω ↦ ⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω :=
    Measurable.biSup (Iic n) (to_countable _) fun j _ ↦ measurable_condLExp' _ _ _
  have hconst : r / (r - 1) / (r / (r - 1) - 1) = r := by
    field_simp
    ring
  -- The conjugate power of `g ^ (r - 1)` is `g ^ r`.
  have hpow : ∫⁻ ω, (g ω ^ (r - 1)) ^ (r / (r - 1)) ∂μ = ∫⁻ ω, g ω ^ r ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [← ENNReal.rpow_mul]
      congr 1
      field_simp
  have h := eLpNorm_biSup_condLExp_le (μ := μ) (ℱ := ℱ) (n := n) hW.aemeasurable hr'
  rw [hconst, eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hM.aemeasurable,
    eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hW.aemeasurable,
    ENNReal.toReal_ofReal (by linarith), hpow, one_div_div] at h
  exact h

/-- The core estimate for `p > q`: a measurable function `g ≤ ∑ᵢ (u i★) ^ q` with finite `Lʳ`
integral, `r > 1`, satisfies
`∫ g ^ r ≤ ((q / (q - 1)) ^ q r) ^ r ∫ (∑ᵢ (u i n) ^ q) ^ r`. -/
private theorem lintegral_rpow_le_of_le_tsum_biSup_rpow [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {u : κ → ι → Ω → ℝ≥0∞}
    (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : 1 < r) {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hgF : ∀ ω, g ω ≤ ∑' i, (⨆ j ≤ n, u i j ω) ^ q) (hgfin : ∫⁻ ω, g ω ^ r ∂μ ≠ ∞) :
    ∫⁻ ω, g ω ^ r ∂μ ≤ (ENNReal.ofReal (q / (q - 1)) ^ q * ENNReal.ofReal r) ^ r *
      ∫⁻ ω, (∑' i, u i n ω ^ q) ^ r ∂μ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set c := ENNReal.ofReal (q / (q - 1)) ^ q
  set G : Ω → ℝ≥0∞ := fun ω ↦ ∑' i, u i n ω ^ q
  set M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ j ≤ n, μ⁻[fun ω ↦ g ω ^ (r - 1) | ℱ j] ω
  set I := ∫⁻ ω, g ω ^ r ∂μ
  have hG : Measurable G := Measurable.tsum fun i ↦
    ((hu i n le_rfl).mono (ℱ.le n) le_rfl).pow_const q
  have hM : Measurable M :=
    Measurable.biSup (Iic n) (to_countable _) fun j _ ↦ measurable_condLExp' _ _ _
  -- Hölder's inequality at the exponents `r` and `r / (r - 1)`, then Doob for `M`.
  have hmain : I ≤ c * ENNReal.ofReal r * (∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r) *
      I ^ ((r - 1) / r) := calc
    I ≤ c * ∫⁻ ω, (G * M) ω ∂μ := lintegral_rpow_le_lintegral_tsum_mul_biSup_condLExp hu hsub
        hq hr.le hg hgF
    _ ≤ c * ((∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r) *
          (∫⁻ ω, M ω ^ (r / (r - 1)) ∂μ) ^ (1 / (r / (r - 1)))) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hr)
          hG.aemeasurable hM.aemeasurable
    _ ≤ c * ((∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r) * (ENNReal.ofReal r * I ^ ((r - 1) / r))) := by
        rw [one_div_div]
        gcongr
        exact lintegral_biSup_condLExp_rpow_le hr hg
    _ = c * ENNReal.ofReal r * (∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r) * I ^ ((r - 1) / r) := by ring
  -- Cancel the factor `I ^ ((r - 1) / r)`, which is finite.
  have hcancel := ENNReal.rpow_one_sub_le_of_le_mul_rpow
    (by rw [div_lt_one hr0]; linarith) hgfin hmain
  rw [show 1 - (r - 1) / r = 1 / r by field_simp; ring] at hcancel
  calc I = (I ^ (1 / r)) ^ r := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ (c * ENNReal.ofReal r * (∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hcancel hr0.le
    _ = (c * ENNReal.ofReal r) ^ r * ∫⁻ ω, G ω ^ r ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
          ENNReal.rpow_one]

/-- Doob's inequality in `Lʳ` for the sum of the `q`-th powers of the running maxima, `1 ≤ r`. -/
private theorem eLpNorm_tsum_biSup_rpow_le [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {u : κ → ι → Ω → ℝ≥0∞}
    (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {q : ℝ} (hq : 1 < q) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun ω ↦ ∑' i, (⨆ j ≤ n, u i j ω) ^ q) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (q / (q - 1)) ^ q * ENNReal.ofReal r *
        eLpNorm (fun ω ↦ ∑' i, u i n ω ^ q) (ENNReal.ofReal r) μ := by
  set F : Ω → ℝ≥0∞ := fun ω ↦ ∑' i, (⨆ j ≤ n, u i j ω) ^ q
  set G : Ω → ℝ≥0∞ := fun ω ↦ ∑' i, u i n ω ^ q
  have hF : Measurable F := Measurable.tsum fun i ↦
    (measurable_biSup_le_of_le (hu i)).pow_const q
  have hG : Measurable G :=
    Measurable.tsum fun i ↦ ((hu i n le_rfl).mono (ℱ.le n) le_rfl).pow_const q
  rcases hr.eq_or_lt with rfl | hr1
  · -- At `r = 1` the estimate is the weighted inequality for the unit weight.
    have h := lintegral_tsum_biSup_rpow_withDensity_le hu hsub (v := fun _ _ ↦ 1) (w := 1)
      (fun _ _ ↦ measurable_const) (fun _ _ _ _ ↦ le_rfl) hq
    rw [withDensity_one, withDensity_biSup_le_one] at h
    rw [ENNReal.ofReal_one, mul_one,
      eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable]
    simpa only [eNorm_eq_self] using h
  -- For `r > 1`, approximate `F` from below by measurable functions with finite `Lʳ` seminorm,
  -- and apply the core estimate to each of them.
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le n)
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨g, hgm, hgF, hgfin, hbg⟩ :=
    exists_measurable_le_lt_eLpNorm hp0 ENNReal.ofReal_ne_top hF.aemeasurable hb
  refine hbg.trans_le ?_
  have hfin : ∫⁻ ω, g ω ^ r ∂μ ≠ ∞ := by
    rw [lintegral_rpow_eq_eLpNorm_ofReal_rpow hgm.aemeasurable hr0]
    exact ENNReal.rpow_ne_top_of_nonneg hr0.le hgfin
  rw [eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hgm.aemeasurable,
    eLpNorm_eq_lintegral_rpow hp0 ENNReal.ofReal_ne_top hG.aemeasurable,
    ENNReal.toReal_ofReal hr0.le]
  calc (∫⁻ ω, g ω ^ r ∂μ) ^ (1 / r)
      ≤ ((ENNReal.ofReal (q / (q - 1)) ^ q * ENNReal.ofReal r) ^ r *
          ∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_le_of_le_tsum_biSup_rpow hu hsub hq hr1 hgm hgF hfin)
          (by positivity)
    _ = ENNReal.ofReal (q / (q - 1)) ^ q * ENNReal.ofReal r * (∫⁻ ω, G ω ^ r ∂μ) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **Doob's inequality in mixed norms `Lᵖ(ℓ^q)`.** Let `(u i)` be a countable family of
processes with values in `[0, ∞]`, each measurable at every time `j ≤ n` and dominated by its
value at `n` in set integrals over the conditioning sets of time `j`, on a σ-finite filtration.
For `1 < q ≤ p < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm of the running maxima up to `n` is at most
`q / (q - 1) · (p / q) ^ (1 / q)` times the `Lᵖ` seminorm of the `ℓ^q` norm of the values at `n`.
The constant does not depend on the family, and the measure may be infinite. -/
theorem eLpNorm_tsum_biSup_rpow_rpow_inv_le [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {u : κ → ι → Ω → ℝ≥0∞}
    (hu : ∀ i, ∀ j ≤ n, Measurable[ℱ j] (u i j))
    (hsub : ∀ i, ∀ j ≤ n, ∀ s, MeasurableSet[ℱ j] s →
      ∫⁻ ω in s, u i j ω ∂μ ≤ ∫⁻ ω in s, u i n ω ∂μ)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, u i j ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (q / (q - 1) * (p / q) ^ q⁻¹) *
        eLpNorm (fun ω ↦ (∑' i, u i n ω ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans_le hqp
  have hqi : 0 ≤ q⁻¹ := inv_nonneg.2 hq0.le
  -- The `Lᵖ` seminorm of `H ^ (1 / q)` is the `1 / q`-th power of the `L^{p/q}` seminorm of `H`.
  have hrw (H : Ω → ℝ≥0∞) (hH : AEMeasurable H μ) :
      eLpNorm (fun ω ↦ H ω ^ q⁻¹) (ENNReal.ofReal p) μ =
        eLpNorm H (ENNReal.ofReal (p / q)) μ ^ q⁻¹ := by
    have h := eLpNorm_eNorm_rpow H (p := ENNReal.ofReal p) hH.aestronglyMeasurable
      (inv_pos.2 hq0)
    simp only [eNorm_eq_self] at h
    rw [h, ← ENNReal.ofReal_mul hp0.le, div_eq_mul_inv]
  have hconst : ENNReal.ofReal (q / (q - 1) * (p / q) ^ q⁻¹) =
      (ENNReal.ofReal (q / (q - 1)) ^ q * ENNReal.ofReal (p / q)) ^ q⁻¹ := by
    have hq1 : 0 ≤ q / (q - 1) := div_nonneg hq0.le (by linarith)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqi, ← ENNReal.rpow_mul, mul_inv_cancel₀ hq0.ne',
      ENNReal.rpow_one, ENNReal.ofReal_mul hq1,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hp0.le hq0.le) hqi]
  rw [hrw _ (Measurable.tsum fun i ↦
      (measurable_biSup_le_of_le (hu i)).pow_const q).aemeasurable,
    hrw _ (Measurable.tsum fun i ↦ ((hu i n le_rfl).mono (ℱ.le n)
      le_rfl).pow_const q).aemeasurable,
    hconst, ← ENNReal.mul_rpow_of_nonneg _ _ hqi]
  exact ENNReal.rpow_le_rpow (eLpNorm_tsum_biSup_rpow_le hu hsub hq
    ((one_le_div hq0).2 hqp)) hqi

/-- **Doob's inequality in `Lᵖ(ℓ^q)` for submartingales.** For a countable family of real
submartingales on a σ-finite filtration and `1 < q ≤ p < ∞`, the `Lᵖ` seminorm of the `ℓ^q` norm
of the running maxima up to `n` of the positive parts is at most `q / (q - 1) · (p / q) ^ (1 / q)`
times the `Lᵖ` seminorm of the `ℓ^q` norm of the positive parts at time `n`. For nonnegative
submartingales the positive parts are the submartingales themselves. -/
theorem eLpNorm_tsum_biSup_ofReal_rpow_rpow_inv_le [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {u : κ → ι → Ω → ℝ} (hu : ∀ i, Submartingale (u i) ℱ μ)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, ENNReal.ofReal (u i j ω)) ^ q) ^ q⁻¹)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (q / (q - 1) * (p / q) ^ q⁻¹) *
        eLpNorm (fun ω ↦ (∑' i, ENNReal.ofReal (u i n ω) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_biSup_rpow_rpow_inv_le (u := fun i j ω ↦ ENNReal.ofReal (u i j ω))
    (fun i j _ ↦ ((hu i).stronglyAdapted j).measurable.ennreal_ofReal)
    (fun i _ hj _ hs ↦ (hu i).setLIntegral_ofReal_le hj hs) hq hqp

/-- **Doob's inequality in `Lᵖ(ℓ^q)` for Banach-valued martingales.** For a countable family of
martingales on a cover over a σ-finite filtration and `1 < q ≤ p < ∞`, the `Lᵖ` seminorm of the
`ℓ^q` norm of the running maxima up to `n` of their norms is at most
`q / (q - 1) · (p / q) ^ (1 / q)` times the `Lᵖ` seminorm of the `ℓ^q` norm of their norms at
time `n`. -/
theorem eLpNorm_tsum_biSup_eNorm_rpow_rpow_inv_le [Countable ι] [Countable κ]
    [SigmaFiniteFiltration μ ℱ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : κ → ι → Ω → E} (hf : ∀ i, MartingaleOnCover (f i) ℱ μ)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    eLpNorm (fun ω ↦ (∑' i, (⨆ j ≤ n, ‖f i j ω‖ₑ) ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (q / (q - 1) * (p / q) ^ q⁻¹) *
        eLpNorm (fun ω ↦ (∑' i, ‖f i n ω‖ₑ ^ q) ^ q⁻¹) (ENNReal.ofReal p) μ :=
  eLpNorm_tsum_biSup_rpow_rpow_inv_le (u := fun i j ω ↦ ‖f i j ω‖ₑ)
    (fun i j _ ↦ ((hf i).stronglyAdapted j).eNorm)
    (fun i _ hj _ hs ↦ (hf i).setLIntegral_eNorm_le hj hs) hq hqp

end TauCeti
