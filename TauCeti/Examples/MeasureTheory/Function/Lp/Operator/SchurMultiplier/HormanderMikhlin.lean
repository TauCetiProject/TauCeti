/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.HormanderMikhlin.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Examples: Hörmander–Mikhlin–Schur norms

These examples compute the norm `TauCeti.hmsNorm` of some symbols.

* On the real line, where the order is `σ = 1`, the Toeplitz symbol `sign (x - y)` of the
  triangular projection has norm `2`: its derivatives vanish off the diagonal
  (`TauCeti.Examples.HormanderMikhlin.hmsNorm_sign`).
* The smooth symbol `φ (x - y)` with `φ ξ = ξ / √(1 + ξ²)` has norm `2 + 4 / (3 √3)`
  (`TauCeti.Examples.HormanderMikhlin.hmsNorm_smoothSign`), and so has `φ (t (x - y))` for every
  `t ≠ 0` (`TauCeti.Examples.HormanderMikhlin.hmsNorm_smoothSign_mul`).
* The symbol `sin ⟪u, x⟫`, `u ≠ 0`, has infinite norm
  (`TauCeti.Examples.HormanderMikhlin.hmsNorm_sin_inner`), while its Schur multiplier has norm at
  most `1` on every Schatten class
  (`TauCeti.Examples.HormanderMikhlin.schurMultiplierNorm_sin_inner_le_one`): finiteness of the
  norm is not necessary for boundedness on `S_p`.
* The smooth symbol `x` on `ℝ × ℝ` has infinite norm and is not essentially bounded, so it defines
  no Schur multiplier (`TauCeti.Examples.HormanderMikhlin.hmsNorm_fst`,
  `TauCeti.Examples.HormanderMikhlin.not_memLp_top_fst`).
-/

public section

open MeasureTheory MeasureTheory.Lp Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.Examples.HormanderMikhlin

/-! ### The sign -/

private theorem eventuallyEq_sign {ξ : ℝ} (hξ : ξ ≠ 0) :
    Real.sign =ᶠ[𝓝 ξ] fun _ ↦ Real.sign ξ := by
  rcases hξ.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with x hx
    rw [Real.sign_of_neg hx, Real.sign_of_neg h]
  · filter_upwards [Ioi_mem_nhds h] with x hx
    rw [Real.sign_of_pos hx, Real.sign_of_pos h]

/-- **Check: the sign.** On the real line `|||sign (x - y)||| = 2`. -/
theorem hmsNorm_sign : hmsNorm (fun q : ℝ × ℝ ↦ Real.sign (q.1 - q.2)) = 2 := by
  have hC : ContDiffOn ℝ 1 Real.sign {0}ᶜ := fun ξ hξ ↦
    (contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_sign hξ)).contDiffWithinAt
  have h₀ : ⨆ (ξ : ℝ) (_ : ξ ≠ 0), ‖Real.sign ξ‖ₑ = 1 := by
    refine le_antisymm (iSup₂_le fun ξ hξ ↦ ?_) (le_iSup₂_of_le 1 one_ne_zero (by simp))
    rcases Real.sign_apply_eq_of_ne_zero ξ hξ with h | h <;> simp [h]
  have h₁ : ⨆ (ξ : ℝ) (_ : ξ ≠ 0), ‖ξ‖ₑ * ‖deriv Real.sign ξ‖ₑ = 0 := by
    simp only [ENNReal.iSup_eq_zero]
    intro ξ hξ
    rw [(eventuallyEq_sign hξ).deriv_eq, deriv_const, eNorm_zero, mul_zero]
  rw [hmsNorm_toeplitz_real hC, h₀, h₁, add_zero, mul_one]

/-! ### A smooth approximation of the sign -/

/-- The function `φ ξ = ξ / √(1 + ξ²)`, a smooth increasing function with limits `±1` at `±∞`. -/
noncomputable def smoothSign (ξ : ℝ) : ℝ := ξ / √(1 + ξ ^ 2)

theorem smoothSign_def (ξ : ℝ) : smoothSign ξ = ξ / √(1 + ξ ^ 2) := (rfl)

/-- `φ' ξ = 1 / √(1 + ξ²)³`. -/
theorem hasDerivAt_smoothSign (ξ : ℝ) : HasDerivAt smoothSign (1 / √(1 + ξ ^ 2) ^ 3) ξ := by
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hs : 0 < √(1 + ξ ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 + ξ ^ 2) (2 * ξ) ξ := by
    simpa using (hasDerivAt_pow 2 ξ).const_add 1
  have h := (hasDerivAt_id ξ).div (h1.sqrt hpos.ne') hs.ne'
  refine h.congr_deriv ?_
  have hsq : √(1 + ξ ^ 2) ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt hpos.le
  simp only [id]
  field_simp
  linear_combination hsq

/-- The function `φ` is smooth. -/
theorem contDiff_smoothSign {n : WithTop ℕ∞} : ContDiff ℝ n smoothSign := by
  have hpos (ξ : ℝ) : 1 + ξ ^ 2 ≠ 0 := by positivity
  exact contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt hpos)
    fun ξ ↦ (Real.sqrt_pos.2 (by positivity)).ne'

private theorem iSup_eNorm_smoothSign : ⨆ (ξ : ℝ) (_ : ξ ≠ 0), ‖smoothSign ξ‖ₑ = 1 := by
  refine le_antisymm (iSup₂_le fun ξ _ ↦ ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [smoothSign_def, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      div_le_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.abs_le_sqrt (by linarith)
  -- `|φ ξ| → 1` as `ξ → ∞`
  have hlim : Tendsto smoothSign atTop (𝓝 1) := by
    have h1 : Tendsto (fun ξ : ℝ ↦ (√(1 + (ξ ^ 2)⁻¹))⁻¹) atTop (𝓝 1) := by
      have h := ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_add
        1).sqrt.inv₀ (by simp)
      simpa using h
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    have h2 : 1 + (ξ ^ 2)⁻¹ = (1 + ξ ^ 2) / ξ ^ 2 := by field_simp; ring
    rw [h2, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hξ.le, inv_div, smoothSign_def]
  have hlim' : Tendsto (fun ξ ↦ ‖smoothSign ξ‖ₑ) atTop (𝓝 1) := by
    simpa using hlim.eNorm
  obtain ⟨ξ, hξ, hξ₀⟩ := ((hlim'.eventually_const_lt hc).and (eventually_gt_atTop 0)).exists
  exact hξ.trans_le (le_iSup₂_of_le ξ hξ₀.ne' le_rfl)

/-- The function `|ξ| φ' ξ = |ξ| (1 + ξ²)^{-3/2}` is at most `2 / (3 √3)`. -/
private theorem abs_mul_deriv_smoothSign_le (ξ : ℝ) :
    |ξ| * (1 / √(1 + ξ ^ 2) ^ 3) ≤ 2 / (3 * √3) := by
  have hsq : √(1 + ξ ^ 2) ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt (by positivity)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h6 : (√(1 + ξ ^ 2) ^ 3) ^ 2 = (1 + ξ ^ 2) ^ 3 := by rw [pow_right_comm, hsq]
  rw [mul_pow, mul_pow, mul_pow, h6, sq_abs, Real.sq_sqrt (by norm_num)]
  nlinarith [mul_nonneg (sq_nonneg (2 * ξ ^ 2 - 1)) (by positivity : (0 : ℝ) ≤ ξ ^ 2 + 4)]

private theorem iSup_eNorm_mul_deriv_smoothSign :
    ⨆ (ξ : ℝ) (_ : ξ ≠ 0), ‖ξ‖ₑ * ‖deriv smoothSign ξ‖ₑ = ENNReal.ofReal (2 / (3 * √3)) := by
  have h (ξ : ℝ) : ‖ξ‖ₑ * ‖deriv smoothSign ξ‖ₑ =
      ENNReal.ofReal (|ξ| * (1 / √(1 + ξ ^ 2) ^ 3)) := by
    rw [(hasDerivAt_smoothSign ξ).deriv, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / √(1 + ξ ^ 2) ^ 3)]
  simp only [h]
  refine le_antisymm (iSup₂_le fun ξ _ ↦
    ENNReal.ofReal_le_ofReal (abs_mul_deriv_smoothSign_le ξ)) ?_
  -- the maximum is attained at `ξ = 1 / √2`
  have h2 : (0 : ℝ) < √2 := by positivity
  refine le_iSup₂_of_le (√2)⁻¹ (inv_ne_zero h2.ne') (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h3 : 1 + (√2)⁻¹ ^ 2 = 3 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h3, abs_of_pos (inv_pos.2 h2), Real.sqrt_div (by norm_num)]
  field_simp
  linear_combination 2 * h3' - 3 * h2'

/-- **Check: a smooth approximation of the sign.** `|||φ (x - y)||| = 2 + 4 / (3 √3)` for
`φ ξ = ξ / √(1 + ξ²)`: the terms of order `0` and `1` are `2` and `4 / (3 √3)`. -/
theorem hmsNorm_smoothSign :
    hmsNorm (fun q : ℝ × ℝ ↦ smoothSign (q.1 - q.2)) = ENNReal.ofReal (2 + 4 / (3 * √3)) := by
  rw [hmsNorm_toeplitz_real contDiff_smoothSign.contDiffOn, iSup_eNorm_smoothSign,
    iSup_eNorm_mul_deriv_smoothSign, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- **Check: dilation.** `|||φ (t (x - y))||| = 2 + 4 / (3 √3)` for every `t ≠ 0`. -/
theorem hmsNorm_smoothSign_mul {t : ℝ} (ht : t ≠ 0) :
    hmsNorm (fun q : ℝ × ℝ ↦ smoothSign (t * (q.1 - q.2))) =
      ENNReal.ofReal (2 + 4 / (3 * √3)) := by
  rw [← hmsNorm_smoothSign,
    ← hmsNorm_comp_smul_add ht 0 (fun q : ℝ × ℝ ↦ smoothSign (q.1 - q.2))]
  simp [mul_sub]

/-! ### The condition is not necessary -/

section Sin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Check: `sin ⟪u, x⟫` has infinite norm** for `u ≠ 0`. -/
theorem hmsNorm_sin_inner {u : E} (hu : u ≠ 0) :
    hmsNorm (fun q : E × E ↦ Real.sin ⟪u, q.1⟫_ℝ) = ∞ := by
  have hd : HasFDerivAt (fun x : E ↦ Real.sin ⟪u, x⟫_ℝ)
      (Real.cos ⟪u, (0 : E)⟫_ℝ • innerSL ℝ u) 0 :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt (0 : E) (innerSL ℝ u).hasFDerivAt
  refine hmsNorm_comp_fst_eq_top (f := fun x : E ↦ Real.sin ⟪u, x⟫_ℝ) (x₀ := 0)
    (Real.contDiff_sin.comp (contDiff_const.inner ℝ contDiff_id)).contDiffAt ?_
  rw [hd.fderiv, inner_zero_right, Real.cos_zero, one_smul]
  intro h
  have hz := DFunLike.congr_fun h u
  simp [hu] at hz

/-- The class of `x ↦ sin ⟪u, x⟫` in `L^∞(E)`. -/
theorem memLp_top_sin_inner (u : E) : MemLp (fun x : E ↦ Real.sin ⟪u, x⟫_ℝ) ∞ volume :=
  memLp_top_of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ Real.abs_sin_le_one _)

/-- The symbol `(x, y) ↦ sin ⟪u, x⟫` is in `L^∞(E × E)`. -/
theorem memLp_top_sin_inner_fst (u : E) :
    MemLp (fun q : E × E ↦ Real.sin ⟪u, q.1⟫_ℝ) ∞ ((volume : Measure E).prod volume) :=
  memLp_top_of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ Real.abs_sin_le_one _)

/-- **Check: the Schur multiplier of `sin ⟪u, x⟫` is bounded on every `S_p`**, with norm at most
`1`: it is multiplication on the left by a function bounded by `1`. -/
theorem schurMultiplierNorm_sin_inner_le_one (u : E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    schurMultiplierNorm p ((memLp_top_sin_inner_fst u).toLp) ≤ 1 := by
  have h1 : MemLp (fun _ : E ↦ (1 : ℝ)) ∞ volume := memLp_top_const 1
  have hM : (memLp_top_sin_inner_fst u).toLp =
      prodMul ((memLp_top_sin_inner u).toLp) (h1.toLp) := by
    refine Lp.ext ?_
    filter_upwards [(memLp_top_sin_inner_fst u).coeFn_toLp,
      coeFn_prodMul ((memLp_top_sin_inner u).toLp) (h1.toLp),
      Measure.quasiMeasurePreserving_fst.ae (memLp_top_sin_inner u).coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae h1.coeFn_toLp] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_one]
  have hb {f : E → ℝ} (hf : MemLp f ∞ volume) (h : ∀ x, ‖f x‖ ≤ 1) : ‖hf.toLp‖ₑ ≤ 1 := by
    rw [Lp.eNorm_toLp]
    simpa using
      eLpNorm_le_of_ae_bound (p := ∞) (μ := volume) hf.aestronglyMeasurable (ae_of_all _ h)
  rw [hM]
  refine (schurMultiplierNorm_prodMul_le _ _).trans ?_
  exact (mul_le_mul' (hb _ fun _ ↦ Real.abs_sin_le_one _) (hb h1 fun _ ↦ by simp)).trans_eq
    (one_mul 1)

end Sin

/-! ### An unbounded smooth symbol -/

/-- **Check: the symbol `x` has infinite norm.** -/
theorem hmsNorm_fst : hmsNorm (fun q : ℝ × ℝ ↦ q.1) = ∞ :=
  hmsNorm_comp_fst_eq_top (f := fun x : ℝ ↦ x) (x₀ := 0) contDiffAt_id (by
    rw [fderiv_fun_id]
    exact fun h ↦ one_ne_zero (DFunLike.congr_fun h (1 : ℝ)))

/-- **Check: the symbol `x` is not essentially bounded**, so it defines no Schur multiplier. -/
theorem not_memLp_top_fst :
    ¬ MemLp (fun q : ℝ × ℝ ↦ q.1) ∞ ((volume : Measure ℝ).prod volume) := by
  intro h
  rw [memLp_exponent_top measurable_fst.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] at h
  set c := essSup (fun q : ℝ × ℝ ↦ ‖q.1‖ₑ) ((volume : Measure ℝ).prod volume)
  -- the essential supremum dominates the continuous function `|x|` at every point
  have hle (x : ℝ) : ‖x‖ₑ ≤ c := by
    have hc : Continuous fun q : ℝ × ℝ ↦ ‖q.1‖ₑ := continuous_fst.eNorm
    exact le_essSup_of_lowerSemicontinuousAt (x := (x, (0 : ℝ)))
      hc.continuousAt.lowerSemicontinuousAt
      (by simp only [Measure.support_eq_univ, mem_univ])
  have h1 := ENNReal.toReal_mono h.ne (hle (c.toReal + 1))
  rw [toReal_eNorm, Real.norm_of_nonneg (by positivity)] at h1
  linarith

end TauCeti.Examples.HormanderMikhlin
