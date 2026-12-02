/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Strichartz.Endpoint
public import TauCeti.MeasureTheory.Function.Lp.Const
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.L2Space

/-!
# The endpoint Strichartz estimate fails at the decay rate `σ = 1`

The abstract endpoint theorem of Keel and Tao
(`TauCeti.exists_enorm_integral_adjoint_le_of_endpoint`) concerns bounded operators
`U(t) : H → L²(X, μ)` with the energy bound `‖U(t)‖ ≤ M`, the dispersive estimate
`‖U(s) U(t)* g‖_∞ ≤ A |s - t| ^ (-σ) ‖g‖₁` and a non-endpoint dual Strichartz estimate. For
`σ > 1` it gives the endpoint dual estimate `‖∫ U(t)* F(t) dt‖ ≤ C ‖F‖_{L²_t L^{r'}_x}`,
`1 / r' = (σ + 1) / (2σ)`. At `σ = 1` the endpoint pair is `(q, r) = (2, ∞)`, the excluded triple
`(2, ∞, 1)` of `σ`-admissibility; for the Schrödinger propagator this is the pair `(2, ∞)` in
dimension two. This file shows that the hypothesis `σ > 1` cannot be weakened to `σ ≥ 1`: there
is a family satisfying every other hypothesis with `σ = 1`, `A = M = 1`, for which the endpoint
dual estimate, with `r' = 1`, fails for every constant
(`TauCeti.not_forall_exists_enorm_integral_adjoint_le_of_decay_one`).

## The family

Let `X` be a single point, so that `L²(X)`, `L¹(X)` and `L^∞(X)` are all the line. A family
`U(t) = ⟪e(t), ·⟫` given by vectors `e(t)` of a Hilbert space has `U(s) U(t)* = ⟪e(s), e(t)⟫`, so
the dispersive estimate with `σ = 1` asks `|⟪e(s), e(t)⟫| ≤ A |s - t|⁻¹`, while the endpoint dual
estimate asks `‖∫ G(t) e(t) dt‖ ≤ C ‖G‖_{L²}`. Testing against `G = 1_{[0, N]}`, the latter fails as
soon as the Gram kernel `⟪e(s), e(t)⟫` is not integrable along the diagonal: the borderline decay
`|s - t|⁻¹` leaves a logarithm.

The vectors `e(t) = TauCeti.slowDecayVector t` in `L²(ℝ²)` are
`e(t)(x, y) = √(2 / (1 + y)³)` for `y > 0` and `t ≤ x ≤ t + y`, and `0` elsewhere: a superposition
over `y > 0` of the indicators of the intervals `[t, t + y]`. The intervals for `s` and `t`
overlap in length `(y - |s - t|)⁺`, so
`⟪e(s), e(t)⟫ = ∫_{|s - t|}^∞ 2 (y - |s - t|) / (1 + y)³ dy = (1 + |s - t|)⁻¹`
(`TauCeti.inner_slowDecayVector`). This kernel is bounded by `1` and by `|s - t|⁻¹`, but
`‖∫_0^N e(t) dt‖² = ∫_0^N ∫_0^N (1 + |s - t|)⁻¹ ds dt ≥ (N + 1) log (N + 1) - N`
(`TauCeti.le_norm_setIntegral_slowDecayVector_sq`), which is not `O(N)`.

The family `TauCeti.slowDecayFamily t = ⟪e(t), ·⟫ 1 : L²(ℝ²) → L²(δ)` then has norm `1`
(`TauCeti.norm_slowDecayFamily`), pairings decaying like `|s - t| ^ (-γ)` for every `0 ≤ γ ≤ 1`
(`TauCeti.eLpNorm_slowDecayFamily_apply_adjoint_apply_le`), hence, by the non-endpoint `TT*`
argument `TauCeti.exists_enorm_integral_adjoint_le`, the dual Strichartz estimates at every
non-endpoint pair (`TauCeti.exists_enorm_integral_slowDecayFamily_adjoint_le`), but no endpoint
estimate (`TauCeti.not_exists_enorm_integral_slowDecayFamily_adjoint_le`).

The kernel `(1 + |τ|)⁻¹` is convex and decreasing on `τ ≥ 0`, so by Pólya's criterion it is
positive definite; the vectors above realize it as a superposition of the triangle kernels
`(y - |τ|)⁺`, the autocorrelations of the indicators of intervals of length `y`, which is the
mechanism of that criterion.

The failure of the endpoint estimate for the two-dimensional Schrödinger propagator itself, due to
Montgomery-Smith, is not proved here.

## References

* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3, the remark after Theorem 2.3.
* S. J. Montgomery-Smith, *Time decay for the bounded mean oscillation of solutions of the
  Schrödinger and wave equations*, Duke Math. J. 91 (1998), 393–408.
* G. Pólya, *Remarks on characteristic functions*, Proc. First Berkeley Symp. Math. Statist.
  Probab. (1949), 115–123.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology InnerProductSpace InnerProduct

public section

namespace TauCeti

/-! ### The vectors `e(t)` and their Gram kernel -/

/-- The region `{(x, y) | 0 < y, t ≤ x ≤ t + y}` carrying `e(t)`. -/
private def slowDecayRegion (t : ℝ) : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ t ≤ z.1 ∧ z.1 ≤ t + z.2}

/-- The function `e(t)(x, y) = √(2 / (1 + y)³)` on `slowDecayRegion t`, and `0` elsewhere. -/
private noncomputable def slowDecayProfile (t : ℝ) : ℝ × ℝ → ℝ :=
  (slowDecayRegion t).indicator fun z ↦ √(2 / (1 + z.2) ^ 3)

private theorem mem_slowDecayRegion {t : ℝ} {z : ℝ × ℝ} :
    z ∈ slowDecayRegion t ↔ 0 < z.2 ∧ t ≤ z.1 ∧ z.1 ≤ t + z.2 :=
  Iff.rfl

private theorem measurableSet_slowDecayRegion (t : ℝ) : MeasurableSet (slowDecayRegion t) := by
  simp only [slowDecayRegion, ofPred_and]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.const_add t)))

private theorem measurable_slowDecayProfile (t : ℝ) : Measurable (slowDecayProfile t) :=
  (Measurable.sqrt (measurable_const.div
    ((measurable_const.add measurable_snd).pow_const 3))).indicator
      (measurableSet_slowDecayRegion t)

private theorem slowDecayProfile_nonneg (t : ℝ) (z : ℝ × ℝ) : 0 ≤ slowDecayProfile t z :=
  indicator_nonneg (fun _ _ ↦ sqrt_nonneg _) z

/-- The product `e(s) e(t)` at `(x, y)`: the weight `2 / (1 + y)³` on the overlap of the two
intervals. -/
private theorem slowDecayProfile_mul (s t : ℝ) (z : ℝ × ℝ) :
    slowDecayProfile s z * slowDecayProfile t z =
      (Icc (max s t) (min (s + z.2) (t + z.2))).indicator
        (fun _ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ 2 / (1 + y) ^ 3) z.2) z.1 := by
  obtain ⟨x, y⟩ := z
  dsimp only
  by_cases hy : 0 < y
  · have h : √(2 / (1 + y) ^ 3) * √(2 / (1 + y) ^ 3) = 2 / (1 + y) ^ 3 :=
      mul_self_sqrt (by positivity)
    by_cases hs : s ≤ x ∧ x ≤ s + y <;> by_cases ht : t ≤ x ∧ x ≤ t + y
    · rw [slowDecayProfile, slowDecayProfile,
        indicator_of_mem (mem_slowDecayRegion.mpr ⟨hy, hs⟩),
        indicator_of_mem (mem_slowDecayRegion.mpr ⟨hy, ht⟩),
        indicator_of_mem (show x ∈ Icc (max s t) (min (s + y) (t + y)) from
          ⟨max_le hs.1 ht.1, le_min hs.2 ht.2⟩), indicator_of_mem (mem_Ioi.mpr hy), h]
    all_goals
      rw [indicator_of_notMem (fun hx ↦ by
        simp only [mem_Icc, max_le_iff, le_min_iff] at hx; grind), mul_eq_zero]
      first
        | exact Or.inl (indicator_of_notMem (fun hx ↦ hs (mem_slowDecayRegion.mp hx).2) _)
        | exact Or.inr (indicator_of_notMem (fun hx ↦ ht (mem_slowDecayRegion.mp hx).2) _)
  · rw [slowDecayProfile, indicator_of_notMem (fun hx ↦ hy (mem_slowDecayRegion.mp hx).1),
      zero_mul, indicator_of_notMem (s := Ioi (0 : ℝ)) (fun hx ↦ hy hx)]
    simp

private theorem volume_Icc_max_min (s t y : ℝ) :
    volume (Icc (max s t) (min (s + y) (t + y))) = ENNReal.ofReal (y - |s - t|) := by
  rw [Real.volume_Icc, min_add_add_right]
  congr 1
  linarith [max_sub_min_eq_abs s t, max_sub_min_eq_abs' s t]

private theorem two_mul_sub_div_one_add_pow_three_nonneg {c y : ℝ} (hc : 0 ≤ c) (hy : y ∈ Ioi c) :
    0 ≤ 2 * (y - c) / (1 + y) ^ 3 :=
  div_nonneg (mul_nonneg zero_le_two (by linarith [mem_Ioi.mp hy]))
    (pow_nonneg (by linarith [mem_Ioi.mp hy]) 3)

/-- `∫_c^∞ 2 (y - c) / (1 + y)³ dy = (1 + c)⁻¹` for `c ≥ 0`, with the integrand integrable. -/
private theorem integral_Ioi_two_mul_sub_div_one_add_pow_three {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun y ↦ 2 * (y - c) / (1 + y) ^ 3) (Ioi c) ∧
      ∫ y in Ioi c, 2 * (y - c) / (1 + y) ^ 3 = (1 + c)⁻¹ := by
  -- an antiderivative tending to `0` at infinity
  set G : ℝ → ℝ := fun y ↦ -2 / (1 + y) + (1 + c) / (1 + y) ^ 2
  have hG : ∀ y, 0 ≤ y → HasDerivAt G (2 * (y - c) / (1 + y) ^ 3) y := by
    intro y hy
    have hy' : 0 < 1 + y := by linarith
    have h1 : HasDerivAt (fun y ↦ 1 + y) 1 y := (hasDerivAt_id y).const_add 1
    have := ((hasDerivAt_const y (-2 : ℝ)).div h1 hy'.ne').add
      ((hasDerivAt_const y (1 + c)).div (h1.pow 2) (pow_ne_zero 2 hy'.ne'))
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hcont : ContinuousWithinAt G (Ici c) c := (hG c hc).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Ioi c, HasDerivAt G (2 * (y - c) / (1 + y) ^ 3) y :=
    fun y hy ↦ hG y (hc.trans (le_of_lt hy))
  have hpos : ∀ y ∈ Ioi c, 0 ≤ 2 * (y - c) / (1 + y) ^ 3 := fun _ hy ↦
    two_mul_sub_div_one_add_pow_three_nonneg hc hy
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 + y) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    simpa using (tendsto_const_nhds.div_atTop h1).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp h1))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
  simp only [G]
  field_simp
  ring

/-- The Gram integral `∫ e(s) e(t) = (1 + |s - t|)⁻¹`, as a lower Lebesgue integral. Integrating
first along `x`, the overlap of `[s, s + y]` and `[t, t + y]` has length `(y - |s - t|)⁺`. -/
private theorem lintegral_slowDecayProfile_mul (s t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (slowDecayProfile s z * slowDecayProfile t z) =
      ENNReal.ofReal (1 + |s - t|)⁻¹ := by
  have hc : 0 ≤ |s - t| := abs_nonneg _
  rw [Measure.volume_eq_prod, lintegral_prod_symm
    (fun z ↦ ENNReal.ofReal (slowDecayProfile s z * slowDecayProfile t z))
    ((measurable_slowDecayProfile s).mul
      (measurable_slowDecayProfile t)).ennreal_ofReal.aemeasurable]
  have hsec : ∀ y : ℝ,
      ∫⁻ x, ENNReal.ofReal (slowDecayProfile s (x, y) * slowDecayProfile t (x, y)) =
        (Ioi |s - t|).indicator (fun y ↦ ENNReal.ofReal (2 * (y - |s - t|) / (1 + y) ^ 3)) y := by
    intro y
    simp_rw [slowDecayProfile_mul]
    have : (fun x ↦ ENNReal.ofReal ((Icc (max s t) (min (s + y) (t + y))).indicator
        (fun _ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ 2 / (1 + y) ^ 3) y) x)) =
        (Icc (max s t) (min (s + y) (t + y))).indicator
          (fun _ ↦ ENNReal.ofReal ((Ioi (0 : ℝ)).indicator (fun y ↦ 2 / (1 + y) ^ 3) y)) := by
      ext x
      simp only [indicator]
      split_ifs <;> simp
    rw [this, lintegral_indicator_const measurableSet_Icc, volume_Icc_max_min]
    by_cases hy : |s - t| < y
    · have hy0 : 0 < y := hc.trans_lt hy
      rw [indicator_of_mem (mem_Ioi.mpr hy), indicator_of_mem (mem_Ioi.mpr hy0),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · rw [ENNReal.ofReal_of_nonpos (show y - |s - t| ≤ 0 by linarith), mul_zero,
        indicator_of_notMem (by simpa using hy)]
  simp_rw [hsec]
  obtain ⟨hint, hval⟩ := integral_Ioi_two_mul_sub_div_one_add_pow_three hc
  rw [lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ hy ↦
      two_mul_sub_div_one_add_pow_three_nonneg hc hy)), hval]

private theorem integrable_slowDecayProfile_mul (s t : ℝ) :
    Integrable (fun z ↦ slowDecayProfile s z * slowDecayProfile t z) := by
  refine ⟨((measurable_slowDecayProfile s).mul
    (measurable_slowDecayProfile t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦
    mul_nonneg (slowDecayProfile_nonneg s z) (slowDecayProfile_nonneg t z)),
    lintegral_slowDecayProfile_mul]
  exact ENNReal.ofReal_lt_top

private theorem integral_slowDecayProfile_mul (s t : ℝ) :
    ∫ z, slowDecayProfile s z * slowDecayProfile t z = (1 + |s - t|)⁻¹ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦
    mul_nonneg (slowDecayProfile_nonneg s z) (slowDecayProfile_nonneg t z))
    ((measurable_slowDecayProfile s).mul (measurable_slowDecayProfile t)).aestronglyMeasurable,
    lintegral_slowDecayProfile_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem memLp_slowDecayProfile (t : ℝ) : MemLp (slowDecayProfile t) 2 :=
  (memLp_two_iff_integrable_sq (measurable_slowDecayProfile t).aestronglyMeasurable).mpr
    (by simpa [sq] using integrable_slowDecayProfile_mul t t)

/-- The vector `e(t) ∈ L²(ℝ²)`, `e(t)(x, y) = √(2 / (1 + y)³)` for `y > 0` and `t ≤ x ≤ t + y`,
and `0` elsewhere (`TauCeti.coeFn_slowDecayVector`). Its Gram kernel is
`⟪e(s), e(t)⟫ = (1 + |s - t|)⁻¹` (`TauCeti.inner_slowDecayVector`), which decays like
`|s - t|⁻¹` but is not integrable along the diagonal. -/
noncomputable def slowDecayVector (t : ℝ) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  (memLp_slowDecayProfile t).toLp _

/-- The representative of `e(t)`: `√(2 / (1 + y)³)` on `{(x, y) | 0 < y, t ≤ x ≤ t + y}`. -/
theorem coeFn_slowDecayVector (t : ℝ) :
    (slowDecayVector t : ℝ × ℝ → ℝ) =ᵐ[volume]
      {z : ℝ × ℝ | 0 < z.2 ∧ t ≤ z.1 ∧ z.1 ≤ t + z.2}.indicator fun z ↦ √(2 / (1 + z.2) ^ 3) :=
  (memLp_slowDecayProfile t).coeFn_toLp

/-- **The Gram kernel of `e(t)`**: `⟪e(s), e(t)⟫ = (1 + |s - t|)⁻¹`. -/
@[simp]
theorem inner_slowDecayVector (s t : ℝ) :
    ⟪slowDecayVector s, slowDecayVector t⟫_ℝ = (1 + |s - t|)⁻¹ := by
  rw [L2.inner_def, ← integral_slowDecayProfile_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_slowDecayProfile s).coeFn_toLp,
    (memLp_slowDecayProfile t).coeFn_toLp] with z hs ht
  simp [slowDecayVector, hs, ht, mul_comm]

/-- Each `e(t)` is a unit vector. -/
@[simp]
theorem norm_slowDecayVector (t : ℝ) : ‖slowDecayVector t‖ = 1 := by
  have h : ‖slowDecayVector t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_slowDecayVector]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- `‖e(s) - e(t)‖² = 2 - 2 (1 + |s - t|)⁻¹`. -/
theorem norm_slowDecayVector_sub (s t : ℝ) :
    ‖slowDecayVector s - slowDecayVector t‖ = √(2 - 2 * (1 + |s - t|)⁻¹) := by
  rw [← sqrt_sq (norm_nonneg _), norm_sub_sq_real]
  simp only [norm_slowDecayVector, inner_slowDecayVector]
  ring_nf

/-- `t ↦ e(t)` is continuous in `L²(ℝ²)`, since `‖e(s) - e(t)‖ → 0` as `s → t`. -/
theorem continuous_slowDecayVector : Continuous slowDecayVector := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_slowDecayVector_sub]
  have : Continuous fun s : ℝ ↦ √(2 - 2 * (1 + |s - t|)⁻¹) :=
    (continuous_const.sub (continuous_const.mul ((continuous_const.add
      (continuous_id.sub continuous_const).abs).inv₀ fun s ↦
        (by positivity : (0 : ℝ) < 1 + |s - t|).ne'))).sqrt
  simpa using this.tendsto t

/-- **The Gram kernel is not integrable along the diagonal**:
`‖∫_0^N e(t) dt‖² = ∫_0^N ∫_0^N (1 + |s - t|)⁻¹ ds dt ≥ (N + 1) log (N + 1) - N`, which is not
`O(N)`. -/
theorem le_norm_setIntegral_slowDecayVector_sq {N : ℝ} (hN : 0 ≤ N) :
    (N + 1) * log (N + 1) - N ≤ ‖∫ t in Icc 0 N, slowDecayVector t‖ ^ 2 := by
  have hint : IntegrableOn slowDecayVector (Icc 0 N) :=
    continuous_slowDecayVector.integrableOn_Icc
  set X := ∫ t in Icc 0 N, slowDecayVector t
  have hk : ∀ s, Continuous fun t : ℝ ↦ (1 + |s - t|)⁻¹ := fun s ↦
    (continuous_const.add (continuous_const.sub continuous_id).abs).inv₀ fun t ↦
      (by positivity : (0 : ℝ) < 1 + |s - t|).ne'
  have h1 : ‖X‖ ^ 2 = ∫ s in Icc 0 N, ⟪slowDecayVector s, X⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner hint X]
    exact integral_congr_ae (ae_of_all _ fun s ↦ real_inner_comm _ _)
  have h2 : ∀ s, ⟪slowDecayVector s, X⟫_ℝ = ∫ t in Icc 0 N, (1 + |s - t|)⁻¹ := by
    intro s
    rw [← integral_inner hint]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ inner_slowDecayVector s t
  -- the inner integral is at least its part over `t ≥ s`, which is `log (1 + N - s)`
  have h3 : ∀ s ∈ Icc 0 N, log (1 + N - s) ≤ ∫ t in Icc 0 N, (1 + |s - t|)⁻¹ := by
    intro s hs
    calc log (1 + N - s) = ∫ t in s..N, (t + (1 - s))⁻¹ := by
          rw [intervalIntegral.integral_comp_add_right (fun x ↦ x⁻¹), integral_inv_of_pos
            (by linarith) (by linarith [hs.2])]
          congr 1
          ring
      _ = ∫ t in Icc s N, (1 + |s - t|)⁻¹ := by
          rw [intervalIntegral.integral_of_le hs.2, integral_Icc_eq_integral_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [abs_of_nonpos (by linarith [ht.1])]
          ring_nf
      _ ≤ ∫ t in Icc 0 N, (1 + |s - t|)⁻¹ :=
          setIntegral_mono_set ((hk s).integrableOn_Icc)
            (Eventually.of_forall fun t ↦ by positivity)
            (ae_of_all _ (Icc_subset_Icc_left hs.1))
  calc (N + 1) * log (N + 1) - N = ∫ s in Icc 0 N, log (1 + N - s) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN,
          intervalIntegral.integral_comp_sub_left (fun x ↦ log x), integral_log]
        simp only [sub_zero, add_sub_cancel_right, log_one, mul_zero]
        rw [add_comm 1 N]
        ring
    _ ≤ ∫ s in Icc 0 N, ⟪slowDecayVector s, X⟫_ℝ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun s hs ↦ (h3 s hs).trans (h2 s).ge
        · exact ContinuousOn.integrableOn_Icc fun s hs ↦
            (continuousAt_log (by linarith [hs.2])).comp_continuousWithinAt
              ((continuous_const.sub continuous_id).continuousWithinAt)
        · exact (continuous_slowDecayVector.inner continuous_const).integrableOn_Icc
    _ = ‖X‖ ^ 2 := h1.symm

/-! ### The family `U(t) = ⟪e(t), ·⟫` into a one-point space -/

/-- The operators `U(t) g = ⟪e(t), g⟫ 1` from `L²(ℝ²)` to the `L²` space of a single point, with
`e(t) = TauCeti.slowDecayVector t`. They have norm `1`, and their pairings
`U(s) U(t)* = ⟪e(s), e(t)⟫ = (1 + |s - t|)⁻¹` decay like `|s - t|⁻¹`. -/
noncomputable def slowDecayFamily (t : ℝ) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →L[ℝ] Lp ℝ 2 (Measure.dirac ()) :=
  InnerProductSpace.rankOne ℝ (Lp.const 2 (Measure.dirac ()) (1 : ℝ)) (slowDecayVector t)

@[simp]
theorem slowDecayFamily_apply (t : ℝ) (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    slowDecayFamily t f = ⟪slowDecayVector t, f⟫_ℝ • Lp.const 2 (Measure.dirac ()) (1 : ℝ) := by
  rw [slowDecayFamily, InnerProductSpace.rankOne_apply]

/-- The energy bound: each `U(t)` has norm `1`. -/
@[simp]
theorem norm_slowDecayFamily (t : ℝ) : ‖slowDecayFamily t‖ = 1 := by
  simp [slowDecayFamily]

/-- The adjoint `U(t)* g = g(pt) e(t)`. -/
@[simp]
theorem slowDecayFamily_adjoint_apply (t : ℝ) (g : Lp ℝ 2 (Measure.dirac ())) :
    ((slowDecayFamily t)†) g = (g : Unit → ℝ) () • slowDecayVector t := by
  simp [slowDecayFamily]

/-- The pairings `U(s) U(t)* g = (1 + |s - t|)⁻¹ g`. -/
theorem slowDecayFamily_apply_adjoint_apply (s t : ℝ) (g : Lp ℝ 2 (Measure.dirac ())) :
    slowDecayFamily s (((slowDecayFamily t)†) g) =
      ((g : Unit → ℝ) () * (1 + |s - t|)⁻¹) • Lp.const 2 (Measure.dirac ()) (1 : ℝ) := by
  simp [slowDecayFamily, smul_smul]

/-- `(1 + |τ|)⁻¹ ≤ |τ| ^ (-γ)` for `τ ≠ 0` and `0 ≤ γ ≤ 1`. -/
private theorem ofReal_inv_one_add_abs_le_rpow {τ γ : ℝ} (hτ : τ ≠ 0) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) : ENNReal.ofReal (1 + |τ|)⁻¹ ≤ ‖τ‖ₑ ^ (-γ) := by
  have hpos : 0 < |τ| := abs_pos.mpr hτ
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_neg hpos.le]
  refine inv_anti₀ (rpow_pos_of_pos hpos γ) ?_
  rcases le_total |τ| 1 with h | h
  · linarith [rpow_le_one hpos.le h hγ₀]
  · have := Real.rpow_le_rpow_of_exponent_le h hγ₁
    rw [Real.rpow_one] at this
    linarith

/-- **The dispersive estimate for `U(t)`**: for `s ≠ t` and every `0 ≤ γ ≤ 1`,
`‖U(s) U(t)* g‖_p ≤ |s - t| ^ (-γ) ‖g‖_{p'}`, for all exponents `p, p' ≠ 0`, which all agree on a
point. With `γ = 1`, `p = ∞` and `p' = 1` this is the dispersive estimate with decay rate `σ = 1`
and constant `1`. -/
theorem eLpNorm_slowDecayFamily_apply_adjoint_apply_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {s t : ℝ} (hst : s ≠ t) (g : Lp ℝ 2 (Measure.dirac ())) {p p' : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p' ≠ 0) :
    eLpNorm (slowDecayFamily s (((slowDecayFamily t)†) g)) p (Measure.dirac ()) ≤
      1 * ‖s - t‖ₑ ^ (-γ) * eLpNorm g p' (Measure.dirac ()) := by
  -- on a point both sides are `‖·‖ₑ`, and `U(s) U(t)* g = (1 + |s - t|)⁻¹ g`
  have hpair : ‖slowDecayFamily s (((slowDecayFamily t)†) g)‖ₑ =
      ‖(1 + |s - t|)⁻¹‖ₑ * ‖g‖ₑ := by
    simp [eNorm_smul, mul_comm, Lp.eNorm_def g, eLpNorm_dirac _ _ two_ne_zero]
  rw [Lp.eLpNorm_dirac_eq_eNorm _ hp two_ne_zero, Lp.eLpNorm_dirac_eq_eNorm _ hp' two_ne_zero,
    hpair, one_mul]
  gcongr
  rw [Real.eNorm_of_nonneg (by positivity)]
  exact ofReal_inv_one_add_abs_le_rpow (sub_ne_zero.mpr hst) hγ₀ hγ₁

/-- `t ↦ U(t)* G(t)` is almost everywhere strongly measurable when `G` is. -/
theorem aestronglyMeasurable_slowDecayFamily_adjoint_apply {G : ℝ → Lp ℝ 2 (Measure.dirac ())}
    (hG : AEStronglyMeasurable G) :
    AEStronglyMeasurable fun t ↦ ((slowDecayFamily t)†) (G t) := by
  have h : (fun t ↦ ((slowDecayFamily t)†) (G t)) =
      fun t ↦ ⟪Lp.const 2 (Measure.dirac ()) (1 : ℝ), G t⟫_ℝ • slowDecayVector t := by
    ext1 t
    simp [slowDecayFamily_adjoint_apply]
  rw [h]
  exact ((innerSL ℝ _).continuous.comp_aestronglyMeasurable hG).smul
    continuous_slowDecayVector.aestronglyMeasurable

/-- A time exponent `p` with `1 / 2 < 1 / p < 1` has `1 < p` and conjugate exponent `2 < q`. -/
private theorem one_lt_toNNReal_and_two_lt_conjExponent {p : ℝ≥0∞} (hp₁ : 2⁻¹ < p.toReal⁻¹)
    (hp₂ : p.toReal⁻¹ < 1) : 1 < p.toNNReal ∧ 2 < p.toNNReal.conjExponent := by
  have hp₀ : 1 < p.toNNReal := by
    have hpos : 0 < p.toReal⁻¹ := (by norm_num : (0 : ℝ) < 2⁻¹).trans hp₁
    rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]
    simpa using (inv_lt_inv₀ (inv_pos.mp hpos) one_pos).mp (by simpa using hp₂)
  have hconj := NNReal.HolderConjugate.conjExponent hp₀
  have hq_inv : ((p.toNNReal.conjExponent : ℝ≥0) : ℝ)⁻¹ = 1 - p.toReal⁻¹ := by
    have h' := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hconj.inv_add_inv_eq_one
    push_cast at h'
    linarith
  have hq_pos : (0 : ℝ) < (p.toNNReal.conjExponent : ℝ) := by exact_mod_cast hconj.symm.pos
  have : ((p.toNNReal.conjExponent : ℝ≥0) : ℝ)⁻¹ < 2⁻¹ := by rw [hq_inv]; linarith
  exact ⟨hp₀, by exact_mod_cast (inv_lt_inv₀ hq_pos (by norm_num)).mp this⟩

/-- **The non-endpoint dual Strichartz estimates for `U(t)`.** For every time exponent `1 < p < 2`,
the dual of a non-endpoint pair at the decay rate `σ = 1`, and every exponent `b ≠ 0`, there is
`K` with `‖∫ U(t)* G(t) dt‖ ≤ K ‖G‖_{L^p_t L^b_x}`. This is the non-endpoint `TT*` argument
`TauCeti.exists_enorm_integral_adjoint_le`, with the decay `|s - t| ^ (-2 / q)`,
`1 / p + 1 / q = 1`, of `TauCeti.eLpNorm_slowDecayFamily_apply_adjoint_apply_le`. -/
theorem exists_enorm_integral_slowDecayFamily_adjoint_le {p b : ℝ≥0∞} (hp₁ : 2⁻¹ < p.toReal⁻¹)
    (hp₂ : p.toReal⁻¹ < 1) (hb : b ≠ 0) :
    ∃ K : ℝ≥0, ∀ G : ℝ → Lp ℝ 2 (Measure.dirac ()), AEStronglyMeasurable G →
      ‖∫ t, ((slowDecayFamily t)†) (G t)‖ₑ ≤
        K * eLpNorm (fun t ↦ eLpNorm (G t) b (Measure.dirac ())) p := by
  have hp_top : p ≠ ∞ := by
    rintro rfl
    norm_num at hp₁
  -- the conjugate time exponent `q` of `p`, with `2 < q`
  obtain ⟨hp₀, hq⟩ := one_lt_toNNReal_and_two_lt_conjExponent hp₁ hp₂
  have hconj := NNReal.HolderConjugate.conjExponent hp₀
  have hγ : 2 / (p.toNNReal.conjExponent : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast two_pos.trans hq)]
    exact_mod_cast hq.le
  obtain ⟨C, hC⟩ := exists_enorm_integral_adjoint_le (𝕜 := ℝ)
    (H := Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (E := ℝ) (μ := Measure.dirac ()) (r := 2) (r' := 2)
    hq hconj
  refine ⟨C, fun G hG ↦ ?_⟩
  have h := hC slowDecayFamily 1 (fun s t hst g ↦
    eLpNorm_slowDecayFamily_apply_adjoint_apply_le (by positivity) hγ hst g two_ne_zero
      two_ne_zero) G hG
  rw [ENNReal.one_rpow, mul_one, ENNReal.coe_toNNReal hp_top] at h
  -- on a point every exponent gives the same norm, so `b` may be replaced by `2`
  have hGb : (fun t ↦ eLpNorm (G t) b (Measure.dirac ())) =
      fun t ↦ eLpNorm (G t) 2 (Measure.dirac ()) := by
    ext1 t
    rw [Lp.eLpNorm_dirac_eq_eNorm _ hb two_ne_zero,
      Lp.eLpNorm_dirac_eq_eNorm _ two_ne_zero two_ne_zero]
  rw [hGb]
  exact h

/-- **The endpoint dual estimate fails for `U(t)`**: no constant `C` gives
`‖∫ U(t)* F(t) dt‖ ≤ C ‖F‖_{L²_t L¹_x}` for every integrable `F`. For `F = 1_{[0, N]}` the left
side is `‖∫_0^N e(t) dt‖`, whose square is at least `(N + 1) log (N + 1) - N`
(`TauCeti.le_norm_setIntegral_slowDecayVector_sq`), while the right side is `C √N`. -/
theorem not_exists_enorm_integral_slowDecayFamily_adjoint_le :
    ¬ ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℝ 2 (Measure.dirac ()), Integrable F →
      ‖∫ t, ((slowDecayFamily t)†) (F t)‖ₑ ≤
        C * eLpNorm (fun t ↦ eLpNorm (F t) 1 (Measure.dirac ())) 2 := by
  rintro ⟨C, hC⟩
  set N : ℝ := exp ((C : ℝ) ^ 2 + 2) with hN_def
  have hN : 0 < N := exp_pos _
  set c₁ := Lp.const 2 (Measure.dirac ()) (1 : ℝ)
  have hc₁ : ‖c₁‖ₑ = 1 := by simp [c₁]
  set F : ℝ → Lp ℝ 2 (Measure.dirac ()) := (Icc 0 N).indicator fun _ ↦ c₁
  have hF : Integrable F :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hUF : (fun t ↦ ((slowDecayFamily t)†) (F t)) = (Icc 0 N).indicator slowDecayVector := by
    ext1 t
    by_cases ht : t ∈ Icc 0 N <;> simp [F, c₁, ht, slowDecayFamily_adjoint_apply]
  -- the left side of the estimate for `F` is `‖∫_0^N e‖`
  have hlhs : ‖∫ t, ((slowDecayFamily t)†) (F t)‖ₑ =
      ENNReal.ofReal ‖∫ t in Icc 0 N, slowDecayVector t‖ := by
    rw [hUF, integral_indicator measurableSet_Icc, ofReal_norm]
  -- the right side is `√N`: on a point every `Lᵖ` norm is the norm, and `‖F‖ = 1_{[0, N]}`
  have hrhs : eLpNorm (fun t ↦ eLpNorm (F t) 1 (Measure.dirac ())) 2 = ENNReal.ofReal √N := by
    have hF1 : (fun t ↦ eLpNorm (F t) 1 (Measure.dirac ())) = fun t ↦ ‖F t‖ₑ :=
      funext fun t ↦ Lp.eLpNorm_dirac_eq_eNorm _ one_ne_zero two_ne_zero
    rw [hF1, eLpNorm_eNorm _ hF.aestronglyMeasurable,
      eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
    simp [hc₁, sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hN.le]
  have h : ‖∫ t in Icc 0 N, slowDecayVector t‖ ≤ C * √N := by
    have h := hC F hF
    rwa [hlhs, hrhs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hsq : ‖∫ t in Icc 0 N, slowDecayVector t‖ ^ 2 ≤ (C : ℝ) ^ 2 * N := by
    calc _ ≤ ((C : ℝ) * √N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (C : ℝ) ^ 2 * N := by rw [mul_pow, sq_sqrt hN.le]
  -- against the lower bound `(N + 1) log (N + 1) - N`, with `log (N + 1) > C² + 2`
  have hlow := le_norm_setIntegral_slowDecayVector_sq hN.le
  have hlog : (C : ℝ) ^ 2 + 2 < log (N + 1) := by
    rw [← log_exp ((C : ℝ) ^ 2 + 2)]
    exact log_lt_log (exp_pos _) (by rw [← hN_def]; linarith)
  nlinarith [log_nonneg (show (1 : ℝ) ≤ N + 1 by linarith)]

/-- **The endpoint theorem of Keel and Tao fails at the decay rate `σ = 1`.** This is the negation
of the statement of `TauCeti.exists_enorm_integral_adjoint_le_of_endpoint` with `σ = 1`, for
`H = L²(ℝ²)` and a one-point measure space. There the exponents of that theorem are a dual
non-endpoint pair `(p, b)` with `1 / 2 < 1 / b < 1` and `1 / p = 3 / 2 - 1 / b`, so `1 < p < 2`,
and the dual endpoint exponent `r' = 1`; the statement fails for all such exponents, and more
generally for every `1 < p < 2` and all `b, r' ≠ 0`. The family `TauCeti.slowDecayFamily` satisfies
the energy bound with `M = 1`, the dispersive estimate with `A = 1`, the non-endpoint dual estimate
and the measurability hypothesis, but no endpoint dual estimate. So the hypothesis `1 < σ` of the
endpoint theorem cannot be weakened to `1 ≤ σ`. -/
theorem not_forall_exists_enorm_integral_adjoint_le_of_decay_one {p b r' : ℝ≥0∞}
    (hp₁ : 2⁻¹ < p.toReal⁻¹) (hp₂ : p.toReal⁻¹ < 1) (hb : b ≠ 0) (hr' : r' ≠ 0) :
    ¬ ∀ A M K : ℝ≥0, ∃ C : ℝ≥0, ∀ U : ℝ → Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →L[ℝ]
        Lp ℝ 2 (Measure.dirac ()), (∀ t, ‖U t‖ₑ ≤ M) →
      (∀ s t, s ≠ t → ∀ g : Lp ℝ 2 (Measure.dirac ()),
        eLpNorm (U s (((U t)†) g)) ∞ (Measure.dirac ()) ≤
          A * ‖s - t‖ₑ ^ (-1 : ℝ) * eLpNorm g 1 (Measure.dirac ())) →
      (∀ G : ℝ → Lp ℝ 2 (Measure.dirac ()), AEStronglyMeasurable G →
        Integrable (fun t ↦ ((U t)†) (G t)) →
        ‖∫ t, ((U t)†) (G t)‖ₑ ≤ K * eLpNorm (fun t ↦ eLpNorm (G t) b (Measure.dirac ())) p) →
      (∀ G : ℝ → Lp ℝ 2 (Measure.dirac ()), AEStronglyMeasurable G →
        AEStronglyMeasurable fun t ↦ ((U t)†) (G t)) →
      ∀ F : ℝ → Lp ℝ 2 (Measure.dirac ()), Integrable F →
        ‖∫ t, ((U t)†) (F t)‖ₑ ≤
          C * eLpNorm (fun t ↦ eLpNorm (F t) r' (Measure.dirac ())) 2 := by
  obtain ⟨K, hK⟩ := exists_enorm_integral_slowDecayFamily_adjoint_le hp₁ hp₂ hb
  intro h
  obtain ⟨C, hC⟩ := h 1 1 K
  refine not_exists_enorm_integral_slowDecayFamily_adjoint_le ⟨C, fun F hF ↦ ?_⟩
  -- on a point every exponent gives the same norm, so `r'` may be replaced by `1`
  have hr'F : (fun t ↦ eLpNorm (F t) 1 (Measure.dirac ())) =
      fun t ↦ eLpNorm (F t) r' (Measure.dirac ()) := by
    ext1 t
    rw [Lp.eLpNorm_dirac_eq_eNorm _ one_ne_zero two_ne_zero,
      Lp.eLpNorm_dirac_eq_eNorm _ hr' two_ne_zero]
  rw [hr'F]
  refine hC slowDecayFamily (fun t ↦ ?_) (fun s t hst g ↦ ?_) (fun G hG _ ↦ hK G hG)
    (fun G hG ↦ aestronglyMeasurable_slowDecayFamily_adjoint_apply hG) F hF
  · rw [← ofReal_norm, norm_slowDecayFamily, ENNReal.ofReal_one, ENNReal.coe_one]
  · rw [ENNReal.coe_one]
    exact eLpNorm_slowDecayFamily_apply_adjoint_apply_le zero_le_one le_rfl hst g
      ENNReal.top_ne_zero one_ne_zero

end TauCeti
