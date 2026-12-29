/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Order.QuadraticDiscriminant

/-!
# The conditional Cauchy–Schwarz inequality

For square-integrable real functions `u` and `v`, almost everywhere
`E[u v | m]² ≤ E[u² | m] E[v² | m]`. The version for a real function `u` and a function `f` with
values in a Banach space is `‖E[u • f | m]‖² ≤ E[u² | m] E[‖f‖² | m]`. The measure is arbitrary and
`m` need not be a sub-σ-algebra: in the degenerate cases the conditional expectations vanish.

The conditional second moments define a conditional `L²` seminorm `√E[u² | m]`, which satisfies
the triangle inequality almost everywhere: `|√E[u² | m] - √E[w² | m]| ≤ √E[(u - w)² | m]`. It is
square integrable, and when `m` is a sub-σ-algebra on which the measure is σ-finite it has the
same `L²` seminorm as `u`; by the triangle inequality, `u ↦ √E[u² | m]` is `1`-Lipschitz in
`L²`. Along a line `s + t h` the conditional second moment is the quadratic
`E[s² | m] + 2 t E[s h | m] + t² E[h² | m]`, and when `h` vanishes where `s` does its square root
is differentiable at `t = 0` from the right in `L²`, with derivative `E[s h | m] / √E[s² | m]`.

They bound the conditional mean of `f` on a null-measurable set `A` of finite measure by the
conditional probability of `A` and the conditional second moment of `f` on `A`:
`‖E[1_A f | m]‖² ≤ P[A | m] E[1_A ‖f‖² | m]`. This only requires `f` to be square integrable on `A`.
For a finite measure and a globally square-integrable, conditionally centered `f`, that is
`E[f | m] = 0`, an alternative bound in terms of the full conditional second moment of `f` is
`‖E[1_A f | m]‖² ≤ P[A | m] P[Aᶜ | m] E[‖f‖² | m]`.

## Main results

* `MeasureTheory.MemLp.condExp_mul_sq_le`: the inequality for real functions.
* `MeasureTheory.MemLp.condExp_add_smul_sq_ae_eq`: the conditional second moment of `s + t h`
  as a quadratic in `t`.
* `MeasureTheory.MemLp.abs_sqrt_condExp_sq_sub_le`: the conditional Minkowski inequality
  for real functions.
* `MeasureTheory.memLp_sqrt_condExp_sq`, `MeasureTheory.MemLp.eLpNorm_sqrt_condExp_sq`: the
  conditional `L²` seminorm `√E[u² | m]` of `u` is square integrable, with the `L²` seminorm of
  `u`.
* `MeasureTheory.MemLp.eLpNorm_sqrt_condExp_sq_sub_le`: the conditional `L²` seminorm is
  `1`-Lipschitz in `L²`.
* `MeasureTheory.MemLp.ae_condExp_sq_eq_zero_imp`: `E[h² | m]` vanishes where `E[s² | m]` does,
  if `h` vanishes where `s` does.
* `MeasureTheory.MemLp.tendsto_eLpNorm_slope_sqrt_condExp_sq`: the conditional `L²` seminorm is
  differentiable in `L²` along a line.
* `MeasureTheory.MemLp.norm_condExp_smul_sq_le`: the inequality for the product of a real function
  and a Banach-valued function.
* `MeasureTheory.MemLp.norm_condExp_indicator_sq_le`: the inequality on a set.
* `MeasureTheory.MemLp.norm_condExp_indicator_sq_le_mul`: the inequality on a set, for a
  conditionally centered function.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declarations
`condExp_mul_sq_le` and `norm_condExp_smul_sq_le`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.MemLp

variable {Ω F : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Conditional Cauchy–Schwarz inequality** for real functions: for square-integrable `u` and
`v`, `E[u v | m]² ≤ E[u² | m] E[v² | m]` almost everywhere. -/
theorem condExp_mul_sq_le {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    ∀ᵐ ω ∂P, P[u * v | m] ω ^ 2 ≤ P[u ^ 2 | m] ω * P[v ^ 2 | m] ω := by
  have huv : Integrable (u * v) P := hu.integrable_mul hv
  have hu2 : Integrable (u ^ 2) P := hu.integrable_sq
  have hv2 : Integrable (v ^ 2) P := hv.integrable_sq
  -- The conditional expectation of `(q v - u)²` is nonnegative for all rational `q` at once.
  have hq (q : ℚ) : ∀ᵐ ω ∂P,
      0 ≤ P[u ^ 2 | m] ω + 2 * q * -P[u * v | m] ω + q ^ 2 * P[v ^ 2 | m] ω := by
    have h_eq : (fun ω ↦ (q * v ω - u ω) ^ 2)
        = (q * q : ℝ) • v ^ 2 + (-2 * q : ℝ) • (u * v) + u ^ 2 := by
      ext ω
      simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_nonneg : 0 ≤ᵐ[P] P[fun ω ↦ (q * v ω - u ω) ^ 2 | m] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
    rw [h_eq] at h_nonneg
    filter_upwards [h_nonneg,
      condExp_add ((hv2.smul (q * q : ℝ)).add (huv.smul (-2 * q : ℝ))) hu2 m,
      condExp_add (hv2.smul (q * q : ℝ)) (huv.smul (-2 * q : ℝ)) m,
      condExp_smul (μ := P) (q * q : ℝ) (v ^ 2) m,
      condExp_smul (μ := P) (-2 * q : ℝ) (u * v) m] with ω h1 h2 h3 h4 h5
    simp only [h2, h3, h4, h5, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith
  filter_upwards [ae_all_iff.2 hq] with ω hω
  simpa using TauCeti.sq_le_mul_of_forall_rat_nonneg hω

/-- The conditional second moment of `s + t h` is the quadratic
`E[s² | m] + 2 t E[s h | m] + t² E[h² | m]`. -/
theorem condExp_add_smul_sq_ae_eq {s h : Ω → ℝ} (hs : MemLp s 2 P) (hh : MemLp h 2 P)
    (t : ℝ) :
    P[(s + t • h) ^ 2 | m] =ᵐ[P]
      fun z ↦ P[s ^ 2 | m] z + 2 * t * P[s * h | m] z + t ^ 2 * P[h ^ 2 | m] z := by
  have heq : (s + t • h) ^ 2 = s ^ 2 + (2 * t) • (s * h) + (t ^ 2) • h ^ 2 := by
    funext z
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs2 : Integrable (s ^ 2) P := hs.integrable_sq
  have hh2 : Integrable (h ^ 2) P := hh.integrable_sq
  have hsh : Integrable (s * h) P := hs.integrable_mul hh
  rw [heq]
  filter_upwards [condExp_add (hs2.add (hsh.smul (2 * t))) (hh2.smul (t ^ 2)) m,
    condExp_add hs2 (hsh.smul (2 * t)) m, condExp_smul (μ := P) (2 * t) (s * h) m,
    condExp_smul (μ := P) (t ^ 2) (h ^ 2) m] with z h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- **Conditional Minkowski inequality** for real functions: for square-integrable `u` and `w`,
`|√E[u² | m] - √E[w² | m]| ≤ √E[(u - w)² | m]` almost everywhere. -/
theorem abs_sqrt_condExp_sq_sub_le {u w : Ω → ℝ} (hu : MemLp u 2 P) (hw : MemLp w 2 P) :
    ∀ᵐ ω ∂P, |√(P[u ^ 2 | m] ω) - √(P[w ^ 2 | m] ω)| ≤ √(P[(u - w) ^ 2 | m] ω) := by
  have hv : MemLp (u - w) 2 P := hu.sub hw
  -- `u² = w² + 2 w (u - w) + (u - w)²`, and the cross term is controlled by Cauchy–Schwarz
  have hq := hw.condExp_add_smul_sq_ae_eq (m := m) hv 1
  rw [one_smul, add_sub_cancel] at hq
  filter_upwards [condExp_mul_sq_le (m := m) hw hv, hq,
    condExp_nonneg (μ := P) (m := m) (f := w ^ 2) (ae_of_all _ fun ω ↦ sq_nonneg (w ω)),
    condExp_nonneg (μ := P) (m := m) (f := (u - w) ^ 2)
      (ae_of_all _ fun ω ↦ sq_nonneg ((u - w) ω))]
    with ω hcs h1 hw0 hv0
  simp only [Pi.zero_apply] at hw0 hv0
  rw [h1, mul_one, one_pow, one_mul]
  -- with `a = E[w²]`, `b = E[w (u - w)]`, `c = E[(u - w)²]` and `b² ≤ a c`, the quadratic
  -- `a + 2 b + c` lies between `(√a - √c)²` and `(√a + √c)²`
  set a := P[w ^ 2 | m] ω
  set b := P[w * (u - w) | m] ω
  set c := P[(u - w) ^ 2 | m] ω
  have hab : |b| ≤ √a * √c := by
    rw [← Real.sqrt_mul hw0]
    exact Real.abs_le_sqrt hcs
  have hsa := Real.sq_sqrt hw0
  have hsc := Real.sq_sqrt hv0
  have hle : √(a + 2 * b + c) ≤ √a + √c := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ √a + √c)] using
      Real.sqrt_le_sqrt (by nlinarith [le_abs_self b] : a + 2 * b + c ≤ (√a + √c) ^ 2)
  have hge : |√a - √c| ≤ √(a + 2 * b + c) := by
    simpa [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (by nlinarith [neg_abs_le b] : (√a - √c) ^ 2 ≤ a + 2 * b + c)
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · linarith [le_abs_self (√a - √c)]

/-- The conditional `L²` seminorm `√E[u² | m]` is square integrable, for every real function `u`
and every sub-σ-algebra `m`. -/
theorem _root_.MeasureTheory.memLp_sqrt_condExp_sq (u : Ω → ℝ) :
    MemLp (fun ω ↦ √(P[u ^ 2 | m] ω)) 2 P := by
  by_cases hm : m ≤ mΩ
  swap
  · simp [condExp_of_not_le hm]
  have hmeas : AEStronglyMeasurable (fun ω ↦ √(P[u ^ 2 | m] ω)) P :=
    (Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_condExp.mono hm)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2
    ((integrable_condExp (m := m) (f := u ^ 2)).congr ?_)
  filter_upwards [condExp_nonneg (μ := P) (m := m) (f := u ^ 2)
    (ae_of_all _ fun ω ↦ sq_nonneg (u ω))] with ω hω
  exact (Real.sq_sqrt hω).symm

/-- The conditional `L²` seminorm `√E[u² | m]` of a square-integrable `u` has the `L²` seminorm
of `u`, for a sub-σ-algebra `m` on which the measure is σ-finite. -/
theorem eLpNorm_sqrt_condExp_sq (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {u : Ω → ℝ}
    (hu : MemLp u 2 P) : eLpNorm (fun ω ↦ √(P[u ^ 2 | m] ω)) 2 P = eLpNorm u 2 P := by
  rw [(memLp_sqrt_condExp_sq (m := m) u).eLpNorm_two_eq_ofReal_sqrt_integral,
    hu.eLpNorm_two_eq_ofReal_sqrt_integral]
  congr 2
  calc ∫ ω, ‖√(P[u ^ 2 | m] ω)‖ ^ 2 ∂P = ∫ ω, P[u ^ 2 | m] ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_nonneg (μ := P) (m := m) (f := u ^ 2)
          (ae_of_all _ fun ω ↦ sq_nonneg (u ω))] with ω hω
        simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by simpa using hω)]
    _ = ∫ ω, (u ^ 2) ω ∂P := integral_condExp hm
    _ = ∫ ω, ‖u ω‖ ^ 2 ∂P := by simp

/-- The conditional `L²` seminorm is `1`-Lipschitz in `L²`: for square-integrable `u` and `w`, the
`L²` seminorm of `√E[u² | m] - √E[w² | m]` is at most that of `u - w`. -/
theorem eLpNorm_sqrt_condExp_sq_sub_le {u w : Ω → ℝ} (hu : MemLp u 2 P) (hw : MemLp w 2 P) :
    eLpNorm (fun ω ↦ √(P[u ^ 2 | m] ω) - √(P[w ^ 2 | m] ω)) 2 P ≤ eLpNorm (u - w) 2 P := by
  by_cases hm : m ≤ mΩ
  swap
  · simp [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (P.trim hm)
  swap
  · simp [condExp_of_not_sigmaFinite hm hσ]
  rw [← (hu.sub hw).eLpNorm_sqrt_condExp_sq hm]
  refine eLpNorm_mono_ae ((memLp_sqrt_condExp_sq u).aestronglyMeasurable.sub
    (memLp_sqrt_condExp_sq w).aestronglyMeasurable) ?_
  filter_upwards [hu.abs_sqrt_condExp_sq_sub_le (m := m) hw] with ω hω
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hω

/-- If `h` vanishes almost everywhere where `s` does, then `E[h² | m]` vanishes almost everywhere
where `E[s² | m]` does. -/
theorem ae_condExp_sq_eq_zero_imp {s h : Ω → ℝ} (hs : MemLp s 2 P)
    (hsh : ∀ᵐ z ∂P, s z = 0 → h z = 0) :
    ∀ᵐ z ∂P, P[s ^ 2 | m] z = 0 → P[h ^ 2 | m] z = 0 := by
  by_cases hm : m ≤ mΩ
  swap
  · exact ae_of_all _ fun z _ ↦ by simp [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (P.trim hm)
  swap
  · exact ae_of_all _ fun z _ ↦ by simp [condExp_of_not_sigmaFinite hm hσ]
  have hN : MeasurableSet[m] {z | P[s ^ 2 | m] z = 0} :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hpos := hs.integrable_sq.ae_pos_imp_condExp_pos hm
    (ae_of_all _ fun z ↦ sq_nonneg (s z))
  have hh0 : h ^ 2 =ᵐ[P.restrict {z | P[s ^ 2 | m] z = 0}] 0 := by
    rw [EventuallyEq, ae_restrict_iff' (hm _ hN)]
    filter_upwards [hpos, hsh] with z hz hz' hAz
    have hs0 : s z = 0 := by
      by_contra hne
      exact (hz (by positivity)).ne' hAz
    simp [hz' hs0]
  exact ae_imp_of_ae_restrict (condExp_ae_eq_restrict_zero hN hh0)

/-- For `a ≥ 0` with `b ^ 2 ≤ a c`, a value `x` within `t √c` of `√a` has difference quotient
`t⁻¹ (x - √a)` within `2 √c` of `b / √a`. -/
private theorem abs_inv_mul_sub_sqrt_sub_div_le {a b c t x : ℝ} (ha : 0 ≤ a)
    (hb : b ^ 2 ≤ a * c) (ht : 0 < t) (hx : |x - √a| ≤ t * √c) :
    |t⁻¹ * (x - √a) - b / √a| ≤ 2 * √c := by
  have h1 : |t⁻¹ * (x - √a)| ≤ √c := by
    rw [abs_mul, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht]
    exact hx
  have h2 : |b / √a| ≤ √c := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · rw [abs_div, abs_of_pos (Real.sqrt_pos.2 ha'), div_le_iff₀ (Real.sqrt_pos.2 ha'),
        mul_comm, ← Real.sqrt_mul ha]
      exact Real.abs_le_sqrt hb
  calc _ ≤ |t⁻¹ * (x - √a)| + |b / √a| := abs_sub _ _
    _ ≤ √c + √c := add_le_add h1 h2
    _ = 2 * √c := by ring

/-- For `a ≥ 0` with `b ^ 2 ≤ a c` and `c = 0` when `a = 0`, the difference quotients of
`t ↦ √(a + 2 t b + t² c)` at `0` converge to `b / √a` from the right. -/
private theorem tendsto_slope_sqrt_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : b ^ 2 ≤ a * c)
    (hac : a = 0 → c = 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (√(a + 2 * t * b + t ^ 2 * c) - √a)) (𝓝[>] 0)
      (𝓝 (b / √a)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl := hac rfl
    obtain rfl : b = 0 := by nlinarith [sq_nonneg b]
    simp
  · have h1 : HasDerivAt (fun t : ℝ ↦ a + 2 * t * b) (2 * b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const b).const_add a
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
    have hd : HasDerivAt (fun t : ℝ ↦ a + 2 * t * b + t ^ 2 * c) (2 * b) 0 := by
      convert h1.add h2 using 1
      simp
    have hs := (hd.sqrt (by simpa using ha'.ne')).tendsto_slope_zero_right
    convert hs using 2 with t
    · simp [smul_eq_mul]
    · simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      field_simp

/-- **Differentiability of the conditional `L²` seminorm along a line.** For square-integrable
`s` and `h`, with `h` vanishing where `s` does, the difference quotients at `0` of
`t ↦ √E[(s + t h)² | m]` converge in `L²(P)` from the right to `E[s h | m] / √E[s² | m]`. -/
theorem tendsto_eLpNorm_slope_sqrt_condExp_sq {s h : Ω → ℝ} (hs : MemLp s 2 P)
    (hh : MemLp h 2 P) (hsh : ∀ᵐ z ∂P, s z = 0 → h z = 0) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun z ↦ t⁻¹ * (√(P[(s + t • h) ^ 2 | m] z) -
      √(P[s ^ 2 | m] z)) - P[s * h | m] z / √(P[s ^ 2 | m] z)) 2 P) (𝓝[>] 0) (𝓝 0) := by
  -- for each `t`, the conditional second moment is a.e. the quadratic `A + 2 t B + t² C`
  suffices H : Tendsto (fun t : ℝ ↦ eLpNorm (fun z ↦ t⁻¹ * (√(P[s ^ 2 | m] z +
      2 * t * P[s * h | m] z + t ^ 2 * P[h ^ 2 | m] z) - √(P[s ^ 2 | m] z)) -
      P[s * h | m] z / √(P[s ^ 2 | m] z)) 2 P) (𝓝[>] 0) (𝓝 0) by
    refine H.congr fun t ↦ eLpNorm_congr_ae ?_
    filter_upwards [hs.condExp_add_smul_sq_ae_eq (m := m) hh t] with z hz
    rw [hz]
  by_cases hm : m ≤ mΩ
  swap
  · simp [condExp_of_not_le hm]
  have hmeas : ∀ F : Ω → ℝ, Measurable (P[F | m]) := fun F ↦
    (stronglyMeasurable_condExp.mono hm).measurable
  have hA0 := condExp_nonneg (μ := P) (m := m) (f := s ^ 2) (ae_of_all _ fun z ↦ sq_nonneg (s z))
  have hC0 := condExp_nonneg (μ := P) (m := m) (f := h ^ 2) (ae_of_all _ fun z ↦ sq_nonneg (h z))
  have hCS := hs.condExp_mul_sq_le (m := m) hh
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := fun z ↦ P[s * h | m] z / √(P[s ^ 2 | m] z))
    ENNReal.ofNat_ne_top (Eventually.of_forall fun t ↦ ?_) (memLp_sqrt_condExp_sq (m := m) h)
    (C := 2) ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := exact hmeas _))
  · -- domination: by the conditional Minkowski inequality, the quadratic is within `t √C` of `√A`
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hth : s + t • h - s = t • h := by abel
    have hsm : (t • h) ^ 2 = (t ^ 2) • h ^ 2 := by
      funext z
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
      ring
    filter_upwards [hA0, hCS, hs.condExp_add_smul_sq_ae_eq (m := m) hh t,
      condExp_smul (μ := P) (t ^ 2) (h ^ 2) m,
      (hs.add (hh.const_smul t)).abs_sqrt_condExp_sq_sub_le (m := m) hs, hC0]
      with z hAz hBz hqz hsmz hz hCz
    rw [hqz, hth, hsm, hsmz, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le] at hz
    have := ENNReal.ofReal_le_ofReal (abs_inv_mul_sub_sqrt_sub_div_le hAz hBz ht hz)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← Real.eNorm_eq_ofReal_abs,
      ← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)] at this
    exact_mod_cast this
  · -- pointwise convergence, using `E[h² | m] = 0` where `E[s² | m] = 0`
    filter_upwards [hA0, hCS, hs.ae_condExp_sq_eq_zero_imp hsh] with z hAz hBz hACz
    exact tendsto_slope_sqrt_quadratic hAz hBz hACz

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Ω → F} {A : Set Ω}

/-- **Conditional Cauchy–Schwarz inequality** for the product of a real function `u` and a function
`f` with values in a Banach space, both square integrable:
`‖E[u • f | m]‖² ≤ E[u² | m] E[‖f‖² | m]` almost everywhere. -/
theorem norm_condExp_smul_sq_le {u : Ω → ℝ} (hu : MemLp u 2 P) (hf : MemLp f 2 P) :
    ∀ᵐ ω ∂P, ‖P[u • f | m] ω‖ ^ 2 ≤ P[u ^ 2 | m] ω * P[fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  have h_norm : (fun ω ↦ ‖(u • f) ω‖) = (fun ω ↦ ‖u ω‖) * fun ω ↦ ‖f ω‖ := by
    ext ω
    simp [norm_smul]
  have h_sq : (fun ω ↦ ‖u ω‖) ^ 2 = u ^ 2 := by
    ext ω
    simp
  filter_upwards [norm_condExp_le (μ := P) (m := m) (u • f), hu.norm.condExp_mul_sq_le hf.norm]
    with ω h1 h2
  rw [h_norm] at h1
  rw [h_sq] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **Conditional Cauchy–Schwarz inequality on a set**: for a null-measurable set `A` of finite
measure and a function `f` which is square integrable on `A`,
`‖E[1_A f | m]‖² ≤ P[A | m] E[1_A ‖f‖² | m]` almost everywhere. -/
theorem norm_condExp_indicator_sq_le (hf : MemLp f 2 (P.restrict A)) (hA : NullMeasurableSet A P)
    (hPA : P A ≠ ∞) :
    ∀ᵐ ω ∂P, ‖P[A.indicator f | m] ω‖ ^ 2 ≤
      P[A.indicator (1 : Ω → ℝ) | m] ω * P[A.indicator fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  have hA1 : MemLp (A.indicator (1 : Ω → ℝ)) 2 P := memLp_indicator_const 2 hA 1 (.inr hPA)
  have h := hA1.norm_condExp_smul_sq_le (m := m) ((memLp_indicator_iff_restrict hA).2 hf)
  have h1 : A.indicator (1 : Ω → ℝ) • A.indicator f = A.indicator f := funext fun ω ↦ by
    simpa [indicator_indicator] using
      (indicator_smul_apply_left A (1 : Ω → ℝ) (A.indicator f) ω).symm
  have h2 : A.indicator (1 : Ω → ℝ) ^ 2 = A.indicator 1 := by
    rw [sq, ← inter_indicator_one, inter_self]
  have h3 : (fun ω ↦ ‖A.indicator f ω‖ ^ 2) = A.indicator fun ω ↦ ‖f ω‖ ^ 2 :=
    (indicator_comp_of_zero (g := fun x : F ↦ ‖x‖ ^ 2) (by simp)).symm
  rwa [h1, h2, h3] at h

/-- **Conditional Cauchy–Schwarz inequality on a set, for a centered function**: for a finite
measure, a square-integrable `f` with `E[f | m] = 0` and a null-measurable set `A`,
`‖E[1_A f | m]‖² ≤ P[A | m] P[Aᶜ | m] E[‖f‖² | m]` almost everywhere. -/
theorem norm_condExp_indicator_sq_le_mul [IsFiniteMeasure P] (hf : MemLp f 2 P)
    (hf_cond : P[f | m] =ᵐ[P] 0) (hA : NullMeasurableSet A P) :
    ∀ᵐ ω ∂P, ‖P[A.indicator f | m] ω‖ ^ 2 ≤ P[A.indicator (1 : Ω → ℝ) | m] ω *
      P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω * P[fun ω ↦ ‖f ω‖ ^ 2 | m] ω := by
  by_cases hm : m ≤ mΩ
  swap; · simp [condExp_of_not_le hm]
  have hfi : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := hf.integrable_norm_pow two_ne_zero
  have h_add := condExp_add (μ := P) (hfi.indicator₀ hA) (hfi.indicator₀ hA.compl) m
  have h_add2 := condExp_add (μ := P) (hf2.indicator₀ hA) (hf2.indicator₀ hA.compl) m
  rw [indicator_self_add_compl] at h_add h_add2
  filter_upwards [(hf.restrict A).norm_condExp_indicator_sq_le (m := m) hA (measure_ne_top P A),
    (hf.restrict Aᶜ).norm_condExp_indicator_sq_le (m := m) hA.compl (measure_ne_top P Aᶜ),
    h_add, h_add2, hf_cond, TauCeti.condExp_indicator_one_add_compl hm hA,
    condExp_nonneg (μ := P) (m := m) (ae_of_all _ (indicator_nonneg (s := A) fun ω _ ↦
      zero_le_one (α := ℝ))),
    condExp_nonneg (μ := P) (m := m) (ae_of_all _ (indicator_nonneg (s := Aᶜ) fun ω _ ↦
      zero_le_one (α := ℝ)))] with ω h1 h2 h3 h4 h5 h6 ha hb
  -- `E[1_{Aᶜ} f | m] = - E[1_A f | m]`, so both bounds hold for `E[1_A f | m]`.
  rw [h5, Pi.add_apply, Pi.zero_apply, eq_comm, add_comm] at h3
  rw [eq_neg_of_add_eq_zero_left h3, norm_neg] at h2
  rw [h4, Pi.add_apply]
  set x := ‖P[A.indicator f | m] ω‖ ^ 2
  calc x = P[Aᶜ.indicator (1 : Ω → ℝ) | m] ω * x + P[A.indicator (1 : Ω → ℝ) | m] ω * x := by
        rw [← add_mul, add_comm, h6, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hb) (mul_le_mul_of_nonneg_left h2 ha)
    _ = _ := by ring

end MeasureTheory.MemLp
