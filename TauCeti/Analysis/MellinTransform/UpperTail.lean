/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Beta
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Upper Mellin tails

For a kernel valued in a complex normed space with decay `O(t ^ (-r))`, the upper Mellin integral
with weight `t ^ (z - 1)` is holomorphic on `Re z < r` for any cutoff `a > 0`. It converges
absolutely there if the kernel is locally integrable on `[a, ∞)`.

Integrating a kernel against `t ^ (-(s + 1))` over `(a, ∞)`, `a > 0`, gives a holomorphic function
on `r < re s` when the kernel is `O(t ^ r)` at infinity. This holds even without local
integrability: in that case all the totalized integrals vanish. Absolute convergence and
differentiation under the integral sign require local integrability on the closed ray, including
its boundary point `a`. On `0 < re s`, a measurable kernel bounded by `C` on `(a, ∞)` gives an
absolutely convergent integral over `(a, ∞)` of norm at most `C a ^ (-re s) / re s`.

The proofs cut off kernels below `a` and use `mellin_indicator_Ici` to express the resulting
integrals as Mellin transforms. These upper tails occur in partial summation, in the
fractional-part formula for the Riemann zeta function, and in first-order Euler–Maclaurin
remainders at arbitrary positive cutoffs.

## Motivation and provenance

These upper tails control analytic Abel remainders in Dirichlet-series continuation. One
application motivating the general kernel interface is Matteo Cipollina's
[PNT+ Abel-kernel formalization](https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/e316efa96ec1faa14c06dccf912b7f1bcefb4d2a/PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannZetaAbelKernel.lean).
The bounded-kernel estimate is extracted from the native partial-sum norm estimate in
`TauCeti.NumberTheory.LSeries.SumCoeff`; the proofs use the existing Mellin suppliers.

## Main results

* `TauCeti.differentiableOn_integral_Ioi_cpow_smul_of_isBigO`,
  `TauCeti.differentiableAt_integral_Ioi_cpow_smul_of_isBigO`: holomorphy of vector-valued tails.
* `TauCeti.differentiableAt_integral_Ioc_cpow_smul_of_isBigO`: lower-tail holomorphy by inversion.
* `TauCeti.integrableOn_Ioi_cpow_smul_of_isBigO`,
  `TauCeti.mellinConvergent_indicator_Ioi_of_isBigO`: absolute convergence of the weighted kernel
  and of the Mellin transform of its truncation.
* `TauCeti.differentiableOn_integral_mul_cpow_of_isBigO`: holomorphy from an upper power bound.
* `TauCeti.integrableOn_mul_cpow_of_isBigO` and
  `TauCeti.integrableOn_mul_log_mul_cpow_of_isBigO`: absolute convergence of the upper tail and its
  `log t`-weighted companion with local integrability.
* `TauCeti.hasDerivAt_integral_mul_cpow_of_isBigO`: complex derivative of the upper tail on
  `r < Re s` with local integrability.
* `TauCeti.integrableOn_Ioi_cpow_smul_of_re_le`: integrability of `t ^ s g(t)` on `(a, ∞)` passes to
  every power `t ^ w` with `Re w ≤ Re s`.
* `TauCeti.integrableOn_mul_cpow_of_bound`: absolute convergence for a bounded kernel.
* `TauCeti.norm_integral_mul_cpow_le_of_bound`: the explicit bound for a bounded kernel.
* `TauCeti.integrableOn_ramp_mul_cpow` and `TauCeti.integral_ramp_mul_cpow`: integrability and
  Mellin transform `r ^ (-s) / (s * (s - 1))` of the ramp `y ↦ (y / r - 1) * y ^ (-s - 1)` on
  `(r, ∞)` for `0 < r` and `1 < Re s`.
* `TauCeti.integrableOn_ramp_mul_rpow` and `TauCeti.integral_ramp_mul_rpow`: the same for the real
  ramp `y ↦ (y / r - 1) * y ^ (-σ - 1)` with `1 < σ`.
* `TauCeti.hasMellin_max_one_sub_mul_inv`: the Mellin transform `r ^ (1 - s) / (s * (s - 1))` of
  `y ↦ max (1 - r * y⁻¹) 0` at `1 - s`, for `0 < r` and `1 < Re s`.
-/

public section

open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A cutoff below `a > 0` gives Mellin convergence, log-weighted convergence, and the complex
derivative in its strip. -/
private theorem upperTail_mellin_regular {g : ℝ → E} {r a : ℝ} (ha : 0 < a) {s : ℂ}
    (hg : LocallyIntegrableOn g (Ici a)) (hO : g =O[atTop] fun t ↦ t ^ r)
    (hs : r < s.re) :
    MellinConvergent ((Ici a).indicator g) (-s) ∧
      MellinConvergent (fun t : ℝ ↦ Real.log t • (Ici a).indicator g t) (-s) ∧
      HasDerivAt (mellin ((Ici a).indicator g))
        (mellin (fun t : ℝ ↦ Real.log t • (Ici a).indicator g t) (-s)) (-s) := by
  have hlocal : LocallyIntegrableOn ((Ici a).indicator g) (Ioi 0) :=
    hg.indicator_of_isClosed measurableSet_Ici.nullMeasurableSet
      isOpen_Ioi.isLocallyClosed isClosed_Ici Set.inter_subset_right (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact fun hn ↦ (hn ht).elim)
  have htop : (Ici a).indicator g =O[atTop] fun t ↦ t ^ (-(-r)) := by
    rw [neg_neg]
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop a] with t ht
    exact (Set.indicator_of_mem ht g).symm
  have hbot : (Ici a).indicator g =O[𝓝[>] 0] fun t ↦ t ^ (-((-s).re - 1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    simp only [Set.indicator_of_notMem (Set.notMem_Ici.mpr ht.2) g,
      norm_zero, zero_mul, le_refl]
  have hstrip : (-s).re < -r := by simpa using hs
  exact ⟨mellinConvergent_of_isBigO_rpow hlocal htop hstrip hbot (sub_one_lt (-s).re),
    mellin_hasDerivAt_of_isBigO_rpow hlocal htop hstrip hbot (sub_one_lt (-s).re)⟩

/-- The upper Mellin integral of a kernel that is `O(t ^ (-r))` is holomorphic on
`Re z < r`. If no weight gives convergence, the totalized integral vanishes identically. -/
theorem differentiableOn_integral_Ioi_cpow_smul_of_isBigO {g : ℝ → E} {r a : ℝ} (ha : 0 < a)
    (hO : g =O[atTop] fun t ↦ t ^ (-r)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Set.Ioi a, (t : ℂ) ^ (z - 1) • g t)
      {z | z.re < r} := by
  by_cases hg : LocallyIntegrableOn g (Set.Ici a)
  · intro z hz
    rw [Set.mem_ofPred_eq] at hz
    have hd := (upperTail_mellin_regular ha hg hO (s := -z)
      (by simpa using hz)).2.2
    rw [neg_neg] at hd
    simpa only [funext (mellin_indicator_Ici g ha.le)] using
      hd.differentiableAt.differentiableWithinAt (s := {z | z.re < r})
  · have hzero (z : ℂ) : (∫ t in Set.Ioi a, (t : ℂ) ^ (z - 1) • g t) = 0 := by
      apply integral_undef
      intro hi
      apply hg
      have hi' : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g t) (Set.Ici a) :=
        (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi
      have hm := (mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ici
        (Ici_subset_Ioi.mpr ha)).mpr hi'
      exact (hm.locallyIntegrableOn.mono_set (Ici_subset_Ioi.mpr ha)).congr
        (eqOn_indicator.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ici))
    simp_rw [hzero]
    exact differentiableOn_const 0

/-- Local integrability up to the positive cutoff and decay `O(t ^ (-r))` give absolute
convergence of the upper Mellin integral for `Re z < r`. -/
theorem integrableOn_Ioi_cpow_smul_of_isBigO
    {g : ℝ → E} {r a : ℝ} (ha : 0 < a) (hg : LocallyIntegrableOn g (Set.Ici a))
    (hO : g =O[atTop] fun t ↦ t ^ (-r)) {z : ℂ} (hz : z.re < r) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g t) (Set.Ioi a) := by
  have hconv := (upperTail_mellin_regular ha hg hO (s := -z) (by simpa using hz)).1
  rw [neg_neg] at hconv
  refine (hconv.mono_set (Set.Ioi_subset_Ioi ha.le)).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi
  exact congrArg (_ • ·) (Set.indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le) g)

/-- The upper Mellin integral is complex differentiable at every point with `Re z < r`
when the kernel is `O(t ^ (-r))` at infinity and the cutoff is positive. -/
theorem differentiableAt_integral_Ioi_cpow_smul_of_isBigO {g : ℝ → E} {r a : ℝ} (ha : 0 < a)
    (hO : g =O[atTop] fun t ↦ t ^ (-r)) {z : ℂ} (hz : z.re < r) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∫ t in Ioi a, (t : ℂ) ^ (w - 1) • g t) z :=
  (differentiableOn_integral_Ioi_cpow_smul_of_isBigO ha hO).differentiableAt
    ((isOpen_lt continuous_re continuous_const).mem_nhds hz)

/-- By inversion, a bound `O(t^{-b})` at zero makes the lower Mellin integral holomorphic on
`b < Re z`, including when the totalized integral vanishes identically. -/
theorem differentiableAt_integral_Ioc_cpow_smul_of_isBigO {g : ℝ → E}
    {b : ℝ} (hg0 : g =O[𝓝[>] 0] (· ^ (-b))) {z : ℂ} (hz : b < z.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (w - 1) • g t) z := by
  have h : (fun t : ℝ ↦ g t⁻¹) =O[atTop] (· ^ (-(-b))) := by
    simpa only [Function.comp_def, ← Real.rpow_neg_eq_inv_rpow] using
      hg0.comp_tendsto tendsto_inv_atTop_nhdsGT_zero
  simp_rw [integral_Ioc_cpow_smul_eq_integral_Ioi_comp_inv]
  exact (differentiableAt_integral_Ioi_cpow_smul_of_isBigO one_pos h
    (z := -z) (by simpa using hz)).comp z differentiableAt_id.neg

/-- **DLMF Table 2.5.1, second row.** For a positive cutoff `a`, local integrability on
`[a, ∞)` and decay `O(t ^ (-r))` give Mellin convergence of the truncation on `Re z < r`. -/
theorem mellinConvergent_indicator_Ioi_of_isBigO {f : ℝ → E} {r a : ℝ} (ha : 0 < a)
    (hf : LocallyIntegrableOn f (Ici a)) (hf1 : f =O[atTop] (· ^ (-r))) {z : ℂ} (hz : z.re < r) :
    MellinConvergent ((Ioi a).indicator f) z :=
  (mellinConvergent_indicator_Ioi_iff ha.le).mpr
    (integrableOn_Ioi_cpow_smul_of_isBigO ha hf hf1 hz)

/-- **Holomorphy of an integral against `t ^ (-(s + 1))`.** If `a > 0` and `g` is `O(t ^ r)` at
infinity, then `s ↦ ∫ t in Set.Ioi a, g t * t ^ (-(s + 1))` is complex-differentiable on `r < Re s`.
No local-integrability hypothesis is needed: if it fails, all these Bochner integrals are zero. -/
theorem differentiableOn_integral_mul_cpow_of_isBigO {g : ℝ → ℂ} {r a : ℝ} (ha : 0 < a)
    (hO : g =O[atTop] fun t ↦ t ^ r) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1)))
      {s | r < s.re} := by
  have hd := differentiableOn_integral_Ioi_cpow_smul_of_isBigO (r := -r) ha
    (g := g) (by simpa using hO)
  have hm : MapsTo (fun s : ℂ ↦ -s) {s | r < s.re} {z | z.re < -r} :=
    fun s hs ↦ by
      simp only [Set.mem_ofPred_eq] at hs ⊢
      simpa using hs
  simpa only [Function.comp_def, Pi.neg_apply, id_eq, smul_eq_mul, neg_add', mul_comm] using
    hd.comp differentiableOn_id.neg hm

/-- On `(a, ∞)`, `a > 0`, integrability of `t ^ s g(t)` gives that of `t ^ w g(t)` for
`Re w ≤ Re s`: the factor `t ^ (w - s)` is bounded there by `a ^ (Re w - Re s)`. -/
theorem integrableOn_Ioi_cpow_smul_of_re_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℝ → E} {a : ℝ} (ha : 0 < a) {s w : ℂ} (hws : w.re ≤ s.re)
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • g t) (Ioi a)) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ w • g t) (Ioi a) := by
  refine IntegrableOn.congr_fun (f := fun t : ℝ ↦ (t : ℂ) ^ (w - s) • ((t : ℂ) ^ s • g t)) ?_
    (fun t (ht : a < t) ↦ ?_) measurableSet_Ioi
  · refine hg.bdd_smul (a ^ (w - s).re) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : a < t)
    rw [norm_cpow_eq_rpow_re_of_pos (ha.trans ht)]
    exact Real.rpow_le_rpow_of_nonpos ha ht.le (by simpa using hws)
  · simp only [smul_smul, ← cpow_add _ _ (ofReal_ne_zero.2 (ha.trans ht).ne'), sub_add_cancel]

/-- If `g` is locally integrable on `[a, ∞)`, `a > 0`, and `O(t ^ r)` at infinity, then
`t ↦ g t * t ^ (-(s + 1))` is integrable on `(a, ∞)` for `r < Re s`. -/
theorem integrableOn_mul_cpow_of_isBigO {g : ℝ → ℂ} {r a : ℝ} (ha : 0 < a)
    (hg : LocallyIntegrableOn g (Set.Ici a)) (hO : g =O[atTop] fun t ↦ t ^ r) {s : ℂ}
    (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi a) := by
  simpa only [smul_eq_mul, mul_comm, neg_add'] using
    integrableOn_Ioi_cpow_smul_of_isBigO ha hg (r := -r)
      (by simpa using hO) (z := -s) (by simpa using hs)

/-- If `g` is locally integrable on `[a, ∞)`, `a > 0`, and `O(t ^ r)` at infinity, then
`t ↦ g t * log t * t ^ (-(s + 1))` is integrable on `(a, ∞)` for `r < Re s`. -/
theorem integrableOn_mul_log_mul_cpow_of_isBigO {g : ℝ → ℂ} {r a : ℝ} (ha : 0 < a)
    (hg : LocallyIntegrableOn g (Set.Ici a)) (hO : g =O[atTop] fun t ↦ t ^ r) {s : ℂ}
    (hs : r < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi a) := by
  have hconv := (upperTail_mellin_regular ha hg hO hs).2.1
  refine (hconv.mono_set (Set.Ioi_subset_Ioi ha.le)).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [Set.indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le), Complex.real_smul,
    smul_eq_mul, neg_add']
  ring

/-- **Derivative of an integral against `t ^ (-(s + 1))`.** If `g` is locally integrable on
`[a, ∞)`, `a > 0`, and `O(t ^ r)` at infinity, then on `r < Re s` the complex derivative of
`z ↦ ∫ t in Set.Ioi a, g t * t ^ (-(z + 1))` at `s` is
`-∫ t in Set.Ioi a, g t * log t * t ^ (-(s + 1))`. -/
theorem hasDerivAt_integral_mul_cpow_of_isBigO {g : ℝ → ℂ} {r a : ℝ} (ha : 0 < a)
    (hg : LocallyIntegrableOn g (Set.Ici a)) (hO : g =O[atTop] fun t ↦ t ^ r) {s : ℂ}
    (hs : r < s.re) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(z + 1)))
      (-(∫ t in Set.Ioi a, g t * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))) s := by
  have hd : HasDerivAt (fun z : ℂ ↦ mellin ((Set.Ici a).indicator g) (-z))
      (mellin (fun t : ℝ ↦ Real.log t • (Set.Ici a).indicator g t) (-s) * -1) s :=
    (upperTail_mellin_regular ha hg hO hs).2.2.comp s (hasDerivAt_id s).neg
  have hfun : (fun z : ℂ ↦ mellin ((Set.Ici a).indicator g) (-z)) =
      fun z : ℂ ↦ ∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(z + 1)) := by
    ext z
    simp only [mellin_indicator_Ici _ ha.le, smul_eq_mul, neg_add', mul_comm]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have hind : (fun t : ℝ ↦ Real.log t • (Set.Ici a).indicator g t) =
      (Set.Ici a).indicator fun t : ℝ ↦ Real.log t • g t := by
    ext t
    by_cases ht : t ∈ Set.Ici a <;> simp [ht]
  rw [hind, mellin_indicator_Ici _ ha.le, mul_neg, mul_one]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.real_smul, smul_eq_mul, neg_add']
  ring

/-- The pointwise domination of `g t * t ^ (-(s + 1))` by `C * t ^ (-(re s + 1))` on `(a, ∞)`. -/
private theorem ae_norm_mul_cpow_le_of_bound {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) (s : ℂ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi a), ‖g t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans ht)]
  simp only [neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (hg t ht) (Real.rpow_nonneg (ha.trans ht).le _)

/-- If `g` is measurable with `‖g t‖ ≤ C` on `(a, ∞)`, `a > 0`, then `t ↦ g t * t ^ (-(s + 1))` is
integrable on `(a, ∞)` for `0 < Re s`. -/
theorem integrableOn_mul_cpow_of_bound {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi a)))
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ g t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi a) :=
  Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) ha).const_mul C)
    (hgm.mul (measurable_ofReal.pow_const _).aestronglyMeasurable)
    (ae_norm_mul_cpow_le_of_bound ha hg s)

/-- If `‖g t‖ ≤ C` on `(a, ∞)`, `a > 0`, then
`‖∫ t in Set.Ioi a, g t * t ^ (-(s + 1))‖ ≤ C * a ^ (-s.re) / s.re` on `Re(s) > 0`. -/
theorem norm_integral_mul_cpow_le_of_bound {g : ℝ → ℂ} {C a : ℝ} (ha : 0 < a)
    (hg : ∀ t ∈ Set.Ioi a, ‖g t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi a, g t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * a ^ (-s.re) / s.re := by
  calc
    _ ≤ ∫ t in Set.Ioi a, C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt
        (by linarith : -(s.re + 1) < -1) ha).const_mul C) (ae_norm_mul_cpow_le_of_bound ha hg s)
    _ = C * a ^ (-s.re) / s.re := by
      have hexp : -(s.re + 1) + 1 = -s.re := by ring
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ha, hexp, neg_div_neg_eq,
        mul_div_assoc]

/-- For `0 < r` and `1 < s.re`, the Mellin transform of `y ↦ max (1 - r * y⁻¹) 0` at `1 - s` is
`r ^ (1 - s) / (s * (s - 1))`. -/
theorem hasMellin_max_one_sub_mul_inv {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun y : ℝ ↦ ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ)) (1 - s)
      ((r : ℂ) ^ (1 - s) / (s * (s - 1))) := by
  have hs1 : 0 < (s - 1).re := by simp only [sub_re, one_re]; linarith
  have h1 : HasMellin (fun t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ)) (s - 1)
      (((s - 1) * s)⁻¹) := by
    simpa [ascPochhammer_succ_eval] using hasMellin_max_one_sub_pow_div_factorial 1 le_rfl hs1
  have hconv : MellinConvergent (fun y : ℝ ↦ ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ)) (1 - s) := by
    have hinv : (1 - s) / ((-1 : ℝ) : ℂ) = s - 1 := by push_cast; ring
    simpa only [Real.rpow_neg_one] using
      (MellinConvergent.comp_rpow (f := fun t : ℝ ↦ ((max (1 - r * t) 0 : ℝ) : ℂ))
        (s := 1 - s) (a := -1) (by norm_num)).mpr
        (by rw [hinv]; exact (MellinConvergent.comp_mul_left hr).mpr h1.1)
  refine ⟨hconv, ?_⟩
  rw [mellin_comp_inv (fun t : ℝ ↦ ((max (1 - r * t) 0 : ℝ) : ℂ)), neg_sub,
    mellin_comp_mul_left (fun t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ)) (s - 1) hr, h1.2, smul_eq_mul]
  simp only [neg_sub, div_eq_mul_inv, mul_comm s]

private theorem mul_ramp_mul_cpow_eq {r y : ℝ} (hr : 0 < r) (hy : r < y) (s : ℂ) :
    (y : ℂ) ^ (-s) * ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ) =
      (r : ℂ) * (((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1)) := by
  have hypos : 0 < y := hr.trans hy
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hypos.ne'
  have hmax : max (1 - r * y⁻¹) 0 = 1 - r * y⁻¹ :=
    max_eq_left (sub_nonneg.mpr (by rw [← div_eq_mul_inv]; exact (div_le_one hypos).mpr hy.le))
  rw [hmax, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
  calc (y : ℂ) ^ (-s) * (1 - (r : ℂ) * (y : ℂ)⁻¹)
      = ((y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (-s - 1)) * (1 - (r : ℂ) * (y : ℂ)⁻¹) := by
          rw [← Complex.cpow_add _ _ hyc, show (1 : ℂ) + (-s - 1) = -s by ring]
    _ = (r : ℂ) * (((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1)) := by
          rw [Complex.cpow_one]
          field_simp [Complex.ofReal_ne_zero.mpr hr.ne', hyc]

/-- For `0 < r` and `1 < s.re`, the ramp term `y ↦ (y / r - 1) * y ^ (-s - 1)` is integrable on
`(r, ∞)`. -/
theorem integrableOn_ramp_mul_cpow {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ ((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1)) (Set.Ioi r) := by
  have hm := (hasMellin_max_one_sub_mul_inv hr hs).1
  have h1 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (-s) * ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ))
      (Set.Ioi r) := by
    simpa only [MellinConvergent, smul_eq_mul, show (1 - s) - 1 = -s by ring] using
      hm.mono_set (Set.Ioi_subset_Ioi hr.le)
  refine IntegrableOn.congr_fun (h1.const_mul (r : ℂ)⁻¹) (fun y hy ↦ ?_) measurableSet_Ioi
  rw [mul_ramp_mul_cpow_eq hr hy s, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

/-- For `0 < r` and `1 < s.re`, the Mellin integral of `y ↦ (y / r - 1) * y ^ (-s - 1)` on
`(r, ∞)` equals `r ^ (-s) / (s * (s - 1))`. -/
theorem integral_ramp_mul_cpow {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi r, ((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1) =
      (r : ℂ) ^ (-s) / (s * (s - 1)) := by
  have heq : ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (-s) * ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ) =
      ∫ y in Set.Ioi r, (y : ℂ) ^ (-s) * ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Set.Ioi_subset_Ioi hr.le) (.of_forall fun y hy ↦ ?_)
    have hypos : 0 < y := hy.1
    have hyr : y ≤ r := not_lt.mp hy.2
    have hle : 1 - r * y⁻¹ ≤ 0 :=
      sub_nonpos.mpr (by rw [← div_eq_mul_inv]; exact (one_le_div hypos).mpr hyr)
    simp [max_eq_right hle]
  have hint : ∫ y in Set.Ioi r, (y : ℂ) ^ (-s) * ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ) =
      (r : ℂ) * ∫ y in Set.Ioi r, ((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ mul_ramp_mul_cpow_eq hr hy s
  have hval : ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (-s) * ((max (1 - r * y⁻¹) 0 : ℝ) : ℂ) =
      (r : ℂ) ^ (1 - s) / (s * (s - 1)) := by
    simpa only [mellin, smul_eq_mul, show (1 - s) - 1 = -s by ring] using
      (hasMellin_max_one_sub_mul_inv hr hs).2
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  calc ∫ y in Set.Ioi r, ((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1)
      = (r : ℂ)⁻¹ * ((r : ℂ) * ∫ y in Set.Ioi r, ((y : ℂ) / r - 1) * (y : ℂ) ^ (-s - 1)) := by
          rw [inv_mul_cancel_left₀ hrc]
    _ = (r : ℂ)⁻¹ * ((r : ℂ) ^ (1 - s) / (s * (s - 1))) := by rw [← hint, ← heq, hval]
    _ = (r : ℂ) ^ (-s) / (s * (s - 1)) := by
          rw [sub_eq_neg_add, Complex.cpow_add _ _ hrc, Complex.cpow_one]
          field_simp

/-- For `0 ≤ y`, the complex ramp term at a real exponent `σ` is the cast of the real ramp term. -/
private theorem ramp_mul_cpow_ofReal {r y : ℝ} (hy : 0 ≤ y) (σ : ℝ) :
    ((y : ℂ) / r - 1) * (y : ℂ) ^ (-(σ : ℂ) - 1) = (((y / r - 1) * y ^ (-σ - 1) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hy]
  push_cast
  ring

/-- For `0 < r` and `1 < σ`, the real ramp term `y ↦ (y / r - 1) * y ^ (-σ - 1)` is integrable on
`(r, ∞)`. -/
theorem integrableOn_ramp_mul_rpow {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun y : ℝ ↦ (y / r - 1) * y ^ (-σ - 1)) (Set.Ioi r) := by
  have h := (integrableOn_ramp_mul_cpow hr (s := σ) (by simpa using hσ)).congr_fun
    (fun y hy ↦ ramp_mul_cpow_ofReal (hr.trans hy).le σ) measurableSet_Ioi
  simpa using h.re

/-- For `0 < r` and `1 < σ`, the integral of the real ramp term `y ↦ (y / r - 1) * y ^ (-σ - 1)`
on `(r, ∞)` equals `r ^ (-σ) / (σ * (σ - 1))`. -/
theorem integral_ramp_mul_rpow {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : 1 < σ) :
    ∫ y in Set.Ioi r, (y / r - 1) * y ^ (-σ - 1) = r ^ (-σ) / (σ * (σ - 1)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← setIntegral_congr_fun measurableSet_Ioi
    (fun y hy ↦ ramp_mul_cpow_ofReal (hr.trans hy).le σ),
    integral_ramp_mul_cpow hr (by simpa using hσ), Complex.ofReal_div, Complex.ofReal_cpow hr.le,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

end TauCeti
