/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitesimalArray
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ZeroFree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of sums of independent identically distributed rows

Let `ρ n` be laws on `ℝ`, or on a separable real inner product space, and let `k n → ∞` be integers
such that the sum of `k n` independent draws from `ρ n` converges in distribution to a law `ν`. This
file studies `ν` and the sums of fewer draws through characteristic functions:
`charFun (ρ n) ^ k n → charFun ν`, locally uniformly.

* The characteristic function of `ν` has no zeros. This reduces to `ℝ` by projecting to a line. For
  every `m ≥ 1`, the sums of `⌊k n / m⌋` draws have characteristic functions whose squared moduli
  converge to `‖charFun ν‖ ^ (2 / m)`. By Lévy's continuity theorem the limits are characteristic
  functions, and `TauCeti.charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow` applies.
* So, on `ℝ`, `ν` has a distinguished logarithm `ψ = distLog (charFun ν)`, and the sums of `j n`
  draws with `j n / k n → c` have characteristic functions converging to `exp (c * ψ)`
  (`TauCeti.tendsto_pow_cexp_mul_distLog`).
* On `ℝ`, taking `j n = ⌊k n / m⌋` gives an `m`-th root of `ν` for every `m ≥ 1`, so `ν` is
  infinitely divisible.
* Taking `j n = 1` along each line `s ↦ s • t` gives `charFun (ρ n) → 1`, so the rows are
  infinitesimal, in any finite dimension.

The draws are the coordinates of the product space `Fin (k n) → E` under `Measure.pi`.

## Main results

* `Filter.Eventually.tendstoInDistribution_iid`: the sums converge in distribution to `ν` when they
  have law `ν` for all large `n`.
* `TauCeti.tendstoInDistribution_sum_range_infinitePi_iff`: the sums of `k n` draws converge in
  distribution if and only if the sums of the first `k n` coordinates do, under the infinite product
  of copies of `ρ n`.
* `TauCeti.tendstoInDistribution_iid_iff_tendsto_charFun_pow`: in finite dimension, the sums of
  `k n` draws converge in distribution to `ν` exactly when `charFun (ρ n) ^ k n → charFun ν`
  pointwise.
* `MeasureTheory.TendstoInDistribution.tendstoLocallyUniformly_charFun_pow_of_iid`: the convergence
  of the powers is then locally uniform.
* `MeasureTheory.TendstoInDistribution.charFun_ne_zero_of_iid`: the characteristic function of the
  limit has no zeros.
* `MeasureTheory.TendstoInDistribution.tendsto_charFun_pow_of_iid`: on `ℝ`, the characteristic
  functions of the sums of `j n` draws converge to `exp (c * distLog (charFun ν))` when
  `j n / k n → c`.
* `MeasureTheory.TendstoInDistribution.isInfinitelyDivisible_of_iid`: on `ℝ`, the limit is
  infinitely divisible.
* `MeasureTheory.TendstoInDistribution.isInfinitesimalArray_of_iid`: in finite dimension, the rows
  form an infinitesimal array.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Lemma 7.3, p. 149.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Complex TauCeti

/-- If the sum of `k i` independent draws from `ρ i` eventually has law `ν` along `l`, then these
sums converge in distribution to `ν` along `l`. -/
theorem Filter.Eventually.tendstoInDistribution_iid {ι E : Type*} {l : Filter ι}
    [TopologicalSpace E] [AddCommMonoid E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] {ρ : ι → Measure E} [∀ i, IsProbabilityMeasure (ρ i)] {k : ι → ℕ}
    {ν : Measure E} [IsProbabilityMeasure ν] (h : ∀ᶠ i in l, iidSumLaw (ρ i) (k i) = ν) :
    TendstoInDistribution (fun i (x : Fin (k i) → E) ↦ ∑ j, x j) l id
      (fun i ↦ Measure.pi fun _ ↦ ρ i) ν :=
  (tendstoInDistribution_const (Z := id) (μ' := ν) aemeasurable_id).congr_map
    (fun _ ↦ by fun_prop) aemeasurable_id
    (h.mono fun i hi ↦ by simpa only [Measure.map_id, iidSumLaw_def] using hi.symm) rfl

/-- The sums of the first `k i` coordinates, under the infinite product of copies of `ρ i`, converge
in distribution to `Z` if and only if the sums of all coordinates, under the product of `k i` copies
of `ρ i`, do. The two sums have the same law; the first is the value at time `k i` of the random
walk with steps of law `ρ i`. -/
theorem TauCeti.tendstoInDistribution_sum_range_infinitePi_iff {ι E Ω : Type*} {l : Filter ι}
    [TopologicalSpace E] [AddCommMonoid E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableAdd₂ E] {ρ : ι → Measure E} [∀ i, IsProbabilityMeasure (ρ i)] {k : ι → ℕ}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E} :
    TendstoInDistribution (fun i (x : ℕ → E) ↦ ∑ j ∈ Finset.range (k i), x j) l Z
        (fun i ↦ Measure.infinitePi fun _ ↦ ρ i) P ↔
      TendstoInDistribution (fun i (x : Fin (k i) → E) ↦ ∑ j, x j) l Z
        (fun i ↦ Measure.pi fun _ ↦ ρ i) P := by
  have hlaw (i : ι) : (Measure.infinitePi fun _ ↦ ρ i).map
      (fun x : ℕ → E ↦ ∑ j ∈ Finset.range (k i), x j) =
        (Measure.pi fun _ ↦ ρ i).map fun x : Fin (k i) → E ↦ ∑ j, x j := by
    rw [(hasLaw_sum_range_infinitePi (ρ i) (k i)).map_eq, iidSumLaw_def]
  exact ⟨fun h ↦ h.congr_map (fun _ ↦ by fun_prop) h.aemeasurable_limit (.of_forall hlaw) rfl,
    fun h ↦ h.congr_map (fun _ ↦ by fun_prop) h.aemeasurable_limit
      (.of_forall fun i ↦ (hlaw i).symm) rfl⟩

/-- If `k n → ∞` and the powers `charFun (ρ n) ^ k n` converge pointwise to the characteristic
function of a measure `ν` on `ℝ`, then the latter has no zeros. -/
private theorem charFun_ne_zero_of_tendsto_charFun_pow {ρ : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure ℝ}
    (h : ∀ s, Tendsto (fun n ↦ charFun (ρ n) s ^ k n) atTop (𝓝 (charFun ν s)))
    (hk : Tendsto k atTop atTop) (t : ℝ) : charFun ν t ≠ 0 := by
  refine charFun_ne_zero_of_forall_exists_charFun_eq_norm_rpow (fun m ↦ ?_) t
  have hm : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  have hc : Continuous fun s ↦ ((‖charFun ν s‖ ^ (2 / (m + 1 : ℝ)) : ℝ) : ℂ) :=
    continuous_ofReal.comp
      (continuous_charFun_of_opensMeasurableSpace.norm.rpow_const fun _ ↦ Or.inr (by positivity))
  -- `σ n` is the law of the sum of the first `j n = ⌊k n / (m + 1)⌋` draws
  let j (n : ℕ) : ℕ := ⌊1 / (m + 1 : ℝ) * k n⌋₊
  let σ (n : ℕ) : Measure ℝ := iidSumLaw (ρ n) (j n)
  have hj : Tendsto (fun n ↦ (2 * (j n / k n) : ℝ)) atTop (𝓝 (2 / (m + 1))) := by
    simpa only [mul_one_div, Function.comp_def] using ((tendsto_nat_floor_mul_div_atTop hm).comp
      (tendsto_natCast_atTop_atTop.comp hk)).const_mul 2
  obtain ⟨τ, ⟨hτ, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (μ := fun n ↦ ⟨((σ n).prod (σ n)).map fun p ↦ p.1 - p.2, inferInstance⟩) hc.continuousAt
    fun s ↦ by
      have hs : Tendsto (fun n ↦ ‖charFun (ρ n) s ^ k n‖) atTop (𝓝 ‖charFun ν s‖) :=
        (h s).norm
      refine ((continuous_ofReal.tendsto _).comp
        (hs.rpow hj (Or.inr (by positivity)))).congr' ?_
      filter_upwards [hk.eventually_ne_atTop 0] with n hn
      have hexp : (k n : ℝ) * (2 * (j n / k n)) = (j n * 2 : ℕ) := by
        push_cast
        field_simp
      have hpow : ‖charFun (ρ n) s ^ k n‖ ^ (2 * (j n / k n) : ℝ) =
          ‖charFun (ρ n) s ^ j n‖ ^ 2 := by
        calc ‖charFun (ρ n) s ^ k n‖ ^ (2 * (j n / k n) : ℝ)
            = ‖charFun (ρ n) s‖ ^ ((j n * 2 : ℕ) : ℝ) := by
              rw [norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _), hexp]
          _ = ‖charFun (ρ n) s ^ j n‖ ^ 2 := by rw [Real.rpow_natCast, pow_mul, norm_pow]
      rw [Function.comp_apply, hpow, ProbabilityMeasure.coe_mk, charFun_map_sub_prod, mul_conj,
        normSq_eq_norm_sq, charFun_iidSumLaw]
  exact ⟨τ, fun s ↦ congrFun hτ s⟩

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- If the sums of `k i` independent draws from `ρ i` converge in distribution to `ν`, then the
powers `charFun (ρ i) ^ k i` converge to `charFun ν` locally uniformly. -/
theorem MeasureTheory.TendstoInDistribution.tendstoLocallyUniformly_charFun_pow_of_iid
    [SecondCountableTopology E] {ι : Type*} {l : Filter ι} {ρ : ι → Measure E}
    [∀ i, IsProbabilityMeasure (ρ i)] {k : ι → ℕ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hρ : TendstoInDistribution (fun i (x : Fin (k i) → E) ↦ ∑ j, x j) l id
      (fun i ↦ Measure.pi fun _ ↦ ρ i) ν) :
    TendstoLocallyUniformly (fun i ↦ charFun (ρ i) ^ k i) (charFun ν) l := by
  have h := tendstoLocallyUniformly_charFun hρ.tendsto
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id, ← iidSumLaw_def] at h
  exact h.congr fun i t ↦ by simp

/-- **No zeros.** If the sums of `k n → ∞` independent draws from `ρ n` converge in distribution to
a law `ν` on a separable real inner product space, then the characteristic function of `ν` has no
zeros. -/
theorem MeasureTheory.TendstoInDistribution.charFun_ne_zero_of_iid [SecondCountableTopology E]
    {ρ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure E}
    [IsProbabilityMeasure ν]
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → E) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) (t : E) :
    charFun ν t ≠ 0 := by
  -- project to the line spanned by `t`
  have h := charFun_ne_zero_of_tendsto_charFun_pow (ρ := fun n ↦ (ρ n).map fun x ↦ inner ℝ x t)
    (ν := ν.map fun x ↦ inner ℝ x t) (fun s ↦ ?_) hk 1
  · simpa only [charFun_map_inner, one_smul] using h
  · simpa only [charFun_map_inner, Pi.pow_apply] using
      hρ.tendstoLocallyUniformly_charFun_pow_of_iid.tendsto_at (s • t)

variable [FiniteDimensional ℝ E] {ρ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ρ n)]
  {k : ℕ → ℕ} {ν : Measure E} [IsProbabilityMeasure ν]

/-- **The characteristic function criterion.** The sums of `k n` independent draws from `ρ n`
converge in distribution to `ν` exactly when `charFun (ρ n) ^ k n` converges pointwise to
`charFun ν`. -/
theorem TauCeti.tendstoInDistribution_iid_iff_tendsto_charFun_pow :
    TendstoInDistribution (fun n (x : Fin (k n) → E) ↦ ∑ i, x i) atTop id
        (fun n ↦ Measure.pi fun _ ↦ ρ n) ν ↔
      ∀ t, Tendsto (fun n ↦ charFun (ρ n) t ^ k n) atTop (𝓝 (charFun ν t)) := by
  rw [tendstoInDistribution_iff_tendsto_charFun (fun n ↦ by fun_prop) aemeasurable_id]
  simp only [← iidSumLaw_def, charFun_iidSumLaw, Measure.map_id]

namespace MeasureTheory.TendstoInDistribution

/-- **Infinitesimality.** If the sums of `k n → ∞` independent draws from `ρ n` converge in
distribution to some law on a finite-dimensional real inner product space, then the rows of `k n`
independent draws from `ρ n` form an infinitesimal array: `ρ n {‖x‖ > ε} → 0` for every `ε > 0`. The
hypothesis `k n → ∞` cannot be dropped: a single draw from a fixed law other than `δ₀` converges in
distribution, but its rows are not infinitesimal. -/
theorem isInfinitesimalArray_of_iid
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → E) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) :
    IsInfinitesimalArray (fun n ↦ Measure.pi fun _ : Fin (k n) ↦ ρ n) (fun n i x ↦ x i) := by
  refine (isInfinitesimalArray_iff_charFun fun n i ↦
    (measurable_pi_apply (X := fun _ : Fin (k n) ↦ E) i).aemeasurable).2 fun t ↦ ?_
  have hlim : Tendsto (fun n ↦ charFun (ρ n) t) atTop (𝓝 1) := by
    have hline : TendstoLocallyUniformly (fun n ↦ (fun s : ℝ ↦ charFun (ρ n) (s • t)) ^ k n)
        (fun s ↦ charFun ν (s • t)) atTop :=
      (hρ.tendstoLocallyUniformly_charFun_pow_of_iid.comp (fun s : ℝ ↦ s • t)
        (by fun_prop)).congr fun n s ↦ by simp
    have hc (n : ℕ) : Continuous fun s : ℝ ↦ charFun (ρ n) (s • t) :=
      continuous_charFun_of_opensMeasurableSpace.comp (by fun_prop)
    have hj : Tendsto (fun n ↦ ((1 : ℕ) / k n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hk
    simpa using tendsto_pow_cexp_mul_distLog hc (by simp)
      (fun s ↦ hρ.charFun_ne_zero_of_iid hk (s • t)) hline (hk.eventually_ne_atTop 0) hj 1
  have hmap (n : ℕ) (i : Fin (k n)) :
      (Measure.pi fun _ : Fin (k n) ↦ ρ n).map (fun x ↦ x i) = ρ n :=
    (measurePreserving_eval (fun _ : Fin (k n) ↦ ρ n) i).map_eq
  simp only [hmap]
  refine squeeze_zero (fun n ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    (fun n ↦ Real.iSup_le (fun _ ↦ le_rfl) (norm_nonneg _)) ?_
  simpa using (hlim.const_sub 1).norm

end MeasureTheory.TendstoInDistribution

end InnerProductSpace

section Real

namespace MeasureTheory.TendstoInDistribution

variable {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure ℝ}
  [IsProbabilityMeasure ν]

/-- **Sums of a fraction of the draws.** Let the sums of `k n → ∞` independent draws from `ρ n`
converge in distribution to a law `ν` on `ℝ`. If `j n / k n → c`, then the characteristic function
`charFun (ρ n) ^ j n` of the sum of `j n` independent draws from `ρ n` converges pointwise to
`exp (c * distLog (charFun ν))`. -/
theorem tendsto_charFun_pow_of_iid
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) {j : ℕ → ℕ} {c : ℝ}
    (hj : Tendsto (fun n ↦ (j n / k n : ℝ)) atTop (𝓝 c)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (ρ n) t ^ j n) atTop (𝓝 (cexp (c * distLog (charFun ν) t))) :=
  tendsto_pow_cexp_mul_distLog (fun _ ↦ continuous_charFun_of_opensMeasurableSpace) (by simp)
    (hρ.charFun_ne_zero_of_iid hk) hρ.tendstoLocallyUniformly_charFun_pow_of_iid
    (hk.eventually_ne_atTop 0) hj t

/-- **Infinite divisibility.** If the sums of `k n → ∞` independent draws from `ρ n` converge in
distribution to a law `ν` on `ℝ`, then `ν` is infinitely divisible. An `m`-th root of `ν` is the
limit of the laws of the sums of `⌊k n / m⌋` draws. The hypothesis `k n → ∞` cannot be dropped:
with `k n = 1`, every law `ν` is such a limit. -/
theorem isInfinitelyDivisible_of_iid
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) :
    IsInfinitelyDivisible ν := by
  refine isInfinitelyDivisible_iff.2 ⟨inferInstance, fun m hm ↦ ?_⟩
  have hν : Continuous (charFun ν) := continuous_charFun_of_opensMeasurableSpace
  have hne := hρ.charFun_ne_zero_of_iid hk
  have hχ : Continuous fun t ↦ cexp (((1 / m : ℝ) : ℂ) * distLog (charFun ν) t) :=
    ((continuous_distLog hν (by simp) hne).const_mul _).cexp
  have hj : Tendsto (fun n ↦ (⌊1 / (m : ℝ) * k n⌋₊ / k n : ℝ)) atTop (𝓝 (1 / m)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hk)
  obtain ⟨σ, ⟨hσ, -⟩, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (μ := fun n ↦ ⟨iidSumLaw (ρ n) ⌊1 / (m : ℝ) * k n⌋₊, inferInstance⟩) hχ.continuousAt
    fun t ↦ by simpa using hρ.tendsto_charFun_pow_of_iid hk hj t
  refine ⟨σ, inferInstance, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_iidSumLaw, hσ]
  simpa [div_eq_inv_mul] using cexp_distLog_div_pow hν (by simp) hne hm.ne' t

end MeasureTheory.TendstoInDistribution

end Real
