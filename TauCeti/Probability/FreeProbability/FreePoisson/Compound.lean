/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.FreePoisson.Law
public import TauCeti.Probability.FreeProbability.Law.PoissonLimit
import TauCeti.Combinatorics.NoncrossingPartition.Norm
import TauCeti.LinearAlgebra.Matrix.Hankel.Hamburger
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Moments.Bounded

/-!
# Compound free Poisson laws

For a rate `r ≥ 0` and a compactly supported probability measure `ν` on `ℝ`, the *compound free
Poisson law* `π_{r, ν}` (`TauCeti.Probability.compoundFreePoisson`) is the compactly supported
probability measure on `ℝ` whose free cumulants are

`κ_n(π_{r, ν}) = r ∫ xⁿ dν` for `n ≥ 1`.

It is the free analogue of the compound Poisson law with rate `r` and jump law `ν`. For
`ν = δ_c` it is the free Poisson law `π_{r, c}`, and for `r = 1` it is `MP₁ ⊠ ν`.

The law exists for every rate. It is the weak limit of the free convolution powers
`((1 - r / N) δ₀ + (r / N) ν)^{⊞N}`: the moments of these powers converge to
`m_n = ∑_{π ∈ NC(n)} ∏_{B ∈ π} r ∫ x^{|B|} dν` (the limit theorem
`TauCeti.Probability.tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul`). The limit
sequence `m` inherits a positive semidefinite Hankel matrix, so by Hamburger's theorem some measure
has these moments (`TauCeti.exists_represents_of_tendsto`). If `ν` is
carried by `[-K, K]`, then `|m_n| ≤ (4 max(1, r) K)ⁿ`, so by Markov's inequality this measure is
carried by a compact interval, and its free cumulants are read off from the moment–cumulant
formula.

Since free cumulants determine compactly supported laws and linearize free additive convolution,
the compound free Poisson laws with a common jump law form a semigroup in the rate,
`π_{r, ν} ⊞ π_{r', ν} = π_{r + r', ν}`, and dilating the jumps dilates the law.

## Main definitions

* `TauCeti.Probability.compoundFreePoisson r ν`: the compound free Poisson law of rate `r` and jump
  law `ν`.

## Main results

* `TauCeti.Probability.isProbabilityMeasure_compoundFreePoisson`,
  `TauCeti.Probability.isCompact_support_compoundFreePoisson`: `π_{r, ν}` is a compactly supported
  probability measure.
* `MeasureTheory.Measure.freeCumulant_compoundFreePoisson`: `κ_n(π_{r, ν}) = r ∫ xⁿ dν` for
  `n ≥ 1`, and `MeasureTheory.Measure.eq_compoundFreePoisson_iff_freeCumulant`: these cumulants
  characterize `π_{r, ν}` among compactly supported probability measures.
* `TauCeti.Probability.integral_pow_compoundFreePoisson`: the moments of `π_{r, ν}`.
* `TauCeti.Probability.tendsto_freeConvPow_compoundFreePoisson`: `μ_N^{⊞N} → π_{r, ν}` weakly
  when `N ∫ xᵏ dμ_N → r ∫ xᵏ dν` for every `k ≥ 1`, as for `μ_N = (1 - r / N) δ₀ + (r / N) ν`.
* `MeasureTheory.Measure.compoundFreePoisson_dirac`: `π_{r, δ_c} = π_{r, c}`.
* `MeasureTheory.Measure.compoundFreePoisson_freeConv_compoundFreePoisson`,
  `MeasureTheory.Measure.freeConvPow_compoundFreePoisson`: the semigroup law in the rate.
* `MeasureTheory.Measure.map_compoundFreePoisson_const_mul`: dilating `π_{r, ν}` by `c` gives
  `π_{r, ν ∘ (c ·)⁻¹}`.
* `MeasureTheory.Measure.marchenkoPastur_one_freeMulConv`: `MP₁ ⊠ ν = π_{1, ν}`.

## Implementation notes

`compoundFreePoisson r ν` is chosen among the compactly supported probability measures with the
prescribed free cumulants; such a measure is unique (`ext_of_forall_freeCumulant_eq`). If there is
none, which can only happen when `ν` is not a compactly supported probability measure, the
definition gives `0`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 12, for the
  free compound Poisson law as a limit of free convolution powers, and Theorem 13.1 for the limit
  theorem for sums of free, identically distributed elements.
* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Theorem 1.12, for
  Hamburger's theorem.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-! ### Existence -/

/-- The Bernoulli-type law `(1 - t) δ₀ + t ν`, for `0 ≤ t ≤ 1`, is a compactly supported
probability measure with the moments `t ∫ xᵏ dν` for `k ≥ 1`. -/
private theorem bernoulli_spec {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • Measure.dirac (0 : ℝ) + ENNReal.ofReal t • ν) ∧
      IsCompact (ENNReal.ofReal (1 - t) • Measure.dirac (0 : ℝ) + ENNReal.ofReal t • ν).support ∧
      ∀ k, k ≠ 0 → ∫ x, x ^ k ∂(ENNReal.ofReal (1 - t) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal t • ν) = t * ∫ x, x ^ k ∂ν := by
  have h := ((represents_dirac 0).smul (ENNReal.ofReal_ne_top (r := 1 - t))).add
    ((represents_of_isCompact_support hν).smul (ENNReal.ofReal_ne_top (r := t)))
  simp only [ENNReal.toReal_ofReal (sub_nonneg.2 ht₁), ENNReal.toReal_ofReal ht₀] at h
  refine ⟨h.isProbabilityMeasure (by simp), ?_, fun k hk => ?_⟩
  · -- The law is carried by the compact set `{0} ∪ supp ν`.
    refine ((isCompact_singleton (x := (0 : ℝ))).union hν).of_isClosed_subset
      Measure.isClosed_support ?_
    rw [Measure.support_add]
    refine Set.union_subset_union (Measure.support_subset_of_isClosed isClosed_singleton ?_)
      (Measure.support_subset_of_isClosed Measure.isClosed_support ?_)
    · rw [mem_ae_iff]
      simp
    · rw [mem_ae_iff, smul_apply, Measure.measure_compl_support, smul_zero]
  · simpa [zero_pow hk] using h.integral_pow k

/-- **Existence of the compound free Poisson law.** For a compactly supported probability measure
`ν` and `r ≥ 0`, some compactly supported probability measure has the free cumulants
`κ_n = r ∫ xⁿ dν`, `n ≥ 1`. -/
private theorem exists_freeCumulant_eq_mul_integral_pow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      ∀ n, n ≠ 0 → μ.freeCumulant n = r * ∫ x, x ^ n ∂ν := by
  set c : ℕ → ℝ := fun k => r * ∫ x, x ^ k ∂ν with hc
  set m : ℕ → ℝ := fun n =>
    ∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, c #B with hm
  -- The moments of the free convolution powers of `(1 - t_N) δ₀ + t_N ν`, `t_N = min (r / N) 1`,
  -- converge to `m`, so `m` is a moment sequence.
  set t : ℕ → ℝ := fun N => min (r / N) 1
  have ht₀ (N : ℕ) : 0 ≤ t N := le_min (by positivity) zero_le_one
  choose hP hK hmom using fun N => bernoulli_spec hν (ht₀ N) (min_le_right _ 1)
  have hm0 : m 0 = 1 := by
    simp only [hm]
    rw [Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 (by simp), prod_empty]
  obtain ⟨ρ, hρ⟩ := exists_represents_of_tendsto
    (fun N => have := Measure.isProbabilityMeasure_freeConvPow (hK N) N
      represents_of_isCompact_support (Measure.isCompact_support_freeConvPow _ N))
    (tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul hK fun k hk =>
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop ⌈(r : ℝ)⌉₊, eventually_ne_atTop 0] with N hN hN0
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
        have htN : t N = r / N := min_eq_left
          ((div_le_one (by positivity)).2 ((Nat.le_ceil _).trans (by exact_mod_cast hN)))
        rw [hmom N k hk, htN, hc]
        field_simp) :
      ∀ n, Tendsto _ atTop (𝓝 (m n)))
  have := hρ.isProbabilityMeasure hm0
  -- The jumps are bounded by some `K ≥ 0`, so `|m n| ≤ (4 max(1, r) K) ^ n`, and `ρ` is carried
  -- by `[-R, R]` for `R = 4 max(1, r) K`.
  obtain ⟨K, hK0, hνK⟩ : ∃ K, 0 ≤ K ∧ ∀ᵐ x ∂ν, |x| ≤ K := by
    obtain ⟨K, hKs⟩ := hν.isBounded.subset_closedBall 0
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    filter_upwards [Measure.support_mem_ae] with x hx
    simpa using (mem_closedBall_zero_iff.1 (hKs hx)).trans (le_max_left K 0)
  have hck (k : ℕ) (hk : k ≠ 0) : ‖c k‖ ≤ (max 1 (r : ℝ) * K) ^ k := by
    simp only [hc, Real.norm_eq_abs, abs_mul, NNReal.abs_eq, mul_pow]
    exact mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hk))
      (abs_integral_pow_le hνK k) (abs_nonneg _) (by positivity)
  have hbound (n : ℕ) : |m n| ≤ (4 * (max 1 (r : ℝ) * K)) ^ n :=
    (Real.norm_eq_abs (m n)).symm.trans_le (NoncrossingPartition.norm_sum_prod_le hck n)
  have hρR := hρ.ae_abs_le (C := 1) (by positivity) fun n =>
    (le_abs_self _).trans ((hbound _).trans_eq (one_mul _).symm)
  exact ⟨ρ, this, isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc (hρR.mono fun x hx => abs_le.1 hx)),
    fun n hn => (ρ.freeCumulant_eq_of_forall_integral_pow_eq_sum_prod
      (fun n _ => hρ.integral_pow n) hn)⟩

/-! ### The compound free Poisson law -/

open Classical in
/-- The **compound free Poisson law** `π_{r, ν}` of rate `r ≥ 0` and jump law `ν`: the compactly
supported probability measure on `ℝ` with the free cumulants `κ_n = r ∫ xⁿ dν` for `n ≥ 1`. It
exists and is unique when `ν` is a compactly supported probability measure
(`MeasureTheory.Measure.eq_compoundFreePoisson_iff_freeCumulant`); otherwise, if no such measure
exists, `compoundFreePoisson r ν = 0`. -/
def compoundFreePoisson (r : ℝ≥0) (ν : Measure ℝ) : Measure ℝ :=
  if h : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      ∀ n, n ≠ 0 → μ.freeCumulant n = r * ∫ x, x ^ n ∂ν then
    h.choose
  else 0

/-- The defining properties of `compoundFreePoisson r ν`, whenever some compactly supported
probability measure has the free cumulants `r ∫ xⁿ dν`. -/
private theorem compoundFreePoisson_spec_of_exists {r : ℝ≥0} {ν : Measure ℝ}
    (h : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      ∀ n, n ≠ 0 → μ.freeCumulant n = r * ∫ x, x ^ n ∂ν) :
    IsProbabilityMeasure (compoundFreePoisson r ν) ∧ IsCompact (compoundFreePoisson r ν).support ∧
      ∀ n, n ≠ 0 → (compoundFreePoisson r ν).freeCumulant n = r * ∫ x, x ^ n ∂ν := by
  rw [compoundFreePoisson, dite_eq_left h]
  exact h.choose_spec

/-- The defining properties of `compoundFreePoisson r ν` for a compactly supported probability
measure `ν`. -/
private theorem compoundFreePoisson_spec {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) :
    IsProbabilityMeasure (compoundFreePoisson r ν) ∧ IsCompact (compoundFreePoisson r ν).support ∧
      ∀ n, n ≠ 0 → (compoundFreePoisson r ν).freeCumulant n = r * ∫ x, x ^ n ∂ν :=
  compoundFreePoisson_spec_of_exists (exists_freeCumulant_eq_mul_integral_pow hν r)

/-- The compound free Poisson law of a compactly supported probability measure is a probability
measure. -/
theorem isProbabilityMeasure_compoundFreePoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) : IsProbabilityMeasure (compoundFreePoisson r ν) :=
  (compoundFreePoisson_spec hν r).1

/-- The compound free Poisson law has compact support. -/
theorem isCompact_support_compoundFreePoisson (r : ℝ≥0) (ν : Measure ℝ) :
    IsCompact (compoundFreePoisson r ν).support := by
  rw [compoundFreePoisson]
  split_ifs with h
  · exact h.choose_spec.2.1
  · simp

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti TauCeti.Probability

/-- The free cumulants of the compound free Poisson law are `κ_n(π_{r, ν}) = r ∫ xⁿ dν` for
`n ≥ 1`. -/
theorem freeCumulant_compoundFreePoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) {n : ℕ} (hn : n ≠ 0) :
    (compoundFreePoisson r ν).freeCumulant n = r * ∫ x, x ^ n ∂ν :=
  (compoundFreePoisson_spec hν r).2.2 n hn

/-- **Free cumulants determine the compound free Poisson law.** A compactly supported probability
measure is `π_{r, ν}` if and only if its free cumulants are `κ_n = r ∫ xⁿ dν` for every
`n ≥ 1`. -/
theorem eq_compoundFreePoisson_iff_freeCumulant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsCompact μ.support) (r : ℝ≥0) (ν : Measure ℝ) :
    μ = compoundFreePoisson r ν ↔ ∀ n, n ≠ 0 → μ.freeCumulant n = r * ∫ x, x ^ n ∂ν := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- `compoundFreePoisson r ν` is not the junk value `0`, so it has the defining cumulants.
    by_cases hex : ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
        ∀ n, n ≠ 0 → μ.freeCumulant n = r * ∫ x, x ^ n ∂ν
    · exact h ▸ (compoundFreePoisson_spec_of_exists hex).2.2
    · rw [compoundFreePoisson, dite_eq_right hex] at h
      exact absurd h (IsProbabilityMeasure.ne_zero μ)
  · obtain ⟨_, hc, hκ⟩ := compoundFreePoisson_spec_of_exists ⟨μ, ‹_›, hμ, h⟩
    exact ext_of_forall_freeCumulant_eq hμ hc fun n hn => by rw [h n hn, hκ n hn]

/-- With a point mass as jump law, the compound free Poisson law is the free Poisson law:
`π_{r, δ_c} = π_{r, c}`. -/
@[simp]
theorem compoundFreePoisson_dirac (r : ℝ≥0) (c : ℝ) :
    compoundFreePoisson r (dirac c) = freePoisson r c := by
  refine ((eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_freePoisson r c) r _).2
    fun n hn => ?_).symm
  rw [freeCumulant_freePoisson r c hn, integral_dirac]

/-- At rate `0` the compound free Poisson law is the point mass at `0`, whatever the jump law. -/
@[simp]
theorem compoundFreePoisson_zero (ν : Measure ℝ) : compoundFreePoisson 0 ν = dirac 0 := by
  refine ((eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_dirac 0) 0 ν).2
    fun n hn => ?_).symm
  simp [freeCumulant_dirac 0 hn]

/-- **Compound free Poisson laws form a semigroup under free convolution.** For a common jump law
`ν`, `π_{r, ν} ⊞ π_{r', ν} = π_{r + r', ν}`. -/
theorem compoundFreePoisson_freeConv_compoundFreePoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r r' : ℝ≥0) :
    (compoundFreePoisson r ν).freeConv (compoundFreePoisson r' ν) =
      compoundFreePoisson (r + r') ν := by
  have hr := isCompact_support_compoundFreePoisson r ν
  have hr' := isCompact_support_compoundFreePoisson r' ν
  have := isProbabilityMeasure_compoundFreePoisson hν r
  have := isProbabilityMeasure_compoundFreePoisson hν r'
  have := isProbabilityMeasure_freeConv hr hr'
  refine (eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_freeConv _ _) _ ν).2
    fun n hn => ?_
  rw [freeCumulant_freeConv hr hr' hn, freeCumulant_compoundFreePoisson hν _ hn,
    freeCumulant_compoundFreePoisson hν _ hn]
  push_cast
  ring

/-- The free convolution powers of a compound free Poisson law are compound free Poisson laws:
`π_{r, ν}^{⊞N} = π_{N r, ν}`. -/
theorem freeConvPow_compoundFreePoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) (N : ℕ) :
    (compoundFreePoisson r ν).freeConvPow N = compoundFreePoisson (N * r) ν := by
  have hr := isCompact_support_compoundFreePoisson r ν
  have := isProbabilityMeasure_compoundFreePoisson hν r
  have := isProbabilityMeasure_freeConvPow hr N
  refine (eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_freeConvPow _ _) _ ν).2
    fun n hn => ?_
  rw [freeCumulant_freeConvPow hr hn, freeCumulant_compoundFreePoisson hν _ hn]
  push_cast
  ring

/-- **Dilating the jumps dilates the law.** For `c ∈ ℝ`, the image of `π_{r, ν}` under
`x ↦ c x` is the compound free Poisson law of rate `r` whose jump law is the image of `ν`. -/
theorem map_compoundFreePoisson_const_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) (c : ℝ) :
    (compoundFreePoisson r ν).map (c * ·) = compoundFreePoisson r (ν.map (c * ·)) := by
  have hmeas : Measurable (c * · : ℝ → ℝ) := measurable_const_mul c
  have := isProbabilityMeasure_compoundFreePoisson hν r
  have hcpt {μ : Measure ℝ} (hμ : IsCompact μ.support) : IsCompact (μ.map (c * ·)).support :=
    isCompact_support_map μ support_mem_ae hμ (continuous_const_mul c)
  refine (eq_compoundFreePoisson_iff_freeCumulant
    (hcpt (isCompact_support_compoundFreePoisson r ν)) r _).2 fun n hn => ?_
  rw [freeCumulant_map_const_mul, freeCumulant_compoundFreePoisson hν r hn,
    integral_map hmeas.aemeasurable (by fun_prop)]
  simp_rw [mul_pow, integral_const_mul]
  ring

/-- **`MP₁ ⊠ ν` is the compound free Poisson law of rate `1`:** for a compactly supported
probability measure `ν`, `MP₁ ⊠ ν = π_{1, ν}`. -/
theorem marchenkoPastur_one_freeMulConv {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) :
    (marchenkoPastur 1).freeMulConv ν = compoundFreePoisson 1 ν := by
  have := isProbabilityMeasure_freeMulConv (isCompact_support_marchenkoPastur 1)
    (ae_nonneg_marchenkoPastur 1) hν
  refine (eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_freeMulConv _ _) 1 ν).2
    fun n _ => ?_
  rw [freeCumulant_marchenkoPastur_one_freeMulConv hν, NNReal.coe_one, one_mul]

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- **The moments of the compound free Poisson law** are given by the moment–cumulant formula:
`∫ xⁿ dπ_{r, ν} = ∑_{π ∈ NC(n)} ∏_{B ∈ π} r ∫ x^{|B|} dν`. -/
theorem integral_pow_compoundFreePoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ n ∂compoundFreePoisson r ν =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
        ∏ B ∈ π.val.parts, r * ∫ x, x ^ #B ∂ν := by
  have := isProbabilityMeasure_compoundFreePoisson hν r
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 (by simp), prod_empty]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := (compoundFreePoisson r ν).integral_pow_card_eq_sum_prod_freeCumulant
    (s := (univ : Finset (Fin n))) univ_nonempty
  rw [card_univ, Fintype.card_fin] at h
  rw [h]
  exact sum_congr rfl fun π _ => prod_congr rfl fun B hB =>
    Measure.freeCumulant_compoundFreePoisson hν r (π.val.nonempty_of_mem_parts hB).card_ne_zero

/-- **Moment convergence in the compound free Poisson limit theorem.** Let `μ N` be compactly
supported probability measures with `N ∫ xᵏ dμ_N → r ∫ xᵏ dν` for every `k ≥ 1`. Then every
moment of `μ_N^{⊞N}` converges to the corresponding moment of `π_{r, ν}`. -/
theorem tendsto_integral_pow_freeConvPow_compoundFreePoisson {μ : ℕ → Measure ℝ}
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, IsCompact (μ N).support) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) {r : ℝ≥0}
    (hmom : ∀ k, k ≠ 0 →
      Tendsto (fun N : ℕ => (N : ℝ) * ∫ x, x ^ k ∂μ N) atTop (𝓝 (r * ∫ x, x ^ k ∂ν)))
    (n : ℕ) :
    Tendsto (fun N => ∫ x, x ^ n ∂(μ N).freeConvPow N) atTop
      (𝓝 (∫ x, x ^ n ∂compoundFreePoisson r ν)) := by
  rw [integral_pow_compoundFreePoisson hν]
  exact tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul hμ hmom n

/-- **The compound free Poisson limit theorem.** Let `μ N` be compactly supported probability
measures with `N ∫ xᵏ dμ_N → r ∫ xᵏ dν` for every `k ≥ 1`, as for
`μ_N = (1 - r / N) δ₀ + (r / N) ν` once `N ≥ r`. Then the free convolution powers `μ_N^{⊞N}`
converge weakly to the compound free Poisson law `π_{r, ν}`. -/
theorem tendsto_freeConvPow_compoundFreePoisson {μ : ℕ → Measure ℝ}
    [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, IsCompact (μ N).support) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) {r : ℝ≥0}
    (hmom : ∀ k, k ≠ 0 →
      Tendsto (fun N : ℕ => (N : ℝ) * ∫ x, x ^ k ∂μ N) atTop (𝓝 (r * ∫ x, x ^ k ∂ν))) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N => ⟨(μ N).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow (hμ N) N⟩) atTop
      (𝓝 ⟨compoundFreePoisson r ν, isProbabilityMeasure_compoundFreePoisson hν r⟩) := by
  have := isProbabilityMeasure_compoundFreePoisson hν r
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    (isCompact_support_compoundFreePoisson r ν) Measure.measure_compl_support
    (fun n => .of_forall fun N =>
      have := Measure.isProbabilityMeasure_freeConvPow (hμ N) N
      integrable_of_continuousOn_of_measure_compl_eq_zero
        (Measure.isCompact_support_freeConvPow _ _) Measure.measure_compl_support (by fun_prop))
    fun n => tendsto_integral_pow_freeConvPow_compoundFreePoisson hμ hν hmom n

end TauCeti.Probability
