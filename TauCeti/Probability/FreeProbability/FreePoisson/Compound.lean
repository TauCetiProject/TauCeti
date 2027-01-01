/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.FreeProbability.FreePoisson.Law
public import TauCeti.Probability.FreeProbability.Law.PoissonLimit
import TauCeti.Combinatorics.NoncrossingPartition.Norm
import TauCeti.LinearAlgebra.Matrix.Hankel.Hamburger
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support.Bounded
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
* `TauCeti.Probability.ae_abs_le_compoundFreePoisson`,
  `TauCeti.Probability.support_compoundFreePoisson_subset_Icc`: if `ν` is carried by `[-K, K]`,
  then `π_{r, ν}` is carried by `[-R, R]` for `R = 4 max(1, r) K`.
* `TauCeti.Probability.tendsto_freeConvPow_compoundFreePoisson`: `μ_N^{⊞N} → π_{r, ν}` weakly
  when `N ∫ xᵏ dμ_N → r ∫ xᵏ dν` for every `k ≥ 1`, and
  `TauCeti.Probability.tendsto_freeConvPow_atomMixture_compoundFreePoisson`: the case
  `μ_N = (1 - r / N) δ₀ + (r / N) ν`.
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

/-- The laws `(1 - r / N) δ₀ + (r / N) ν` have the rescaled moments `N ∫ xᵏ → r ∫ xᵏ dν`, `k ≥ 1`.
The weight `1 - r / N` of the atom is truncated to `[0, 1]`, which only matters for `N < r`. -/
private theorem tendsto_natCast_mul_integral_pow_atomMixture (r : ℝ≥0) (ν : Measure ℝ) {k : ℕ}
    (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => (N : ℝ) * ∫ x, x ^ k ∂ν.atomMixture 0
      (Set.projIcc 0 1 zero_le_one (1 - r / N : ℝ))) atTop (𝓝 (r * ∫ x, x ^ k ∂ν)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈(r : ℝ)⌉₊, eventually_ne_atTop 0] with N hN hN0
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hle : (r : ℝ) / N ≤ 1 :=
    (div_le_one (by positivity)).2 ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  have hmem : (1 - r / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hle, sub_le_self _ (by positivity)⟩
  rw [Measure.integral_atomMixture_of_eq_zero _ _ _ (zero_pow hk), Set.projIcc_of_mem _ hmem,
    sub_sub_cancel, smul_eq_mul]
  field_simp

/-- If the jump law `ν` is carried by `[-K, K]`, a measure whose moments are given by the
moment–cumulant formula for the cumulants `r ∫ xⁿ dν` is carried by `[-R, R]`, where
`R = 4 max(1, r) K`. -/
private theorem ae_abs_le_of_represents_sum_prod {ν ρ : Measure ℝ} [IsProbabilityMeasure ν]
    {r : ℝ≥0} {K : ℝ} (hνK : ∀ᵐ x ∂ν, |x| ≤ K)
    (hρ : Represents ρ fun n => ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
      ∏ B ∈ π.val.parts, r * ∫ x, x ^ #B ∂ν) :
    ∀ᵐ x ∂ρ, |x| ≤ 4 * max 1 (r : ℝ) * K := by
  obtain ⟨x, hx⟩ := hνK.exists
  have hK : 0 ≤ K := (abs_nonneg x).trans hx
  have hc (k : ℕ) (hk : k ≠ 0) : ‖r * ∫ x, x ^ k ∂ν‖ ≤ (max 1 (r : ℝ) * K) ^ k := by
    simp only [Real.norm_eq_abs, abs_mul, NNReal.abs_eq, mul_pow]
    exact mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hk))
      (abs_integral_pow_le hνK k) (abs_nonneg _) (by positivity)
  refine hρ.ae_abs_le (C := 1) (by positivity) fun n => (le_abs_self _).trans ?_
  simpa [mul_assoc] using
    NoncrossingPartition.norm_sum_prod_le hc (univ : Finset (Fin (2 * n)))

/-- **Existence of the compound free Poisson law.** For a compactly supported probability measure
`ν` and `r ≥ 0`, some compactly supported probability measure has the free cumulants
`κ_n = r ∫ xⁿ dν`, `n ≥ 1`. -/
private theorem exists_freeCumulant_eq_mul_integral_pow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) (r : ℝ≥0) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      ∀ n, n ≠ 0 → μ.freeCumulant n = r * ∫ x, x ^ n ∂ν := by
  -- The moments of the free convolution powers of `(1 - r / N) δ₀ + (r / N) ν` converge, so their
  -- limits form a moment sequence.
  have hK (N : ℕ) := Measure.isCompact_support_atomMixture hν 0
    (Set.projIcc 0 1 zero_le_one (1 - r / N : ℝ))
  obtain ⟨ρ, hρ⟩ := exists_represents_of_tendsto
    (fun N => have := Measure.isProbabilityMeasure_freeConvPow (hK N) N
      represents_of_isCompact_support (Measure.isCompact_support_freeConvPow _ N))
    (tendsto_integral_pow_freeConvPow_of_tendsto_natCast_mul hK fun _ hk =>
      tendsto_natCast_mul_integral_pow_atomMixture r ν hk)
  obtain ⟨K, hνK⟩ := Measure.exists_ae_norm_le_of_isBounded_support hν.isBounded
  refine ⟨ρ, hρ.isProbabilityMeasure ?_,
    Measure.isCompact_support_of_ae_norm_le (ae_abs_le_of_represents_sum_prod hνK hρ),
    fun n hn => ρ.freeCumulant_eq_of_forall_integral_pow_eq_sum_prod
      (c := fun k => r * ∫ x, x ^ k ∂ν) (fun n _ => hρ.integral_pow n) hn⟩
  rw [Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 (by simp), prod_empty]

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
theorem compoundFreePoisson_zero_left (ν : Measure ℝ) : compoundFreePoisson 0 ν = dirac 0 := by
  refine ((eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_dirac 0) 0 ν).2
    fun n hn => ?_).symm
  simp [freeCumulant_dirac 0 hn]

/-- For the zero measure in place of the jump law, the compound free Poisson law is the point mass
at `0`, whatever the rate. -/
@[simp]
theorem compoundFreePoisson_zero_right (r : ℝ≥0) : compoundFreePoisson r 0 = dirac 0 := by
  refine ((eq_compoundFreePoisson_iff_freeCumulant (isCompact_support_dirac 0) r 0).2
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

/-- **The compact-support bound for the compound free Poisson law.** If the jump law `ν` is carried
by `[-K, K]`, then `π_{r, ν}` is carried by `[-R, R]`, where `R = 4 max(1, r) K`. -/
theorem ae_abs_le_compoundFreePoisson {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ}
    (hνK : ∀ᵐ x ∂ν, |x| ≤ K) (r : ℝ≥0) :
    ∀ᵐ x ∂compoundFreePoisson r ν, |x| ≤ 4 * max 1 (r : ℝ) * K := by
  have hν : IsCompact ν.support := Measure.isCompact_support_of_ae_norm_le hνK
  have := isProbabilityMeasure_compoundFreePoisson hν r
  refine ae_abs_le_of_represents_sum_prod hνK ?_
  simpa only [integral_pow_compoundFreePoisson hν] using
    represents_of_isCompact_support (isCompact_support_compoundFreePoisson r ν)

/-- If the jump law `ν` is carried by `[-K, K]`, then the support of `π_{r, ν}` lies in `[-R, R]`,
where `R = 4 max(1, r) K`. -/
theorem support_compoundFreePoisson_subset_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ}
    (hνK : ∀ᵐ x ∂ν, |x| ≤ K) (r : ℝ≥0) :
    (compoundFreePoisson r ν).support ⊆
      Set.Icc (-(4 * max 1 (r : ℝ) * K)) (4 * max 1 (r : ℝ) * K) :=
  Measure.support_subset_of_isClosed isClosed_Icc
    ((ae_abs_le_compoundFreePoisson hνK r).mono fun _ hx => abs_le.1 hx)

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

/-- **The compound free Poisson law as a limit of free convolution powers.** The `N`-fold free
convolution powers of the laws `(1 - r / N) δ₀ + (r / N) ν` converge weakly to `π_{r, ν}`. The
weight `1 - r / N` of the atom is truncated to `[0, 1]`, which only matters for `N < r`. -/
theorem tendsto_freeConvPow_atomMixture_compoundFreePoisson {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) (r : ℝ≥0) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ => ⟨(ν.atomMixture 0 (Set.projIcc 0 1 zero_le_one (1 - r / N : ℝ))).freeConvPow N,
        Measure.isProbabilityMeasure_freeConvPow (Measure.isCompact_support_atomMixture hν 0 _) N⟩)
      atTop (𝓝 ⟨compoundFreePoisson r ν, isProbabilityMeasure_compoundFreePoisson hν r⟩) :=
  tendsto_freeConvPow_compoundFreePoisson
    (fun _ => Measure.isCompact_support_atomMixture hν 0 _) hν
    fun _ hk => tendsto_natCast_mul_integral_pow_atomMixture r ν hk

end TauCeti.Probability
