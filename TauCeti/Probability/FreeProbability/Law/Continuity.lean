/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Law.MultiplicativeConvolution
public import TauCeti.Probability.Moments.WeakConvergence
import TauCeti.MeasureTheory.Integral.IntegrableOn

/-!
# Weak continuity of free cumulants and free convolutions

The free cumulants `κ_n(μ)` of a measure `μ` on `ℝ` and its moments `m_k(μ) = ∫ x ^ k dμ`
determine each other through finitely many terms: for `n ≥ 1`, `κ_n(μ)` is a polynomial in the
moments of orders `1, …, n` and `m_n(μ)` is a polynomial in the free cumulants of orders
`1, …, n`, while `κ_0(μ) = 1` for every `μ`. Hence the moments of positive order of a family of
measures converge if and only if their free cumulants of positive order do. This turns the method
of moments into a *method of free cumulants*: a family of probability measures whose even moments
are eventually finite and whose free cumulants converge to those of a moment-determinate law
converges weakly to it.

Free cumulants linearize free additive convolution: `κ_n(μ ⊞ ν) = κ_n(μ) + κ_n(ν)` for `n ≥ 1`
and compactly supported probability measures `μ` and `ν`. This gives the continuity of `⊞`. For
compactly supported probability measures, convergence of the moments of positive order of `μᵢ`
and `νᵢ` to those of `μ` and `ν` implies convergence of the moments of `μᵢ ⊞ νᵢ` to those of
`μ ⊞ ν`, and so weak convergence of `μᵢ ⊞ νᵢ` to `μ ⊞ ν`; no common bound on the supports is
needed. When the supports of the `μᵢ` and the `νᵢ` lie in a common compact
set, weak convergence of the factors implies convergence of their moments, so free additive
convolution is weakly continuous on probability measures with uniformly bounded supports. The
same holds for the free convolution powers `μ^{⊞N}`.

For free multiplicative convolution, the moment of order `n ≥ 1` of `μ ⊠ ν` is
`∑_{π ∈ NC(n)} (∏_{B ∈ π} κ_{|B|}(μ)) ∏_{B ∈ K(π)} ∫ x^{|B|} dν`, a polynomial in the moments of
`μ` and `ν` of orders `1, …, n`. So the same arguments show that `⊠` is weakly continuous on
compactly supported probability measures, the first factor on `[0, ∞)`, with uniformly bounded
supports, and that convergence of the moments of positive order of the factors suffices without a
common bound.

## Main results

* `MeasureTheory.Measure.tendsto_freeCumulant_of_tendsto_integral_pow` and
  `MeasureTheory.Measure.tendsto_integral_pow_of_tendsto_freeCumulant`: the free cumulant of
  order `n` converges when the moments of orders `1, …, n` do; conversely, for `n ≥ 1` the moment
  of order `n` converges when the free cumulants of orders `1, …, n` do.
* `MeasureTheory.ProbabilityMeasure.tendsto_freeCumulant_of_tendsto`: free cumulants converge
  along a weakly convergent family of probability measures concentrated on a common compact set.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_freeCumulant`: the method of free
  cumulants for a moment-determinate limit and a family whose even moments are eventually
  finite.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_pow_freeConv` and
  `MeasureTheory.ProbabilityMeasure.tendsto_freeConv_of_tendsto_integral_pow`: convergence of the
  moments, and weak convergence, of `μᵢ ⊞ νᵢ` from convergence of the moments of positive order
  of compactly supported factors.
* `MeasureTheory.ProbabilityMeasure.tendsto_freeConv`: weak continuity of free additive
  convolution on probability measures supported in a common compact set.
* `MeasureTheory.ProbabilityMeasure.tendsto_freeConvPow_of_tendsto_integral_pow` and
  `MeasureTheory.ProbabilityMeasure.tendsto_freeConvPow`: the same for the free convolution powers
  `μ ↦ μ^{⊞N}`.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_pow_freeMulConv`,
  `MeasureTheory.ProbabilityMeasure.tendsto_freeMulConv_of_tendsto_integral_pow` and
  `MeasureTheory.ProbabilityMeasure.tendsto_freeMulConv`: the same for free multiplicative
  convolution `μ ⊠ ν`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lectures 11, 12
  and 14.
* H. Bercovici, D. Voiculescu, *Free convolution of measures with unbounded support*, Indiana
  Univ. Math. J. 42 (1993), for the continuity of `⊞` without a bound on the supports.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι}

namespace MeasureTheory.Measure

/-! ### Free cumulants and moments -/

/-- **Free cumulants are continuous in the moments.** If the moments of orders `1, …, n` of
measures `μᵢ` on `ℝ` converge to those of `μ`, then `κ_n(μᵢ) → κ_n(μ)`. The moments of order `0`
need not converge: the blocks of a partition are nonempty, so `κ_n` involves only moments of
positive order. -/
theorem tendsto_freeCumulant_of_tendsto_integral_pow {μs : ι → Measure ℝ} {μ : Measure ℝ}
    {n : ℕ}
    (h : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂μs i) l (𝓝 (∫ x, x ^ k ∂μ))) :
    Tendsto (fun i ↦ (μs i).freeCumulant n) l (𝓝 (μ.freeCumulant n)) := by
  simp_rw [freeCumulant_eq_sum_mu_mul_prod_integral_pow]
  exact tendsto_finsetSum _ fun π _ ↦ (tendsto_finsetProd _ fun B hB ↦
    h _ (π.val.nonempty_of_mem_parts hB).card_ne_zero
      ((card_le_univ B).trans (Fintype.card_fin n).le)).const_mul _

/-- **Moments are continuous in the free cumulants.** If `n ≥ 1` and the free cumulants of orders
`1, …, n` of measures `μᵢ` on `ℝ` converge to those of `μ`, then `∫ xⁿ dμᵢ → ∫ xⁿ dμ`. For
`n = 0` the moment is the total mass, which the free cumulants do not see. -/
theorem tendsto_integral_pow_of_tendsto_freeCumulant {μs : ι → Measure ℝ} {μ : Measure ℝ}
    {n : ℕ} (hn : n ≠ 0)
    (h : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ (μs i).freeCumulant k) l (𝓝 (μ.freeCumulant k))) :
    Tendsto (fun i ↦ ∫ x, x ^ n ∂μs i) l (𝓝 (∫ x, x ^ n ∂μ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have key (ν : Measure ℝ) : ∫ x, x ^ n ∂ν =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin n)),
        ∏ B ∈ π.val.parts, ν.freeCumulant #B := by
    simpa using integral_pow_card_eq_sum_prod_freeCumulant ν (univ_nonempty (α := Fin n))
  simp_rw [key]
  exact tendsto_finsetSum _ fun π _ ↦ tendsto_finsetProd _ fun B hB ↦
    h _ (π.val.nonempty_of_mem_parts hB).card_ne_zero
      ((card_le_univ B).trans (Fintype.card_fin n).le)

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-! ### Free cumulants and weak convergence -/

/-- **Free cumulants along weak convergence.** If probability measures `μᵢ → μ` weakly on `ℝ` and
eventually every `μᵢ` is concentrated on a fixed compact set `K`, then every free cumulant
converges: `κ_n(μᵢ) → κ_n(μ)`. -/
theorem tendsto_freeCumulant_of_tendsto {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {K : Set ℝ} (hK : IsCompact K)
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0) (n : ℕ) :
    Tendsto (fun i ↦ (μs i : Measure ℝ).freeCumulant n) l
      (𝓝 ((μ : Measure ℝ).freeCumulant n)) :=
  Measure.tendsto_freeCumulant_of_tendsto_integral_pow fun k _ _ ↦
    tendsto_integral_pow_of_tendsto h hK hμs k

/-- **The method of free cumulants.** Let `μᵢ` and `μ` be probability measures on `ℝ` such that
`μ` is determined by its moments, every even moment of `μᵢ` is eventually finite, and
`κ_n(μᵢ) → κ_n(μ)` for every `n ≥ 1`. Then `μᵢ → μ` weakly. -/
theorem tendsto_of_tendsto_freeCumulant {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : (μ : Measure ℝ).IsMomentDeterminate)
    (hμs : ∀ n, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ (2 * n)) (μs i : Measure ℝ))
    (h : ∀ n ≠ 0, Tendsto (fun i ↦ (μs i : Measure ℝ).freeCumulant n) l
      (𝓝 ((μ : Measure ℝ).freeCumulant n))) :
    Tendsto μs l (𝓝 μ) := by
  refine tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hμ hμs fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using tendsto_const_nhds
  · exact Measure.tendsto_integral_pow_of_tendsto_freeCumulant hn fun k hk _ ↦ h k hk

/-! ### Free additive convolution -/

/-- **Moments of free convolutions.** Let `μᵢ`, `νᵢ`, `μ` and `ν` be probability measures on `ℝ`,
with `μ` and `ν` compactly supported and `μᵢ` and `νᵢ` eventually compactly supported. If the
moments of orders `1, …, n` of `μᵢ` and `νᵢ` converge to those of `μ` and `ν`, then the moment of
order `n` of `μᵢ ⊞ νᵢ` converges to that of `μ ⊞ ν`. No common bound on the supports is
needed. -/
theorem tendsto_integral_pow_freeConv {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμs : ∀ᶠ i in l, IsCompact (μs i : Measure ℝ).support)
    (hνs : ∀ᶠ i in l, IsCompact (νs i : Measure ℝ).support)
    (hμ : IsCompact (μ : Measure ℝ).support) (hν : IsCompact (ν : Measure ℝ).support) {n : ℕ}
    (hμn : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    (hνn : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ)))) :
    Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ).freeConv (νs i)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ).freeConv ν)) := by
  have := Measure.isProbabilityMeasure_freeConv hμ hν
  rcases eq_or_ne n 0 with rfl | hn
  · -- The moment of order `0` is the total mass `1`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hμs, hνs] with i hi hj
    have := Measure.isProbabilityMeasure_freeConv hi hj
    simp
  refine Measure.tendsto_integral_pow_of_tendsto_freeCumulant hn fun k hk₀ hk ↦ ?_
  -- Free cumulants of order `k ≥ 1` add up under free convolution.
  rw [Measure.freeCumulant_freeConv hμ hν hk₀]
  refine ((Measure.tendsto_freeCumulant_of_tendsto_integral_pow fun j hj₀ hj ↦
    hμn j hj₀ (hj.trans hk)).add (Measure.tendsto_freeCumulant_of_tendsto_integral_pow
    fun j hj₀ hj ↦ hνn j hj₀ (hj.trans hk))).congr' ?_
  filter_upwards [hμs, hνs] with i hi hj
  rw [Measure.freeCumulant_freeConv hi hj hk₀]

/-- **Weak convergence of free convolutions from convergence of moments.** Let `μᵢ`, `νᵢ`, `μ`
and `ν` be compactly supported probability measures on `ℝ`. If every moment of positive order of
`μᵢ` and of `νᵢ` converges to the corresponding moment of `μ` and of `ν`, then `μᵢ ⊞ νᵢ → μ ⊞ ν`
weakly. No common bound on the supports is needed. -/
theorem tendsto_freeConv_of_tendsto_integral_pow {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hνs : ∀ i, IsCompact (νs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    (hν : IsCompact (ν : Measure ℝ).support)
    (hμn : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ))))
    (hνn : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(ν : Measure ℝ)))) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConv (νs i),
        Measure.isProbabilityMeasure_freeConv (hμs i) (hνs i)⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConv ν, Measure.isProbabilityMeasure_freeConv hμ hν⟩) := by
  refine tendsto_of_tendsto_integral_pow (Measure.isCompact_support_freeConv _ _)
    Measure.measure_compl_support (fun n ↦ .of_forall fun i ↦ ?_) fun n ↦
      tendsto_integral_pow_freeConv (.of_forall hμs) (.of_forall hνs) hμ hν
        (fun k hk _ ↦ hμn k hk) fun k hk _ ↦ hνn k hk
  have := Measure.isProbabilityMeasure_freeConv (hμs i) (hνs i)
  exact TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero
    (Measure.isCompact_support_freeConv _ _) Measure.measure_compl_support (by fun_prop)

/-- **Weak continuity of free additive convolution on uniformly bounded supports.** Let `μᵢ`,
`νᵢ`, `μ` and `ν` be compactly supported probability measures on `ℝ`, with `μᵢ` and `νᵢ`
eventually concentrated on a common compact set `K`. If `μᵢ → μ` and `νᵢ → ν` weakly, then
`μᵢ ⊞ νᵢ → μ ⊞ ν` weakly. -/
theorem tendsto_freeConv {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hνs : ∀ i, IsCompact (νs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    (hν : IsCompact (ν : Measure ℝ).support) {K : Set ℝ} (hK : IsCompact K)
    (hμK : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0) (hνK : ∀ᶠ i in l, (νs i : Measure ℝ) Kᶜ = 0)
    (hμt : Tendsto μs l (𝓝 μ)) (hνt : Tendsto νs l (𝓝 ν)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConv (νs i),
        Measure.isProbabilityMeasure_freeConv (hμs i) (hνs i)⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConv ν, Measure.isProbabilityMeasure_freeConv hμ hν⟩) :=
  tendsto_freeConv_of_tendsto_integral_pow hμs hνs hμ hν
    (fun n _ ↦ tendsto_integral_pow_of_tendsto hμt hK hμK n)
    fun n _ ↦ tendsto_integral_pow_of_tendsto hνt hK hνK n

/-! ### Free convolution powers -/

/-- **Weak convergence of free convolution powers from convergence of moments.** Let `μᵢ` and `μ`
be compactly supported probability measures on `ℝ`. If every moment of positive order of `μᵢ`
converges to the corresponding moment of `μ`, then `μᵢ^{⊞N} → μ^{⊞N}` weakly for every `N`. No
common bound on the supports is needed. -/
theorem tendsto_freeConvPow_of_tendsto_integral_pow {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hμ : IsCompact (μ : Measure ℝ).support)
    (h : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ)))) (N : ℕ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConvPow N,
        Measure.isProbabilityMeasure_freeConvPow (hμs i) N⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow hμ N⟩) := by
  have := Measure.isProbabilityMeasure_freeConvPow hμ N
  have hdet : ((μ : Measure ℝ).freeConvPow N).IsMomentDeterminate :=
    .of_isCompact_of_measure_compl_eq_zero (Measure.isCompact_support_freeConvPow _ N)
      Measure.measure_compl_support
  refine tendsto_of_tendsto_freeCumulant hdet (fun n ↦ .of_forall fun i ↦ ?_) fun n hn ↦ ?_
  · have := Measure.isProbabilityMeasure_freeConvPow (hμs i) N
    exact TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero
      (Measure.isCompact_support_freeConvPow _ N) Measure.measure_compl_support (by fun_prop)
  -- `κ_n(μ^{⊞N}) = N κ_n(μ)` for `n ≥ 1`.
  have hlim := (Measure.tendsto_freeCumulant_of_tendsto_integral_pow (n := n) fun k hk _ ↦
    h k hk).const_mul (N : ℝ)
  rw [← Measure.freeCumulant_freeConvPow hμ hn N] at hlim
  exact hlim.congr fun i ↦ (Measure.freeCumulant_freeConvPow (hμs i) hn N).symm

/-- **Weak continuity of free convolution powers on uniformly bounded supports.** Let `μᵢ` and
`μ` be compactly supported probability measures on `ℝ`, with `μᵢ` eventually concentrated on a
common compact set `K`. If `μᵢ → μ` weakly, then `μᵢ^{⊞N} → μ^{⊞N}` weakly for every `N`. -/
theorem tendsto_freeConvPow {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    {K : Set ℝ} (hK : IsCompact K) (hμK : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0)
    (h : Tendsto μs l (𝓝 μ)) (N : ℕ) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeConvPow N,
        Measure.isProbabilityMeasure_freeConvPow (hμs i) N⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeConvPow N, Measure.isProbabilityMeasure_freeConvPow hμ N⟩) :=
  tendsto_freeConvPow_of_tendsto_integral_pow hμs hμ
    (fun n _ ↦ tendsto_integral_pow_of_tendsto h hK hμK n) N

/-! ### Free multiplicative convolution -/

/-- **Moments of free multiplicative convolutions.** Let `μᵢ`, `νᵢ`, `μ` and `ν` be probability
measures on `ℝ`, with `μ` and `ν` compactly supported, `μ` concentrated on `[0, ∞)`, and `μᵢ` and
`νᵢ` eventually compactly supported, with `μᵢ` eventually concentrated on `[0, ∞)`. If the
moments of orders `1, …, n` of `μᵢ` and `νᵢ` converge to those of `μ` and `ν`, then the moment of
order `n` of `μᵢ ⊠ νᵢ` converges to that of `μ ⊠ ν`. No common bound on the supports is
needed. -/
theorem tendsto_integral_pow_freeMulConv {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμs : ∀ᶠ i in l, IsCompact (μs i : Measure ℝ).support)
    (hμs₀ : ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure ℝ), 0 ≤ x)
    (hνs : ∀ᶠ i in l, IsCompact (νs i : Measure ℝ).support)
    (hμ : IsCompact (μ : Measure ℝ).support) (hμ₀ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (hν : IsCompact (ν : Measure ℝ).support) {n : ℕ}
    (hμn : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ))))
    (hνn : ∀ k ≠ 0, k ≤ n → Tendsto (fun i ↦ ∫ x, x ^ k ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ)))) :
    Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ).freeMulConv (νs i)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ).freeMulConv ν)) := by
  -- The moment of order `n` is a polynomial in the free cumulants of `μ` of orders at most `n`
  -- and in the moments of `ν` of orders `1, …, n`.
  have key {ρ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
      (hρ : IsCompact ρ.support) (hρ₀ : ∀ᵐ x ∂ρ, 0 ≤ x) (hτ : IsCompact τ.support) :
      ∫ x, x ^ n ∂ρ.freeMulConv τ = ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin n)),
        (∏ B ∈ π.val.parts, ρ.freeCumulant #B) *
          ∏ B ∈ (TauCeti.NoncrossingPartition.kreweras π).val.parts, ∫ x, x ^ #B ∂τ := by
    simpa using Measure.integral_pow_card_freeMulConv hρ hρ₀ hτ (univ : Finset (Fin n))
  have hcard {π : TauCeti.NoncrossingPartition (univ : Finset (Fin n))} {B : Finset (Fin n)}
      (hB : B ∈ π.val.parts) : #B ≠ 0 ∧ #B ≤ n :=
    ⟨(π.val.nonempty_of_mem_parts hB).card_ne_zero, (card_le_univ B).trans (Fintype.card_fin n).le⟩
  rw [key hμ hμ₀ hν]
  refine (tendsto_finsetSum _ fun π _ ↦ (tendsto_finsetProd _ fun B hB ↦
    Measure.tendsto_freeCumulant_of_tendsto_integral_pow fun k hk₀ hk ↦
      hμn k hk₀ (hk.trans (hcard hB).2)).mul (tendsto_finsetProd _ fun B hB ↦
    hνn _ (hcard hB).1 (hcard hB).2)).congr' ?_
  filter_upwards [hμs, hμs₀, hνs] with i hi hi₀ hj
  rw [key hi hi₀ hj]

/-- **Weak convergence of free multiplicative convolutions from convergence of moments.** Let `μᵢ`,
`νᵢ`, `μ` and `ν` be compactly supported probability measures on `ℝ`, with `μᵢ` and `μ`
concentrated on `[0, ∞)`. If every moment of positive order of `μᵢ` and of `νᵢ` converges to the
corresponding moment of `μ` and of `ν`, then `μᵢ ⊠ νᵢ → μ ⊠ ν` weakly. No common bound on the
supports is needed. -/
theorem tendsto_freeMulConv_of_tendsto_integral_pow {μs νs : ι → ProbabilityMeasure ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hμs₀ : ∀ i, ∀ᵐ x ∂(μs i : Measure ℝ), 0 ≤ x)
    (hνs : ∀ i, IsCompact (νs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    (hμ₀ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) (hν : IsCompact (ν : Measure ℝ).support)
    (hμn : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(μ : Measure ℝ))))
    (hνn : ∀ n ≠ 0, Tendsto (fun i ↦ ∫ x, x ^ n ∂(νs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ n ∂(ν : Measure ℝ)))) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeMulConv (νs i),
        Measure.isProbabilityMeasure_freeMulConv (hμs i) (hμs₀ i) (hνs i)⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeMulConv ν, Measure.isProbabilityMeasure_freeMulConv hμ hμ₀ hν⟩) := by
  refine tendsto_of_tendsto_integral_pow (Measure.isCompact_support_freeMulConv _ _)
    Measure.measure_compl_support (fun n ↦ .of_forall fun i ↦ ?_) fun n ↦
      tendsto_integral_pow_freeMulConv (.of_forall hμs) (.of_forall hμs₀) (.of_forall hνs) hμ hμ₀
        hν (fun k hk _ ↦ hμn k hk) fun k hk _ ↦ hνn k hk
  have := Measure.isProbabilityMeasure_freeMulConv (hμs i) (hμs₀ i) (hνs i)
  exact TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero
    (Measure.isCompact_support_freeMulConv _ _) Measure.measure_compl_support (by fun_prop)

/-- **Weak continuity of free multiplicative convolution on uniformly bounded supports.** Let
`μᵢ`, `νᵢ`, `μ` and `ν` be compactly supported probability measures on `ℝ`, with `μᵢ` and `μ`
concentrated on `[0, ∞)`, and with `μᵢ` and `νᵢ` eventually concentrated on a common compact set
`K`. If `μᵢ → μ` and `νᵢ → ν` weakly, then `μᵢ ⊠ νᵢ → μ ⊠ ν` weakly. -/
theorem tendsto_freeMulConv {μs νs : ι → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}
    (hμs : ∀ i, IsCompact (μs i : Measure ℝ).support)
    (hμs₀ : ∀ i, ∀ᵐ x ∂(μs i : Measure ℝ), 0 ≤ x)
    (hνs : ∀ i, IsCompact (νs i : Measure ℝ).support) (hμ : IsCompact (μ : Measure ℝ).support)
    (hμ₀ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) (hν : IsCompact (ν : Measure ℝ).support) {K : Set ℝ}
    (hK : IsCompact K) (hμK : ∀ᶠ i in l, (μs i : Measure ℝ) Kᶜ = 0)
    (hνK : ∀ᶠ i in l, (νs i : Measure ℝ) Kᶜ = 0) (hμt : Tendsto μs l (𝓝 μ))
    (hνt : Tendsto νs l (𝓝 ν)) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun i ↦ ⟨(μs i : Measure ℝ).freeMulConv (νs i),
        Measure.isProbabilityMeasure_freeMulConv (hμs i) (hμs₀ i) (hνs i)⟩) l
      (𝓝 ⟨(μ : Measure ℝ).freeMulConv ν, Measure.isProbabilityMeasure_freeMulConv hμ hμ₀ hν⟩) :=
  tendsto_freeMulConv_of_tendsto_integral_pow hμs hμs₀ hνs hμ hμ₀ hν
    (fun n _ ↦ tendsto_integral_pow_of_tendsto hμt hK hμK n)
    fun n _ ↦ tendsto_integral_pow_of_tendsto hνt hK hνK n

end MeasureTheory.ProbabilityMeasure
