/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Martingale.SquareIntegrable.ModifiedJump
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The maximal inequality strictly before a stopping time

For a square-integrable martingale `M` and a stopping time `τ`, Doob's inequality bounds
`E sup_{t ≤ τ} ‖M_t‖²` by `4 E‖M_τ‖²`, which involves the jump of `M` at `τ`. For the theory of
stochastic integration with respect to semimartingales, one needs a bound of the supremum
_strictly_ before `τ` by quantities known strictly before `τ`. The inequality of Métivier and
Pellaumail provides it. In discrete time, for a martingale `M` in `L²` with `M_0 = 0`, it reads

`E sup_{k < τ} ‖M_k‖² ≤ 4 E ∑_{k + 1 < τ} (‖ΔM_{k+1}‖² + E[‖ΔM_{k+1}‖² | 𝓕_k])`.

In general, let `M = N + ∑ n, ξ_n 1_{[[S_n, ∞[[}` with centered jumps `ξ_n` at stopping times `S_n`
with disjoint graphs, and with `N` orthogonal to all the centered jumps at the times `S_n`. Then

`E sup_{t < τ} ‖M_t‖² ≤ 4 (‖N‖² + ∑ n, E[1_{S_n < τ} (‖ξ_n‖² + E[‖ξ_n‖² | 𝓕_{S_n−}])])`.

The decomposition is needed only strictly before `τ`, so `N` can be stopped at `τ`. A martingale
constant in time is orthogonal to all the centered jumps
(`TauCeti.IsCenteredJump.inner_mk_const_eq_zero`): in discrete time, `N` is the initial
value `M_0 1_{0 < τ}`.

The proof replaces the jumps `ξ_n` on `{τ ≤ S_n}`
(`TauCeti.IsCenteredJump.exists_hasSum_toSquareIntegrable_eq_of_lt`): this does not change `M`
strictly before `τ`, and Doob's inequality for the modified martingale gives the bound.

## Main statements

* `TauCeti.SquareIntegrable.lintegral_iSup_lt_le`: Doob's inequality for a process which coincides
  with a square-integrable martingale strictly before a random time.
* `TauCeti.IsCenteredJump.lintegral_iSup_lt_le_of_hasSum`: the maximal inequality strictly before a
  stopping time, for the sum of a series of centered jumps and of a martingale orthogonal to them.
* `MeasureTheory.Martingale.lintegral_iSup_lt_le_tsum`: the maximal inequality strictly before a
  stopping time in discrete time.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 19.4, 19.5
  and 20.6.
* M. Métivier and J. Pellaumail, *Stochastic Integration*, Academic Press, 1980.

## Provenance

The proof is adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne, declaration
`IsSquareIntegrable.lintegral_iSup_lt_le`. There the bound is stated with the predictable quadratic
variation and the jumps of a square-integrable martingale `M`, and the decomposition of `M` is
constructed in the proof. The statement in discrete time is not taken from there.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [CompleteSpace E] [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} {M : ι → Ω → E}

/-- **Doob's `L²` inequality strictly before a random time.** If a process `M` almost surely
coincides with a square-integrable martingale `X` strictly before a random time `τ`, then
`E sup_{t < τ} ‖M_t‖² ≤ 4 ‖X‖²`. -/
theorem SquareIntegrable.lintegral_iSup_lt_le [NormedSpace ℝ E] (X : SquareIntegrable E P 𝓕)
    (hM : ∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → M t ω = X t ω) :
    ∫⁻ ω, ⨆ (t : ι) (_ : t < τ ω), ‖M t ω‖ₑ ^ 2 ∂P ≤ 4 * ‖X‖ₑ ^ 2 := by
  calc ∫⁻ ω, ⨆ (t : ι) (_ : t < τ ω), ‖M t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hM] with ω hω
        refine iSup₂_le fun t ht ↦ ?_
        rw [hω t ht]
        gcongr
        exact le_iSup (‖X · ω‖ₑ) t
    _ ≤ 4 * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P := X.isSquareIntegrable.lintegral_iSup_eNorm_sq_le
    _ ≤ 4 * ‖X‖ₑ ^ 2 := by
        gcongr
        refine iSup_le fun t ↦ ?_
        rw [← eLpNorm_two_sq_eq_lintegral (X.isSquareIntegrable.memLp_two t).aestronglyMeasurable]
        gcongr
        exact X.eLpNorm_apply_le t

variable [InnerProductSpace ℝ E]

section Series

variable {κ : Type*} {S : κ → Ω → WithTop ι} {ξ : κ → Ω → E} {N w : SquareIntegrable E P 𝓕}

/-- If, strictly before the random time `τ`, the process `M` is the sum of a martingale `N` and of a
series of martingales orthogonal to `N` with sum `w`, and if `‖w‖² ≤ C`, then
`E sup_{t < τ} ‖M_t‖² ≤ 4 (‖N‖² + C)`. -/
private theorem lintegral_iSup_lt_le_add {Z : κ → SquareIntegrable E P 𝓕} (hw : HasSum Z w)
    (hN : ∀ n, ⟪N, Z n⟫_ℝ = 0) {C : ℝ≥0∞} (hC : ‖w‖ₑ ^ 2 ≤ C)
    (hM : ∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → M t ω = N t ω + w t ω) :
    ∫⁻ ω, ⨆ (t : ι) (_ : t < τ ω), ‖M t ω‖ₑ ^ 2 ∂P ≤ 4 * (‖N‖ₑ ^ 2 + C) := by
  have hNw : ⟪N, w⟫_ℝ = 0 := by
    have hsum : HasSum (fun n ↦ ⟪N, Z n⟫_ℝ) ⟪N, w⟫_ℝ := (innerSL ℝ N).hasSum hw
    simp only [hN] at hsum
    exact hsum.unique hasSum_zero
  have hpyth : ‖N + w‖ₑ ^ 2 = ‖N‖ₑ ^ 2 + ‖w‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [norm_add_sq_real, hNw, mul_zero, add_zero, ENNReal.ofReal_add (by positivity)
      (by positivity)]
  refine ((N + w).lintegral_iSup_lt_le ?_).trans ?_
  · filter_upwards [hM, SquareIntegrable.coeFn_add N w] with ω hω hadd t ht
    rw [hω t ht, hadd t, Pi.add_apply, Pi.add_apply]
  · rw [hpyth]
    gcongr

variable [OrderBot ι]

/-- **The maximal inequality strictly before a stopping time** (Métivier 19.4–19.5, Métivier and
Pellaumail). Let `ξ n` be centered jumps at stopping times `S n` with pairwise disjoint graphs, such
that the series of the martingales `ξ n 1_{[[S n, ∞[[}` has a sum `w` in `ℳ²(E)`, and let
`N ∈ ℳ²(E)` be orthogonal to every centered jump at one of the times `S n`. If a process `M` almost
surely coincides with `N + w` strictly before the stopping time `τ`, then
`E sup_{t < τ} ‖M_t‖² ≤ 4 (‖N‖² + ∑ n, E[1_{S n < τ} (‖ξ n‖² + E[‖ξ n‖² | 𝓕_{S n −}])])`. -/
theorem IsCenteredJump.lintegral_iSup_lt_le_of_hasSum [𝓕.IsComplete P] [Countable κ]
    (h : ∀ n, IsCenteredJump (S n) (ξ n) 𝓕 P)
    (hS : Pairwise fun n m ↦ Disjoint (stochGraph (S n)) (stochGraph (S m)))
    (hw : HasSum (fun n ↦ (h n).toSquareIntegrable) w)
    (hN : ∀ n ζ (hζ : IsCenteredJump (S n) ζ 𝓕 P), ⟪N, hζ.toSquareIntegrable⟫_ℝ = 0)
    (hτ : IsStoppingTime 𝓕 τ) (hM : ∀ᵐ ω ∂P, ∀ t : ι, t < τ ω → M t ω = N t ω + w t ω) :
    ∫⁻ ω, ⨆ (t : ι) (_ : t < τ ω), ‖M t ω‖ₑ ^ 2 ∂P ≤
      4 * (‖N‖ₑ ^ 2 + ∑' n, ∫⁻ ω in {ω | S n ω < τ ω}, (‖ξ n ω‖ₑ ^ 2 +
        ENNReal.ofReal ((P[fun ω ↦ ‖ξ n ω‖ ^ 2 | 𝓕.leftMeasurableSpace (S n)]) ω)) ∂P) := by
  obtain ⟨ξ', h', W, hW, hWw, hle⟩ :=
    IsCenteredJump.exists_hasSum_toSquareIntegrable_eq_of_lt h hS hw hτ
  refine lintegral_iSup_lt_le_add hW (fun n ↦ hN n _ (h' n)) hle ?_
  filter_upwards [hM, hWw] with ω hω hωW t ht
  rw [hω t ht, hωW t ht]

end Series

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
/-- A path in discrete time is the sum of its initial value and of its increments, seen as single
jumps. Only the increments up to the current time matter. -/
private theorem add_sum_singleJump_eq {M ζ : ℕ → Ω → E} {ω : Ω} {t n : ℕ} (htn : t ≤ n)
    (h : ∀ k, k + 1 ≤ t → ζ k ω = M (k + 1) ω - M k ω) :
    M 0 ω + ∑ k ∈ Finset.range n, singleJump (fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) (ζ k) t ω =
      M t ω := by
  have hterm (k : ℕ) : singleJump (fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) (ζ k) t ω =
      if k < t then M (k + 1) ω - M k ω else 0 := by
    split_ifs with hk
    · rw [← h k hk]
      exact singleJump_of_le (WithTop.coe_le_coe.2 hk)
    · exact singleJump_of_lt (WithTop.coe_lt_coe.2 (Nat.lt_succ_of_le (not_lt.1 hk)))
  have hfilter : (Finset.range n).filter (· < t) = Finset.range t := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp_rw [hterm]
  rw [← Finset.sum_filter, hfilter, Finset.sum_range_sub (M · ω), add_sub_cancel]

/-- The maximal inequality of `MeasureTheory.Martingale.lintegral_iSup_lt_le_tsum`, for the supremum
over the times `k ≤ n`. -/
private theorem lintegral_iSup_lt_min_le {𝓕 : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    {τ : Ω → WithTop ℕ} (hM : Martingale M 𝓕 P) (hM2 : ∀ n, MemLp (M n) 2 P)
    (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) :
    ∫⁻ ω, ⨆ (k : ℕ) (_ : k < min (τ ω) (n + 1 : ℕ)), ‖M k ω‖ₑ ^ 2 ∂P ≤
      4 * (∫⁻ ω in {ω | 0 < τ ω}, ‖M 0 ω‖ₑ ^ 2 ∂P +
        ∑' k : ℕ, ∫⁻ ω in {ω | (k + 1 : ℕ) < τ ω}, (‖M (k + 1) ω - M k ω‖ₑ ^ 2 +
          ENNReal.ofReal ((P[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | 𝓕 k]) ω)) ∂P) := by
  have h (k : ℕ) :
      IsCenteredJump (fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) (M (k + 1) - M k) 𝓕 P :=
    hM.isCenteredJump_sub_of_covBy (Order.covBy_add_one k) (hM2 k) (hM2 (k + 1))
  choose ζ hζ heq hle using fun k ↦ (h k).exists_isCenteredJump_eq_on_lt hτ
  have hleft (k : ℕ) : (𝓕.leftMeasurableSpace fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) = 𝓕 k :=
    Filtration.leftMeasurableSpace_const_of_covBy (Order.covBy_add_one k)
  simp only [hleft, Pi.sub_apply] at hle
  -- The martingale `N` constant in time, equal to `M_0` on `{0 < τ}`.
  have hA : MeasurableSet[𝓕 0] {ω | 0 < τ ω} := hτ.measurableSet_gt 0
  have hN2 : MemLp ({ω | 0 < τ ω}.indicator (M 0)) 2 P :=
    (hM2 0).indicator (𝓕.le 0 _ hA).nullMeasurableSet
  have hNs : IsAESquareIntegrable (fun _ : ℕ ↦ {ω | 0 < τ ω}.indicator (M 0)) 𝓕 P :=
    (((hM.stronglyAdapted 0).indicator hA).isSquareIntegrable_const_fun hN2).isAESquareIntegrable
  set N : SquareIntegrable E P 𝓕 := .mk _ hNs
  have hNnorm : ‖N‖ₑ ^ 2 = ∫⁻ ω in {ω | 0 < τ ω}, ‖M 0 ω‖ₑ ^ 2 ∂P := by
    rw [SquareIntegrable.eNorm_mk, iSup_const,
      eLpNorm_indicator_eq_eLpNorm_restrict (𝓕.le 0 _ hA).nullMeasurableSet,
      eLpNorm_two_sq_eq_lintegral (hM2 0).aestronglyMeasurable.restrict]
  -- The sum of the first `n` modified jumps.
  have hw := hasSum_fintype fun k : Fin n ↦ (hζ k).toSquareIntegrable
  have hdisj : Pairwise fun i j : Fin n ↦ Disjoint
      (stochGraph fun _ : Ω ↦ ((i + 1 : ℕ) : WithTop ℕ))
      (stochGraph fun _ : Ω ↦ ((j + 1 : ℕ) : WithTop ℕ)) := fun i j hij ↦
    disjoint_stochGraph_iff.2 fun _ hω ↦
      absurd (Fin.ext (Nat.succ_injective (WithTop.coe_injective hω))) hij
  rw [← hNnorm]
  have hC := (SquareIntegrable.eNorm_sq_le_tsum_of_hasSum_toSquareIntegrable
    (fun k : Fin n ↦ hζ k) hdisj hw fun k ↦ hle k).trans <|
      tsum_comp_le_tsum_of_injective Fin.val_injective fun k ↦ ∫⁻ ω in {ω | (k + 1 : ℕ) < τ ω},
        (‖M (k + 1) ω - M k ω‖ₑ ^ 2 +
          ENNReal.ofReal ((P[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | 𝓕 k]) ω)) ∂P
  refine lintegral_iSup_lt_le_add hw (fun k ↦ (hζ k).inner_mk_const_eq_zero hNs) hC ?_
  filter_upwards [SquareIntegrable.coeFn_mk _ hNs, SquareIntegrable.ae_apply_eq_of_hasSum hw,
    ae_all_iff.2 fun k ↦ (hζ k).coeFn_toSquareIntegrable] with ω hNω hwω hζω t ht
  obtain ⟨htτ, htn⟩ := lt_min_iff.1 ht
  rw [hNω t, hwω t _ (hasSum_fintype _),
    indicator_of_mem (s := {ω | 0 < τ ω}) (bot_le.trans_lt htτ)]
  simp_rw [hζω _ t]
  rw [Fin.sum_univ_eq_sum_range fun k ↦ singleJump (fun _ ↦ ((k + 1 : ℕ) : WithTop ℕ)) (ζ k) t ω]
  exact (add_sum_singleJump_eq (Nat.lt_succ_iff.1 (WithTop.coe_lt_coe.1 htn)) fun k hk ↦
    heq k ω ((WithTop.coe_le_coe.2 hk).trans_lt htτ)).symm

/-- **The maximal inequality strictly before a stopping time, in discrete time** (Métivier and
Pellaumail). Let `M` be a martingale indexed by `ℕ` with values in a Hilbert space, such that every
`M n` is in `L²`, and let `τ` be a stopping time. Then
`E sup_{k < τ} ‖M_k‖² ≤
  4 (E[1_{0 < τ} ‖M_0‖²] + ∑ k, E[1_{k + 1 < τ} (‖ΔM_{k+1}‖² + E[‖ΔM_{k+1}‖² | 𝓕_k])])`,
where `ΔM_{k+1} = M_{k+1} - M_k`. The right side does not involve the jump of `M` at time `τ`. Both
sides can be infinite. -/
theorem _root_.MeasureTheory.Martingale.lintegral_iSup_lt_le_tsum {𝓕 : Filtration ℕ mΩ}
    {M : ℕ → Ω → E} {τ : Ω → WithTop ℕ} (hM : Martingale M 𝓕 P) (hM2 : ∀ n, MemLp (M n) 2 P)
    (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (k : ℕ) (_ : k < τ ω), ‖M k ω‖ₑ ^ 2 ∂P ≤
      4 * (∫⁻ ω in {ω | 0 < τ ω}, ‖M 0 ω‖ₑ ^ 2 ∂P +
        ∑' k : ℕ, ∫⁻ ω in {ω | (k + 1 : ℕ) < τ ω}, (‖M (k + 1) ω - M k ω‖ₑ ^ 2 +
          ENNReal.ofReal ((P[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | 𝓕 k]) ω)) ∂P) := by
  have hmeas (n : ℕ) : Measurable fun ω ↦
      ⨆ (k : ℕ) (_ : k < min (τ ω) (n + 1 : ℕ)), ‖M k ω‖ₑ ^ 2 := by
    refine .iSup fun k ↦ ?_
    have hk : MeasurableSet {ω | (k : WithTop ℕ) < min (τ ω) (n + 1 : ℕ)} :=
      𝓕.le k _ ((hτ.min_const (n + 1)).measurableSet_gt k)
    convert (((hM.stronglyMeasurable k).mono (𝓕.le k)).eNorm.pow_const 2).indicator hk with ω
    classical simp only [iSup_eq_if, indicator_apply, mem_ofPred_eq, bot_eq_zero']
  have hmono : Monotone fun (n : ℕ) ω ↦
      ⨆ (k : ℕ) (_ : k < min (τ ω) (n + 1 : ℕ)), ‖M k ω‖ₑ ^ 2 := fun m n hmn ω ↦
    iSup_mono fun k ↦ iSup_mono' fun hk ↦ ⟨hk.trans_le (by gcongr), le_rfl⟩
  calc ∫⁻ ω, ⨆ (k : ℕ) (_ : k < τ ω), ‖M k ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ⨆ (n : ℕ) (k : ℕ) (_ : k < min (τ ω) (n + 1 : ℕ)), ‖M k ω‖ₑ ^ 2 ∂P :=
        lintegral_mono fun ω ↦ iSup₂_le fun k hk ↦ le_iSup_of_le k <| le_iSup₂_of_le k
          (lt_min hk (WithTop.coe_lt_coe.2 k.lt_succ_self)) le_rfl
    _ = ⨆ n : ℕ, ∫⁻ ω, ⨆ (k : ℕ) (_ : k < min (τ ω) (n + 1 : ℕ)), ‖M k ω‖ₑ ^ 2 ∂P :=
        lintegral_iSup hmeas hmono
    _ ≤ _ := iSup_le (lintegral_iSup_lt_min_le hM hM2 hτ)

end TauCeti
