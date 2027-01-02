/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.DilationGap
public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.GaugeLimits
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Lattice
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.SetIntegral
import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.DisjointSum
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import Mathlib.Data.Int.Log
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The uniform dilation gap forced by order continuity of the dual norm

Let `ψ` be concave and nonnegative on `(0, ∞)`. On the half-line `(0, ∞)` with Lebesgue measure,
the dual norm of the Marcinkiewicz space `M_ψ(0, ∞)` is order continuous exactly when `ψ` has a
uniform lower dilation gap: `c ψ(t) ≤ ψ(s t)` for all `t > 0`, for some `s > 1` and `c > 1`. The
gap gives order continuity on every measure space
(`TauCeti.FunctionNorm.hasOrderContinuousDualNorm_marcinkiewicz`); this file proves the converse on
the half-line. In particular, if `M_ψ(0, ∞)` is a Grothendieck space, then `ψ` has a uniform lower
dilation gap.

Without a uniform lower gap, `M_ψ(0, ∞)` contains a bounded disjoint sequence of positive elements
whose convex combinations are bounded away from zero, so by Mazur's lemma it is not weakly null. If
`ψ(0⁺) > 0`, normalised indicators of disjoint intervals in a bounded interval `(0, r]` span a copy
of `ℓ¹`. If `ψ(0⁺) = 0`, the sequence consists of disjoint copies of a dyadic profile of `ψ`. Let
`pₖ` be the slope of `ψ` on `[2ᵏ, 2ᵏ⁺¹]`, `k ∈ ℤ`. By concavity `pₖ` is nonnegative and
nonincreasing in `k`, and `∑_{j ≤ k < m} pₖ 2ᵏ = ψ(2ᵐ) - ψ(2ʲ)`. The `n`-th copy `h` takes the value
`pₖ` on an interval of length `2ᵏ` for every `k`, and the intervals of all copies are pairwise
disjoint. With `2ᵐ ≤ t < 2ᵐ⁺¹`, the truncation formula at the level `pₘ` gives `∫₀ᵗ h* ≤ 3 ψ(t)`,
and the integral of `h` over its blocks with `j ≤ k < m`, for `ψ(2ʲ)` small, gives
`ψ(t) / 4 ≤ ∫₀ᵗ h*`.

The lower bound for convex combinations holds on any measure space and along any filter `l` of
positive arguments. Without a lower gap along `l`, for every `N` and every `c > 1` there are
`l`-frequently `τ` with `ψ(N τ) ≤ c ψ(τ)`. If `x` is a convex combination of `N` positive functions
`u i` with `b ψ(τ) ≤ ∫₀^τ (u i)*` for `l`-eventually all `τ`, the superadditivity
`∑ᵢ ∫₀^τ (u i)* ≤ ∫₀^{N τ} (∑ᵢ u i)*` gives `b ψ(τ) ≤ ‖x‖ ψ(N τ) ≤ c ‖x‖ ψ(τ)`. Letting `c → 1`
gives `‖x‖ ≥ b`.

## Main results

* `TauCeti.FunctionNorm.le_norm_of_mem_convexHull_of_not_hasLowerDilationGap`: without a lower
  gap along a filter `l` of positive arguments, convex combinations of positive elements of
  `M_ψ(μ)` whose integrated rearrangements dominate `b ψ` eventually along `l` have norm at least
  `b`, on any measure space.
* `TauCeti.FunctionNorm.exists_disjoint_le_norm_of_mem_convexHull_of_not_hasLowerDilationGap_Ioi`:
  without a uniform lower gap, `M_ψ(0, ∞)` contains a disjoint sequence of positive elements in the
  unit ball that is not weakly null and whose convex combinations are bounded away from zero.
* `TauCeti.FunctionNorm.hasOrderContinuousDualNorm_marcinkiewicz_Ioi_iff`: the dual norm of
  `M_ψ(0, ∞)` is order continuous if and only if `ψ` has a uniform lower dilation gap.
* `TauCeti.FunctionNorm.hasLowerDilationGap_of_isGrothendieck_marcinkiewicz_Ioi`: if `M_ψ(0, ∞)`
  is a Grothendieck space, then `ψ` has a uniform lower dilation gap.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Proposition 5.3 and Lemma 5.4.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* B. de Pagter and F. A. Sukochev, *The Grothendieck property in Marcinkiewicz spaces*,
  arXiv:1912.01162, §5.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti.FunctionNorm

open MeasureTheory

universe v

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ψ : ℝ → ℝ}

/-! ### Convex combinations without a gap -/

/-- Let `ψ` be positive on `(0, ∞)` without a lower dilation gap along a filter `l` of positive
arguments, and let `f i`, `i ∈ s`, be classes with `b ψ(τ) ≤ ∫₀^τ (f i)*` for `l`-eventually all
`τ`. Then every weighted sum `∑ᵢ aᵢ f i` with weights summing to one has Marcinkiewicz norm at
least `b`. -/
theorem ofReal_le_marcinkiewicz_sum_smul_of_not_hasLowerDilationGap
    (hψ₀ : ∀ t, 0 < t → 0 < ψ t) {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 < t)
    (hgap : ¬HasLowerDilationGap ψ l) {ι : Type*} {s : Finset ι} {a : ι → ℝ≥0}
    (ha : ∑ i ∈ s, a i = 1) {f : ι → α →ₘ[μ] ℝ≥0∞} {b : ℝ}
    (hb : ∀ i ∈ s, ∀ᶠ τ in l,
      ENNReal.ofReal (b * ψ τ) ≤ μ.integratedDecreasingRearrangement (f i) τ) :
    ENNReal.ofReal b ≤ marcinkiewicz μ ψ (∑ i ∈ s, a i • f i) := by
  have hs : s.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ha]; exact one_ne_zero)
  set M := marcinkiewicz μ ψ (∑ i ∈ s, a i • f i)
  have key (c : ℝ) (hc : 1 < c) : ENNReal.ofReal b ≤ M * ENNReal.ofReal c := by
    -- Scales `τ` at which dilation by the number of terms raises `ψ` by at most a factor `c`.
    have hfreq : ∃ᶠ τ in l, ψ (s.card * τ) ≤ c * ψ τ := by
      rcases (Nat.one_le_iff_ne_zero.2 hs.card_pos.ne').eq_or_lt with hN | hN
      · refine ((not_hasLowerDilationGap_iff.1 hgap 2 one_lt_two c hc).and_eventually
          hl).mono fun τ ⟨_, hτ⟩ ↦ ?_
        rw [← hN, Nat.cast_one, one_mul]
        exact le_mul_of_one_le_left (hψ₀ τ hτ).le hc.le
      · exact (not_hasLowerDilationGap_iff.1 hgap s.card (by exact_mod_cast hN) c hc).mono
          fun _ h ↦ h.le
    obtain ⟨τ, hτN, hτ, hbτ⟩ :=
      (hfreq.and_eventually (hl.and ((eventually_all_finset s).2 hb))).exists
    have hψτ := hψ₀ τ hτ
    have hτ' : ENNReal.ofReal b * ENNReal.ofReal (ψ τ) ≤
        M * ENNReal.ofReal c * ENNReal.ofReal (ψ τ) :=
      calc ENNReal.ofReal b * ENNReal.ofReal (ψ τ)
          = ∑ i ∈ s, (a i : ℝ≥0∞) * ENNReal.ofReal (b * ψ τ) := by
            have ha' : ∑ i ∈ s, (a i : ℝ≥0∞) = 1 := by exact_mod_cast ha
            rw [← Finset.sum_mul, ha', one_mul, ENNReal.ofReal_mul' hψτ.le]
        _ ≤ ∑ i ∈ s, μ.integratedDecreasingRearrangement ⇑(a i • f i) τ :=
            Finset.sum_le_sum fun i hi ↦ by
              rw [μ.integratedDecreasingRearrangement_coeFn_smul]
              exact mul_le_mul_right (hbτ i hi) _
        _ ≤ M * ENNReal.ofReal (ψ (s.card * τ)) :=
            sum_integratedDecreasingRearrangement_le_marcinkiewicz_sum_mul _
              (hψ₀ _ (mul_pos (by exact_mod_cast hs.card_pos) hτ))
        _ ≤ M * ENNReal.ofReal c * ENNReal.ofReal (ψ τ) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hτN) _
    exact (ENNReal.mul_le_mul_iff_left (by simpa using hψτ) ENNReal.ofReal_ne_top).1 hτ'
  -- Let `c → 1`.
  have hlim : Tendsto (fun c : ℝ ↦ M * ENNReal.ofReal c) (𝓝[>] 1) (𝓝 M) := by
    have h1 : Tendsto ENNReal.ofReal (𝓝[>] 1) (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ))))
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inl one_ne_zero)
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- For nonnegative `u i` and weights `w i ≥ 0`, the extended norm of `∑ᵢ w i • u i` is the
weighted sum of the extended norms of the `u i`. -/
private theorem comp_eNorm_sum_smul_of_nonneg {ρ : FunctionNorm μ} {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {u : ι → ρ.space} (hu : ∀ i ∈ s, 0 ≤ u i) :
    ((∑ i ∈ s, w i • u i : ρ.space) : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm =
      ∑ i ∈ s, (w i).toNNReal • ((u i : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm) := by
  refine AEEqFun.ext ?_
  filter_upwards [AEEqFun.coeFn_comp _ continuous_eNorm
      ((∑ i ∈ s, w i • u i : ρ.space) : α →ₘ[μ] ℝ),
    coeFn_finsetSum_smul s w u,
    AEEqFun.coeFn_finsetSum s fun i ↦ (w i).toNNReal •
      ((u i : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm),
    (eventually_all_finset s).2 fun i _ ↦ AEEqFun.coeFn_smul (w i).toNNReal
      ((u i : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm),
    (eventually_all_finset s).2 fun i _ ↦ AEEqFun.coeFn_comp _ continuous_eNorm
      (u i : α →ₘ[μ] ℝ),
    (eventually_all_finset s).2 fun i hi ↦ coeFn_nonneg.2 (hu i hi)]
    with z hy hsum hsum' hsmul hU hnn
  have hnn' (i : ι) (hi : i ∈ s) : 0 ≤ w i * (u i : α → ℝ) z := mul_nonneg (hw i hi) (hnn i hi)
  rw [hy, hsum', Finset.sum_apply, Function.comp_apply, hsum,
    Real.eNorm_eq_ofReal (Finset.sum_nonneg hnn'), ENNReal.ofReal_sum_of_nonneg hnn']
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hsmul i hi, Pi.smul_apply, hU i hi, Function.comp_apply,
    Real.eNorm_eq_ofReal (hnn i hi), ENNReal.smul_def, smul_eq_mul,
    ENNReal.ofReal_mul (hw i hi), ENNReal.ofNNReal_toNNReal]

/-- Let `ψ` be positive on `(0, ∞)` without a lower dilation gap along a filter `l` of positive
arguments, and let `u i` be positive elements of `M_ψ(μ)` with `b ψ(τ) ≤ ∫₀^τ (u i)*` for
`l`-eventually all `τ`. Then every convex combination of the `u i` has norm at least `b`. -/
theorem le_norm_of_mem_convexHull_of_not_hasLowerDilationGap
    (hψ₀ : ∀ t, 0 < t → 0 < ψ t) {l : Filter ℝ} (hl : ∀ᶠ t in l, 0 < t)
    (hgap : ¬HasLowerDilationGap ψ l) {ι : Type*} {u : ι → (marcinkiewicz μ ψ).space}
    (hu₀ : ∀ i, 0 ≤ u i) {b : ℝ}
    (hb : ∀ i, ∀ᶠ τ in l, ENNReal.ofReal (b * ψ τ) ≤
      μ.integratedDecreasingRearrangement (fun x ↦ ‖(u i : α → ℝ) x‖ₑ) τ)
    {x : (marcinkiewicz μ ψ).space} (hx : x ∈ convexHull ℝ (range u)) :
    b ≤ ‖x‖ := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination s u w hw₁]
  have hU (i : ι) : ∀ᶠ τ in l, ENNReal.ofReal (b * ψ τ) ≤
      μ.integratedDecreasingRearrangement ((u i : α →ₘ[μ] ℝ).comp (‖·‖ₑ) continuous_eNorm) τ := by
    filter_upwards [hb i] with τ hτ
    rwa [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_comp _ continuous_eNorm _)]
  have h := ofReal_le_marcinkiewicz_sum_smul_of_not_hasLowerDilationGap hψ₀ hl hgap
    (by rw [← Real.toNNReal_sum_of_nonneg hw₀, hw₁, Real.toNNReal_one]) fun i _ ↦ hU i
  rw [← comp_eNorm_sum_smul_of_nonneg hw₀ fun i _ ↦ hu₀ i, ← eNormOf_def,
    ← ofReal_norm_eq_eNormOf] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h

/-! ### The dyadic profile and its disjoint copies -/

/-- The slope of `ψ` on the dyadic interval `[2 ^ k, 2 ^ (k + 1)]`. -/
private def dyadicSlope (ψ : ℝ → ℝ) (k : ℤ) : ℝ :=
  (ψ (2 ^ (k + 1)) - ψ (2 ^ k)) / 2 ^ k

private theorem dyadicSlope_mul (ψ : ℝ → ℝ) (k : ℤ) :
    dyadicSlope ψ k * 2 ^ k = ψ (2 ^ (k + 1)) - ψ (2 ^ k) :=
  div_mul_cancel₀ _ (zpow_ne_zero k two_ne_zero)

private theorem sub_nonneg_of_monotoneOn (hmono : MonotoneOn ψ (Ioi 0)) (k : ℤ) :
    0 ≤ ψ (2 ^ (k + 1)) - ψ (2 ^ k) :=
  sub_nonneg.2 (hmono (zpow_pos two_pos k) (zpow_pos two_pos _)
    (zpow_le_zpow_right₀ one_le_two (by omega)))

private theorem dyadicSlope_nonneg (hmono : MonotoneOn ψ (Ioi 0)) (k : ℤ) :
    0 ≤ dyadicSlope ψ k :=
  div_nonneg (sub_nonneg_of_monotoneOn hmono k) (zpow_pos two_pos k).le

private theorem antitone_dyadicSlope (hψ : ConcaveOn ℝ (Ioi 0) ψ) : Antitone (dyadicSlope ψ) := by
  refine antitone_int_of_succ_le fun k ↦ ?_
  have h := hψ.mul_sub_le_mul_sub one_le_two (zpow_pos two_pos k)
    (zpow_le_zpow_right₀ one_le_two (by omega : k ≤ k + 1))
  rw [mul_comm 2 ((2 : ℝ) ^ (k + 1)), mul_comm 2 ((2 : ℝ) ^ k), ← zpow_add_one₀ two_ne_zero,
    ← zpow_add_one₀ two_ne_zero] at h
  rw [dyadicSlope, dyadicSlope, div_le_div_iff₀ (zpow_pos two_pos _) (zpow_pos two_pos _)]
  linarith

/-- The `k`-th block of the `n`-th copy of the profile: an interval of length `2 ^ k` inside the
dyadic shell `(2 ^ (k + n + 1), 2 ^ (k + n + 2)]`. -/
private def block (n : ℕ) (k : ℤ) : Set ℝ :=
  Ioc (2 ^ (k + n + 2) - 2 ^ (k + 1)) (2 ^ (k + n + 2) - 2 ^ k)

private theorem measurableSet_block (n : ℕ) (k : ℤ) : MeasurableSet (block n k) :=
  measurableSet_Ioc

private theorem block_subset_shell (n : ℕ) (k : ℤ) :
    block n k ⊆ Ioc (2 ^ (k + n + 1)) (2 ^ (k + n + 2)) := by
  intro x ⟨hx₁, hx₂⟩
  have h₁ : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (k + n + 1) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  have h₂ : (2 : ℝ) ^ (k + n + 2) = 2 * 2 ^ (k + n + 1) := by
    rw [show k + n + 2 = k + n + 1 + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
  exact ⟨by linarith, by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) k]⟩

private theorem block_subset_Ioi (n : ℕ) (k : ℤ) : block n k ⊆ Ioi 0 := fun _ hx ↦
  (zpow_pos two_pos _).trans (block_subset_shell n k hx).1

private theorem restrict_block (n : ℕ) (k : ℤ) :
    volume.restrict (Ioi (0 : ℝ)) (block n k) = ENNReal.ofReal (2 ^ k) := by
  rw [Measure.restrict_apply (measurableSet_block n k), inter_eq_left.2 (block_subset_Ioi n k),
    block, Real.volume_Ioc, zpow_add_one₀ two_ne_zero]
  ring_nf

/-- A point of two blocks lies in a single dyadic shell, so `k + n = k' + n'`. -/
private theorem add_eq_of_mem_block {n n' : ℕ} {k k' : ℤ} {x : ℝ} (hx : x ∈ block n k)
    (hx' : x ∈ block n' k') : k + n = k' + n' := by
  have h := block_subset_shell n k hx
  have h' := block_subset_shell n' k' hx'
  rw [show k + n + 2 = Order.succ (k + n + 1) by rw [Order.succ_eq_add_one]; ring] at h
  rw [show k' + n' + 2 = Order.succ (k' + n' + 1) by rw [Order.succ_eq_add_one]; ring] at h'
  by_contra hne
  exact disjoint_left.1 (Monotone.pairwise_disjoint_on_Ioc_succ
    (zpow_right_mono₀ (one_le_two : (1 : ℝ) ≤ 2)) (by omega : k + n + 1 ≠ k' + n' + 1)) h h'

private theorem notMem_block_of_lt {n n' : ℕ} {k k' : ℤ} (hn : n < n') (hk : k + n = k' + n')
    {x : ℝ} (hx : x ∈ block n k) : x ∉ block n' k' := by
  intro hx'
  have hS : k' + n' + 2 = k + n + 2 := by omega
  have : (2 : ℝ) ^ (k' + 1) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
  have h₁ := hx.2
  have h₂ := hx'.1
  rw [hS] at h₂
  linarith

private theorem disjoint_block {n n' : ℕ} {k k' : ℤ} (h : (n, k) ≠ (n', k')) :
    Disjoint (block n k) (block n' k') := by
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  have hk := add_eq_of_mem_block hx hx'
  rcases lt_trichotomy n n' with hn | rfl | hn
  · exact notMem_block_of_lt hn hk hx hx'
  · exact h (by rw [show k = k' by omega])
  · exact notMem_block_of_lt hn hk.symm hx' hx

/-- The `n`-th copy of the dyadic profile of `ψ`: the value `dyadicSlope ψ k` on `block n k`. -/
private def profileCopy (ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, (block n k).indicator (fun _ ↦ ENNReal.ofReal (dyadicSlope ψ k)) x

private theorem measurable_profileCopy (ψ : ℝ → ℝ) (n : ℕ) : Measurable (profileCopy ψ n) :=
  Measurable.tsum fun k ↦ measurable_const.indicator (measurableSet_block n k)

private theorem profileCopy_of_mem {n : ℕ} {k : ℤ} {x : ℝ} (hx : x ∈ block n k) :
    profileCopy ψ n x = ENNReal.ofReal (dyadicSlope ψ k) := by
  rw [profileCopy, tsum_eq_single k fun j hj ↦ indicator_of_notMem (fun hj' ↦
    disjoint_left.1 (disjoint_block (by simp [hj])) hj' hx) _, indicator_of_mem hx]

/-- Applying `F` with `F 0 = 0` to a copy of the profile commutes with the sum over the blocks. -/
private theorem apply_profileCopy {F : ℝ≥0∞ → ℝ≥0∞} (hF : F 0 = 0) (n : ℕ) (x : ℝ) :
    F (profileCopy ψ n x) =
      ∑' k : ℤ, (block n k).indicator (fun _ ↦ F (ENNReal.ofReal (dyadicSlope ψ k))) x := by
  by_cases hx : ∃ k, x ∈ block n k
  · obtain ⟨k, hk⟩ := hx
    rw [profileCopy_of_mem hk, tsum_eq_single k fun j hj ↦ indicator_of_notMem (fun hj' ↦
      disjoint_left.1 (disjoint_block (by simp [hj])) hj' hk) _, indicator_of_mem hk]
  · simp only [not_exists] at hx
    simp [profileCopy, indicator_of_notMem (hx _), hF]

/-- Copies with different indices have disjoint supports. -/
private theorem profileCopy_eq_zero_or {n n' : ℕ} (h : n ≠ n') (x : ℝ) :
    profileCopy ψ n x = 0 ∨ profileCopy ψ n' x = 0 := by
  by_cases hx : ∃ k, x ∈ block n k
  · obtain ⟨k, hk⟩ := hx
    refine Or.inr (tsum_eq_zero_iff.2 fun k' ↦ indicator_of_notMem (fun hk' ↦
      disjoint_left.1 (disjoint_block (by simp [h])) hk hk') _)
  · simp only [not_exists] at hx
    exact Or.inl (tsum_eq_zero_iff.2 fun k ↦ indicator_of_notMem (hx k) _)

private theorem lintegral_profileCopy_sub (ψ : ℝ → ℝ) (n : ℕ) (c : ℝ≥0∞) :
    ∫⁻ x, (profileCopy ψ n x - c) ∂volume.restrict (Ioi 0) =
      ∑' k : ℤ, (ENNReal.ofReal (dyadicSlope ψ k) - c) * ENNReal.ofReal (2 ^ k) := by
  simp_rw [apply_profileCopy (F := (· - c)) (zero_tsub c)]
  rw [lintegral_tsum_indicator_const fun k ↦ (measurableSet_block n k).nullMeasurableSet]
  simp_rw [restrict_block]

private theorem setLIntegral_profileCopy_block (ψ : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    ∫⁻ x in block n k, profileCopy ψ n x ∂volume.restrict (Ioi 0) =
      ENNReal.ofReal (dyadicSlope ψ k) * ENNReal.ofReal (2 ^ k) := by
  rw [setLIntegral_congr_fun (measurableSet_block n k) fun _ hx ↦ profileCopy_of_mem hx,
    setLIntegral_const, restrict_block]

/-- Concavity gives `ψ(2ᵐ⁺¹) ≤ 2 ψ(2ᵐ)`. -/
private theorem apply_zpow_add_one_le (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t)
    (m : ℤ) : ψ (2 ^ (m + 1)) ≤ 2 * ψ (2 ^ m) := by
  rw [zpow_add_one₀ two_ne_zero, mul_comm]
  exact hψ.apply_mul_le_mul_apply hψ₀ one_le_two (zpow_pos two_pos m)

/-- Above the level `pₘ` only the blocks with `k < m` contribute to `∫ (h - pₘ)`, and their
contributions telescope to at most `ψ(2ᵐ)`. -/
private theorem tsum_sub_dyadicSlope_mul_le (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) (m : ℤ) :
    ∑' k : ℤ, (ENNReal.ofReal (dyadicSlope ψ k) - ENNReal.ofReal (dyadicSlope ψ m)) *
      ENNReal.ofReal (2 ^ k) ≤ ENNReal.ofReal (ψ (2 ^ m)) := by
  have hmono := hψ.monotoneOn_Ioi_of_nonneg hψ₀
  set p := dyadicSlope ψ
  refine tsum_le_of_sum_le' zero_le fun s ↦ ?_
  obtain ⟨j₀, hj₀⟩ := s.bddBelow
  set j := min j₀ m
  calc ∑ k ∈ s, (ENNReal.ofReal (p k) - ENNReal.ofReal (p m)) * ENNReal.ofReal (2 ^ k)
      = ∑ k ∈ s with k < m,
          (ENNReal.ofReal (p k) - ENNReal.ofReal (p m)) * ENNReal.ofReal (2 ^ k) := by
        refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
        by_contra! hmk
        exact hk (by rw [tsub_eq_zero_of_le
          (ENNReal.ofReal_le_ofReal (antitone_dyadicSlope hψ hmk)), zero_mul])
    _ ≤ ∑ k ∈ Finset.Ico j m,
          (ENNReal.ofReal (p k) - ENNReal.ofReal (p m)) * ENNReal.ofReal (2 ^ k) :=
        Finset.sum_le_sum_of_subset fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          exact Finset.mem_Ico.2 ⟨(min_le_left _ _).trans (hj₀ hk.1), hk.2⟩
    _ ≤ ∑ k ∈ Finset.Ico j m, ENNReal.ofReal (ψ (2 ^ (k + 1)) - ψ (2 ^ k)) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [← dyadicSlope_mul, ENNReal.ofReal_mul (dyadicSlope_nonneg hmono k)]
          gcongr
          exact tsub_le_self
    _ = ENNReal.ofReal (ψ (2 ^ m) - ψ (2 ^ j)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sub_nonneg_of_monotoneOn hmono k,
          Finset.sum_Ico_int_sub_of_le (fun k ↦ ψ (2 ^ k)) (min_le_right _ _)]
    _ ≤ ENNReal.ofReal (ψ (2 ^ m)) :=
        ENNReal.ofReal_le_ofReal (by linarith [hψ₀ _ (zpow_pos two_pos j)])

/-- Each copy of the profile has `∫₀ᵗ h* ≤ 3 ψ(t)`. -/
private theorem integratedDecreasingRearrangement_profileCopy_le (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (volume.restrict (Ioi (0 : ℝ))).integratedDecreasingRearrangement (profileCopy ψ n) t ≤
      3 * ENNReal.ofReal (ψ t) := by
  have hmono := hψ.monotoneOn_Ioi_of_nonneg hψ₀
  set m := Int.log 2 t
  have hm₁ : (2 : ℝ) ^ m ≤ t := by exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two ht
  have hm₂ : t < 2 ^ (m + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) one_lt_two t
  have hpow : (0 : ℝ) < 2 ^ m := zpow_pos two_pos m
  set p := dyadicSlope ψ
  -- Test the truncation formula at the level `p m`. The level term is
  -- `t p m ≤ 2 (ψ(2ᵐ⁺¹) - ψ(2ᵐ)) ≤ 2 ψ(2ᵐ)`.
  have hlevel : ENNReal.ofReal t * ENNReal.ofReal (p m) ≤ ENNReal.ofReal (2 * ψ (2 ^ m)) := by
    rw [← ENNReal.ofReal_mul ht.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdouble := apply_zpow_add_one_le hψ hψ₀ m
    have hpm := dyadicSlope_nonneg hmono m
    have hmul := dyadicSlope_mul ψ m
    have : t * p m ≤ 2 ^ (m + 1) * p m := mul_le_mul_of_nonneg_right hm₂.le hpm
    rw [zpow_add_one₀ two_ne_zero] at this
    nlinarith
  calc (volume.restrict (Ioi (0 : ℝ))).integratedDecreasingRearrangement (profileCopy ψ n) t
      ≤ ∫⁻ x, (profileCopy ψ n x - ENNReal.ofReal (p m)) ∂volume.restrict (Ioi 0) +
          ENNReal.ofReal t * ENNReal.ofReal (p m) :=
        Measure.integratedDecreasingRearrangement_le_lintegral_sub _
          (measurable_profileCopy ψ n).aemeasurable t _
    _ ≤ ENNReal.ofReal (ψ (2 ^ m)) + ENNReal.ofReal (2 * ψ (2 ^ m)) := by
        rw [lintegral_profileCopy_sub]
        exact add_le_add (tsum_sub_dyadicSlope_mul_le hψ hψ₀ m) hlevel
    _ ≤ 3 * ENNReal.ofReal (ψ t) := by
        have hψm := hmono hpow ht hm₁
        rw [← ENNReal.ofReal_add (hψ₀ _ hpow) (by linarith [hψ₀ _ hpow]),
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The blocks `j ≤ k < m` of a copy have total measure at most `2ᵐ - 2ʲ`. -/
private theorem restrict_biUnion_block_le (n : ℕ) {j m : ℤ} (hjm : j ≤ m) :
    volume.restrict (Ioi (0 : ℝ)) (⋃ k ∈ Finset.Ico j m, block n k) ≤
      ENNReal.ofReal (2 ^ m - 2 ^ j) :=
  calc volume.restrict (Ioi (0 : ℝ)) (⋃ k ∈ Finset.Ico j m, block n k)
      ≤ ∑ k ∈ Finset.Ico j m, volume.restrict (Ioi (0 : ℝ)) (block n k) :=
        measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (2 ^ m - 2 ^ j) := by
        simp_rw [restrict_block]
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (zpow_pos two_pos k).le,
          ← Finset.sum_Ico_int_sub_of_le (fun k ↦ (2 : ℝ) ^ k) hjm]
        refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [zpow_add_one₀ two_ne_zero]
        ring

/-- The integral of a copy over its blocks `j ≤ k < m` telescopes to `ψ(2ᵐ) - ψ(2ʲ)`. -/
private theorem setLIntegral_biUnion_block (hmono : MonotoneOn ψ (Ioi 0)) (n : ℕ) {j m : ℤ}
    (hjm : j ≤ m) :
    ∫⁻ x in ⋃ k ∈ Finset.Ico j m, block n k, profileCopy ψ n x ∂volume.restrict (Ioi 0) =
      ENNReal.ofReal (ψ (2 ^ m) - ψ (2 ^ j)) := by
  have hdisj : (↑(Finset.Ico j m) : Set ℤ).PairwiseDisjoint (block n) := fun k _ k' _ hkk' ↦
    disjoint_block (by simp [hkk'])
  rw [lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_block _ _]
  simp_rw [setLIntegral_profileCopy_block]
  rw [← Finset.sum_Ico_int_sub_of_le (fun k ↦ ψ (2 ^ k)) hjm,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sub_nonneg_of_monotoneOn hmono k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← dyadicSlope_mul, ENNReal.ofReal_mul (dyadicSlope_nonneg hmono k)]

/-- If `ψ(0⁺) = 0`, each copy of the profile has `ψ(τ) / 4 ≤ ∫₀^τ h*`. -/
private theorem le_integratedDecreasingRearrangement_profileCopy (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 < ψ t) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) (n : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    ENNReal.ofReal (1 / 4 * ψ τ) ≤
      (volume.restrict (Ioi (0 : ℝ))).integratedDecreasingRearrangement (profileCopy ψ n) τ := by
  have hψ₀' (t : ℝ) (ht : 0 < t) : 0 ≤ ψ t := (hψ₀ t ht).le
  have hmono := hψ.monotoneOn_Ioi_of_nonneg hψ₀'
  have hpow (k : ℤ) : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set m := Int.log 2 τ
  have hm₁ : (2 : ℝ) ^ m ≤ τ := by exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two hτ
  have hm₂ : τ < 2 ^ (m + 1) := by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) one_lt_two τ
  -- Choose `j ≤ m` with `ψ(2ʲ) < ψ(2ᵐ) / 2`, using `ψ(0⁺) = 0`.
  obtain ⟨δ, hδ, hδψ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (h0.eventually (gt_mem_nhds (half_pos (hψ₀ _ (hpow m)))))
  rw [mem_Ioi] at hδ
  set j := min m (Int.log 2 δ - 1)
  have hjδ : (2 : ℝ) ^ j < δ :=
    calc (2 : ℝ) ^ j ≤ 2 ^ (Int.log 2 δ - 1) := zpow_le_zpow_right₀ one_le_two (min_le_right _ _)
      _ < 2 ^ Int.log 2 δ := zpow_lt_zpow_right₀ one_lt_two (by omega)
      _ ≤ δ := by exact_mod_cast Int.zpow_log_le_self (b := 2) one_lt_two hδ
  have hψj : ψ (2 ^ j) < ψ (2 ^ m) / 2 := hδψ ⟨hpow j, hjδ⟩
  have hjm : j ≤ m := min_le_left _ _
  -- `ψ(τ) ≤ ψ(2ᵐ⁺¹) ≤ 2 ψ(2ᵐ)`.
  have hψτ : ψ τ ≤ 2 * ψ (2 ^ m) :=
    (hmono hτ (hpow _) hm₂.le).trans (apply_zpow_add_one_le hψ hψ₀' m)
  calc ENNReal.ofReal (1 / 4 * ψ τ) ≤ ENNReal.ofReal (ψ (2 ^ m) - ψ (2 ^ j)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ x in ⋃ k ∈ Finset.Ico j m, block n k, profileCopy ψ n x ∂volume.restrict (Ioi 0) :=
        (setLIntegral_biUnion_block hmono n hjm).symm
    _ ≤ _ := Measure.setLIntegral_le_integratedDecreasingRearrangement _ _
        ((restrict_biUnion_block_le n hjm).trans
          (ENNReal.ofReal_le_ofReal (by linarith [hpow j])))

/-! ### The half-line -/

/-- The case `ψ(0⁺) = 0`: a third of the copies of the dyadic profile lie in the unit ball of
`M_ψ(0, ∞)` and have `ψ(τ) / 12 ≤ ∫₀^τ h*`, so their convex combinations have norm at least
`1 / 12`. -/
private theorem exists_disjoint_le_norm_of_mem_convexHull_of_tendsto (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 < ψ t) (h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0))
    (hgap : ¬HasLowerDilationGap ψ (𝓟 (Ioi 0))) :
    ∃ u : ℕ → (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space,
      (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      ∃ c > 0, ∀ x ∈ convexHull ℝ (range u), c ≤ ‖x‖ := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hψ₀' (t : ℝ) (ht : 0 < t) : 0 ≤ ψ t := (hψ₀ t ht).le
  set h : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ 3⁻¹ * profileCopy ψ n x
  have hmeas (n : ℕ) : Measurable (h n) := (measurable_profileCopy ψ n).const_mul _
  set F : ℕ → ℝ →ₘ[μ] ℝ≥0∞ := fun n ↦ AEEqFun.mk (h n) (hmeas n).aestronglyMeasurable
  have hF (n : ℕ) : ⇑(F n) =ᵐ[μ] h n := AEEqFun.coeFn_mk _ _
  have hF1 (n : ℕ) : marcinkiewicz μ ψ (F n) ≤ 1 :=
    (marcinkiewicz_le_iff ENNReal.one_ne_top).2 fun t ht ↦ by
      rw [μ.integratedDecreasingRearrangement_congr_ae (hF n),
        μ.integratedDecreasingRearrangement_const_mul, one_mul]
      calc 3⁻¹ * μ.integratedDecreasingRearrangement (profileCopy ψ n) t
          ≤ 3⁻¹ * (3 * ENNReal.ofReal (ψ t)) := by
            gcongr
            exact integratedDecreasingRearrangement_profileCopy_le hψ hψ₀' n ht
        _ = ENNReal.ofReal (ψ t) := ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)
  choose u hu₀ hue hun using fun n ↦ exists_mem_space_of_map_lt_top ((hF1 n).trans_lt
    ENNReal.one_lt_top)
  have hue' (n : ℕ) : (fun x ↦ ‖(u n : ℝ → ℝ) x‖ₑ) =ᵐ[μ] h n := (hue n).trans (hF n)
  have hnonneg (n : ℕ) : 0 ≤ u n := coeFn_nonneg.1 (hu₀ n)
  have hlow (n : ℕ) (τ : ℝ) (hτ : 0 < τ) : ENNReal.ofReal (1 / 12 * ψ τ) ≤
      μ.integratedDecreasingRearrangement (fun x ↦ ‖(u n : ℝ → ℝ) x‖ₑ) τ := by
    rw [μ.integratedDecreasingRearrangement_congr_ae (hue' n),
      μ.integratedDecreasingRearrangement_const_mul,
      show 1 / 12 * ψ τ = 3⁻¹ * (1 / 4 * ψ τ) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos three_pos, ENNReal.ofReal_ofNat]
    gcongr
    exact le_integratedDecreasingRearrangement_profileCopy hψ hψ₀ h0 n hτ
  refine ⟨u, hnonneg, fun n ↦ ?_, fun i j hij ↦ ?_, 1 / 12, by norm_num, fun x hx ↦ ?_⟩
  · rw [norm_def, hun n]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hF1 n)
  · dsimp only
    rw [← abs_of_nonneg (hnonneg i), ← abs_of_nonneg (hnonneg j)]
    refine abs_inf_abs_eq_zero_of_ae_eq_zero_or_eq_zero ?_
    filter_upwards [hue' i, hue' j] with x hi hj
    rw [← eNorm_eq_zero, hi, ← eNorm_eq_zero (a := (u j : ℝ → ℝ) x), hj]
    exact (profileCopy_eq_zero_or (ψ := ψ) hij x).imp (by simp [h, ·]) (by simp [h, ·])
  · exact le_norm_of_mem_convexHull_of_not_hasLowerDilationGap hψ₀
      (eventually_mem_principal _) hgap hnonneg (fun n ↦ eventually_principal.2 (hlow n)) hx

/-- The case `ψ(0⁺) > 0`: normalised indicators of disjoint intervals in a bounded interval
`(0, r]` span a copy of `ℓ¹`, so their convex combinations are bounded away from zero. -/
private theorem exists_disjoint_le_norm_of_mem_convexHull_of_not_tendsto
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) (h0 : ¬Tendsto ψ (𝓝[>] 0) (𝓝 0)) :
    ∃ u : ℕ → (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space,
      (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      ∃ c > 0, ∀ x ∈ convexHull ℝ (range u), c ≤ ‖x‖ := by
  classical
  -- The Lebesgue interval `(0, ∞)` is the half-line.
  have hγ : Ioi 0 ∩ {t : ℝ | ENNReal.ofReal t < ∞} = Ioi 0 := by simp
  have h := exists_disjoint_le_norm_sum_of_not_tendsto_nhdsGT_zero_positiveInterval hψ hψ₀
    ENNReal.zero_lt_top h0
  rw [hγ] at h
  obtain ⟨u, hu₀, hu₁, hud, -, c, hc, hl⟩ := h
  refine ⟨u, hu₀, hu₁, hud, c, hc, fun x hx ↦ ?_⟩
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination s u w hw₁]
  calc c = c * ∑ n ∈ s, |w n| := by
        rw [Finset.sum_congr rfl fun n hn ↦ abs_of_nonneg (hw₀ n hn), hw₁, mul_one]
    _ ≤ ‖∑ n ∈ s, w n • u n‖ := hl s w

/-- Let `ψ` be concave and nonnegative on `(0, ∞)` without a uniform lower dilation gap. Then the
Marcinkiewicz space `M_ψ(0, ∞)` on the half-line contains a disjoint sequence of positive elements
of norm at most one that is not weakly null, and whose convex combinations have norm bounded away
from zero. -/
theorem exists_disjoint_le_norm_of_mem_convexHull_of_not_hasLowerDilationGap_Ioi
    (hψ : ConcaveOn ℝ (Ioi 0) ψ) (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t)
    (hgap : ¬HasLowerDilationGap ψ (𝓟 (Ioi 0))) :
    ∃ u : ℕ → (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space,
      (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧ Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧
      (∃ φ : StrongDual ℝ (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space,
        ¬Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) ∧
      ∃ c > 0, ∀ x ∈ convexHull ℝ (range u), c ≤ ‖x‖ := by
  obtain ⟨u, hu₀, hu₁, hud, c, hc, hconv⟩ : ∃ u : ℕ → (marcinkiewicz
      (volume.restrict (Ioi (0 : ℝ))) ψ).space, (∀ n, 0 ≤ u n) ∧ (∀ n, ‖u n‖ ≤ 1) ∧
      Pairwise (fun i j ↦ u i ⊓ u j = 0) ∧ ∃ c > 0, ∀ x ∈ convexHull ℝ (range u), c ≤ ‖x‖ := by
    by_cases h0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)
    · exact exists_disjoint_le_norm_of_mem_convexHull_of_tendsto hψ
        (fun _ ht ↦ apply_pos_of_not_hasLowerDilationGap hψ hψ₀
          (eventually_mem_principal _) hgap ht) h0 hgap
    · exact exists_disjoint_le_norm_of_mem_convexHull_of_not_tendsto hψ hψ₀ h0
  refine ⟨u, hu₀, hu₁, hud, ?_, c, hc, hconv⟩
  -- By Mazur's lemma a weakly null sequence has `0` in the closure of its convex hull.
  by_contra! hnull
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ 0)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ by simpa using hnull φ
  have hclosed : IsClosed {x : (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space |
      c ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm
  have := closure_minimal (fun x hx ↦ hconv x hx) hclosed
    (mem_closure_convexHull_range_of_tendsto_weak hweak)
  exact hc.not_ge (by simpa using this)

/-- On the half-line `(0, ∞)` with Lebesgue measure, let `ψ` be concave and nonnegative on
`(0, ∞)`. The dual norm of the Marcinkiewicz space `M_ψ(0, ∞)` is order continuous if and only if
`ψ` has a uniform lower dilation gap. -/
theorem hasOrderContinuousDualNorm_marcinkiewicz_Ioi_iff (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t) :
    HasOrderContinuousDualNorm.{v} (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space ↔
      HasLowerDilationGap ψ (𝓟 (Ioi 0)) := by
  refine ⟨fun h ↦ ?_, hasOrderContinuousDualNorm_marcinkiewicz hψ hψ₀⟩
  by_contra hgap
  obtain ⟨u, hu₀, hu₁, hud, ⟨φ, hφ⟩, -⟩ :=
    exists_disjoint_le_norm_of_mem_convexHull_of_not_hasLowerDilationGap_Ioi hψ hψ₀ hgap
  exact hφ (hasOrderContinuousDualNorm_iff_hasWeaklyNullBoundedDisjointPositiveSequences.1 h
    u hu₀ hu₁ hud φ)

/-- On the half-line `(0, ∞)` with Lebesgue measure, let `ψ` be concave and nonnegative on
`(0, ∞)`. If the Marcinkiewicz space `M_ψ(0, ∞)` is a Grothendieck space, then `ψ` has a uniform
lower dilation gap. -/
theorem hasLowerDilationGap_of_isGrothendieck_marcinkiewicz_Ioi (hψ : ConcaveOn ℝ (Ioi 0) ψ)
    (hψ₀ : ∀ t, 0 < t → 0 ≤ ψ t)
    (h : IsGrothendieck ℝ (marcinkiewicz (volume.restrict (Ioi (0 : ℝ))) ψ).space) :
    HasLowerDilationGap ψ (𝓟 (Ioi 0)) :=
  (hasOrderContinuousDualNorm_marcinkiewicz_Ioi_iff.{0} hψ hψ₀).1 h.hasOrderContinuousDualNorm

end TauCeti.FunctionNorm
