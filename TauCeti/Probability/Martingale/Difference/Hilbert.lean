/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Order.Monotone.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Martingale.QuadraticSums

/-!
# Orthogonality of Hilbert-valued martingale differences

A martingale indexed by any preorder has increments with integrable inner product against every
essentially bounded, almost everywhere strongly measurable coefficient at the earlier time.
That inner product has integral zero
(`MeasureTheory.Martingale.integrable_inner_increment_and_integral_eq_zero`). This uses
`TauCeti.IsRelativeCondExp.integral_inner_sub_eq_zero` and requires sigma-finiteness of the
measure trimmed to that conditioning level.

For a square-integrable martingale with values in a Hilbert space over `𝕜`, each difference
`f (j + 1) - f j` has vanishing conditional expectation given `ℱ j`, so it is orthogonal to the
`ℱ j`-measurable level `f j` (`MeasureTheory.eLpNorm_add_sq_eq_of_condExp_eq_zero`). Summing the
resulting Pythagorean identities gives the Hilbert-valued form of the orthogonality of martingale
differences: the second moment of the terminal value is the second moment of the initial value
plus the second moments of the differences. This identity also holds, with both sides infinite, when
the terminal value is not square integrable. Applied to the partial sums of a sequence of
martingale differences, it says that the second moment of a finite sum of martingale differences
is the sum of their second moments; the real-valued form of this identity is
`TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero`. Transforming each difference by
a deterministic continuous linear map keeps it a martingale difference, which bounds the second
moment of the transformed sum by the operator norms of the maps. For deterministic real weights
`w s` and a real Hilbert space, the second moment of `∑_{s < t} w s • Y s` is exactly
`∑_{s < t} (w s)² ∫ ‖Y s‖²`.

## Main results

* `MeasureTheory.Martingale.eLpNorm_sq_eq_add_sum`: orthogonality of the differences of a
  Hilbert-valued martingale indexed by `ℕ`, as an identity in `[0, ∞]`.
* `MeasureTheory.Martingale.setLIntegral_eNorm_sub_sq_eq_add`: the squared norms of consecutive
  increments add up, over an event known at the intermediate time, for Lebesgue integrals and
  without an integrability assumption; `MeasureTheory.Martingale.setIntegral_norm_sub_sq_eq_add` is
  the same identity for Bochner integrals, if the total increment is square integrable on the event.
* `MeasureTheory.Martingale.lintegral_sum_eNorm_sub_sq`: along a finite grid in any preorder, the
  expected sum of the squared increments is the second moment of the total increment.
* `MeasureTheory.lintegral_sum_eNorm_condExp_sub_sq_le`: the expected sum of the squared increments
  of `i ↦ E[h | ℱ i]` along a finite grid is at most the second moment of `h`.
* `MeasureTheory.Martingale.lintegral_eNorm_sub_sq_mono`: the second moment of an increment is at
  most that of the increment over a containing interval.
* `TauCeti.MeasureTheory.eLpNorm_sum_range_sq_of_condExp_eq_zero`: the second moment of a finite
  sum of Hilbert-valued martingale differences is the sum of their second moments.
* `TauCeti.MeasureTheory.eLpNorm_sum_range_apply_sq_le`: the second moment of
  `∑_{s < t} L s (Y s)`, for martingale differences `Y s` and continuous linear maps `L s`, is at
  most `∑_{s < t} ‖L s‖² ‖Y s‖₂²`.
* `TauCeti.MeasureTheory.integral_norm_sq_sum_range_smul_of_condExp_eq_zero`: the second moment
  of `∑_{s < t} w s • Y s`, for martingale differences `Y s` and real weights `w s`, is
  `∑_{s < t} (w s)² ∫ ‖Y s‖²`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5.
-/

public section

open Finset
open scoped ENNReal

namespace MeasureTheory

/-- A Hilbert-valued martingale increment paired with an essentially bounded coefficient
almost everywhere strongly measurable at the earlier time is integrable and has integral zero.
The time index may be any preorder. The measure trimmed to that earlier conditioning level
must be sigma-finite. -/
theorem Martingale.integrable_inner_increment_and_integral_eq_zero
    {Ω E ι : Type*} [Preorder ι] {m : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : Filtration ι m} {u : ι → Ω → E} (hu : Martingale u F μ) {i j : ι} (hij : i ≤ j)
    [SigmaFinite (μ.trim (F.le i))] {a : Ω → E}
    (ha : AEStronglyMeasurable[F i] a μ) (ha_top : MemLp a ∞ μ) :
    Integrable (fun ω ↦ inner ℝ (a ω) (u j ω - u i ω)) μ ∧
      ∫ ω, inner ℝ (a ω) (u j ω - u i ω) ∂μ = 0 := by
  have hint := ha_top.integrable_inner_of_holderConjugate (𝕜 := ℝ)
    (memLp_one_iff_integrable.2 ((hu.integrable j).sub (hu.integrable i)))
  have hce := ((hu.integrable j).isRelativeCondExp_condExp (hm := F.le i)).congr_right
    (hu.condExp_ae_eq hij)
  exact ⟨hint, hce.integral_inner_sub_eq_zero (𝕜 := ℝ)
    (hu.integrable j).sigmaIntegrable ha⟩

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

include 𝕜 in
/-- **Orthogonality of martingale differences.** For a martingale with values in a Hilbert space
over `𝕜`, the second moment of `f n` is the second moment of `f 0` plus the second moments of the
differences `f (j + 1) - f j`, `j < n`. No square integrability is assumed: the two sides are
infinite together. The filtration need not be σ-finite. -/
theorem Martingale.eLpNorm_sq_eq_add_sum {ℱ : Filtration ℕ m₀} {f : ℕ → Ω → H}
    (hf : Martingale f ℱ μ) (n : ℕ) :
    eLpNorm (f n) 2 μ ^ 2 =
      eLpNorm (f 0) 2 μ ^ 2 + ∑ j ∈ range n, eLpNorm (f (j + 1) - f j) 2 μ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    by_cases hn : SigmaFinite (μ.trim (ℱ.le n))
    · by_cases h₂ : MemLp (f (n + 1)) 2 μ
      · have hcond : μ[f (n + 1) - f n | ℱ n] =ᵐ[μ] 0 := by
          simpa using hf.condExp_sub_ae_eq (le_refl n) n.le_succ
        have hn₂ := hf.memLp_of_le n.le_succ one_le_two h₂
        have h := eLpNorm_add_sq_eq_of_condExp_eq_zero 𝕜 (ℱ.le n)
          (hf.stronglyMeasurable n).aestronglyMeasurable hn₂
          ((hf.integrable (n + 1)).sub (hf.integrable n)) (h₂.sub hn₂) hcond
        rwa [add_sub_cancel] at h
      · -- Otherwise `f n` or `f (n + 1) - f n` is not square integrable either.
        have htop {g : Ω → H} (hg : Integrable g μ) (h : ¬ MemLp g 2 μ) :
            eLpNorm g 2 μ ^ 2 = ∞ := by
          rw [TauCeti.eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable]
          exact not_lt_top_iff.1
            (mt hg.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2 h)
        rw [htop (hf.integrable _) h₂, eq_comm, ENNReal.add_eq_top]
        by_cases hn₂ : MemLp (f n) 2 μ
        · refine .inr (htop ((hf.integrable _).sub (hf.integrable _)) fun h ↦ h₂ ?_)
          simpa using hn₂.add h
        · exact .inl (htop (hf.integrable n) hn₂)
    · -- Otherwise `f n` vanishes almost everywhere.
      have h0 := hf.ae_eq_zero_of_not_sigmaFinite hn
      have h1 : f (n + 1) - f n =ᵐ[μ] f (n + 1) := h0.mono fun ω hω ↦ by simp [hω]
      rw [eLpNorm_congr_ae h0, eLpNorm_congr_ae h1]
      simp

include 𝕜 in
/-- **Pythagoras for consecutive martingale increments**, for the Lebesgue integral. For a
martingale with values in a Hilbert space over `𝕜`, `i ≤ j ≤ k` and `A` known at time `j`,
`∫_A ‖X k - X i‖² = ∫_A ‖X j - X i‖² + ∫_A ‖X k - X j‖²`. No integrability beyond that of the
martingale is assumed: both sides may be infinite. -/
theorem Martingale.setLIntegral_eNorm_sub_sq_eq_add {ι : Type*} [Preorder ι]
    {ℱ : Filtration ι m₀} {X : ι → Ω → H} (hX : Martingale X ℱ μ) {i j k : ι} (hij : i ≤ j)
    (hjk : j ≤ k) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    ∫⁻ ω in A, ‖X k ω - X i ω‖ₑ ^ 2 ∂μ =
      ∫⁻ ω in A, ‖X j ω - X i ω‖ₑ ^ 2 ∂μ + ∫⁻ ω in A, ‖X k ω - X j ω‖ₑ ^ 2 ∂μ := by
  have hsq (a b : ι) : ∫⁻ ω in A, ‖X b ω - X a ω‖ₑ ^ 2 ∂μ =
      eLpNorm (A.indicator (X b - X a)) 2 μ ^ 2 := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (ℱ.le j A hA).nullMeasurableSet,
      TauCeti.eLpNorm_two_sq_eq_lintegral
        ((hX.integrable b).sub (hX.integrable a)).aestronglyMeasurable.restrict]
    rfl
  -- From time `j` on, the increment since time `i`, cut down to `A`, is a martingale.
  have hY : Martingale (fun l : Set.Ici j ↦ X l - X i)
      (ℱ.comp (Subtype.val_monotone (p := (j ≤ ·)))) μ := by
    refine ⟨fun l ↦ ?_, fun {l m} hlm ↦ ?_⟩ <;> rw [Filtration.comp_apply]
    · exact (hX.stronglyMeasurable l).sub
        ((hX.stronglyMeasurable i).mono (ℱ.mono (hij.trans l.property)))
    · exact hX.condExp_sub_ae_eq (hij.trans l.property) hlm
  have hYA := hY.indicator (s := A) fun l ↦ by
    rw [Filtration.comp_apply]
    exact ℱ.mono l.property _ hA
  -- Apply orthogonality to the martingale with the two times `j ≤ k`.
  let σ : ℕ → Set.Ici j := fun n ↦ if n = 0 then ⟨j, le_rfl⟩ else ⟨k, hjk⟩
  have hσ : Monotone σ := monotone_nat_of_le_succ fun n ↦ by
    rcases n with _ | n <;> simp [σ, hjk]
  have h := (hYA.comp hσ).eLpNorm_sq_eq_add_sum 𝕜 1
  simp only [range_one, sum_singleton, zero_add, σ, one_ne_zero, ite_true, ite_false,
    ← Set.indicator_sub', sub_sub_sub_cancel_right] at h
  rwa [hsq, hsq, hsq]

include 𝕜 in
/-- **Pythagoras for consecutive martingale increments**, on an event known at the intermediate
time. For a martingale with values in a Hilbert space over `𝕜`, `i ≤ j ≤ k` and `A` known at time
`j` such that the increment `X k - X i` is square integrable on `A`,
`∫_A ‖X k - X i‖² = ∫_A ‖X j - X i‖² + ∫_A ‖X k - X j‖²`.
The initial value `X i` need not be square integrable. -/
theorem Martingale.setIntegral_norm_sub_sq_eq_add {ι : Type*} [Preorder ι]
    {ℱ : Filtration ι m₀} {X : ι → Ω → H} (hX : Martingale X ℱ μ) {i j k : ι} (hij : i ≤ j)
    (hjk : j ≤ k) {A : Set Ω} (hk : MemLp (X k - X i) 2 (μ.restrict A))
    (hA : MeasurableSet[ℱ j] A) :
    ∫ ω in A, ‖X k ω - X i ω‖ ^ 2 ∂μ =
      ∫ ω in A, ‖X j ω - X i ω‖ ^ 2 ∂μ + ∫ ω in A, ‖X k ω - X j ω‖ ^ 2 ∂μ := by
  have hm (a b : ι) : AEStronglyMeasurable (fun ω ↦ X b ω - X a ω) (μ.restrict A) :=
    ((hX.integrable b).sub (hX.integrable a)).aestronglyMeasurable.restrict
  have h := hX.setLIntegral_eNorm_sub_sq_eq_add 𝕜 hij hjk hA
  have hfin := ((hm i k).memLp_two_iff_lintegral_enorm_sq_lt_top.1 hk).ne
  rw [h, ENNReal.add_ne_top] at hfin
  rw [integral_norm_sq_eq_toReal_lintegral_enorm (hm i k),
    integral_norm_sq_eq_toReal_lintegral_enorm (hm i j),
    integral_norm_sq_eq_toReal_lintegral_enorm (hm j k), h, ENNReal.toReal_add hfin.1 hfin.2]

include 𝕜 in
/-- **Orthogonality of martingale increments along a grid.** For a martingale with values in a
Hilbert space over `𝕜`, indexed by any preorder, the expected sum of the squared increments along a
nondecreasing finite grid is the second moment of the total increment. No integrability is assumed:
the two sides are infinite together. The filtration need not be σ-finite. -/
theorem Martingale.lintegral_sum_eNorm_sub_sq {ι : Type*} [Preorder ι] {ℱ : Filtration ι m₀}
    {M : ι → Ω → H} (hM : Martingale M ℱ μ) {τ : ℕ → ι} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) :
    ∫⁻ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2 ∂μ =
      ∫⁻ ω, ‖M (τ n) ω - M (τ 0) ω‖ₑ ^ 2 ∂μ := by
  have hmeas (s t : ι) : AEStronglyMeasurable (M s - M t) μ :=
    ((hM.integrable s).sub (hM.integrable t)).aestronglyMeasurable
  have hsq (s t : ι) : ∫⁻ ω, ‖M s ω - M t ω‖ₑ ^ 2 ∂μ = eLpNorm (M s - M t) 2 μ ^ 2 :=
    (TauCeti.eLpNorm_two_sq_eq_lintegral (hmeas s t)).symm
  have hsum : ∫⁻ ω, ∑ i ∈ range n, ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2 ∂μ =
      ∑ i ∈ range n, eLpNorm (M (τ (i + 1)) - M (τ i)) 2 μ ^ 2 := by
    rw [lintegral_finsetSum' _ fun i _ ↦ by simpa using (hmeas _ _).eNorm.pow_const 2]
    exact sum_congr rfl fun i _ ↦ hsq _ _
  rw [hsum, hsq]
  -- Apply orthogonality to the martingale `k ↦ M (σ k) - M (σ 0)`, where `σ` is the grid `τ`
  -- frozen after its last point.
  let σ : ℕ → ι := fun k ↦ τ (min k n)
  have hσ : Monotone σ := hτ.comp_inf_right
  have hσ_eq {k : ℕ} (hk : k ≤ n) : σ k = τ k := congrArg τ (min_eq_left hk)
  have hf : Martingale (fun k ↦ M (σ k) - M (σ 0)) (ℱ.comp hσ) μ :=
    ⟨fun k ↦ ((hM.comp hσ).stronglyMeasurable k).sub
      (((hM.comp hσ).stronglyMeasurable 0).mono ((ℱ.comp hσ).mono k.zero_le)),
      fun {i _} hij ↦ (hM.comp hσ).condExp_sub_ae_eq i.zero_le hij⟩
  have h := hf.eLpNorm_sq_eq_add_sum 𝕜 n
  simp only [sub_sub_sub_cancel_right, sub_self, eLpNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at h
  rw [hσ_eq le_rfl, hσ_eq n.zero_le] at h
  rw [h]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hσ_eq (mem_range.1 hk), hσ_eq (mem_range.1 hk).le]

include 𝕜 in
/-- **Energy estimate for a closed martingale.** The expected sum of the squared increments of the
martingale `i ↦ E[h | ℱ i]`, with values in a Hilbert space over `𝕜`, along a nondecreasing finite
grid is at most the second moment of `h`. No integrability is assumed, and the filtration need not
be σ-finite. -/
theorem lintegral_sum_eNorm_condExp_sub_sq_le {ι : Type*} [Preorder ι] {ℱ : Filtration ι m₀}
    (h : Ω → H) {τ : ℕ → ι} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) :
    ∫⁻ ω, ∑ i ∈ range n, ‖μ[h | ℱ (τ (i + 1))] ω - μ[h | ℱ (τ i)] ω‖ₑ ^ 2 ∂μ ≤
      eLpNorm h 2 μ ^ 2 := by
  have hM : Martingale (fun i ↦ μ[h | ℱ i]) ℱ μ :=
    ⟨fun _ ↦ stronglyMeasurable_condExp, fun {i j} hij ↦ by
      by_cases hi : SigmaFinite (μ.trim (ℱ.le i))
      · have : SigmaFinite (μ.trim (ℱ.le j)) := sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono hij)
        exact ℱ.condExp_condExp h hij
      · simp [condExp_of_not_sigmaFinite (ℱ.le i) hi]⟩
  rw [hM.lintegral_sum_eNorm_sub_sq 𝕜 hτ]
  -- Apply orthogonality to the martingale with the two times `τ 0 ≤ τ n`.
  let σ : ℕ → ι := fun i ↦ if i = 0 then τ 0 else τ n
  have hσ : Monotone σ := monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | i <;> simp [σ, hτ (Set.mem_Iic.2 n.zero_le) Set.self_mem_Iic n.zero_le]
  have h₁ := (hM.comp hσ).eLpNorm_sq_eq_add_sum 𝕜 1
  simp only [range_one, sum_singleton, zero_add, σ, one_ne_zero, ite_true, ite_false] at h₁
  calc _ = eLpNorm (μ[h | ℱ (τ n)] - μ[h | ℱ (τ 0)]) 2 μ ^ 2 :=
        (TauCeti.eLpNorm_two_sq_eq_lintegral
          ((hM.integrable _).sub (hM.integrable _)).aestronglyMeasurable).symm
    _ ≤ eLpNorm (μ[h | ℱ (τ n)]) 2 μ ^ 2 := h₁ ▸ le_add_self
    _ ≤ eLpNorm h 2 μ ^ 2 := by gcongr; exact eLpNorm_condExp_le_eLpNorm h one_le_two

include 𝕜 in
/-- The second moment of a martingale increment is at most that of the increment over any containing
interval. No integrability is assumed. -/
theorem Martingale.lintegral_eNorm_sub_sq_mono {ι : Type*} [Preorder ι] {ℱ : Filtration ι m₀}
    {M : ι → Ω → H} (hM : Martingale M ℱ μ) {s t u v : ι} (hst : s ≤ t) (htu : t ≤ u)
    (huv : u ≤ v) :
    ∫⁻ ω, ‖M u ω - M t ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ‖M v ω - M s ω‖ₑ ^ 2 ∂μ := by
  let τ : ℕ → ι := fun i ↦ if i = 0 then s else if i = 1 then t else if i = 2 then u else v
  have hτ : Monotone τ := monotone_nat_of_le_succ fun i ↦ by
    rcases i with _ | _ | _ | i <;> simp [τ, hst, htu, huv]
  have h := hM.lintegral_sum_eNorm_sub_sq 𝕜 (hτ.monotoneOn (Set.Iic 3))
  have hv : ∫⁻ ω, ‖M v ω - M s ω‖ₑ ^ 2 ∂μ = ∫⁻ ω, ‖M (τ 3) ω - M (τ 0) ω‖ₑ ^ 2 ∂μ := by simp [τ]
  rw [hv, ← h]
  refine lintegral_mono fun ω ↦ ?_
  simpa [τ] using single_le_sum (f := fun i ↦ ‖M (τ (i + 1)) ω - M (τ i) ω‖ₑ ^ 2)
    (fun _ _ ↦ zero_le) (mem_range.2 (by norm_num : 1 < 3))

end MeasureTheory

namespace TauCeti.MeasureTheory

open _root_.MeasureTheory

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  [CompleteSpace H]

include 𝕜 in
/-- **Orthogonality of martingale differences.** If each `Y s` is `ℱ (s + 1)`-measurable and
integrable, with values in a Hilbert space over `𝕜`, and `μ[Y s | ℱ s] = 0`, then the second
moment of `∑_{s < t} Y s` is the sum of the second moments of the `Y s`, as an identity in
`[0, ∞]`. The filtration only needs to be σ-finite. -/
theorem eLpNorm_sum_range_sq_of_condExp_eq_zero [SigmaFiniteFiltration μ ℱ] {Y : ℕ → Ω → H}
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hint : ∀ s, Integrable (Y s) μ)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (t : ℕ) :
    eLpNorm (fun ω ↦ ∑ s ∈ range t, Y s ω) 2 μ ^ 2 = ∑ s ∈ range t, eLpNorm (Y s) 2 μ ^ 2 := by
  have h := (martingale_sum_range hY hint hc).eLpNorm_sq_eq_add_sum 𝕜 t
  have hdiff (j : ℕ) : ((fun ω ↦ ∑ s ∈ range (j + 1), Y s ω) - fun ω ↦ ∑ s ∈ range j, Y s ω) =
      Y j := by
    ext ω
    simp [sum_range_succ]
  simpa [hdiff] using h

include 𝕜 in
/-- The second moment of `∑_{s < t} L s (Y s)`, for martingale differences `Y s` with values in a
Banach space and continuous linear maps `L s` into a Hilbert space over `𝕜`, is at most
`∑_{s < t} ‖L s‖² ‖Y s‖₂²`. The filtration only needs to be σ-finite. -/
theorem eLpNorm_sum_range_apply_sq_le [SigmaFiniteFiltration μ ℱ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ℕ → Ω → E}
    (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s)) (hint : ∀ s, Integrable (Y s) μ)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (L : ℕ → E →L[ℝ] H) (t : ℕ) :
    eLpNorm (fun ω ↦ ∑ s ∈ range t, L s (Y s ω)) 2 μ ^ 2 ≤
      ∑ s ∈ range t, ‖L s‖ₑ ^ 2 * eLpNorm (Y s) 2 μ ^ 2 := by
  have hcL (s : ℕ) : μ[L s ∘ Y s | ℱ s] =ᵐ[μ] 0 := by
    filter_upwards [((L s).comp_condExp_comm (m := ℱ s) (hint s)).symm, hc s] with ω h₁ h₂
    simp [h₁, h₂]
  rw [eLpNorm_sum_range_sq_of_condExp_eq_zero 𝕜
    (fun s ↦ (L s).continuous.comp_stronglyMeasurable (hY s))
    (fun s ↦ (L s).integrable_comp (hint s)) hcL t]
  gcongr with s
  rw [← mul_pow]
  gcongr
  exact (L s).eLpNorm_comp_le

end TauCeti.MeasureTheory

namespace TauCeti.MeasureTheory

open _root_.MeasureTheory

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Orthogonality of weighted martingale differences.** If each `Y s` is `ℱ (s + 1)`-measurable,
integrable and square-integrable, with values in a real Hilbert space, and `μ[Y s | ℱ s] = 0`,
then for deterministic real weights `w s` the second moment of `∑_{s < t} w s • Y s` is
`∑_{s < t} (w s)² ∫ ‖Y s‖²`. The filtration only needs to be σ-finite. -/
theorem integral_norm_sq_sum_range_smul_of_condExp_eq_zero [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → H} (hY : ∀ s, StronglyMeasurable[ℱ (s + 1)] (Y s))
    (hint : ∀ s, Integrable (Y s) μ) (hY₂ : ∀ s, MemLp (Y s) 2 μ)
    (hc : ∀ s, μ[Y s | ℱ s] =ᵐ[μ] 0) (w : ℕ → ℝ) (t : ℕ) :
    ∫ ω, ‖∑ s ∈ range t, w s • Y s ω‖ ^ 2 ∂μ = ∑ s ∈ range t, w s ^ 2 * ∫ ω, ‖Y s ω‖ ^ 2 ∂μ := by
  -- `w s • Y s` is the `s`-th increment of the partial-sum martingale, weighted by the
  -- deterministic height `w s`.
  have h := (martingale_sum_range hY hint hc).integral_norm_sq_sum_bilin_sub
    (ContinuousLinearMap.lsmul ℝ ℝ) (τ := id) (n := t) (v := fun s _ ↦ w s) monotoneOn_id
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun s _ ↦ by simpa [sum_range_succ_sub_sum, Pi.smul_def] using (hY₂ s).const_smul (w s))
  simp only [id, sum_range_succ_sub_sum, ContinuousLinearMap.lsmul_apply] at h
  rw [h]
  refine sum_congr rfl fun s _ ↦ ?_
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact integral_const_mul _ _

end TauCeti.MeasureTheory
