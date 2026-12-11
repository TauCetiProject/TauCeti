/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Gundy.TwoSided

/-!
# The Gundy decomposition of a Banach-valued martingale

Let `f` be a martingale indexed by `ℕ` with values in a real Banach space, on a filtration whose
levels are σ-finite, and let `a ≥ 0` be a height. The Gundy decomposition writes `f = g + b + h`
as a sum of three martingales for the same filtration such that, at every time `n`,

* the good part is bounded: `‖gₙ‖ ≤ 2a` almost everywhere, and `‖gₙ‖₁ ≤ 3‖fₙ‖₁`;
* the bad part vanishes off a small set: `a · μ {∃ j ≤ n, bⱼ ≠ 0} ≤ 3‖fₙ‖₁`;
* the third part has small variation: `∑_{k < n} ‖hₖ₊₁ - hₖ‖₁ ≤ 4‖fₙ‖₁`.

The initial value is split at the height: `g₀ = 1_{‖f₀‖ < a} f₀`, `b₀ = 1_{‖f₀‖ ≥ a} f₀` and
`h₀ = 0`. A step at which `f` does not move almost everywhere is a step at which none of the
three parts moves, so finitely many nonzero differences of `f` give finitely many nonzero
differences of each part.

This is the main tool for passing from strong or weak `Lᵖ` bounds of martingale transforms to
weak-type `(1, 1)` bounds: the good part is bounded with controlled `L¹` norm, so it is controlled
in every `Lᵖ`; the bad part is controlled by the measure of the set where it is nonzero, and the
third part by its variation.

## Implementation notes

The decomposition is derived from the two-sided one,
`MeasureTheory.Martingale.exists_gundy_decomposition_int`, applied to `f` extended by `f 0` before
time `0`, on the filtration extended by `ℱ 0`. The extension does not move before time `0`, so
neither do its parts; their limits at `-∞` are therefore almost everywhere their values at time `0`,
which is the split initial value. Adding to each part a null function known at time `0` makes these
initial values exact. The running maximum of the bad part dominates its values at the times
`j ≤ n`, which bounds the set where one of them is nonzero.

## Main result

* `MeasureTheory.Martingale.exists_gundy_decomposition`: the Gundy decomposition of a Banach-valued
  martingale on a σ-finite filtration indexed by `ℕ`.

## References

* R. F. Gundy, *A decomposition for `L¹`-bounded martingales*, Ann. Math. Statist. 39 (1968),
  134–138, Theorem 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Theorem 3.4.1.
* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31,
  Theorem 6.2.
-/

public section

noncomputable section

open Filter Finset Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Martingale

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

/-- A process indexed by `ℤ` that does not move almost everywhere at negative times is almost
everywhere equal at time `0` to its limit at `-∞`. -/
private theorem ae_eq_of_tendsto_atBot {X : ℤ → Ω → E} {L : Ω → E}
    (hX : ∀ n < 0, X (n + 1) =ᵐ[μ] X n) (hL : ∀ᵐ ω ∂μ, Tendsto (X · ω) atBot (𝓝 (L ω))) :
    X 0 =ᵐ[μ] L := by
  have h : ∀ᵐ ω ∂μ, ∀ n : ℤ, n < 0 → X (n + 1) ω = X n ω := by
    refine ae_all_iff.2 fun n ↦ ?_
    by_cases hn : n < 0
    · exact (hX n hn).mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun ω h ↦ absurd h hn
  filter_upwards [h, hL] with ω h₁ h₂
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₂
  filter_upwards [eventually_le_atBot 0] with n hn
  induction n, hn using Int.leInductionDown with
  | base => rfl
  | pred k hk ih => rw [ih, ← h₁ (k - 1) (by omega), sub_add_cancel]

/-- The level sets of the running maximum contain the events where a value up to time `n` is
nonzero. -/
private theorem measure_exists_ne_zero_le (b : ℤ → Ω → E) (n : ℕ) :
    μ {ω | ∃ j ≤ n, b j ω ≠ 0} ≤ μ {ω | 0 < TauCeti.runningMax b n ω} :=
  measure_mono fun _ ⟨j, hj, hne⟩ ↦
    TauCeti.lt_runningMax_iff.2 ⟨j, by exact_mod_cast hj, by simpa using hne⟩

/-- The steps between nonnegative times up to `n` are among the steps up to `n`. -/
private theorem sum_eLpNorm_sub_le_tsum (h : ℤ → Ω → E) (n : ℕ) :
    ∑ k ∈ range n, eLpNorm (h ((k + 1 : ℕ) : ℤ) - h k) 1 μ ≤
      ∑' j : {k : ℤ // k ≤ n}, eLpNorm (h j - h (j - 1)) 1 μ :=
  calc ∑ k ∈ range n, eLpNorm (h ((k + 1 : ℕ) : ℤ) - h k) 1 μ
      = ∑' k : Fin n, eLpNorm (h ((k : ℕ) + 1 : ℤ) - h ((k : ℕ) + 1 - 1 : ℤ)) 1 μ := by
        rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    _ ≤ ∑' j : {k : ℤ // k ≤ n}, eLpNorm (h j - h (j - 1)) 1 μ :=
        tsum_comp_le_tsum_of_injective
          (f := fun k : Fin n ↦ (⟨(k : ℕ) + 1, by omega⟩ : {k : ℤ // k ≤ n}))
          (fun i j hij ↦ Fin.ext (by simpa using congrArg Subtype.val hij))
          fun j : {k : ℤ // k ≤ n} ↦ eLpNorm (h j - h (j - 1)) 1 μ

variable [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m}

/-- Adding a null function known at time `0` to every value of a martingale gives a martingale. -/
private theorem add_of_ae_eq_zero {X : ℕ → Ω → E} (hX : Martingale X ℱ μ) {c : Ω → E}
    (hc : StronglyMeasurable[ℱ 0] c) (hc₀ : c =ᵐ[μ] 0) : Martingale (fun n ↦ X n + c) ℱ μ :=
  hX.add ⟨fun n ↦ hc.mono (ℱ.mono n.zero_le), fun _ _ _ ↦
    (condExp_congr_ae hc₀).trans (by rw [condExp_zero]; exact hc₀.symm)⟩

variable {f : ℕ → Ω → E}

/-- The Gundy decomposition, with the initial value split at the height almost everywhere. It is
the two-sided decomposition of `f` extended by `f 0` before time `0`. -/
private theorem exists_gundy_decomposition_ae [SigmaFiniteFiltration μ ℱ]
    (hf : Martingale f ℱ μ) (a : ℝ≥0) :
    ∃ g b h : ℕ → Ω → E, Martingale g ℱ μ ∧ Martingale b ℱ μ ∧ Martingale h ℱ μ ∧
      (∀ n, f n = g n + b n + h n) ∧
      g 0 =ᵐ[μ] {ω | ‖f 0 ω‖ < a}.indicator (f 0) ∧
      b 0 =ᵐ[μ] {ω | (a : ℝ) ≤ ‖f 0 ω‖}.indicator (f 0) ∧ h 0 =ᵐ[μ] 0 ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n →
        g (n + 1) =ᵐ[μ] g n ∧ b (n + 1) =ᵐ[μ] b n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      ∀ n, (∀ᵐ ω ∂μ, ‖g n ω‖ ≤ 2 * a) ∧ eLpNorm (g n) 1 μ ≤ 3 * eLpNorm (f n) 1 μ ∧
        (a : ℝ≥0∞) * μ {ω | ∃ j ≤ n, b j ω ≠ 0} ≤ 3 * eLpNorm (f n) 1 μ ∧
        ∑ k ∈ range n, eLpNorm (h (k + 1) - h k) 1 μ ≤ 4 * eLpNorm (f n) 1 μ := by
  have hτ : Monotone Int.toNat := fun _ _ h ↦ Int.toNat_le_toNat h
  have hF : ∀ᵐ ω ∂μ, Tendsto (fun n : ℤ ↦ f n.toNat ω) atBot (𝓝 (f 0 ω)) :=
    ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun n hn ↦ by
      simp [Int.toNat_of_nonpos hn])
  obtain ⟨g, b, h, hg, hb, hh, hsum, hlim, hstep, hbd⟩ :=
    (hf.comp hτ).exists_gundy_decomposition_int hF a
  -- Before time `0` the extension does not move, so the parts at time `0` are their limits.
  have hstep₀ (n : ℤ) (hn : n < 0) := hstep n <| .of_eq <| by
    rw [Int.toNat_of_nonpos hn.le, Int.toNat_of_nonpos (by omega)]
  have hr : (ℱ.comp hτ).comp Nat.mono_cast = ℱ := Filtration.ext <| funext fun n ↦ by simp
  have hrest {X : ℤ → Ω → E} (hX : Martingale X (ℱ.comp hτ) μ) :
      Martingale (fun n : ℕ ↦ X n) ℱ μ := by
    rw [← hr]
    exact hX.comp Nat.mono_cast
  refine ⟨fun n ↦ g n, fun n ↦ b n, fun n ↦ h n, hrest hg, hrest hb, hrest hh, fun n ↦ hsum n,
    ae_eq_of_tendsto_atBot (fun n hn ↦ (hstep₀ n hn).1) (hlim.mono fun _ h ↦ h.1),
    ae_eq_of_tendsto_atBot (fun n hn ↦ (hstep₀ n hn).2.1) (hlim.mono fun _ h ↦ h.2.1),
    ae_eq_of_tendsto_atBot (L := 0) (fun n hn ↦ (hstep₀ n hn).2.2) (hlim.mono fun _ h ↦ h.2.2),
    fun n hn ↦ ?_, fun n ↦ ⟨(hbd n).1, (hbd n).2.1,
      (hbd n).2.2.1.trans' (by gcongr (a : ℝ≥0∞) * ?_; exact measure_exists_ne_zero_le b n),
      (hbd n).2.2.2.trans' (sum_eLpNorm_sub_le_tsum h n)⟩⟩
  have hs := hstep n (by
    rwa [show ((n : ℤ) + 1).toNat = n + 1 by omega, Int.toNat_natCast])
  simpa only [Nat.cast_add, Nat.cast_one] using hs

/-- **The Gundy decomposition.** A martingale `f` indexed by `ℕ` with values in a real Banach space,
on a filtration with σ-finite levels, splits at any height `a ≥ 0` as `f = g + b + h`, a sum of
three martingales for the same filtration. The initial value is split at the height,
`g₀ = 1_{‖f₀‖ < a} f₀`, `b₀ = 1_{‖f₀‖ ≥ a} f₀` and `h₀ = 0`, and a step at which `f` does not
move almost everywhere is a step at which none of the three parts moves. At every time `n`:

* `‖gₙ‖ ≤ 2a` almost everywhere and `‖gₙ‖₁ ≤ 3‖fₙ‖₁`;
* `a · μ {ω | ∃ j ≤ n, bⱼ ω ≠ 0} ≤ 3‖fₙ‖₁`;
* `∑_{k < n} ‖hₖ₊₁ - hₖ‖₁ ≤ 4‖fₙ‖₁`.

It is derived from the two-sided decomposition `exists_gundy_decomposition_int`. -/
theorem exists_gundy_decomposition [SigmaFiniteFiltration μ ℱ] (hf : Martingale f ℱ μ)
    (a : ℝ≥0) :
    ∃ g b h : ℕ → Ω → E, Martingale g ℱ μ ∧ Martingale b ℱ μ ∧ Martingale h ℱ μ ∧
      (∀ n, f n = g n + b n + h n) ∧
      g 0 = {ω | ‖f 0 ω‖ < a}.indicator (f 0) ∧
      b 0 = {ω | (a : ℝ) ≤ ‖f 0 ω‖}.indicator (f 0) ∧ h 0 = 0 ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n →
        g (n + 1) =ᵐ[μ] g n ∧ b (n + 1) =ᵐ[μ] b n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      ∀ n, (∀ᵐ ω ∂μ, ‖g n ω‖ ≤ 2 * a) ∧ eLpNorm (g n) 1 μ ≤ 3 * eLpNorm (f n) 1 μ ∧
        (a : ℝ≥0∞) * μ {ω | ∃ j ≤ n, b j ω ≠ 0} ≤ 3 * eLpNorm (f n) 1 μ ∧
        ∑ k ∈ range n, eLpNorm (h (k + 1) - h k) 1 μ ≤ 4 * eLpNorm (f n) 1 μ := by
  obtain ⟨g, b, h, hg, hb, hh, hsum, hg₀, hb₀, hh₀, hstep, hbd⟩ :=
    exists_gundy_decomposition_ae hf a
  -- Make the initial values exact by adding null functions known at time `0`.
  set cg := {ω | ‖f 0 ω‖ < a}.indicator (f 0) - g 0 with hcg
  set cb := {ω | (a : ℝ) ≤ ‖f 0 ω‖}.indicator (f 0) - b 0 with hcb
  set ch := -h 0 with hch
  have hcg₀ : cg =ᵐ[μ] 0 := hg₀.mono fun ω hω ↦ by simp [hcg, hω]
  have hcb₀ : cb =ᵐ[μ] 0 := hb₀.mono fun ω hω ↦ by simp [hcb, hω]
  have hch₀ : ch =ᵐ[μ] 0 := hh₀.mono fun ω hω ↦ by simp [hch, hω]
  have hD : MeasurableSet[ℱ 0] {ω | ‖f 0 ω‖ < a} :=
    measurableSet_lt (hf.stronglyAdapted 0).norm.measurable measurable_const
  have hcompl : {ω | (a : ℝ) ≤ ‖f 0 ω‖} = {ω | ‖f 0 ω‖ < a}ᶜ := by
    ext ω
    simp
  have hc : cg + cb + ch = 0 := by
    rw [show cg + cb + ch = {ω | ‖f 0 ω‖ < a}.indicator (f 0) +
        {ω | (a : ℝ) ≤ ‖f 0 ω‖}.indicator (f 0) - (g 0 + b 0 + h 0) by rw [hcg, hcb, hch]; abel,
      hcompl, Set.indicator_self_add_compl, ← hsum 0, sub_self]
  have hgn (n : ℕ) : g n + cg =ᵐ[μ] g n := by simpa using EventuallyEq.rfl.add hcg₀
  refine ⟨fun n ↦ g n + cg, fun n ↦ b n + cb, fun n ↦ h n + ch,
    add_of_ae_eq_zero hg (((hf.stronglyAdapted 0).indicator hD).sub (hg.stronglyAdapted 0)) hcg₀,
    add_of_ae_eq_zero hb (((hf.stronglyAdapted 0).indicator (hcompl ▸ hD.compl)).sub
      (hb.stronglyAdapted 0)) hcb₀,
    add_of_ae_eq_zero hh (hh.stronglyAdapted 0).neg hch₀, fun n ↦ ?_, by simp [hcg],
    by simp [hcb], by simp [hch], fun n hn ↦ ?_, fun n ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [show g n + cg + (b n + cb) + (h n + ch) = g n + b n + h n + (cg + cb + ch) by abel, hc,
      add_zero, hsum]
  · obtain ⟨h₁, h₂, h₃⟩ := hstep n hn
    exact ⟨h₁.add .rfl, h₂.add .rfl, h₃.add .rfl⟩
  · filter_upwards [(hbd n).1, hgn n] with ω h₁ h₂
    rwa [h₂]
  · rw [eLpNorm_congr_ae (hgn n)]
    exact (hbd n).2.1
  · refine le_trans ?_ (hbd n).2.2.1
    gcongr (a : ℝ≥0∞) * ?_
    refine measure_mono_ae ?_
    filter_upwards [hcb₀] with ω hω ⟨j, hj, hne⟩
    exact ⟨j, hj, by simpa [hω] using hne⟩
  · simpa only [add_sub_add_right_eq_sub] using (hbd n).2.2.2

end MeasureTheory.Martingale
