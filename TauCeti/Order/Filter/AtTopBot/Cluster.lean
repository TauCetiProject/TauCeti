/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Monoid
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite sets of reals clustering around drifting heights

If `T k` are finite subsets of `ℝ` of uniformly bounded cardinality, then along a subsequence
there are finitely many heights `σ i n`, each a point of `T (φ n)`, whose mutual distances tend
to infinity, such that every point of `T (φ n)` lies within a fixed distance `D` of one of them
(`TauCeti.exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le`). The proof inducts on the
bound: the least point of `T k` either stays within bounded distance of the least height of the
others, or drifts away from it and becomes a new height. Heights drifting apart in this way are
eventually in order (`TauCeti.eventually_forall_le_of_tendsto_sub_atTop`), and the distance of any
two of them tends to infinity (`TauCeti.tendsto_abs_sub_atTop_of_ne`), also for heights spread over
several ends, at the same end (`TauCeti.tendsto_abs_sub_atTop_of_sigma_ne`). Any finitely many
heights can be moved to the positive end by a common shift
(`TauCeti.exists_forall_tendsto_sub_atTop`).
-/

public section

open Filter

namespace TauCeti

section OrderedGroup

variable {ι α G : Type*} [AddCommGroup G] [LinearOrder G] {l : Filter α}

/-- **The distances of drifting heights tend to infinity.** If `σ j n - σ i n → ∞` for all `i < j`,
then `|σ i n - σ j n| → ∞` for all `i ≠ j`. -/
theorem tendsto_abs_sub_atTop_of_ne [LinearOrder ι] {σ : ι → α → G}
    (hσ : ∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) l atTop) {i j : ι} (hij : i ≠ j) :
    Tendsto (fun n ↦ |σ i n - σ j n|) l atTop := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [abs_sub_comm (σ i _)]
    exact tendsto_abs_atTop_atTop.comp (hσ i j h)
  · exact tendsto_abs_atTop_atTop.comp (hσ j i h)

/-- **The distances of drifting heights at the same end tend to infinity.** Let the heights
`σ b i n` be indexed by an end `b` and an index `i` in a linear order depending on `b`. If
`σ b j n - σ b i n → ∞` for all `b` and all `i < j`, then any two different heights at the same end
have distance tending to infinity. -/
theorem tendsto_abs_sub_atTop_of_sigma_ne {β : Type*} {κ : β → Type*} [∀ b, LinearOrder (κ b)]
    {σ : ∀ b, κ b → α → G}
    (hσ : ∀ b i j, i < j → Tendsto (fun n ↦ σ b j n - σ b i n) l atTop) {i j : Σ b, κ b}
    (hij : i ≠ j) (h : i.1 = j.1) :
    Tendsto (fun n ↦ |σ i.1 i.2 n - σ j.1 j.2 n|) l atTop := by
  obtain ⟨b, i⟩ := i
  obtain ⟨b', j⟩ := j
  obtain rfl : b = b' := h
  exact tendsto_abs_sub_atTop_of_ne (hσ b) fun h ↦ hij (congrArg (Sigma.mk b) h)

/-- **Finitely many heights can be moved to the positive end.** For finitely many families of
heights `σ i n` there are shifts `c n` with `σ i n - c n → ∞` for all `i`, along every filter along
which some function `g` tends to infinity. -/
theorem exists_forall_tendsto_sub_atTop [IsOrderedAddMonoid G] [Finite ι] {g : α → G}
    (hg : Tendsto g l atTop) (σ : ι → α → G) :
    ∃ c : α → G, ∀ i, Tendsto (fun n ↦ σ i n - c n) l atTop := by
  have := Fintype.ofFinite ι
  refine ⟨fun n ↦ -(∑ i, |σ i n|) - g n, fun i ↦ tendsto_atTop_mono (fun n ↦ ?_) hg⟩
  have h : -σ i n ≤ ∑ i, |σ i n| := (neg_le_abs _).trans
    (Finset.single_le_sum (f := fun i ↦ |σ i n|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))
  calc g n ≤ σ i n + ∑ i, |σ i n| + g n := le_add_of_nonneg_left (neg_le_iff_add_nonneg'.1 h)
    _ = σ i n - (-(∑ i, |σ i n|) - g n) := by abel

end OrderedGroup

/-- **Drifting heights are eventually in order.** If `σ j n - σ i n → ∞` for all `i < j < m`, then
for all large `n` the heights `σ 0 n, …, σ (m - 1) n` are nondecreasing. -/
theorem eventually_forall_le_of_tendsto_sub_atTop {m : ℕ} {σ : ℕ → ℕ → ℝ}
    (hσ : ∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) :
    ∀ᶠ n in atTop, ∀ i j, i ≤ j → j < m → σ i n ≤ σ j n := by
  have : ∀ p ∈ Finset.range m ×ˢ Finset.range m, ∀ᶠ n in atTop,
      p.1 < p.2 → σ p.1 n ≤ σ p.2 n := fun p hp ↦ by
    by_cases h : p.1 < p.2
    · exact ((hσ p.1 p.2 h (Finset.mem_range.1 (Finset.mem_product.1 hp).2)).eventually_ge_atTop
        0).mono fun _ hn _ ↦ sub_nonneg.1 hn
    · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  filter_upwards [(eventually_all_finset _).2 this] with n hn i j hij hj
  rcases hij.lt_or_eq with hij | rfl
  · exact hn (i, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 hj⟩) hij
  · exact le_rfl

/-- The inductive step of `exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le` when the
least point `μ n` of `T n` drifts away from the heights `σ' i n` of the other points, or there are
none: `μ` becomes a new lowest height. -/
private theorem exists_heights_cons {T : ℕ → Finset ℝ} {μ : ℕ → ℝ} (hμ : ∀ n, μ n ∈ T n)
    {m' : ℕ} {σ' : ℕ → ℕ → ℝ} {D' : ℝ}
    (hσ' : ∀ i j, i < j → j < m' → Tendsto (fun n ↦ σ' j n - σ' i n) atTop atTop)
    (hmem' : ∀ i < m', ∀ n, σ' i n ∈ (T n).erase (μ n))
    (hcov' : ∀ n, ∀ τ ∈ (T n).erase (μ n), ∃ i < m', |τ - σ' i n| ≤ D')
    (ha : 0 < m' → Tendsto (fun n ↦ σ' 0 n - μ n) atTop atTop) :
    ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, σ i n ∈ T n) ∧ ∀ n, ∀ τ ∈ T n, ∃ i < m, |τ - σ i n| ≤ D := by
  refine ⟨m' + 1, fun i n ↦ if i = 0 then μ n else σ' (i - 1) n, max D' 0, ?_, ?_, ?_⟩
  · intro i j hij hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ha (by omega)
      · exact ((hσ' 0 j hj0 (by omega)).atTop_add_atTop (ha (by omega))).congr fun n ↦ by ring
    · simp only [hi.ne', ↓reduceIte]
      exact hσ' (i - 1) j (by omega) (by omega)
  · intro i hi n
    dsimp only
    split_ifs
    · exact hμ n
    · exact Finset.mem_of_mem_erase (hmem' (i - 1) (by omega) n)
  · intro n τ hτ
    by_cases h : τ = μ n
    · exact ⟨0, by omega, by simp [h]⟩
    · obtain ⟨i, hi, hiD⟩ := hcov' n τ (Finset.mem_erase.2 ⟨h, hτ⟩)
      refine ⟨i + 1, by omega, ?_⟩
      simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right]
      exact hiD.trans (le_max_left _ _)

/-- The inductive step of `exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le` when the
least point `μ n` of `T n` stays within `C` of the lowest height `σ' 0 n` of the other points: the
heights are unchanged. -/
private theorem exists_forall_mem_exists_abs_sub_le_of_sub_le {T : ℕ → Finset ℝ} {μ : ℕ → ℝ}
    (hμle : ∀ n, ∀ τ ∈ T n, μ n ≤ τ) {m' : ℕ} (hm' : 0 < m') {σ' : ℕ → ℕ → ℝ} {D' C : ℝ}
    (hmem' : ∀ i < m', ∀ n, σ' i n ∈ (T n).erase (μ n))
    (hcov' : ∀ n, ∀ τ ∈ (T n).erase (μ n), ∃ i < m', |τ - σ' i n| ≤ D')
    (hC : ∀ n, σ' 0 n - μ n ≤ C) :
    ∀ n, ∀ τ ∈ T n, ∃ i < m', |τ - σ' i n| ≤ max D' C := by
  intro n τ hτ
  by_cases h : τ = μ n
  · refine ⟨0, hm', ?_⟩
    have h0 := hμle n _ (Finset.mem_of_mem_erase (hmem' 0 hm' n))
    rw [h, abs_of_nonpos (by linarith)]
    linarith [hC n, le_max_right D' C]
  · obtain ⟨i, hi, hiD⟩ := hcov' n τ (Finset.mem_erase.2 ⟨h, hτ⟩)
    exact ⟨i, hi, hiD.trans (le_max_left _ _)⟩

/-- **Finite sets of bounded cardinality cluster around drifting heights.** Let `T k` be finite
subsets of `ℝ` with at most `N` points each. Then there are a subsequence `φ`, a number `m` of
heights `σ i n` (`i < m`), each a point of `T (φ n)`, and a distance `D`, such that the heights
drift apart, `σ j n - σ i n → ∞` for `i < j < m`, and every point of `T (φ n)` lies within `D` of
one of the heights. -/
theorem exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le {N : ℕ} (T : ℕ → Finset ℝ)
    (hT : ∀ k, (T k).card ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, σ i n ∈ T (φ n)) ∧
      ∀ n, ∀ τ ∈ T (φ n), ∃ i < m, |τ - σ i n| ≤ D := by
  induction N generalizing T with
  | zero =>
    refine ⟨id, strictMono_id, 0, 0, 0, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun n τ hτ ↦ ?_⟩
    have hT0 := Finset.card_eq_zero.1 (Nat.le_zero.1 (hT n))
    simp [id, hT0] at hτ
  | succ N ih =>
    by_cases hne : ∃ᶠ k in atTop, (T k).Nonempty
    swap
    · -- Eventually every `T k` is empty: no heights are needed.
      obtain ⟨K, hK⟩ := eventually_atTop.1 (not_frequently.1 hne)
      refine ⟨(· + K), strictMono_id.add_const K, 0, 0, 0,
        fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun n τ hτ ↦ absurd ⟨τ, hτ⟩ (hK (n + K) (Nat.le_add_left _ _))⟩
    obtain ⟨ψ, hψ, hψT⟩ := extraction_of_frequently_atTop hne
    -- Remove the least point `μ k` of each `T (ψ k)` and cluster the rest.
    set μ : ℕ → ℝ := fun k ↦ (T (ψ k)).min' (hψT k)
    obtain ⟨φ', hφ', m', σ', D', hσ', hmem', hcov'⟩ := ih (fun k ↦ (T (ψ k)).erase (μ k))
      fun k ↦ by
        rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]
        exact Nat.sub_le_of_le_add (hT (ψ k))
    by_cases ha : 0 < m' → Tendsto (fun n ↦ σ' 0 n - μ (φ' n)) atTop atTop
    · -- `μ` drifts away from the other heights, or there are none: it is a new height.
      obtain ⟨m, σ, D, h⟩ := exists_heights_cons (T := fun n ↦ T (ψ (φ' n)))
        (fun n ↦ Finset.min'_mem _ _) hσ' hmem' hcov' ha
      exact ⟨ψ ∘ φ', hψ.comp hφ', m, σ, D, h⟩
    · -- `μ` stays within bounded distance of the lowest height along a subsequence.
      obtain ⟨hm', ha⟩ := not_imp.1 ha
      rw [tendsto_atTop] at ha
      simp only [not_forall, not_eventually, not_le] at ha
      obtain ⟨C, hC⟩ := ha
      obtain ⟨χ, hχ, hχC⟩ := extraction_of_frequently_atTop hC
      exact ⟨ψ ∘ φ' ∘ χ, hψ.comp (hφ'.comp hχ), m', fun i n ↦ σ' i (χ n), max D' C,
        fun i j hij hj ↦ (hσ' i j hij hj).comp hχ.tendsto_atTop, fun i hi n ↦
          Finset.mem_of_mem_erase (hmem' i hi (χ n)),
        exists_forall_mem_exists_abs_sub_le_of_sub_le (T := fun n ↦ T (ψ (φ' (χ n))))
          (μ := fun n ↦ μ (φ' (χ n))) (fun n τ hτ ↦ Finset.min'_le _ _ hτ) hm'
          (fun i hi n ↦ hmem' i hi (χ n)) (fun n ↦ hcov' (χ n)) fun n ↦ (hχC n).le⟩

end TauCeti
