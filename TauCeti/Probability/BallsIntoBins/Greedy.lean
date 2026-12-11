/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.UniformOn
public import TauCeti.Algebra.Order.BigOperators.Majorization
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Algebra.Order.BigOperators.Majorization.AddSingle

/-!
# Greedy allocation is stochastically optimal

Balls arrive one at a time into `n` bins. Ball `t` is offered `d` bins, the tuple `c t`, and an
allocation rule `A : AllocationRule n d` places it into one of the offered bins, depending on the
offers to the earlier balls, the current loads and the current offer. The loads after the first
`t` balls are `allocLoads A t c`. A rule is greedy (`IsGreedy`) if it always places the ball into
an offered bin of least current load, with ties broken in any way.

## Main definitions

* `TauCeti.Probability.maxLoad L`: the largest load of a load vector `L : Fin n → ℕ` (`0` for
  `n = 0`).
* `TauCeti.Probability.AllocationRule n d`, `TauCeti.Probability.allocLoads`,
  `TauCeti.Probability.IsGreedy`.

## Main results

* `TauCeti.Probability.exists_equiv_weaklyMajorizes_allocLoads`: for a greedy rule `G` and any
  rule `A`, there is a bijection `f` of the offer sequences such that the loads of `G` on `c` are
  weakly majorized by the loads of `A` on `f c`.
* `TauCeti.Probability.greedy_maxLoad_tail_le`: under the uniform law on offer sequences, the
  probability that the largest load exceeds `k` is no larger under a greedy rule than under any
  other rule.

The bijection is built ball by ball: given the earlier offers, the offer `ch` to the next ball is
sent to `π ∘ σ⁻¹ ∘ ch`, where `σ` and `π` sort the current loads of the two rules in
nonincreasing order. In these rank coordinates the greedy rule fills the offered rank `ρ` of least
load, and the other rule an offered rank `ρ' ≤ ρ`, so weak majorization is preserved by
`TauCeti.weaklyMajorizes_add_single` and `TauCeti.majorizes_add_single_of_le`.

## References

* Y. Azar, A. Z. Broder, A. R. Karlin, E. Upfal, *Balanced allocations*, SIAM J. Comput. 29
  (1999), 180-200, Theorem 3.5 (p. 188) and Corollary 3.6 (p. 189).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {n d : ℕ}

/-- The largest load of a load vector `L : Fin n → ℕ`, and `0` when there are no bins. -/
def maxLoad (L : Fin n → ℕ) : ℕ :=
  univ.sup L

/-- The largest load is the supremum of the loads. -/
theorem maxLoad_def (L : Fin n → ℕ) : maxLoad L = univ.sup L := (rfl)

/-- Every load is at most the largest load. -/
theorem le_maxLoad (L : Fin n → ℕ) (i : Fin n) : L i ≤ maxLoad L :=
  le_sup (mem_univ i)

/-- The largest load is at most `k` exactly when every load is at most `k`. -/
theorem maxLoad_le_iff {L : Fin n → ℕ} {k : ℕ} : maxLoad L ≤ k ↔ ∀ i, L i ≤ k := by
  simp [maxLoad]

/-- With no balls, the largest load is `0`. -/
@[simp] theorem maxLoad_zero : maxLoad (0 : Fin n → ℕ) = 0 := by
  simp [maxLoad]

/-- Weak majorization of load vectors bounds the largest load. -/
theorem _root_.TauCeti.WeaklyMajorizes.maxLoad_le {L L' : Fin n → ℕ} (h : WeaklyMajorizes L L') :
    maxLoad L ≤ maxLoad L' :=
  h.sup_le_sup

variable (n d) in
/-- An allocation rule for `n` bins and `d` offers per ball: given the number `t` of balls placed
so far, the offers `h` to them, the current loads `L` and the offer `ch` to the next ball, it
chooses one of the `d` offered bins, `ch (A t h L ch)`. -/
abbrev AllocationRule : Type :=
  (t : ℕ) → (Fin t → Fin d → Fin n) → (Fin n → ℕ) → (Fin d → Fin n) → Fin d

/-- The load vector after the first `t` balls, each placed by the rule `A` into one of its offered
bins. -/
def allocLoads (A : AllocationRule n d) : (t : ℕ) → (Fin t → Fin d → Fin n) → Fin n → ℕ
  | 0, _ => 0
  | t + 1, c =>
    allocLoads A t (Fin.init c) +
      Pi.single (c (Fin.last t) (A t (Fin.init c) (allocLoads A t (Fin.init c)) (c (Fin.last t))))
        1

/-- Before the first ball all loads are `0`. -/
@[simp] theorem allocLoads_zero (A : AllocationRule n d) (c : Fin 0 → Fin d → Fin n) :
    allocLoads A 0 c = 0 := (rfl)

/-- Ball `t + 1` adds one to the offered bin chosen by the rule, given the earlier offers and the
current loads. -/
theorem allocLoads_succ (A : AllocationRule n d) (t : ℕ) (c : Fin (t + 1) → Fin d → Fin n) :
    allocLoads A (t + 1) c = allocLoads A t (Fin.init c) +
      Pi.single (c (Fin.last t) (A t (Fin.init c) (allocLoads A t (Fin.init c)) (c (Fin.last t))))
        1 := (rfl)

/-- A rule is greedy if it always places the ball into an offered bin of least current load, with
ties broken in any way. -/
def IsGreedy (A : AllocationRule n d) : Prop :=
  ∀ (t : ℕ) (h : Fin t → Fin d → Fin n) (L : Fin n → ℕ) (ch : Fin d → Fin n) (k : Fin d),
    L (ch (A t h L ch)) ≤ L (ch k)

/-- Unfolding `IsGreedy`. -/
theorem isGreedy_iff {A : AllocationRule n d} : IsGreedy A ↔
    ∀ (t : ℕ) (h : Fin t → Fin d → Fin n) (L : Fin n → ℕ) (ch : Fin d → Fin n) (k : Fin d),
      L (ch (A t h L ch)) ≤ L (ch k) := Iff.rfl

/-- One greedy step preserves weak majorization in rank coordinates. Let `g ≺_w a`, let the
greedy ball go to an offered bin `ch kG` of least `g`-load, and let the other ball go to the bin of
the same rank for `a` as the offered bin `ch k'` has for `g`, ranks taken in the nonincreasing
orders `Tuple.sortDesc`. Then the new loads satisfy `g + e_(ch kG) ≺_w a + e_(...)`. -/
private theorem weaklyMajorizes_add_single_greedy {g a : Fin n → ℕ} (h : WeaklyMajorizes g a)
    {ch : Fin d → Fin n} {kG : Fin d} (hkG : ∀ k, g (ch kG) ≤ g (ch k)) (k' : Fin d) :
    WeaklyMajorizes (g + Pi.single (ch kG) 1)
      (a + Pi.single (Tuple.sortDesc a ((Tuple.sortDesc g).symm (ch k'))) 1) := by
  set σ := Tuple.sortDesc g
  set π := Tuple.sortDesc a
  have hsingle (τ : Equiv.Perm (Fin n)) (b : Fin n) :
      (Pi.single b 1 : Fin n → ℕ) ∘ τ = Pi.single (τ.symm b) 1 := by
    funext x
    simp [Pi.single_apply, Equiv.eq_symm_apply]
  -- The offered bin of largest `g`-rank, which the greedy ball may be moved to.
  obtain ⟨kmax, -, hkmax⟩ := exists_max_image univ (fun k ↦ σ.symm (ch k)) ⟨kG, mem_univ _⟩
  have h₁ : WeaklyMajorizes (g + Pi.single (ch kG) 1) (g + Pi.single (ch kmax) 1) :=
    (majorizes_add_single_of_le (hkG kmax) zero_le_one).weaklyMajorizes
  have h₂ : WeaklyMajorizes (g + Pi.single (ch kmax) 1)
      (a + Pi.single (π (σ.symm (ch kmax))) 1) := by
    rw [← weaklyMajorizes_comp_perm_left_iff σ, ← weaklyMajorizes_comp_perm_right_iff π]
    have := weaklyMajorizes_add_single (Tuple.antitone_sortDesc g) (Tuple.antitone_sortDesc a)
      ((weaklyMajorizes_comp_perm_left_iff σ).2 ((weaklyMajorizes_comp_perm_right_iff π).2 h))
      (σ.symm (ch kmax))
    simpa only [Pi.add_comp, hsingle, Equiv.symm_apply_apply] using this
  have h₃ : WeaklyMajorizes (a + Pi.single (π (σ.symm (ch kmax))) 1)
      (a + Pi.single (π (σ.symm (ch k'))) 1) :=
    (majorizes_add_single_of_le (u := a) (Tuple.antitone_sortDesc a (hkmax k' (mem_univ _)))
      zero_le_one).weaklyMajorizes
  exact h₁.trans (h₂.trans h₃)

/-- **Coupling of a greedy rule with any rule.** For a greedy rule `G`, any rule `A` and any
number `t` of balls, there is a bijection `f` of the offer sequences such that the loads of `G`
on `c` are weakly majorized by the loads of `A` on `f c`, for every `c`. -/
theorem exists_equiv_weaklyMajorizes_allocLoads {G : AllocationRule n d} (hG : IsGreedy G)
    (A : AllocationRule n d) (t : ℕ) :
    ∃ f : (Fin t → Fin d → Fin n) ≃ (Fin t → Fin d → Fin n),
      ∀ c, WeaklyMajorizes (allocLoads G t c) (allocLoads A t (f c)) := by
  induction t with
  | zero => exact ⟨Equiv.refl _, fun c ↦ by simp⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    -- Relabel the bins so that the rank orders of the two load vectors match.
    let ρ (h : Fin t → Fin d → Fin n) : Equiv.Perm (Fin n) :=
      (Tuple.sortDesc (allocLoads G t h)).symm.trans (Tuple.sortDesc (allocLoads A t (f h)))
    let F : (Fin (t + 1) → Fin d → Fin n) ≃ (Fin (t + 1) → Fin d → Fin n) :=
      { toFun c := Fin.snoc (f (Fin.init c)) (ρ (Fin.init c) ∘ c (Fin.last t))
        invFun c := Fin.snoc (f.symm (Fin.init c))
          ((ρ (f.symm (Fin.init c))).symm ∘ c (Fin.last t))
        left_inv c := by simp [Function.comp_def]
        right_inv c := by simp [Function.comp_def] }
    refine ⟨F, fun c ↦ ?_⟩
    rw [allocLoads_succ, allocLoads_succ]
    simpa [F, ρ] using weaklyMajorizes_add_single_greedy (hf (Fin.init c))
      (hG t (Fin.init c) (allocLoads G t (Fin.init c)) (c (Fin.last t)))
      (A t (f (Fin.init c)) (allocLoads A t (f (Fin.init c))) (ρ (Fin.init c) ∘ c (Fin.last t)))

/-- **Greedy allocation is stochastically optimal** (Azar–Broder–Karlin–Upfal). For every greedy
rule `G`, every rule `A`, every number `m` of balls and every `k`, under the uniform law on the
offer sequences, the probability that the largest load exceeds `k` is no larger under `G` than
under `A`. -/
theorem greedy_maxLoad_tail_le {m : ℕ} {G : AllocationRule n d} (hG : IsGreedy G)
    (A : AllocationRule n d) (k : ℕ) :
    (uniformOn (Set.univ : Set (Fin m → Fin d → Fin n))).real
        {c | k < maxLoad (allocLoads G m c)} ≤
      (uniformOn (Set.univ : Set (Fin m → Fin d → Fin n))).real
        {c | k < maxLoad (allocLoads A m c)} := by
  obtain ⟨f, hf⟩ := exists_equiv_weaklyMajorizes_allocLoads hG A m
  rcases isEmpty_or_nonempty (Fin m → Fin d → Fin n) with _ | _
  · simp [Set.eq_empty_of_isEmpty]
  -- The bijection `f` preserves the uniform law.
  have hpre : uniformOn Set.univ (f ⁻¹' {c | k < maxLoad (allocLoads A m c)}) =
      uniformOn Set.univ {c | k < maxLoad (allocLoads A m c)} := by
    rw [uniformOn_univ, uniformOn_univ, Measure.count_apply (Set.toFinite _).measurableSet,
      Measure.count_apply (Set.toFinite _).measurableSet,
      Set.encard_preimage_of_injective_subset_range f.injective (by simp)]
  calc (uniformOn Set.univ).real {c | k < maxLoad (allocLoads G m c)}
      ≤ (uniformOn Set.univ).real (f ⁻¹' {c | k < maxLoad (allocLoads A m c)}) :=
        measureReal_mono fun c (hc : k < _) ↦ hc.trans_le (hf c).maxLoad_le
    _ = (uniformOn Set.univ).real {c | k < maxLoad (allocLoads A m c)} := by
        rw [measureReal_def, hpre, ← measureReal_def]

end TauCeti.Probability
