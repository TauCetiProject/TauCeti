/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Exceptional
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.FormCount
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Penultimate.KeyInequality
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Penultimate.Nonvanishing

import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# No long chains of hyperplane approximation spans of large height

Let `K` be a number field, `L v` a system of linear forms on `ι → K` linearly independent at every
infinite place and every place of `S₀`, with `formCount S₀ L` distinct forms, and `c` exponents
with `approxWeight S₀ c ≤ -ε` and absolute weight at most `A`. Assume `ε > 0` and `card ι ≥ 2`.
Fix a chain length `m + 1`, and `η`, `σ` with

```text
4 log (2 formCount S₀ L) < card ι (card ι + 1) η² (m + 1),   4 card ι (card ι - 1) η A ≤ ε,
0 < σ ≤ 1 / 2,   4 σ ^ (1 / 2 ^ m) < η.
```

Fix a linear order on the coordinates to define `relativeSubspaceLogHeight`. For any
`α > 0` and `C₅`, above some threshold there is no chain of `m + 1` levels `Q h`, with `log Q`
growing by at least the factor `2 / σ` at each step, whose spans `V(Q h)` are hyperplanes of
relative logarithmic height at least `α log Q h - C₅`
(`TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`). At every large level,
the exceptional-subspace estimate gives this lower bound outside `W₀` for one fixed positive
slope `α` and intercept `-C₅`. Thus no such chain of hyperplane spans avoids `W₀`
(`TauCeti.NumberField.exists_ne_top_not_exists_chain_approxSpan`). The conditions on the chain
length and the ratio involve `c` only through `ε` and `A` and the forms only through `card ι` and
their number `formCount S₀ L`, which is at most `card ι · s` when the forms are drawn from
`card ι · s` given ones, however many places there are.

This is the contradiction of the penultimate-minimum theorem (Bombieri–Gubler, Theorem 7.5.13,
Steps IV–VI). Given a chain, choose a large `D` and the multidegree `d h = ⌈D / log Q h⌉`, so that
`D ≤ d h log Q h ≤ D + log Q h` and `d (h + 1) ≤ σ d h`. Siegel's lemma, the generalized Roth lemma
and Evertse's grid lemma give a polynomial `R` of small height whose monomial support, in the
coordinates given by the forms `L v`, lies in the band
`|∑ h, J (h, i) / d h - (m + 1) / card ι| ≤ 2 (m + 1) (card ι - 1) η` at every infinite place and
every place of `S₀`, and which does not vanish at a point built from bases of the `V(Q h)` drawn
from the domains
(`TauCeti.NumberField.exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero`). The product formula
then bounds the value of `R` there
(`TauCeti.NumberField.exists_forall_zero_le_logHeight_add`), and the bound is negative for large
`D` because the weight is negative.

## Main results

* `TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`: no long chain of
  hyperplane spans of large height.
* `TauCeti.NumberField.exists_ne_top_not_exists_chain_approxSpan`: no long chain of hyperplane
  spans other than the exceptional subspace.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.5.13, Steps IV–VI.
* J.-H. Evertse, *An improvement of the quantitative Subspace theorem*, Compos. Math. **101**
  (1996), §7.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), 21–127, Lemmas 12.3–12.4, for conditions on the chain that
  depend on the forms only through their number.
-/

public section

open Finset Module NumberField Submodule

namespace TauCeti.NumberField

/-- **The multidegree along a chain of levels.** For `a h ≥ q₀ > 0` growing by the factor `2 / σ`
and every lower bound `B`, there is `D ≥ B` such that `d h = ⌈D / a h⌉` satisfies
`D₀ ≤ d h`, `d (h + 1) ≤ σ d h`, `D ≤ d h · a h ≤ D + a h` and
`∑ h, d h ≤ (m + 1) (D / q₀ + 1)`. -/
private theorem exists_degrees_of_chain {m : ℕ} {a : Fin (m + 1) → ℝ} {q₀ : ℝ} (hq₀ : 0 < q₀)
    (ha : ∀ h, q₀ ≤ a h) {σ : ℝ} (hσ : 0 < σ)
    (hchain : ∀ i : Fin m, 2 / σ * a i.castSucc ≤ a i.succ) (D₀ : ℕ) (B : ℝ) :
    ∃ D : ℝ, ∃ d : Fin (m + 1) → ℕ, B ≤ D ∧ 0 ≤ D ∧ (∀ h, D₀ ≤ d h) ∧
      (∀ h h' : Fin (m + 1), (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h) ∧
      (∀ h, D ≤ d h * a h ∧ d h * a h ≤ D + a h) ∧
      ∑ h, (d h : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (D / q₀ + 1) := by
  have ha₀ (h : Fin (m + 1)) : 0 < a h := hq₀.trans_le (ha h)
  have hchain' (h h' : Fin (m + 1)) (hh' : (h' : ℕ) = h + 1) : 2 / σ * a h ≤ a h' := by
    have hlt : (h : ℕ) < m := by omega
    have e₁ : Fin.castSucc (⟨h, hlt⟩ : Fin m) = h := Fin.ext rfl
    have e₂ : Fin.succ (⟨h, hlt⟩ : Fin m) = h' := Fin.ext (by simp [hh'])
    simpa [e₁, e₂] using hchain ⟨h, hlt⟩
  set T := ∑ h, a h
  have hT0 : 0 ≤ T := sum_nonneg fun h _ ↦ (ha₀ h).le
  have hT (h : Fin (m + 1)) : a h ≤ T := single_le_sum (fun h _ ↦ (ha₀ h).le) (mem_univ h)
  have hσ' : 0 ≤ 2 / σ := by positivity
  set D := max B 0 + D₀ * T + 2 / σ * T
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hD₀T : 0 ≤ (D₀ : ℝ) * T := by positivity
  have hσT : 0 ≤ 2 / σ * T := by positivity
  have hD : 0 ≤ D := by positivity
  have hdiv (h : Fin (m + 1)) : 0 ≤ D / a h := div_nonneg hD (ha₀ h).le
  have hceil (h : Fin (m + 1)) : (⌈D / a h⌉₊ : ℝ) < D / a h + 1 := Nat.ceil_lt_add_one (hdiv h)
  refine ⟨D, fun h ↦ ⌈D / a h⌉₊, by linarith [le_max_left B 0], hD, fun h ↦ ?_,
    fun h h' hh' ↦ ?_, fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · -- `D ≥ D₀ T ≥ D₀ a h`.
    have h1 : (D₀ : ℝ) * a h ≤ D₀ * T := mul_le_mul_of_nonneg_left (hT h) (Nat.cast_nonneg _)
    have h2 : (D₀ : ℝ) ≤ D / a h := by
      rw [le_div_iff₀ (ha₀ h)]
      linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  · have hscale : 2 / σ * a h ≤ D := by
      have := mul_le_mul_of_nonneg_left (hT h) hσ'
      linarith
    have hstep : 0 < 2 / σ * a h := mul_pos (div_pos (by norm_num) hσ) (ha₀ h)
    have hratio {x : ℝ} (hx : 2 / σ * a h ≤ x) : a h / x ≤ σ / 2 := by
      calc
        _ ≤ a h / (2 / σ * a h) := div_le_div_of_nonneg_left (ha₀ h).le hstep hx
        _ = _ := by field_simp [(ha₀ h).ne']
    exact (TauCeti.natCast_ceil_div_lt_mul_ceil_div (ha₀ h) (ha₀ h')
      (hstep.trans_le hscale)).le.trans (mul_le_mul_of_nonneg_right
        (by linarith [hratio hscale, hratio (hchain' h h' hh')]) (Nat.cast_nonneg _))
  · exact TauCeti.le_ceil_div_mul (ha₀ h)
  · exact (TauCeti.ceil_div_mul_lt_add hD (ha₀ h)).le
  · calc ∑ h, (⌈D / a h⌉₊ : ℝ) ≤ ∑ _h : Fin (m + 1), (D / q₀ + 1) := sum_le_sum fun h _ ↦
          (hceil h).le.trans (add_le_add_left (div_le_div_of_nonneg_left hD hq₀ (ha h)) 1)
      _ = ((m + 1 : ℕ) : ℝ) * (D / q₀ + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The height condition along the chain.** If `∑ h, d h ≤ M (D / q₀ + 1)`, `D ≤ e a`, and `a`,
`q₀` and `D` are large compared with `C₅ / α` and `|C| M / α`, then `C ∑ h, d h ≤ e y` for every
`y ≥ α a - C₅`. -/
private theorem mul_le_mul_of_le_sub {s e a y D q₀ M C α C₅ : ℝ} (hα : 0 < α) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hq₀ : 0 < q₀) (hD : 0 ≤ D) (hsum : s ≤ M * (D / q₀ + 1))
    (hCq : 4 * |C| * M / α ≤ q₀) (hCD : 4 * |C| * M / α ≤ D) (hC₅ : 2 * C₅ / α ≤ a)
    (hDa : D ≤ e * a) (hy : α * a - C₅ ≤ y) : C * s ≤ e * y := by
  rw [div_le_iff₀ hα] at hCq hCD hC₅
  set r := D / q₀
  have hr : 0 ≤ r := div_nonneg hD hq₀.le
  have hrq : r * q₀ = D := div_mul_cancel₀ D hq₀.ne'
  have h1 : C * s ≤ |C| * (M * (r + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hs).trans
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg C))
  have h2 : 4 * |C| * M * r ≤ α * D := by
    calc 4 * |C| * M * r ≤ q₀ * α * r := mul_le_mul_of_nonneg_right hCq hr
      _ = α * D := by rw [← hrq]; ring
  have h3 : e * (α * a) ≤ e * (2 * y) := mul_le_mul_of_nonneg_left (by linarith) he
  have h4 : α * D ≤ α * (e * a) := mul_le_mul_of_nonneg_left hDa hα.le
  linarith

/-- **The final estimate along the chain.** Let `W ≤ -ε`, `A' ≤ A` and `4 n (n - 1) η A ≤ ε`, so
that `n (M / n · W + 2 M (n - 1) η A') ≤ -M ε / 2`. Then the key inequality
`0 ≤ C₃ s + s Γ + D (M / n · W + 2 M (n - 1) η A') + A' S` with `s ≤ M (D / q₀ + 1)` fails once
`q₀` and `D` are large compared with `n |C₃ + Γ| / ε` and `n (|C₃ + Γ| M + A S) / (M ε)`. -/
private theorem false_of_zero_le_add {s Γ C₃ D W A' A S M n ε η q₀ : ℝ} (hn : 1 ≤ n)
    (hM : 0 < M) (hε : 0 < ε) (hη : 0 ≤ η) (hs : 0 ≤ s) (hS : 0 ≤ S) (hq₀ : 0 < q₀) (hD : 0 ≤ D)
    (hkey : 0 ≤ C₃ * s + s * Γ + D * (M / n * W + 2 * M * (n - 1) * η * A') + A' * S)
    (hsum : s ≤ M * (D / q₀ + 1)) (hW : W ≤ -ε) (hA : A' ≤ A)
    (hηA : 4 * n * (n - 1) * η * A ≤ ε) (hGq : 4 * n * |C₃ + Γ| / ε ≤ q₀)
    (hDlarge : 4 * n * (|C₃ + Γ| * M + A * S) / (M * ε) + 1 ≤ D) : False := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  rw [div_le_iff₀ hε] at hGq
  have hD' : 4 * n * (|C₃ + Γ| * M + A * S) < M * ε * D := by
    rw [← div_lt_iff₀' (mul_pos hM hε)]
    linarith
  -- The weight term is at most `-M ε / 2`.
  have hX : n * (M / n * W + 2 * M * (n - 1) * η * A') ≤ -(M * ε) / 2 := by
    have h1 : n * (M / n) = M := mul_div_cancel₀ M hn0.ne'
    have h2 : 0 ≤ 2 * M * (n - 1) * η := by
      have : 0 ≤ n - 1 := by linarith
      positivity
    have h3 := mul_le_mul_of_nonneg_left hA h2
    have h4 := mul_le_mul_of_nonneg_left hW hM.le
    have h5 := mul_le_mul_of_nonneg_left hηA (by positivity : (0 : ℝ) ≤ M / 2)
    have h6 := mul_le_mul_of_nonneg_left h3 hn0.le
    rw [mul_add, ← mul_assoc, h1]
    linarith
  set G := |C₃ + Γ|
  set r := D / q₀
  have hrq : r * q₀ = D := div_mul_cancel₀ D hq₀.ne'
  have h1 : C₃ * s + s * Γ ≤ G * (M * (r + 1)) := by
    have := (mul_le_mul_of_nonneg_right (le_abs_self (C₃ + Γ)) hs).trans
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg (C₃ + Γ)))
    linarith
  have h2 : 4 * n * G * (M * r) ≤ M * ε * D := by
    calc 4 * n * G * (M * r) ≤ q₀ * ε * (M * r) := mul_le_mul_of_nonneg_right hGq (by positivity)
      _ = M * ε * D := by rw [← hrq]; ring
  have h3 : n * (C₃ * s + s * Γ) ≤ n * (G * (M * (r + 1))) := mul_le_mul_of_nonneg_left h1 hn0.le
  have h4 := mul_le_mul_of_nonneg_left hX hD
  have h5 : n * (A' * S) ≤ n * (A * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hS) hn0.le
  have h6 := mul_nonneg hn0.le hkey
  linarith

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- The rows of the matrices of the forms of a system at the infinite places and the places of
`S₀` lie in a finite set with at most `formCount S₀ L` elements. -/
private theorem exists_finset_card_le_formCount_toMatrix'_pi_mem [DecidableEq ι]
    (S₀ : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) :
    ∃ F : Finset (ι → K), #F ≤ formCount S₀ L ∧
      (∀ (v : InfinitePlace K) (i : ι), LinearMap.toMatrix' (LinearMap.pi (L v.val)) i ∈ F) ∧
      ∀ v ∈ S₀, ∀ i : ι, LinearMap.toMatrix' (LinearMap.pi (L v.val)) i ∈ F := by
  classical
  set row : Dual K (ι → K) → ι → K := fun l j ↦ l (Pi.single j 1)
  have hrow (l : ι → Dual K (ι → K)) (i : ι) :
      LinearMap.toMatrix' (LinearMap.pi l) i = row (l i) := by
    ext j
    simp [row, LinearMap.toMatrix'_apply]
  have hfin := (finite_formSet S₀ L).image row
  refine ⟨hfin.toFinset, ?_, fun v i ↦ ?_, fun v hv i ↦ ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin, formCount_def]
    exact Set.ncard_image_le (finite_formSet S₀ L)
  · rw [hrow, Set.Finite.mem_toFinset]
    exact Set.mem_image_of_mem row (apply_mem_formSet_of_infinitePlace S₀ L v i)
  · rw [hrow, Set.Finite.mem_toFinset]
    exact Set.mem_image_of_mem row (apply_mem_formSet_of_mem L hv i)

variable [LinearOrder ι]

/-- **The key inequality along a chain of hyperplane spans.** For forms independent at every
infinite place and every place of `S₀` and `η`, `σ`, `m` as in
`TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`, there are constants
`C₃`, `C`, `D₀` and `Γ` with the following property. Let `d` be a multidegree with `D₀ ≤ d h` and
`d (h + 1) ≤ σ d h`, let `D ≥ 0`, and let `Q h ≥ 1` be levels whose spans `V(Q h)` are hyperplanes
with `C ∑ h', d h' ≤ d h · h(V(Q h))` and `D ≤ d h log Q h ≤ D + log Q h`, where
`h(V) = V.relativeSubspaceLogHeight`. Then, with `n = card ι`, `W` the weight and `A'` the absolute
weight of `c`,
`0 ≤ (C₃ + Γ) ∑ h, d h + D ((m + 1) / n · W + 2 (m + 1) (n - 1) η A') + A' ∑ h, log Q h`. -/
private theorem exists_zero_le_mul_sum_add_of_chain [Nontrivial ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {m : ℕ} {η σ : ℝ}
    (hm : 4 * Real.log (2 * formCount S₀ L) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1))
    (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η) :
    ∃ C₃ C Γ : ℝ, ∃ D₀ : ℕ, ∀ (d : Fin (m + 1) → ℕ) (D : ℝ) (Q : Fin (m + 1) → ℝ),
      (∀ h, D₀ ≤ d h) → (∀ h h' : Fin (m + 1), (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h) →
      0 ≤ D → (∀ h, 1 ≤ Q h ∧ finrank K (approxSpan S₀ L c (Q h)) + 1 = Fintype.card ι ∧
        C * ∑ h', (d h' : ℝ) ≤ d h * (approxSpan S₀ L c (Q h)).relativeSubspaceLogHeight) →
      (∀ h, D ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ D + Real.log (Q h)) →
      0 ≤ C₃ * ∑ h, (d h : ℝ) + (∑ h, (d h : ℝ)) * Γ +
        D * (((m + 1 : ℕ) : ℝ) / (Fintype.card ι : ℕ) * approxWeight S₀ c +
          2 * ((m + 1 : ℕ) : ℝ) * ((Fintype.card ι : ℕ) - 1) * η * approxAbsWeight S₀ c) +
        approxAbsWeight S₀ c * ∑ h, Real.log (Q h) := by
  have hn : 1 < Fintype.card ι := Fintype.one_lt_card
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hση
  -- The coefficient vectors of the forms, and the constants of the nonvanishing theorem and of
  -- the key inequality.
  obtain ⟨F, hFcard, hFInf, hFFin⟩ := exists_finset_card_le_formCount_toMatrix'_pi_mem S₀ L
  have hmF : 4 * Real.log (2 * #F) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * ((m + 1 : ℕ) : ℝ) := by
    have : 0 < #F := card_pos.2 ⟨_, hFInf (Classical.arbitrary _) (Classical.arbitrary _)⟩
    refine lt_of_le_of_lt ?_ (by push_cast; exact hm)
    gcongr
  obtain ⟨C₃, C, D₀, hD₀, hP⟩ := exists_isMultiHomogeneous_eval_sum_intCast_mul_ne_zero
    (m := m + 1) (τ := Fin (Fintype.card ι - 1)) F hmF hσ₀ hσ (by simpa using hση)
  have hβ : 1 ≤ (Fintype.card (Fin (Fintype.card ι - 1)) : ℝ) *
      (2 * Fintype.card (Fin (Fintype.card ι - 1)) / η + 1) :=
    one_le_mul_of_one_le_of_one_le (by simpa using (by omega : 1 ≤ Fintype.card ι - 1))
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨Γ, hΓ⟩ := exists_forall_zero_le_logHeight_add (κ := Fin (m + 1)) hLInf hLFin hβ
  refine ⟨C₃, C, Γ, D₀, fun d D Q hdD₀ hratio hD hQ hda ↦ ?_⟩
  -- Bases of the hyperplanes drawn from the domains, and the polynomial of small height not
  -- vanishing at a grid point of the chain.
  have hy (h : Fin (m + 1)) : ∃ y : Fin (Fintype.card ι - 1) → ι → K,
      (∀ a, y a ∈ approxDomain S₀ L c (Q h)) ∧ span K (Set.range y) = approxSpan S₀ L c (Q h) := by
    have hk : finrank K (approxSpan S₀ L c (Q h)) = Fintype.card ι - 1 := by
      have := (hQ h).2.1
      omega
    rw [← hk, approxSpan_eq_span]
    obtain ⟨y, hy, hspan, -⟩ := exists_fun_fin_finrank_span_eq K (approxDomain S₀ L c (Q h))
    exact ⟨y, hy, hspan⟩
  choose y hyD hyspan using hy
  obtain ⟨R, d', z, hR, hd', hRlog, hband, hz, hne⟩ := hP d hdD₀ hratio y
    (fun h ↦ by rw [hyspan]; exact (hQ h).2.1) fun h ↦ by rw [hyspan]; exact (hQ h).2.2
  -- The grid point lies in the domains, up to a constant at the infinite places.
  have hxFin (h : Fin (m + 1)) :
      (fun j ↦ ∑ a, (z h a : K) * y h a j) ∈ approxModule S₀ L c (Q h) := by
    have : (fun j ↦ ∑ a, (z h a : K) * y h a j) = ∑ a, z h a • y h a := by
      ext j
      simp [Finset.sum_apply, zsmul_eq_mul]
    exact this ▸ sum_mem fun a _ ↦ zsmul_mem (approxDomain_subset_approxModule (hyD h a)) _
  have hunit (l : ι → Dual K (ι → K)) (hl : LinearIndependent K l) :
      IsUnit (LinearMap.toMatrix' (LinearMap.pi l)).det :=
    LinearMap.det_toMatrix' (LinearMap.pi l) ▸ hl.det_pi_ne_zero.isUnit
  -- The product formula at the grid point.
  have hkey := hΓ c d d' R _ _ D Q (fun h ↦ Real.log (Q h))
    (fun h j ↦ ∑ a, (z h a : K) * y h a j) (fun h ↦ hD₀.trans_le (hdD₀ h)) hR hd'
    (fun v ↦ hband _ (hunit _ (hLInf v)) (hFInf v))
    (fun v hv ↦ hband _ (hunit _ (hLFin v hv)) (hFFin v hv))
    hD (fun h ↦ zero_lt_one.trans_le (hQ h).1) hda
    (fun v h i ↦ apply_sum_intCast_mul_le (hyD h) (hz h) v i) hxFin hne
  linarith

/-- **No long chain of hyperplane approximation spans of large height** (Bombieri–Gubler,
Theorem 7.5.13, Steps IV–VI). Let the forms `L v` be linearly independent at every infinite place
and every place of `S₀`, and let `ε > 0`, `approxWeight S₀ c ≤ -ε` and
`approxAbsWeight S₀ c ≤ A`. Assume `card ι ≥ 2` and fix a linear order on the coordinates to
define `relativeSubspaceLogHeight`. Let `η`, `σ` and the chain length `m + 1` satisfy
`4 log (2 formCount S₀ L) < card ι (card ι + 1) η² (m + 1)`, `4 card ι (card ι - 1) η A ≤ ε`,
`0 < σ ≤ 1 / 2` and `4 σ ^ (1 / 2 ^ m) < η`. For every `α > 0` and `C₅` there is a level `q₀`
such that no `m + 1` levels `Q h ≥ 1` with `q₀ ≤ log Q h` and
`(2 / σ) log Q h ≤ log Q (h + 1)` have hyperplane spans `approxSpan S₀ L c (Q h)` of relative
logarithmic height at least `α log Q h - C₅`. -/
theorem exists_not_exists_chain_le_relativeSubspaceLogHeight [Nontrivial ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε A : ℝ} (hε : 0 < ε) (hc : approxWeight S₀ c ≤ -ε) (hA : approxAbsWeight S₀ c ≤ A)
    {m : ℕ} {η σ : ℝ}
    (hm : 4 * Real.log (2 * formCount S₀ L) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1))
    (hηA : 4 * Fintype.card ι * (Fintype.card ι - 1) * η * A ≤ ε)
    (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η)
    {α C₅ : ℝ} (hα : 0 < α) :
    ∃ q₀ : ℝ, ¬∃ Q : Fin (m + 1) → ℝ,
      (∀ h, 1 ≤ Q h ∧ q₀ ≤ Real.log (Q h) ∧
        finrank K (approxSpan S₀ L c (Q h)) + 1 = Fintype.card ι ∧
        α * Real.log (Q h) - C₅ ≤ (approxSpan S₀ L c (Q h)).relativeSubspaceLogHeight) ∧
      ∀ i : Fin m, 2 / σ * Real.log (Q i.castSucc) ≤ Real.log (Q i.succ) := by
  -- The proof fixes the constants of the key inequality along a chain, then the level `q₀`.
  -- Given a chain, it chooses the multidegree `d h = ⌈D / log Q h⌉` for a large `D`, at which
  -- the right side of the key inequality is negative.
  obtain ⟨C₃, C, Γ, D₀, hkey⟩ :=
    exists_zero_le_mul_sum_add_of_chain hLInf hLFin c hm hσ₀ hσ hση
  have hη : 0 < η := lt_of_le_of_lt (by positivity) hση
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card.le
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  refine ⟨max (max (2 * C₅ / α) (4 * |C| * M / α)) (max (4 * n * |C₃ + Γ| / ε) 1), ?_⟩
  rintro ⟨Q, hQ, hchain⟩
  set q₀ := max (max (2 * C₅ / α) (4 * |C| * M / α)) (max (4 * n * |C₃ + Γ| / ε) 1)
  have hq₀ : 0 < q₀ := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have ha (h : Fin (m + 1)) : q₀ ≤ Real.log (Q h) := (hQ h).2.1
  set S := ∑ h, Real.log (Q h)
  -- The multidegree along the chain.
  obtain ⟨D, d, hDB, hD, hdD₀, hratio, hda, hsum⟩ := exists_degrees_of_chain hq₀ ha hσ₀ hchain
    D₀ (max (4 * |C| * M / α) (4 * n * (|C₃ + Γ| * M + A * S) / (M * ε) + 1))
  have hsumd : 0 ≤ ∑ h, (d h : ℝ) := sum_nonneg fun h _ ↦ Nat.cast_nonneg _
  -- The key inequality at this multidegree, whose right side is negative.
  have hkey := hkey d D Q hdD₀ hratio hD (fun h ↦ ⟨(hQ h).1, (hQ h).2.2.1,
    mul_le_mul_of_le_sub hα (Nat.cast_nonneg _) hsumd hq₀ hD hsum
      ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans hDB)
      ((le_max_left _ _).trans ((le_max_left _ _).trans (ha h))) (hda h).1 (hQ h).2.2.2⟩) hda
  exact false_of_zero_le_add hn1 (by positivity) hε hη.le hsumd
    (sum_nonneg fun h _ ↦ hq₀.le.trans (ha h)) hq₀ hD hkey hsum hc hA hηA
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans hDB)

omit [LinearOrder ι] in
/-- **No long chain of hyperplane approximation spans other than the exceptional subspace**
(Bombieri–Gubler, Theorem 7.5.13, Steps IV–VI; Evertse–Schlickewei 2002, Lemmas 12.3–12.4). Under
the same dimension, independence, weight and chain parameter hypotheses as in
`TauCeti.NumberField.exists_not_exists_chain_le_relativeSubspaceLogHeight`,
there are a proper subspace `W₀` and a level `q₀` such that no `m + 1` levels `Q h ≥ 1` with
`q₀ ≤ log Q h` and `(2 / σ) log Q h ≤ log Q (h + 1)` have hyperplane spans
`approxSpan S₀ L c (Q h)` other than `W₀`. -/
theorem exists_ne_top_not_exists_chain_approxSpan [Nontrivial ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε A : ℝ} (hε : 0 < ε) (hc : approxWeight S₀ c ≤ -ε) (hA : approxAbsWeight S₀ c ≤ A)
    {m : ℕ} {η σ : ℝ}
    (hm : 4 * Real.log (2 * formCount S₀ L) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1))
    (hηA : 4 * Fintype.card ι * (Fintype.card ι - 1) * η * A ≤ ε)
    (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η) :
    ∃ W₀ : Submodule K (ι → K), W₀ ≠ ⊤ ∧ ∃ q₀ : ℝ, ¬∃ Q : Fin (m + 1) → ℝ,
      (∀ h, 1 ≤ Q h ∧ q₀ ≤ Real.log (Q h) ∧
        finrank K (approxSpan S₀ L c (Q h)) + 1 = Fintype.card ι ∧
        approxSpan S₀ L c (Q h) ≠ W₀) ∧
      ∀ i : Fin m, 2 / σ * Real.log (Q i.castSucc) ≤ Real.log (Q i.succ) := by
  -- Heights of subspaces are defined through an order of the coordinates; any order will do.
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨W₀, C₄, C₅, _, hW₀, -, -, -, hV⟩ :=
    exists_forall_approxSpan_eq_or_le_relativeSubspaceLogHeight_and_le hLInf hLFin c hε
      (by linarith)
  obtain ⟨q₀, hq₀⟩ := exists_not_exists_chain_le_relativeSubspaceLogHeight hLInf hLFin hε hc hA
    hm hηA hσ₀ hσ hση (α := ε / (4 * (Fintype.card (InfinitePlace K) + S₀.card))) (C₅ := C₅)
    (by positivity)
  refine ⟨W₀, hW₀, max q₀ (C₄ / ε), fun ⟨Q, hQ, hchain⟩ ↦ hq₀ ⟨Q, fun h ↦ ?_, hchain⟩⟩
  obtain ⟨hQ1, hq, hrank, hne⟩ := hQ h
  refine ⟨hQ1, (le_max_left _ _).trans hq, hrank, ?_⟩
  have := ((hV hQ1 ((le_max_right _ _).trans hq) hrank).resolve_left hne).1
  calc ε / (4 * (Fintype.card (InfinitePlace K) + S₀.card)) * Real.log (Q h) - C₅ =
        ε * Real.log (Q h) / (4 * (Fintype.card (InfinitePlace K) + S₀.card)) - C₅ := by ring
    _ ≤ _ := this

end TauCeti.NumberField
