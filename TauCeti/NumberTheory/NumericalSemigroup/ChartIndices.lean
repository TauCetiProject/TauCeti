/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Chart index sets of cyclic extended semi-modules

Let `m` be coprime to `h`. For the superbasic element of `GL_h` of slope `m / h`, the strata of the
determinant-zero component of the affine Deligne–Lusztig variety of an increasing Hodge type `μ`
are indexed by the extended semi-modules `(A, φ)` for `μ`, and the stratum of `(A, φ)` has
dimension the number of elements of its chart index set
`V = {(a, b) ∈ A × A | a < b, φ b < φ a, φ (a - h) < φ b}` ([Vie06, Theorem 4.3]). Viehmann's
dimension formula is `max |V| = ⟨ρ, μ - ν⟩ - (h - 1) / 2`, that is
`2 max |V| = Σᵢ (2i + 1 - h) μᵢ - (h - 1)` in the increasing convention ([Vie06, Theorem 5.3]).

This file computes `|V|` for the cyclic extended semi-module of the normalized semi-module of type
`μ`, which exists by `TauCeti.exists_isNormalizedSemiModule_semiModuleType_eq_of_monotone`: it has
`2 |V| = Σᵢ (2i + 1 - h) μᵢ - (h - 1)` ([Vie06, Proposition 5.2]), so it attains the value of the
upper bound of [Vie06, Theorem 5.3], which is not proved here.

## Main results

* `TauCeti.ExtendedSemiModule.IsCyclic.chartIndices_eq`: the chart index set of a cyclic extended
  semi-module consists of the pairs `(a, b)` with `a` in the residue basis, `b ∈ A`, `a < b` and
  smaller jump at `b` than at `a`.
* `TauCeti.ExtendedSemiModule.IsCyclic.two_mul_ncard_chartIndices`: for `m` coprime to `h`, a
  cyclic extended semi-module whose semi-module has increasing type `μ` has chart index set `V`
  with `2 |V| = Σᵢ (2i + 1 - h) μᵢ - (h - 1)`.
* `TauCeti.ExtendedSemiModule.exists_isCyclic_chartIndices_eq`: for `m` coprime to `h` and an
  increasing `h`-tuple `μ` with sum `m`, some cyclic extended semi-module for `μ` has
  `2 |V| = Σᵢ (2i + 1 - h) μᵢ - (h - 1)`.

## Implementation notes

For a cyclic extended semi-module, `φ` is the jump on `A`, which rises by exactly one from `a`
to `a + h`; so a pair `(a, b) ∈ V` has `a` in the residue basis `{b₀, …, b_{h-1}}`, the cycle of
`A`. Writing `b = bⱼ + k h`, the pair `(bᵢ, bⱼ + k h)` lies in `V` exactly when
`k < μᵢ - μⱼ` and `bᵢ < bⱼ + k h`. For increasing `μ` only `j < i` contributes, and the
contribution of `(i, j)` is
`((μᵢ - μⱼ) - |(bᵢ - bⱼ) / h + 1| + |(bᵢ₊₁ - bⱼ₊₁) / h + 1|) / 2`. Summed over `j < i`, the second
and third terms differ only by the terms involving the start `b₀ = min A` of the cycle, each of
which contributes one, since `b₀ < bᵢ` and `h ∤ bᵢ - b₀` for `0 < i < h`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Lemma 3.3, Theorem 4.3, Proposition 5.2 and
  Theorem 5.3.
-/

public section

namespace TauCeti

open Finset

variable {m h : ℕ} {A : Set ℤ}

/-! ### Counting lemmas -/

/-- `2 #{k < d | a < b + k h} = d - |(a - b) / h + 1| + |(a - b - d h) / h + 1|`. -/
private theorem two_mul_card_filter_lt_add_mul (hh : 0 < h) (d : ℕ) (a b : ℤ) :
    2 * (#((range d).filter fun k : ℕ => a < b + k * h) : ℤ) =
      d - |(a - b) / h + 1| + |(a - b - d * h) / h + 1| := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hfilter : ((range d).filter fun k : ℕ => a < b + k * h) =
      Ico ((a - b) / h + 1).toNat d := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    rw [← sub_lt_iff_lt_add', ← Int.ediv_lt_iff_lt_mul hh']
    omega
  have hsub : (a - b - d * h) / h = (a - b) / h - d := by
    rw [sub_eq_add_neg _ ((d : ℤ) * h), ← neg_mul, Int.add_mul_ediv_right _ _ hh'.ne']
    ring
  rw [hfilter, Nat.card_Ico, hsub]
  rcases abs_cases ((a - b) / h + 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases ((a - b) / h - d + 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    omega

/-- For `0 < x` not divisible by `0 < h`, `|x / h + 1| - |(-x) / h + 1| = 1`. -/
private theorem abs_ediv_add_one_sub_abs_neg_ediv_add_one (hh : 0 < h) {x : ℤ} (hx : 0 < x)
    (hdvd : ¬ (h : ℤ) ∣ x) : |x / h + 1| - |-x / h + 1| = 1 := by
  simp only [Int.neg_ediv, hdvd, ↓reduceIte, Int.sign_natCast_of_ne_zero hh.ne']
  have : 0 ≤ x / h := Int.ediv_nonneg hx.le (by omega)
  rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
  ring

/-- For a semi-module `A` with `m` coprime to `0 < h`, cycle `b` and type `μ`, the pairs `(a, c)`
with `a` in the residue basis, `c ∈ A`, `a < c` and smaller jump at `c` than at `a` are the
`(bᵢ, bⱼ + k h)` with `k < μᵢ - μⱼ` and `bᵢ < bⱼ + k h`. -/
private theorem ncard_setOf_mem_residueBasis_semiModuleJump_lt (hA : IsSemiModule m h A)
    (hh : 0 < h) (hmh : m.Coprime h) :
    {p : ℤ × ℤ | p.1 ∈ residueBasis h A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧
        semiModuleJump m h A p.2 < semiModuleJump m h A p.1}.ncard =
      ∑ i : Fin h, ∑ j : Fin h, #((range (semiModuleType m h A i - semiModuleType m h A j)).filter
        fun k : ℕ => semiModuleCycle m h A i < semiModuleCycle m h A j + k * h) := by
  have hbij := hA.bijOn_semiModuleCycle_add_mul hh hmh
  have hjump (j : Fin h) (k : ℕ) : semiModuleJump m h A (semiModuleCycle m h A j + k * h) =
      semiModuleType m h A j + k := by
    have hmem :=
      hA.add_m_mem _ (semiModuleCycle_mem (h := h) hA.nonempty hA.bddBelow hA.add_m_mem j)
    rw [semiModuleJump_add_mul hh hA.bddBelow ⟨0, by simpa using hmem⟩, semiModuleType_apply]
  -- The set is the image of the finite set of indices `(i, j, k)`.
  have himage : {p : ℤ × ℤ | p.1 ∈ residueBasis h A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧
      semiModuleJump m h A p.2 < semiModuleJump m h A p.1} =
      ↑((univ.sigma fun p : Fin h × Fin h =>
        (range (semiModuleType m h A p.1 - semiModuleType m h A p.2)).filter fun k : ℕ =>
          semiModuleCycle m h A p.1 < semiModuleCycle m h A p.2 + k * h).image
        fun t => (semiModuleCycle m h A t.1.1, semiModuleCycle m h A t.1.2 + t.2 * h)) := by
    ext ⟨a, c⟩
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_sigma, mem_univ,
      true_and, mem_filter, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hc, hac, hlt⟩
      obtain ⟨i, hi, rfl⟩ := (hA.bijOn_semiModuleCycle hmh).surjOn ha
      obtain ⟨⟨j, k⟩, -, rfl⟩ := hbij.surjOn hc
      refine ⟨⟨(⟨i, hi⟩, j), k⟩, ⟨?_, hac⟩, rfl, rfl⟩
      have hi' := semiModuleType_apply (m := m) (A := A) ⟨i, hi⟩
      dsimp only at hlt hi' ⊢
      rw [hjump] at hlt
      omega
    · rintro ⟨⟨⟨i, j⟩, k⟩, ⟨hk, hlt⟩, rfl, rfl⟩
      refine ⟨semiModuleCycle_mem_residueBasis hA.nonempty hA.bddBelow hA.add_m_mem hh i,
        hbij.mapsTo (Set.mem_univ (j, k)), hlt, ?_⟩
      rw [hjump, ← semiModuleType_apply]
      omega
  rw [himage, Set.ncard_coe_finset, card_image_of_injOn, card_sigma, Fintype.sum_prod_type]
  rintro ⟨⟨i, j⟩, k⟩ - ⟨⟨i', j'⟩, k'⟩ - hf
  simp only [Prod.mk.injEq] at hf
  obtain ⟨h1, h2⟩ := hf
  obtain rfl : i = i' := Fin.ext (semiModuleCycle_injOn hmh i.isLt i'.isLt h1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hbij.injOn (Set.mem_univ (j, k)) (Set.mem_univ (j', k')) h2)
  rfl

/-- For a semi-module `A` with `m` coprime to `h = n + 1` and cycle `b`, write
`g x = |x / h + 1|`. Then `∑_{j < i ≤ n} g (bᵢ - bⱼ) = ∑_{j < i ≤ n} g (bᵢ₊₁ - bⱼ₊₁) + n`: shifting
the indices of the cycle changes the sum only in the terms involving its start `b₀ = min A`, and
each of these contributes one. -/
private theorem sum_range_sum_range_abs_ediv_semiModuleCycle {n : ℕ}
    (hA : IsSemiModule m (n + 1) A) (hmh : m.Coprime (n + 1)) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range i,
        |(semiModuleCycle m (n + 1) A i - semiModuleCycle m (n + 1) A j) / ((n + 1 : ℕ) : ℤ) + 1| =
      ∑ i ∈ range (n + 1), ∑ j ∈ range i,
          |(semiModuleCycle m (n + 1) A (i + 1) - semiModuleCycle m (n + 1) A (j + 1)) /
            ((n + 1 : ℕ) : ℤ) + 1| + n := by
  set c := semiModuleCycle m (n + 1) A with hc
  set g : ℤ → ℤ := fun x => |x / ((n + 1 : ℕ) : ℤ) + 1|
  -- `b₀ < bᵢ` and `h ∤ bᵢ - b₀` for `0 < i < h`.
  have hstart (i : ℕ) (hi : i < n) : g (c (i + 1) - c 0) - g (c 0 - c (i + 1)) = 1 := by
    have hmem := semiModuleCycle_mem (h := n + 1) hA.nonempty hA.bddBelow hA.add_m_mem (i + 1)
    have hne : c (i + 1) ≠ c 0 := fun H =>
      (Nat.succ_ne_zero i) (semiModuleCycle_injOn hmh (by simp; omega) (by simp) H)
    have hpos : 0 < c (i + 1) - c 0 := by
      have : c 0 ≤ c (i + 1) := by rw [hc, semiModuleCycle_zero]; exact csInf_le hA.bddBelow hmem
      omega
    have hdvd : ¬ ((n + 1 : ℕ) : ℤ) ∣ c (i + 1) - c 0 := fun H =>
      (Nat.succ_ne_zero i) (eq_of_semiModuleCycle_modEq hmh (by omega) (by omega)
        (Int.modEq_iff_dvd.mpr H).symm)
    rw [← neg_sub (c (i + 1))]
    exact abs_ediv_add_one_sub_abs_neg_ediv_add_one (Nat.succ_pos n) hpos hdvd
  have hone : ∑ i ∈ range n, g (c (i + 1) - c 0) = ∑ i ∈ range n, g (c 0 - c (i + 1)) + n := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib,
      sum_congr rfl fun i hi => hstart i (mem_range.mp hi)]
    simp
  have hper : c (n + 1) = c 0 := by
    have := semiModuleCycle_periodic hA.nonempty hA.bddBelow hA.add_m_mem (h := n + 1) 0
    rwa [zero_add] at this
  have hshift := sum_range_succ_sum_range_add_one_add_one_add_sum_range (fun i j => g (c i - c j)) n
  simp only [hper] at hshift
  linear_combination hone - hshift

namespace ExtendedSemiModule

variable {μ : Fin h → ℕ} {E : ExtendedSemiModule m h μ}

/-- The chart index set of a cyclic extended semi-module consists of the pairs `(a, b)` with `a` in
the residue basis, `b ∈ A`, `a < b` and smaller jump at `b` than at `a`. -/
theorem IsCyclic.chartIndices_eq (hE : E.IsCyclic) :
    E.chartIndices = {p | p.1 ∈ residueBasis h E.A ∧ p.2 ∈ E.A ∧ p.1 < p.2 ∧
      semiModuleJump m h E.A p.2 < semiModuleJump m h E.A p.1} := by
  have hE' := E.isCyclic_iff.mp hE
  ext ⟨a, b⟩
  simp only [mem_chartIndices, Set.mem_ofPred_eq, mem_residueBasis]
  constructor
  · rintro ⟨ha, hb, hab, hφ, hφ'⟩
    -- If `a - h ∈ A`, then `φ (a - h) < φ b < φ (a - h) + 1`.
    have hah : a - h ∉ E.A := fun hah => by
      have hsucc := hE.φ_add_h hah
      rw [sub_add_cancel] at hsucc
      obtain ⟨k, hk⟩ := E.exists_φ_eq_coe hb
      obtain ⟨k', hk'⟩ := E.exists_φ_eq_coe hah
      rw [hsucc, hk', hk] at hφ
      rw [hk', hk] at hφ'
      norm_cast at hφ hφ'
      omega
    refine ⟨⟨ha, hah⟩, hb, hab, ?_⟩
    rw [hE' _ ha, hE' _ hb] at hφ
    exact_mod_cast hφ
  · rintro ⟨⟨ha, hah⟩, hb, hab, hjump⟩
    refine ⟨ha, hb, hab, by rw [hE' _ ha, hE' _ hb]; exact_mod_cast hjump, ?_⟩
    rw [(E.φ_eq_bot_iff _).mpr hah]
    exact WithBot.bot_lt_iff_ne_bot.mpr (E.φ_ne_bot_iff.mpr hb)

/-- For `m` coprime to `h` and a cyclic extended semi-module whose semi-module has increasing
type, with `bᵢ` the cycle and `νᵢ` the jump at `bᵢ`,
`|V| = ∑_{j < i < h} #{k < νᵢ - νⱼ | bᵢ < bⱼ + k h}`. -/
private theorem ncard_chartIndices_eq_sum_range (hE : E.IsCyclic) (hmh : m.Coprime h)
    (hmono : Monotone (semiModuleType m h E.A)) :
    E.chartIndices.ncard = ∑ i ∈ range h, ∑ j ∈ range i,
      #((range (semiModuleJump m h E.A (semiModuleCycle m h E.A i) -
          semiModuleJump m h E.A (semiModuleCycle m h E.A j))).filter fun k : ℕ =>
        semiModuleCycle m h E.A i < semiModuleCycle m h E.A j + k * h) := by
  set Y : ℕ → ℕ → ℕ := fun i j => #((range (semiModuleJump m h E.A (semiModuleCycle m h E.A i) -
    semiModuleJump m h E.A (semiModuleCycle m h E.A j))).filter fun k : ℕ =>
      semiModuleCycle m h E.A i < semiModuleCycle m h E.A j + k * h) with hY
  rw [hE.chartIndices_eq, ncard_setOf_mem_residueBasis_semiModuleJump_lt
    E.isNormalizedSemiModule.toIsSemiModule E.h_pos hmh]
  simp only [semiModuleType_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin h, Y i j)]
  refine sum_congr rfl fun i hi => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => Y i j)]
  -- The pairs with `i ≤ j` contribute nothing, as then `νᵢ ≤ νⱼ`.
  refine (sum_subset (range_mono (mem_range.mp hi).le) fun j hj hji => ?_).symm
  rw [mem_range] at hi hj hji
  have hle := hmono (show (⟨i, hi⟩ : Fin h) ≤ ⟨j, hj⟩ from not_lt.mp hji)
  simp only [semiModuleType_apply] at hle
  simp [hY, Nat.sub_eq_zero_of_le hle]

/-- **Chart index sets of cyclic extended semi-modules** ([Vie06, Proposition 5.2]): for `m` coprime
to `h`, if the semi-module of a cyclic extended semi-module has increasing type `μ`, its chart
index set `V` satisfies `2 |V| = Σᵢ (2i + 1 - h) μᵢ - (h - 1)`. -/
theorem IsCyclic.two_mul_ncard_chartIndices (hE : E.IsCyclic) (hmh : m.Coprime h)
    (hmono : Monotone (semiModuleType m h E.A)) :
    2 * (E.chartIndices.ncard : ℤ) =
      ∑ i : Fin h, (2 * (i : ℤ) + 1 - h) * semiModuleType m h E.A i - ((h : ℤ) - 1) := by
  have hh := E.h_pos
  rw [ncard_chartIndices_eq_sum_range hE hmh hmono]
  set c := semiModuleCycle m h E.A with hc
  set ν : ℕ → ℕ := fun i => semiModuleJump m h E.A (c i) with hν
  -- Each pair `j < i` contributes `(νᵢ - νⱼ) - g (cᵢ - cⱼ) + g (cᵢ₊₁ - cⱼ₊₁)`, `g x = |x / h + 1|`.
  have hpair {i j : ℕ} (hji : j < i) (hi : i < h) :
      2 * (#((range (ν i - ν j)).filter fun k : ℕ => c i < c j + k * h) : ℤ) =
        ((ν i : ℤ) - ν j) - |(c i - c j) / h + 1| + |(c (i + 1) - c (j + 1)) / h + 1| := by
    have hle : ν j ≤ ν i := by
      simpa only [semiModuleType_apply] using
        hmono (show (⟨j, by omega⟩ : Fin h) ≤ ⟨i, hi⟩ from hji.le)
    rw [two_mul_card_filter_lt_add_mul hh, Nat.cast_sub hle, hc, semiModuleCycle_succ (i := i),
      semiModuleCycle_succ (i := j)]
    simp only [hν, hc]
    congr 4
    ring
  have hsum : 2 * ((∑ i ∈ range h, ∑ j ∈ range i,
      #((range (ν i - ν j)).filter fun k : ℕ => c i < c j + k * h) : ℕ) : ℤ) =
      ∑ i ∈ range h, ∑ j ∈ range i,
        (((ν i : ℤ) - ν j) - |(c i - c j) / h + 1| + |(c (i + 1) - c (j + 1)) / h + 1|) := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i hi => (mul_sum _ _ _).trans
      (sum_congr rfl fun j hj => hpair (mem_range.mp hj) (mem_range.mp hi))
  rw [hsum]
  have hΔ := sum_range_sum_range_sub_eq_sum_range_mul (fun i => (ν i : ℤ)) h
  have hfin : ∑ i : Fin h, (2 * (i : ℤ) + 1 - h) * (semiModuleType m h E.A i : ℤ) =
      ∑ i ∈ range h, (2 * (i : ℤ) + 1 - h) * (ν i : ℤ) := by
    simp only [semiModuleType_apply]
    exact Fin.sum_univ_eq_sum_range (fun i => (2 * (i : ℤ) + 1 - h) * (ν i : ℤ)) h
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have hrot := sum_range_sum_range_abs_ediv_semiModuleCycle
    E.isNormalizedSemiModule.toIsSemiModule hmh
  simp only [sum_add_distrib, sum_sub_distrib] at hΔ ⊢
  rw [hfin]
  linear_combination hΔ - hrot + (Nat.cast_succ n : ((n + 1 : ℕ) : ℤ) = n + 1)

/-- **The cyclic chart of increasing type** ([Vie06, Lemma 3.3 and Proposition 5.2]): for `m`
coprime to `h` and an increasing `h`-tuple `μ` with sum `m`, the cyclic extended semi-module of the
normalized semi-module of type `μ` is a cyclic extended semi-module for `μ` whose chart index set
`V` is finite with `2 |V| = Σᵢ (2i + 1 - h) μᵢ - (h - 1)`. This is the value of the upper bound on
`2 |V|` over all extended semi-modules for `μ` in [Vie06, Theorem 5.3]. -/
theorem exists_isCyclic_chartIndices_eq (hmh : m.Coprime h) (hμ : Monotone μ)
    (hsum : ∑ i, μ i = m) :
    ∃ E : ExtendedSemiModule m h μ, E.IsCyclic ∧ E.chartIndices.Finite ∧
      2 * (E.chartIndices.ncard : ℤ) =
        ∑ i : Fin h, (2 * (i : ℤ) + 1 - h) * (μ i : ℤ) - ((h : ℤ) - 1) := by
  obtain ⟨A, hA, htype⟩ := exists_isNormalizedSemiModule_semiModuleType_eq_of_monotone hmh hμ hsum
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by subst h0; simp_all
  have hμ' : ∃ e : Equiv.Perm (Fin h), μ ∘ e = semiModuleType m h A :=
    ⟨1, by rw [htype, Equiv.Perm.coe_one, Function.comp_id]⟩
  have hcyc := isCyclic_cyclic hA hh hmh hμ'
  refine ⟨cyclic hA hh hmh hμ', hcyc, finite_chartIndices _ hmh, ?_⟩
  rw [hcyc.two_mul_ncard_chartIndices hmh (by rwa [cyclic_A, htype]), cyclic_A, htype]

end ExtendedSemiModule

end TauCeti
