/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.Basic

/-!
# The stuffle product of multiple zeta values

The *stuffle* (or *harmonic*, or *quasi-shuffle*) product of two indices is defined recursively
by `[] * l = l`, `k * [] = k` and
```text
(a :: u) * (b :: v) = a :: (u * (b :: v)) + b :: ((a :: u) * v) + (a + b) :: (u * v),
```
a formal sum of indices recorded here, with multiplicity, as the list `stuffles k l`. It describes
how a product of two nested sums `∑_{n₁ > ⋯ > n_r > 0}` splits according to the relative order of
the two sets of summation variables, the merge term `(a + b) :: (u * v)` accounting for the case
where the two largest variables coincide. For example `[2] * [2] = 2 · [2, 2] + [4]`.

The identity holds already for the truncated sums `ζ_N(k) = ∑_{N ≥ n₁ > ⋯ > n_r > 0} ∏ n_i^(-k_i)`,
for all indices and without any convergence hypothesis; passing to the limit gives the stuffle
relation `ζ(k) ζ(l) = ∑_{w ∈ k * l} ζ(w)` between convergent multiple zeta values. Together with
the shuffle relation coming from iterated integrals, these are the double shuffle relations of
Ihara, Kaneko and Zagier.

## Main definitions

* `TauCeti.MultipleZeta.stuffles k l`: the terms of the stuffle product `k * l`, with multiplicity.
* `TauCeti.MultipleZeta.truncatedTuples N r`: the strictly decreasing `r`-tuples of positive
  integers bounded by `N`.
* `TauCeti.MultipleZeta.truncatedSum N k`: the truncated multiple zeta sum
  `ζ_N(k) = ∑_{N ≥ n₁ > ⋯ > n_r > 0} ∏ n_i^(-k_i)`.

## Main statements

* `TauCeti.MultipleZeta.truncatedSum_succ_cons`: the recursion
  `ζ_{N+1}(a :: u) = ζ_N(a :: u) + (N + 1)^(-a) ζ_N(u)`.
* `TauCeti.MultipleZeta.truncatedSum_mul`: the stuffle relation for truncated sums, for all
  indices.
* `TauCeti.MultipleZeta.tendsto_truncatedSum`: for an admissible index, `ζ_N(k) → ζ(k)`.
* `TauCeti.multipleZeta_mul_eq_sum_stuffles`: the stuffle relation
  `ζ(k) ζ(l) = ∑_{w ∈ k * l} ζ(w)` for admissible `k` and `l`.
* `TauCeti.multipleZeta_two_two`: `ζ(2, 2) = π⁴ / 120`, from `ζ(2)² = 2 ζ(2, 2) + ζ(4)`.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §1.
* M. E. Hoffman, *The algebra of multiple harmonic series*, J. Algebra 194 (1997), 477–495.
-/

public section

noncomputable section

open Real Filter Topology

namespace TauCeti

namespace MultipleZeta

/-! ### The stuffle product of indices -/

/-- The terms, with multiplicity, of the *stuffle product* `k * l` of two indices, defined by
`[] * l = l`, `k * [] = k` and
`(a :: u) * (b :: v) = a :: (u * (b :: v)) + b :: ((a :: u) * v) + (a + b) :: (u * v)`. -/
def stuffles : List ℕ → List ℕ → List (List ℕ)
  | [], l => [l]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (stuffles u (b :: v)).map (a :: ·) ++ (stuffles (a :: u) v).map (b :: ·) ++
        (stuffles u v).map ((a + b) :: ·)

@[simp]
theorem stuffles_nil_left (l : List ℕ) : stuffles [] l = [l] := by
  simp [stuffles]

@[simp]
theorem stuffles_nil_right (k : List ℕ) : stuffles k [] = [k] := by
  cases k <;> simp [stuffles]

@[simp]
theorem stuffles_cons_cons (a b : ℕ) (u v : List ℕ) :
    stuffles (a :: u) (b :: v) =
      (stuffles u (b :: v)).map (a :: ·) ++ (stuffles (a :: u) v).map (b :: ·) ++
        (stuffles u v).map ((a + b) :: ·) := by
  simp [stuffles]

/-- The stuffle product of positive indices is a sum of positive indices. -/
theorem PositiveIndex.of_mem_stuffles {k l w : List ℕ} (hk : PositiveIndex k)
    (hl : PositiveIndex l) (hw : w ∈ stuffles k l) : PositiveIndex w := by
  induction k, l using stuffles.induct generalizing w with
  | case1 l => simp_all
  | case2 a u => simp_all
  | case3 a u b v ih₁ ih₂ ih₃ =>
    rw [positiveIndex_cons] at hk hl
    simp only [stuffles_cons_cons, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact positiveIndex_cons.mpr ⟨hk.1, ih₁ hk.2 (positiveIndex_cons.mpr hl) hx⟩
    · exact positiveIndex_cons.mpr ⟨hl.1, ih₂ (positiveIndex_cons.mpr hk) hl.2 hx⟩
    · exact positiveIndex_cons.mpr ⟨by omega, ih₃ hk.2 hl.2 hx⟩

/-- The stuffle product of admissible indices is a sum of admissible indices. -/
theorem Admissible.of_mem_stuffles {k l w : List ℕ} (hk : Admissible k) (hl : Admissible l)
    (hw : w ∈ stuffles k l) : Admissible w := by
  have hw' := hk.positiveIndex.of_mem_stuffles hl.positiveIndex hw
  rcases k with _ | ⟨a, u⟩
  · simp_all
  rcases l with _ | ⟨b, v⟩
  · simp_all
  rw [admissible_cons] at hk hl
  simp only [stuffles_cons_cons, List.mem_append, List.mem_map] at hw
  rcases hw with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩ <;>
    exact admissible_cons.mpr ⟨by omega, (positiveIndex_cons.mp hw').2⟩

/-- The stuffle product is homogeneous for the weight: every term of `k * l` has weight
`k.sum + l.sum`. -/
theorem sum_eq_of_mem_stuffles {k l w : List ℕ} (hw : w ∈ stuffles k l) :
    w.sum = k.sum + l.sum := by
  induction k, l using stuffles.induct generalizing w with
  | case1 l => simp_all
  | case2 a u => simp_all
  | case3 a u b v ih₁ ih₂ ih₃ =>
    simp only [stuffles_cons_cons, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · simp [ih₁ hx]
      omega
    · simp [ih₂ hx]
      omega
    · simp [ih₃ hx]
      omega

/-! ### Truncated multiple zeta sums -/

open Classical in
/-- The strictly decreasing `r`-tuples `N ≥ n₀ > n₁ > ⋯ > n_{r-1} > 0` of positive integers
bounded by `N`: the summation range of the truncated multiple zeta sum. -/
def truncatedTuples (N r : ℕ) : Finset (Fin r → ℕ) :=
  {n ∈ Fintype.piFinset fun _ ↦ Finset.Iic N | n ∈ descendingTuples r}

@[simp]
theorem mem_truncatedTuples {N r : ℕ} {n : Fin r → ℕ} :
    n ∈ truncatedTuples N r ↔ n ∈ descendingTuples r ∧ ∀ i, n i ≤ N := by
  simp [truncatedTuples, and_comm]

/-- Splitting `truncatedTuples (N + 1) (r + 1)` according to whether the first entry is `N + 1`. -/
private theorem sum_truncatedTuples_succ_succ (N r : ℕ) (f : (Fin (r + 1) → ℕ) → ℝ) :
    ∑ n ∈ truncatedTuples (N + 1) (r + 1), f n =
      ∑ n ∈ truncatedTuples N (r + 1), f n + ∑ t ∈ truncatedTuples N r, f (Fin.cons (N + 1) t) := by
  let e : (Fin r → ℕ) ↪ (Fin (r + 1) → ℕ) :=
    ⟨fun t ↦ Fin.cons (N + 1) t, Fin.cons_right_injective (α := fun _ ↦ ℕ) (N + 1)⟩
  have hdisj : Disjoint (truncatedTuples N (r + 1)) ((truncatedTuples N r).map e) := by
    refine Finset.disjoint_left.mpr fun n hn hn' ↦ ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hn'
    simpa [e] using (mem_truncatedTuples.mp hn).2 0
  rw [show ∑ t ∈ truncatedTuples N r, f (Fin.cons (N + 1) t) = ∑ n ∈ (truncatedTuples N r).map e,
    f n from (Finset.sum_map _ e f).symm, ← Finset.sum_disjUnion hdisj]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_disjUnion, Finset.mem_map, mem_truncatedTuples]
  constructor
  · rintro ⟨hn, hle⟩
    rcases (hle 0).lt_or_eq with h | h
    · exact .inl ⟨hn, fun i ↦ ((mem_descendingTuples.mp hn).2.antitone (Fin.zero_le i)).trans
        (Nat.le_of_lt_succ h)⟩
    · have hcons : Fin.cons (N + 1) (Fin.tail n) = n := h ▸ Fin.cons_self_tail n
      rw [← hcons] at hn
      obtain ⟨-, hlt, ht⟩ := cons_mem_descendingTuples.mp hn
      exact .inr ⟨Fin.tail n, ⟨ht, fun i ↦ Nat.le_of_lt_succ (hlt i)⟩, hcons⟩
  · rintro (⟨hn, hle⟩ | ⟨t, ⟨ht, hle⟩, rfl⟩)
    · exact ⟨hn, fun i ↦ (hle i).trans N.le_succ⟩
    · refine ⟨cons_mem_descendingTuples.mpr ⟨N.succ_pos, fun i ↦ Nat.lt_succ_of_le (hle i), ht⟩,
        fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => simp [e]
      | succ i => simpa [e] using (hle i).trans N.le_succ

/-- The *truncated multiple zeta sum* `ζ_N(k) = ∑_{N ≥ n₁ > ⋯ > n_r > 0} ∏ i, n_i ^ (-k_i)`, the
finite partial sum of the multiple zeta series of `k` over the tuples bounded by `N`. -/
def truncatedSum (N : ℕ) (k : List ℕ) : ℝ := ∑ n ∈ truncatedTuples N k.length, term k n

theorem truncatedSum_def (N : ℕ) (k : List ℕ) :
    truncatedSum N k = ∑ n ∈ truncatedTuples N k.length, term k n :=
  (rfl)

@[simp]
theorem truncatedSum_nil (N : ℕ) : truncatedSum N [] = 1 := by
  -- `[].length` reduces to `0`, so the only summand is the empty tuple.
  refine (Finset.sum_eq_single_of_mem (f := term []) (s := truncatedTuples N 0) finZeroElim
    (mem_truncatedTuples.mpr
      ⟨mem_descendingTuples.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩)
    fun n _ hn ↦ (hn (funext fun i ↦ i.elim0)).elim).trans (term_nil _)

@[simp]
theorem truncatedSum_zero_cons (a : ℕ) (u : List ℕ) : truncatedSum 0 (a :: u) = 0 := by
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  obtain ⟨hn, hle⟩ := mem_truncatedTuples.mp hn
  have h₁ := (mem_descendingTuples.mp hn).1 ⟨0, by simp⟩
  have h₂ := hle ⟨0, by simp⟩
  omega

/-- Splitting off the terms whose largest variable is `N + 1`:
`ζ_{N+1}(a :: u) = ζ_N(a :: u) + (N + 1)^(-a) ζ_N(u)`. -/
theorem truncatedSum_succ_cons (N a : ℕ) (u : List ℕ) :
    truncatedSum (N + 1) (a :: u) =
      truncatedSum N (a :: u) + (((N + 1 : ℕ) : ℝ) ^ a)⁻¹ * truncatedSum N u := by
  rw [truncatedSum_def, truncatedSum_def, truncatedSum_def, Finset.mul_sum]
  -- `(a :: u).length` reduces to `u.length + 1`, the shape of the splitting lemma.
  refine (sum_truncatedTuples_succ_succ N u.length (term (a :: u))).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [term_cons, Fin.cons_zero, Fin.tail_cons]

/-- **Stuffle relation for truncated sums.** For all indices `k` and `l` and every bound `N`,
`ζ_N(k) ζ_N(l) = ∑_{w ∈ k * l} ζ_N(w)`. -/
theorem truncatedSum_mul (N : ℕ) (k l : List ℕ) :
    truncatedSum N k * truncatedSum N l = ((stuffles k l).map (truncatedSum N)).sum := by
  induction N generalizing k l with
  | zero =>
    rcases k with _ | ⟨a, u⟩
    · simp
    rcases l with _ | ⟨b, v⟩
    · simp
    simp [stuffles_cons_cons, Function.comp_def]
  | succ N ih =>
    rcases k with _ | ⟨a, u⟩
    · simp
    rcases l with _ | ⟨b, v⟩
    · simp
    have h := ih (a :: u) (b :: v)
    simp only [stuffles_cons_cons, List.map_append, List.map_map, List.sum_append,
      Function.comp_def] at h ⊢
    simp only [truncatedSum_succ_cons, List.sum_map_add, List.sum_map_mul_left, ← ih, pow_add,
      mul_inv]
    linear_combination h

/-- The truncated sums of an admissible index converge to its multiple zeta value. -/
theorem tendsto_truncatedSum {k : List ℕ} (hk : Admissible k) :
    Tendsto (fun N ↦ truncatedSum N k) atTop (𝓝 (multipleZeta k)) := by
  have h : Tendsto (fun s ↦ ∑ n ∈ s, (descendingTuples k.length).indicator (term k) n) atTop
      (𝓝 (multipleZeta k)) :=
    hasSum_subtype_iff_indicator.mp (hasSum_multipleZeta hk)
  have hT : Tendsto (fun N ↦ Fintype.piFinset fun _ : Fin k.length ↦ Finset.Iic N) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun (N M : ℕ) hNM ↦ Fintype.piFinset_subset _ _ fun _ ↦ Finset.Iic_subset_Iic.mpr hNM)
      fun n ↦ ⟨Finset.univ.sup n, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Iic.mpr (Finset.le_sup (Finset.mem_univ i))⟩
  refine (h.comp hT).congr fun N ↦ ?_
  rw [Function.comp_apply, truncatedSum_def, truncatedTuples, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ descendingTuples k.length <;> simp [hn]

end MultipleZeta

open MultipleZeta

/-- **Stuffle relation.** For admissible indices `k` and `l`, the product of their multiple zeta
values is the sum of the multiple zeta values of the terms of the stuffle product:
`ζ(k) ζ(l) = ∑_{w ∈ k * l} ζ(w)`. For example `ζ(2)² = 2 ζ(2, 2) + ζ(4)`. -/
theorem multipleZeta_mul_eq_sum_stuffles {k l : List ℕ} (hk : Admissible k) (hl : Admissible l) :
    multipleZeta k * multipleZeta l = ((stuffles k l).map multipleZeta).sum := by
  refine tendsto_nhds_unique ((tendsto_truncatedSum hk).mul (tendsto_truncatedSum hl)) ?_
  refine (tendsto_list_sum _ fun w hw ↦
    tendsto_truncatedSum (hk.of_mem_stuffles hl hw)).congr fun N ↦ ?_
  exact (truncatedSum_mul N k l).symm

/-- **Euler's evaluation** `ζ(4) = π⁴ / 90`. -/
theorem multipleZeta_four : multipleZeta [4] = π ^ 4 / 90 := by
  have := ofReal_multipleZeta_singleton (n := 4) (by norm_num)
  rw [Nat.cast_ofNat, riemannZeta_four] at this
  exact_mod_cast this

/-- `ζ(2, 2) = π⁴ / 120`, from the stuffle relation `ζ(2)² = 2 ζ(2, 2) + ζ(4)`. -/
theorem multipleZeta_two_two : multipleZeta [2, 2] = π ^ 4 / 120 := by
  have h := multipleZeta_mul_eq_sum_stuffles (k := [2]) (l := [2]) (by simp) (by simp)
  have hs : stuffles [2] [2] = [[2, 2], [2, 2], [4]] := by simp [stuffles_cons_cons]
  simp only [hs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    multipleZeta_two, multipleZeta_four] at h
  linear_combination (-1 / 2 : ℝ) * h

end TauCeti
