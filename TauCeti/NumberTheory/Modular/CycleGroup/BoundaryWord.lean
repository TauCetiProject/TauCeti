/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Periodic
public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
public import TauCeti.NumberTheory.Modular.CycleGroup
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The boundary word of a quadratic cycle group

For a list `n = [n₁, …, n_ℓ]` with prefix sums `N_k = n₁ + ⋯ + n_k` and digit sum `m = N_ℓ`, let
`S_k = T^(N_k) S T^(-N_k)` be the half-turn about `N_k + i`. The *boundary word* of the cycle
group `Γ(n)` is

```text
γ = S₁ S₂ ⋯ S_ℓ Tᵐ = Tⁿ¹ S Tⁿ² S ⋯ Tⁿˡ S,
```

the class in `PSL(2, ℤ)` of the Hirzebruch–Jung matrix `hjMatrix n`: the conjugating powers of
`T` telescope. When `n` is the primitive reduced minus period of a narrow ideal class of a real
quadratic field, `γ` is the primitive hyperbolic automorph of the class, and its axis projects to
the boundary geodesic of the Nielsen core of `Γ(n)`.

This file proves the raw-list part of that picture, for every list with digits at least `2` and
some digit greater than `2`. The word `γ` lies in `Γ(n)`. It is hyperbolic because its matrix
`hjMatrix n` is, which is `TauCeti.HirzebruchJung.isHyperbolic_hjMatrix_iff` and is not restated
here. On the ideal boundary `OnePoint ℝ` the word fixes exactly the periodic value
`w = hjPeriodicEval n` and its conjugate `w' = hjPeriodicEvalConj n`, which therefore lie in the
limit set of `Γ(n)`. Moving along the cycle, put `w₁ = w` and `w_(k+1) = S_k ⋯ S₁ w`, and
similarly for `w'`. Then `w_(k+1) = N_k + hjPeriodicEval (n.rotate k)`, and the endpoint
inequalities

```text
N_k < w'_(k+1) < N_k + 1 ≤ N_(k+1) - 1 < w_(k+1) < N_(k+1)
```

hold for `0 ≤ k < ℓ`. These locate the crossings of the axis of `γ` and its translates with the
semicircles `|z - N_k| = 1` bounding the Ford polygon of `Γ(n)`.

## Main definitions

* `TauCeti.ModularGroup.boundaryWord`: the boundary word `γ = ∏ₖ Tⁿᵏ S ∈ PSL(2, ℤ)`.

## Main results

* `TauCeti.ModularGroup.prod_halfTurn_mul_T_pow_sum`: `S₁ ⋯ S_ℓ Tᵐ = γ`.
* `TauCeti.ModularGroup.boundaryWord_mem_cycleGroup`: `γ ∈ Γ(n)`.
* `TauCeti.ModularGroup.fixedBy_boundaryWord`: the fixed points of `γ` on `OnePoint ℝ` are `w`
  and `w'`.
* `TauCeti.ModularGroup.coe_hjPeriodicEval_mem_limitSet`,
  `TauCeti.ModularGroup.coe_hjPeriodicEvalConj_mem_limitSet`: they lie in the limit set of
  `Γ(n)`.
* `TauCeti.ModularGroup.prod_halfTurn_smul_hjPeriodicEval`,
  `TauCeti.ModularGroup.prod_halfTurn_smul_hjPeriodicEvalConj`: `S_k ⋯ S₁ w = N_k + w(n.rotate k)`,
  and likewise for `w'`.
* `TauCeti.ModularGroup.sum_take_add_hjPeriodicEval_rotate_mem_Ioo`,
  `TauCeti.ModularGroup.sum_take_add_hjPeriodicEvalConj_rotate_mem_Ioo`: the endpoint
  inequalities.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*,
  Ann. of Math. 184 (2016), 949–990, §3, (3.4)–(3.6) and the proof of Theorem 1.
-/

public section

open Matrix.SpecialLinearGroup MulAction
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup HirzebruchJung

variable {n : List ℕ}

/-! ### The boundary word -/

/-- The *boundary word* `γ = Tⁿ¹ S Tⁿ² S ⋯ Tⁿˡ S` of the cycle group of `n = [n₁, …, n_ℓ]`: the
class in `PSL(2, ℤ)` of the Hirzebruch–Jung matrix `hjMatrix n`. It equals `S₁ ⋯ S_ℓ Tᵐ`
(`prod_halfTurn_mul_T_pow_sum`) and lies in `Γ(n)` (`boundaryWord_mem_cycleGroup`). -/
def boundaryWord (n : List ℕ) : PSL(2, ℤ) :=
  (hjMatrix n : PSL(2, ℤ))

theorem boundaryWord_def (n : List ℕ) : boundaryWord n = (hjMatrix n : PSL(2, ℤ)) :=
  (rfl)

@[simp]
theorem boundaryWord_nil : boundaryWord [] = 1 := by
  simp [boundaryWord_def]

theorem boundaryWord_cons (a : ℕ) (n : List ℕ) :
    boundaryWord (a :: n) = (T : PSL(2, ℤ)) ^ (a : ℤ) * S * boundaryWord n := by
  simp [boundaryWord_def, hjStepMatrix_def]

theorem boundaryWord_append (n n' : List ℕ) :
    boundaryWord (n ++ n') = boundaryWord n * boundaryWord n' := by
  simp [boundaryWord_def]

/-- The telescoping identity behind `prod_halfTurn_mul_T_pow_sum`, with the centres shifted
by `a`. -/
private theorem prod_halfTurn_add_mul_T_zpow (n : List ℕ) (a : ℤ) :
    ((List.range n.length).map fun k ↦ halfTurn (a + (n.take (k + 1)).sum)).prod *
      (T : PSL(2, ℤ)) ^ (a + n.sum) = (T : PSL(2, ℤ)) ^ a * boundaryWord n := by
  induction n generalizing a with
  | nil => simp
  | cons b n ih =>
    have h := ih (a + b)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons,
      mul_assoc]
    simp only [Function.comp_def, List.take_succ_cons, List.sum_cons, Nat.cast_add, ← add_assoc,
      List.take_zero, List.sum_nil, add_zero] at h ⊢
    rw [h, halfTurn_def, boundaryWord_cons]
    group

/-- **The boundary word telescopes**: `S₁ S₂ ⋯ S_ℓ Tᵐ = Tⁿ¹ S ⋯ Tⁿˡ S`, where `S_k` is the
half-turn about `N_k + i` and `m` is the digit sum. -/
theorem prod_halfTurn_mul_T_pow_sum (n : List ℕ) :
    ((List.range n.length).map fun k ↦ halfTurn (n.take (k + 1)).sum).prod *
      (T : PSL(2, ℤ)) ^ n.sum = boundaryWord n := by
  have h := prod_halfTurn_add_mul_T_zpow n 0
  simp only [zero_add, zpow_zero, one_mul, zpow_natCast] at h
  exact h

/-- The boundary word of `n` lies in the cycle group `Γ(n)`. -/
theorem boundaryWord_mem_cycleGroup (n : List ℕ) : boundaryWord n ∈ cycleGroup n := by
  rcases eq_or_ne n [] with rfl | hn
  · simp [one_mem]
  rw [← prod_halfTurn_mul_T_pow_sum]
  refine mul_mem (list_prod_mem fun x hx ↦ ?_) (T_pow_sum_mem_cycleGroup n)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact halfTurn_sum_take_mem_cycleGroup hn _

/-! ### Fixed points on the ideal boundary -/

/-- The boundary word acts on the ideal boundary `OnePoint ℝ` as the Möbius transformation of
`hjMatrix n`. -/
theorem psl2zToPSL2R_boundaryWord_smul (n : List ℕ) (c : OnePoint ℝ) :
    psl2zToPSL2R (boundaryWord n) • c = mapGL ℝ (hjMatrix n) • c := by
  rw [boundaryWord_def, psl2zToPSL2R_coe_smul_eq_mapGL_smul]

/-- **The fixed points of the boundary word.** For a nonempty list with digits at least `2`, the
boundary word fixes exactly the periodic value `hjPeriodicEval n` and its conjugate
`hjPeriodicEvalConj n` on the ideal boundary. They are distinct when some digit exceeds `2`
(`hjPeriodicEvalConj_lt_one`, `one_lt_hjPeriodicEval`); when every digit is `2` they coincide,
and the word is parabolic. -/
theorem fixedBy_boundaryWord (hn : n ≠ []) (hb : ∀ a ∈ n, 2 ≤ a) :
    fixedBy (OnePoint ℝ) (psl2zToPSL2R (boundaryWord n)) =
      {(hjPeriodicEval n : OnePoint ℝ), (hjPeriodicEvalConj n : OnePoint ℝ)} := by
  rw [← fixedBy_mapGL_hjMatrix hn hb]
  ext c
  rw [mem_fixedBy, mem_fixedBy, psl2zToPSL2R_boundaryWord_smul]

/-- The boundary word, cast to a real matrix, has trace greater than `2` in absolute value when
the list is admissible. -/
private theorem two_lt_abs_trace_map_hjMatrix (hn : AdmissibleCycle n) :
    2 < |((map (Int.castRingHom ℝ) (hjMatrix n) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  have h : (2 : ℝ) < (hjMatrix n : Matrix (Fin 2) (Fin 2) ℤ).trace := by
    exact_mod_cast (two_lt_trace_hjMatrix_iff fun a ha ↦ hn.two_le ha).2 hn.exists_two_lt
  rw [Matrix.trace_fin_two] at h ⊢
  push_cast at h
  simp only [map_apply_coe, Matrix.map_apply, eq_intCast]
  exact h.trans_le (le_abs_self _)

/-- A fixed point of the boundary word of an admissible list lies in the limit set of `Γ(n)`. -/
private theorem mem_limitSet_of_boundaryWord_smul_eq (hn : AdmissibleCycle n) {ξ : OnePoint ℝ}
    (hξ : psl2zToPSL2R (boundaryWord n) • ξ = ξ) :
    ξ ∈ ((cycleGroup n).map psl2zToPSL2R).limitSet := by
  have hA : sl2zToPSL2R (hjMatrix n) = psl2zToPSL2R (boundaryWord n) := by
    rw [boundaryWord_def, psl2zToPSL2R_mk]
  refine Subgroup.mem_limitSet_of_smul_eq _ (A := map (Int.castRingHom ℝ) (hjMatrix n)) ?_
    (two_lt_abs_trace_map_hjMatrix hn) ?_
  · rw [← sl2zToPSL2R_apply, hA]
    exact Subgroup.mem_map_of_mem _ (boundaryWord_mem_cycleGroup n)
  · rwa [← sl2zToPSL2R_apply, hA]

/-- The periodic value `w`, the attracting endpoint of the axis of the boundary word, lies in
the limit set of `Γ(n)`. -/
theorem coe_hjPeriodicEval_mem_limitSet (hn : AdmissibleCycle n) :
    (hjPeriodicEval n : OnePoint ℝ) ∈ ((cycleGroup n).map psl2zToPSL2R).limitSet :=
  mem_limitSet_of_boundaryWord_smul_eq hn <| by
    rw [psl2zToPSL2R_boundaryWord_smul]
    exact mapGL_hjMatrix_smul_hjPeriodicEval fun a ha ↦ hn.two_le ha

/-- The conjugate `w'`, the repelling endpoint of the axis of the boundary word, lies in the
limit set of `Γ(n)`. -/
theorem coe_hjPeriodicEvalConj_mem_limitSet (hn : AdmissibleCycle n) :
    (hjPeriodicEvalConj n : OnePoint ℝ) ∈ ((cycleGroup n).map psl2zToPSL2R).limitSet :=
  mem_limitSet_of_boundaryWord_smul_eq hn <| by
    rw [psl2zToPSL2R_boundaryWord_smul]
    exact mapGL_hjMatrix_smul_hjPeriodicEvalConj fun a ha ↦ hn.two_le ha

/-! ### Moving the endpoints along the cycle -/

/-- The half-turn about `c + i` acts on the ideal boundary by `x ↦ c - 1 / (x - c)` away from
its pole `c`. -/
theorem psl2zToPSL2R_halfTurn_smul_coe (c : ℤ) {x : ℝ} (hx : x ≠ c) :
    psl2zToPSL2R (halfTurn c) • (x : OnePoint ℝ) = ((c - 1 / (x - c) : ℝ) : OnePoint ℝ) := by
  have h : halfTurn c = ((T ^ c * S * T ^ (-c) : SL(2, ℤ)) : PSL(2, ℤ)) := by
    simp only [halfTurn_def, QuotientGroup.mk_mul, QuotientGroup.mk_zpow]
  have hg (i j : Fin 2) : (mapGL ℝ (T ^ c * S * T ^ (-c)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((T ^ c * S * T ^ (-c) : SL(2, ℤ)) i j : ℝ) := by
    simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast]
  have hx' : x - c ≠ 0 := sub_ne_zero.2 hx
  rw [h, psl2zToPSL2R_coe_smul_eq_mapGL_smul, OnePoint.smul_some_eq_ite]
  simp only [hg, coe_T_zpow_mul_S_mul_T_zpow_neg, Matrix.of_apply, Matrix.cons_val, Int.cast_one,
    Int.cast_neg, Int.cast_sub, Int.cast_pow, one_mul, ← sub_eq_add_neg]
  split_ifs with h0
  · exact absurd h0 hx'
  · rw [OnePoint.coe_eq_coe]
    field_simp
    ring

/-- The rotation `n.rotate k` starts with the digit `n[k]`, and rotating once more moves that
digit to the end. -/
private theorem exists_rotate_eq_cons {k : ℕ} (hk : k < n.length) :
    ∃ L, n.rotate k = n[k] :: L ∧ n.rotate (k + 1) = L ++ [n[k]] := by
  refine ⟨n.drop (k + 1) ++ n.take k, ?_, ?_⟩
  · rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk, List.cons_append]
  · rw [← List.rotate_rotate, List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk,
      List.cons_append, List.rotate_cons_succ, List.rotate_zero]

/-- The step `w_(k+1) ↦ w_(k+2)` for any function `f` of the cycle satisfying the
continued-fraction recursion with positive values: `S_(k+1) (N_k + f(n.rotate k)) =
N_(k+1) + f(n.rotate (k + 1))`. -/
private theorem halfTurn_smul_sum_take_add_rotate {f : List ℕ → ℝ}
    (hf : ∀ (a : ℕ) (L : List ℕ), (∀ x ∈ a :: L, 2 ≤ x) → f (a :: L) = a - 1 / f (L ++ [a]))
    (hf0 : ∀ L : List ℕ, L ≠ [] → (∀ x ∈ L, 2 ≤ x) → 0 < f L)
    (hb : ∀ a ∈ n, 2 ≤ a) {k : ℕ} (hk : k < n.length) :
    psl2zToPSL2R (halfTurn (n.take (k + 1)).sum) •
        ((((n.take k).sum : ℝ) + f (n.rotate k) : ℝ) : OnePoint ℝ) =
      ((((n.take (k + 1)).sum : ℝ) + f (n.rotate (k + 1)) : ℝ) : OnePoint ℝ) := by
  obtain ⟨L, hL, hL'⟩ := exists_rotate_eq_cons hk
  have hb' : ∀ x ∈ n[k] :: L, 2 ≤ x := fun x hx ↦ hb x (List.mem_rotate.1 (hL ▸ hx))
  have hpos := hf0 (L ++ [n[k]]) (by simp) fun x hx ↦ hb x (List.mem_rotate.1 (hL' ▸ hx))
  rw [hL, hL', hf _ _ hb', List.sum_take_succ _ _ hk]
  generalize (n.take k).sum = N
  generalize f (L ++ [n[k]]) = w at hpos
  have hx : (N : ℝ) + (n[k] - 1 / w) ≠ ((N + n[k] : ℕ) : ℤ) := by
    push_cast
    intro h
    have : 1 / w = 0 := by linarith
    simp [hpos.ne'] at this
  rw [psl2zToPSL2R_halfTurn_smul_coe _ hx, OnePoint.coe_eq_coe]
  push_cast
  field_simp
  ring

/-- The orbit `S_k ⋯ S₁ x` of the first endpoint, for `f` as in
`halfTurn_smul_sum_take_add_rotate`. -/
private theorem prod_halfTurn_smul_rotate {f : List ℕ → ℝ}
    (hf : ∀ (a : ℕ) (L : List ℕ), (∀ x ∈ a :: L, 2 ≤ x) → f (a :: L) = a - 1 / f (L ++ [a]))
    (hf0 : ∀ L : List ℕ, L ≠ [] → (∀ x ∈ L, 2 ≤ x) → 0 < f L)
    (hb : ∀ a ∈ n, 2 ≤ a) {k : ℕ} (hk : k ≤ n.length) :
    psl2zToPSL2R (((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).reverse.prod) •
        (f n : OnePoint ℝ) = ((((n.take k).sum : ℝ) + f (n.rotate k) : ℝ) : OnePoint ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
      List.reverse_singleton, List.singleton_append, List.prod_cons, map_mul, mul_smul,
      ih (by omega)]
    exact halfTurn_smul_sum_take_add_rotate hf hf0 hb (by omega)

/-- **The endpoints along the cycle.** With `S_j` the half-turn about `N_j + i`, the point
`S_k ⋯ S₁ w` is `N_k + w(n.rotate k)`, for `k ≤ ℓ`. -/
theorem prod_halfTurn_smul_hjPeriodicEval (hb : ∀ a ∈ n, 2 ≤ a) {k : ℕ} (hk : k ≤ n.length) :
    psl2zToPSL2R (((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).reverse.prod) •
        (hjPeriodicEval n : OnePoint ℝ) =
      ((((n.take k).sum : ℝ) + hjPeriodicEval (n.rotate k) : ℝ) : OnePoint ℝ) :=
  prod_halfTurn_smul_rotate (fun _ _ ↦ hjPeriodicEval_cons) (fun _ ↦ hjPeriodicEval_pos) hb hk

/-- **The conjugate endpoints along the cycle.** With `S_j` the half-turn about `N_j + i`, the
point `S_k ⋯ S₁ w'` is `N_k + w'(n.rotate k)`, for `k ≤ ℓ`. -/
theorem prod_halfTurn_smul_hjPeriodicEvalConj (hb : ∀ a ∈ n, 2 ≤ a) {k : ℕ}
    (hk : k ≤ n.length) :
    psl2zToPSL2R (((List.range k).map fun j ↦ halfTurn (n.take (j + 1)).sum).reverse.prod) •
        (hjPeriodicEvalConj n : OnePoint ℝ) =
      ((((n.take k).sum : ℝ) + hjPeriodicEvalConj (n.rotate k) : ℝ) : OnePoint ℝ) :=
  prod_halfTurn_smul_rotate (fun _ _ ↦ hjPeriodicEvalConj_cons) (fun _ ↦ hjPeriodicEvalConj_pos)
    hb hk

/-! ### The endpoint inequalities -/

/-- **The endpoint inequality for `w`**: `N_(k+1) - 1 < N_k + w(n.rotate k) < N_(k+1)` for an
admissible list and `k < ℓ`. -/
theorem sum_take_add_hjPeriodicEval_rotate_mem_Ioo (hn : AdmissibleCycle n) {k : ℕ}
    (hk : k < n.length) :
    ((n.take k).sum + hjPeriodicEval (n.rotate k) : ℝ) ∈
      Set.Ioo (((n.take (k + 1)).sum : ℝ) - 1) (n.take (k + 1)).sum := by
  obtain ⟨L, hL, -⟩ := exists_rotate_eq_cons hk
  have hn' := (admissibleCycle_rotate_iff n k).2 hn
  rw [hL] at hn' ⊢
  have hb : ∀ x ∈ n[k] :: L, 2 ≤ x := fun x hx ↦ hn'.two_le hx
  have h1 := sub_one_lt_hjPeriodicEval_cons hb hn'.exists_two_lt
  have h2 := hjPeriodicEval_cons_lt hb
  rw [List.sum_take_succ _ _ hk]
  push_cast
  constructor <;> linarith

/-- **The endpoint inequality for `w'`**: `N_k < N_k + w'(n.rotate k) < N_k + 1` for an
admissible list. -/
theorem sum_take_add_hjPeriodicEvalConj_rotate_mem_Ioo (hn : AdmissibleCycle n) (k : ℕ) :
    ((n.take k).sum + hjPeriodicEvalConj (n.rotate k) : ℝ) ∈
      Set.Ioo ((n.take k).sum : ℝ) ((n.take k).sum + 1) := by
  have hn' := (admissibleCycle_rotate_iff n k).2 hn
  have hb : ∀ x ∈ n.rotate k, 2 ≤ x := fun x hx ↦ hn'.two_le hx
  have h1 := hjPeriodicEvalConj_pos hn'.ne_nil hb
  have h2 := hjPeriodicEvalConj_lt_one hb hn'.exists_two_lt
  constructor <;> linarith

end TauCeti.ModularGroup
