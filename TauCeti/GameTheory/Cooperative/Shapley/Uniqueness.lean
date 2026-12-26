/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import TauCeti.GameTheory.Cooperative.Dividend
public import TauCeti.GameTheory.Cooperative.Shapley.Properties
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The dividend formula and Shapley's uniqueness theorem

This file proves the Harsanyi dividend formula for the Shapley value and Shapley's axiomatic
uniqueness theorem on any additively closed class of games containing nonnegative multiples of
the unanimity games.

For every coalition `S`, the players outside `S` are null in `unanimity S` and the players of `S`
are symmetric, so efficiency gives `shapleyValue (unanimity S) i = |S|⁻¹` for `i ∈ S` and `0`
otherwise (including `S = ∅`). Expanding any set function `v` in the unanimity basis then yields
`shapleyValue v i = ∑ S with i ∈ S, dividend v S / |S|`, without assuming `v ∅ = 0`.

On any `C : AddSubmonoid (Finset ι → ℝ)` of normalized games (`v ∅ = 0`) containing
`c • unanimity S` for all `0 ≤ c` and nonempty `S`, efficiency, equal treatment of symmetric
players (or anonymity), the null-player property, and additivity uniquely determine the Shapley
value.

## Main statements

* `TauCeti.shapleyValue_unanimity`: `shapleyValue (unanimity S) i` equals `(|S| : ℝ)⁻¹` for
  `i ∈ S` and `0` otherwise.
* `TauCeti.shapleyValue_eq_sum_dividend`: the dividend formula
  `shapleyValue v i = ∑ S with i ∈ S, dividend v S / S.card`.
* `TauCeti.eq_shapleyValue_of_efficient_of_symmetric_of_null_of_additive`: Shapley's 1952
  uniqueness theorem on an additive submonoid of games.
* `TauCeti.eq_shapleyValue_of_efficient_of_anonymous_of_null_of_additive`: the same uniqueness
  theorem with anonymity in place of equal treatment of symmetric players.

## References

* L. S. Shapley, *A value for n-person games*, RAND paper P-295 (1952), Lemma 2, formula (10),
  and Theorem of Section 3; published in *Contributions to the theory of games II*, Ann. of Math.
  Stud. **28**, Princeton University Press (1953), 307–317.
-/

public section

namespace TauCeti

open Finset Equiv

variable {ι : Type*}

private theorem map_sum_of_add {κ : Type*} {C : AddSubmonoid (Finset ι → ℝ)}
    (ψ : (Finset ι → ℝ) → ι → ℝ) (add : ∀ v ∈ C, ∀ w ∈ C, ψ (v + w) = ψ v + ψ w)
    (s : Finset κ) (f : κ → Finset ι → ℝ) (hf : ∀ k ∈ s, f k ∈ C) :
    ψ (∑ k ∈ s, f k) = ∑ k ∈ s, ψ (f k) := by
  classical
  have h0 : ψ 0 = 0 := by
    have h := add 0 C.zero_mem 0 C.zero_mem
    rw [add_zero] at h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    linarith
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a t hat ih =>
    have ha : f a ∈ C := hf a (mem_insert_self a t)
    have ht : ∀ k ∈ t, f k ∈ C := fun k hk ↦ hf k (mem_insert_of_mem hk)
    rw [sum_insert hat, add _ ha _ (C.sum_mem ht), ih ht, sum_insert hat]

variable [DecidableEq ι]

private theorem unanimity_insert_of_notMem {S T : Finset ι} {i : ι} (hi : i ∉ S) :
    unanimity S (insert i T) = unanimity S T := by
  have h : S ⊆ insert i T ↔ S ⊆ T :=
    ⟨fun hS x hx ↦ (mem_insert.mp (hS hx)).resolve_left (fun hxi ↦ hi (hxi ▸ hx)),
      fun hS ↦ hS.trans (subset_insert i T)⟩
  by_cases hST : S ⊆ T <;> simp [h, hST]

private theorem unanimity_insert_symm {S T : Finset ι} {i j : ι} (hiS : i ∈ S) (hjS : j ∈ S)
    (hiT : i ∉ T) (hjT : j ∉ T) :
    unanimity S (insert i T) = unanimity S (insert j T) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have h1 : ¬ S ⊆ insert i T := fun h ↦ hjT ((mem_insert.mp (h hjS)).resolve_left hij.symm)
  have h2 : ¬ S ⊆ insert j T := fun h ↦ hiT ((mem_insert.mp (h hiS)).resolve_left hij)
  rw [unanimity_of_not_subset h1, unanimity_of_not_subset h2]

private theorem comp_finsetCongr_swap_eq {v : Finset ι → ℝ} {i j : ι}
    (h : ∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) :
    v ∘ (Equiv.swap i j).finsetCongr = v := by
  ext T
  simp only [Function.comp_apply, finsetCongr_apply]
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
  · congr 1
    ext x
    simp only [mem_map_equiv, symm_swap, swap_apply_def]
    grind
  · have hmap : T.map (swap i j).toEmbedding = insert j (T.erase i) := by
      ext x
      simp only [mem_map_equiv, symm_swap, swap_apply_def, mem_insert, mem_erase]
      grind
    rw [hmap]
    conv_rhs => rw [← insert_erase hi]
    exact (h (T.erase i) (notMem_erase i T) (fun h' ↦ hj (mem_of_mem_erase h'))).symm
  · have hmap : T.map (swap i j).toEmbedding = insert i (T.erase j) := by
      ext x
      simp only [mem_map_equiv, symm_swap, swap_apply_def, mem_insert, mem_erase]
      grind
    rw [hmap]
    conv_rhs => rw [← insert_erase hj]
    exact h (T.erase j) (fun h' ↦ hi (mem_of_mem_erase h')) (notMem_erase j T)
  · congr 1
    ext x
    simp only [mem_map_equiv, symm_swap, swap_apply_def]
    grind

variable [Fintype ι]

/-- The Shapley value of the unanimity game of `S` splits `1` equally among the members of `S`
and gives `0` to players outside `S`. For `S = ∅`, every player receives `0`. -/
@[simp]
theorem shapleyValue_unanimity (S : Finset ι) (i : ι) :
    shapleyValue (unanimity S) i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hne : S.Nonempty := ⟨i, hi⟩
    have hsum := sum_shapleyValue (unanimity S)
    rw [unanimity_of_subset (subset_univ S), unanimity_apply_empty_eq_zero_iff.mpr hne,
      sub_zero] at hsum
    have hzero : ∀ j ∉ S, shapleyValue (unanimity S) j = 0 := fun j hj ↦
      shapleyValue_eq_zero_of_forall_insert_eq fun T _ ↦ unanimity_insert_of_notMem hj
    have heq : ∀ j ∈ S, shapleyValue (unanimity S) j = shapleyValue (unanimity S) i := fun j hj ↦
      shapleyValue_eq_shapleyValue_of_forall_insert_eq fun T hjT hiT ↦
        unanimity_insert_symm hj hi hjT hiT
    rw [← sum_subset (subset_univ S) (fun j _ hj ↦ hzero j hj), sum_congr rfl heq, sum_const,
      nsmul_eq_mul] at hsum
    exact eq_inv_of_mul_eq_one_right hsum
  · simp only [hi, ↓reduceIte]
    exact shapleyValue_eq_zero_of_forall_insert_eq fun T _ ↦ unanimity_insert_of_notMem hi

/-- **The dividend formula.** Each coalition's Harsanyi dividend is shared equally among its
members. No normalization `v ∅ = 0` is required. -/
theorem shapleyValue_eq_sum_dividend (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i = ∑ S with i ∈ S, dividend v S / S.card := by
  have hv : v = ∑ S, dividend v S • unanimity S :=
    (eq_sum_smul_unanimity_iff v (dividend v)).mpr rfl
  calc
    shapleyValue v i = shapleyValueLinearMap (∑ S, dividend v S • unanimity S) i := by
      rw [← hv, shapleyValueLinearMap_apply]
    _ = ∑ S, dividend v S * shapleyValue (unanimity S) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        shapleyValueLinearMap_apply]
    _ = ∑ S, if i ∈ S then dividend v S / S.card else 0 :=
      sum_congr rfl fun S _ ↦ by
        rw [shapleyValue_unanimity]
        split_ifs <;> simp [div_eq_mul_inv]
    _ = ∑ S with i ∈ S, dividend v S / S.card := (sum_filter _ _).symm

private theorem apply_smul_unanimity_eq {C : AddSubmonoid (Finset ι → ℝ)}
    (hun : ∀ (c : ℝ) (S : Finset ι), 0 ≤ c → S.Nonempty → c • unanimity S ∈ C)
    (ψ : (Finset ι → ℝ) → ι → ℝ)
    (eff : ∀ v ∈ C, ∑ i, ψ v i = v univ)
    (symm : ∀ v ∈ C, ∀ i j,
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j)
    (null : ∀ v ∈ C, ∀ i, (∀ S : Finset ι, v (insert i S) = v S) → ψ v i = 0)
    {c : ℝ} (hc : 0 ≤ c) {S : Finset ι} (hS : S.Nonempty) :
    ψ (c • unanimity S) = shapleyValue (c • unanimity S) := by
  have hmem := hun c S hc hS
  have hzero : ∀ j ∉ S, ψ (c • unanimity S) j = 0 := fun j hj ↦
    null _ hmem j fun T ↦ by simp only [Pi.smul_apply, smul_eq_mul, unanimity_insert_of_notMem hj]
  have heq : ∀ j ∈ S, ∀ i ∈ S, ψ (c • unanimity S) j = ψ (c • unanimity S) i := fun j hj i hi ↦
    symm _ hmem j i fun T hjT hiT ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, unanimity_insert_symm hj hi hjT hiT]
  ext i
  by_cases hi : i ∈ S
  · have hsum := eff _ hmem
    rw [Pi.smul_apply, smul_eq_mul, unanimity_of_subset (subset_univ S), mul_one] at hsum
    rw [← sum_subset (subset_univ S) (fun j _ hj ↦ hzero j hj),
      sum_congr rfl fun j hj ↦ heq j hj i hi, sum_const, nsmul_eq_mul] at hsum
    have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    rw [shapleyValue_smul, Pi.smul_apply, smul_eq_mul, shapleyValue_unanimity, ite_eq_left hi]
    exact (eq_mul_inv_iff_mul_eq₀ hcard).mpr (by linarith)
  · rw [hzero i hi, shapleyValue_smul, Pi.smul_apply, smul_eq_mul, shapleyValue_unanimity,
      ite_eq_right hi, mul_zero]

/-- **Shapley's uniqueness theorem.** On any additive submonoid `C` of games (`v ∅ = 0`)
containing all nonnegative multiples of nonempty unanimity games, a value that is efficient,
treats symmetric players equally, gives null players `0`, and is additive coincides with
`shapleyValue` on `C`. -/
theorem eq_shapleyValue_of_efficient_of_symmetric_of_null_of_additive
    {C : AddSubmonoid (Finset ι → ℝ)} (hC : ∀ v ∈ C, v ∅ = 0)
    (hun : ∀ (c : ℝ) (S : Finset ι), 0 ≤ c → S.Nonempty → c • unanimity S ∈ C)
    (ψ : (Finset ι → ℝ) → ι → ℝ)
    (eff : ∀ v ∈ C, ∑ i, ψ v i = v univ)
    (symm : ∀ v ∈ C, ∀ i j,
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j)
    (null : ∀ v ∈ C, ∀ i, (∀ S : Finset ι, v (insert i S) = v S) → ψ v i = 0)
    (add : ∀ v ∈ C, ∀ w ∈ C, ψ (v + w) = ψ v + ψ w) :
    ∀ v ∈ C, ψ v = shapleyValue v := by
  intro v hv
  let s : Finset (Finset ι) := univ.filter Finset.Nonempty
  let p : Finset ι → ℝ := ∑ S ∈ s, max (dividend v S) 0 • unanimity S
  let q : Finset ι → ℝ := ∑ S ∈ s, max (-dividend v S) 0 • unanimity S
  have hp_mem : ∀ S ∈ s, max (dividend v S) 0 • unanimity S ∈ C := fun S hS ↦
    hun _ S (le_max_right _ _) (mem_filter.mp hS).2
  have hq_mem : ∀ S ∈ s, max (-dividend v S) 0 • unanimity S ∈ C := fun S hS ↦
    hun _ S (le_max_right _ _) (mem_filter.mp hS).2
  have hv_exp : v = ∑ S ∈ s, dividend v S • unanimity S :=
    (eq_sum_nonempty_smul_unanimity_iff (hC v hv) (dividend v)).mpr fun _ _ ↦ rfl
  have hvq : v + q = p := by
    rw [hv_exp, ← sum_add_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [← add_smul]
    congr 1
    rcases le_total 0 (dividend v S) with h | h <;>
      simp [h, neg_nonpos.mpr, neg_nonneg.mpr]
  have hψp : ψ p = shapleyValue p := by
    rw [map_sum_of_add ψ add s _ hp_mem, ← shapleyValueLinearMap_apply, map_sum]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [shapleyValueLinearMap_apply]
    exact apply_smul_unanimity_eq hun ψ eff symm null (le_max_right _ _) (mem_filter.mp hS).2
  have hψq : ψ q = shapleyValue q := by
    rw [map_sum_of_add ψ add s _ hq_mem, ← shapleyValueLinearMap_apply, map_sum]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [shapleyValueLinearMap_apply]
    exact apply_smul_unanimity_eq hun ψ eff symm null (le_max_right _ _) (mem_filter.mp hS).2
  have hadd := add v hv q (C.sum_mem hq_mem)
  rw [hvq, hψp, hψq, ← hvq, shapleyValue_add] at hadd
  exact add_right_cancel hadd.symm

/-- **Shapley's uniqueness theorem (anonymity form).** Equal treatment of symmetric players may
be replaced by anonymity under permutations of `ι`. -/
theorem eq_shapleyValue_of_efficient_of_anonymous_of_null_of_additive
    {C : AddSubmonoid (Finset ι → ℝ)} (hC : ∀ v ∈ C, v ∅ = 0)
    (hun : ∀ (c : ℝ) (S : Finset ι), 0 ≤ c → S.Nonempty → c • unanimity S ∈ C)
    (ψ : (Finset ι → ℝ) → ι → ℝ)
    (eff : ∀ v ∈ C, ∑ i, ψ v i = v univ)
    (anon : ∀ v ∈ C, ∀ π : Equiv.Perm ι, v ∘ π.finsetCongr ∈ C →
      ∀ i, ψ (v ∘ π.finsetCongr) i = ψ v (π i))
    (null : ∀ v ∈ C, ∀ i, (∀ S : Finset ι, v (insert i S) = v S) → ψ v i = 0)
    (add : ∀ v ∈ C, ∀ w ∈ C, ψ (v + w) = ψ v + ψ w) :
    ∀ v ∈ C, ψ v = shapleyValue v := by
  refine eq_shapleyValue_of_efficient_of_symmetric_of_null_of_additive hC hun ψ eff ?_ null add
  intro v hv i j hsymm
  have hfix : v ∘ (Equiv.swap i j).finsetCongr = v := comp_finsetCongr_swap_eq hsymm
  have hmem : v ∘ (Equiv.swap i j).finsetCongr ∈ C := hfix.symm ▸ hv
  have h := anon v hv (Equiv.swap i j) hmem i
  rwa [hfix, swap_apply_left] at h

/-! ### Examples and sharpness checks -/

-- The constant set function `1 = unanimity ∅` has zero Shapley value.
example (i : Fin 3) : shapleyValue (1 : Finset (Fin 3) → ℝ) i = 0 := by
  rw [← unanimity_empty, shapleyValue_unanimity]
  simp

-- `unanimity {0, 1}` on three players has Shapley value `(1/2, 1/2, 0)`.
example : shapleyValue (unanimity ({0, 1} : Finset (Fin 3))) =
    fun i ↦ if i = 2 then 0 else 1 / 2 := by
  ext i
  fin_cases i <;> norm_num [shapleyValue_unanimity]

-- Normalization `∀ v ∈ C, v ∅ = 0` is necessary: on `Fin 1`, `ψ v _ = v univ` satisfies all
-- four axioms on `{v | ∃ k : ℕ, v ∅ = k ∧ 5 * k ≤ v univ}`, yet disagrees with `shapleyValue`.
example :
    let v : Finset (Fin 1) → ℝ := fun S ↦ if S = ∅ then 1 else 5
    (∑ i, (fun _ : Fin 1 ↦ v univ) i = v univ) ∧ (fun _ : Fin 1 ↦ v univ) 0 ≠ shapleyValue v 0 := by
  intro v
  constructor
  · simp [v]
  · rw [shapleyValue_of_subsingleton]
    norm_num [v]

-- Containing nonnegative multiples of unanimity games is necessary: on `Fin 2`, on the
-- additive submonoid `{k • v₀ | k : ℕ}` generated by `v₀` with `v₀ {0} = 0`, `v₀ {1} = 1`,
-- `v₀ univ = 3`, `ψ v = fun i ↦ if i = 0 then v univ else 0` differs from `shapleyValue v₀`.
example :
    let v₀ : Finset (Fin 2) → ℝ := fun S ↦ if 2 ≤ S.card then 3 else if 1 ∈ S then 1 else 0
    v₀ ∅ = 0 ∧ shapleyValue v₀ 0 = 1 ∧ shapleyValue v₀ 1 = 2 := by
  intro v₀
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
  have hu' : (univ : Finset (Fin 2)) = {1, 0} := by decide
  refine ⟨by simp [v₀], ?_, ?_⟩
  · rw [shapleyValue_of_pair v₀ h01 hu]
    norm_num [v₀]
  · rw [shapleyValue_of_pair v₀ h01.symm hu']
    norm_num [v₀]

end TauCeti
