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
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Data.Finset.Basic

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
* `TauCeti.eq_shapleyValue_of_efficient_of_symmetric_of_null_of_additive`: a form of Shapley's
  uniqueness theorem on an additive submonoid of games, with equal treatment of symmetric players
  in place of his anonymity axiom.
* `TauCeti.eq_shapleyValue_of_efficient_of_anonymous_of_null_of_additive`: the form of Shapley's
  uniqueness theorem with his anonymity axiom.

## References

* L. S. Shapley, *A value for n-person games*, RAND paper P-295 (1952), Lemma 2, formula (10),
  and Theorem of Section 3; published in *Contributions to the theory of games II*, Ann. of Math.
  Stud. **28**, Princeton University Press (1953), 307–317. Shapley treats superadditive games
  with a finite carrier, combining efficiency and null players in his Axiom 2 and using anonymity
  in Axiom 1; the form on an arbitrary additive submonoid `C` (and the equal-treatment form) is
  proved here.
-/

public section

namespace TauCeti

open Finset Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A payoff vector that vanishes outside `S`, is constant on `S`, and sums to `c` splits `c`
equally among the members of `S`. -/
private theorem eq_div_card_of_eq_zero_of_const {S : Finset ι} {f : ι → ℝ} {c : ℝ}
    (hzero : ∀ j ∉ S, f j = 0) (heq : ∀ j ∈ S, ∀ k ∈ S, f j = f k)
    (hsum : ∑ j, f j = c) (i : ι) :
    f i = if i ∈ S then c / S.card else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← sum_subset (subset_univ S) (fun j _ hj ↦ hzero j hj),
      sum_congr rfl fun j hj ↦ heq j hj i hi, sum_const, nsmul_eq_mul, mul_comm] at hsum
    have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    exact (eq_div_iff hcard).mpr hsum
  · simp only [hi, ↓reduceIte]
    exact hzero i hi

/-- The Shapley value of the unanimity game of `S` splits `1` equally among the members of `S`
and gives `0` to players outside `S`. For `S = ∅`, every player receives `0`. -/
@[simp]
theorem shapleyValue_unanimity (S : Finset ι) (i : ι) :
    shapleyValue (unanimity S) i = if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  have hzero : ∀ j ∉ S, shapleyValue (unanimity S) j = 0 := fun j hj ↦
    shapleyValue_eq_zero_of_forall_insert_eq fun T _ ↦ unanimity_insert_of_notMem hj
  have heq : ∀ j ∈ S, ∀ k ∈ S, shapleyValue (unanimity S) j = shapleyValue (unanimity S) k :=
    fun j hj k hk ↦
      shapleyValue_eq_shapleyValue_of_forall_insert_eq fun T hjT hkT ↦
        unanimity_insert_symm hj hk hjT hkT
  have h := eq_div_card_of_eq_zero_of_const hzero heq (sum_shapleyValue (unanimity S)) i
  by_cases hi : i ∈ S
  · have hne : S.Nonempty := ⟨i, hi⟩
    simpa [hi, unanimity_of_subset (subset_univ S),
      unanimity_apply_empty_eq_zero_iff.mpr hne] using h
  · simpa [hi] using h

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

/-- **Shapley's uniqueness theorem (equal-treatment form).** On any additive submonoid `C` of
games (`v ∅ = 0`) containing all nonnegative multiples of nonempty unanimity games, a value that
is efficient, treats symmetric players equally, gives null players `0`, and is additive coincides
with `shapleyValue` on `C`. -/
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
  let ψHom : C →+ (ι → ℝ) :=
    AddMonoidHom.mk' (fun u : C ↦ ψ u) fun u w ↦ add u u.property w w.property
  have hagree (a : Finset ι → ℝ) (ha : ∀ S, 0 ≤ a S) :
      (∑ S ∈ s, a S • unanimity S) ∈ C ∧
        ψ (∑ S ∈ s, a S • unanimity S) = shapleyValue (∑ S ∈ s, a S • unanimity S) := by
    have hterm : ∀ S ∈ s, a S • unanimity S ∈ C := fun S hS ↦
      hun _ S (ha S) (mem_filter.mp hS).2
    refine ⟨C.sum_mem hterm, ?_⟩
    have hsum : ψ (∑ S ∈ s, a S • unanimity S) = ∑ S ∈ s, ψ (a S • unanimity S) := by
      have h := map_sum ψHom (fun S : {S // S ∈ s} ↦ (⟨a S.val • unanimity S.val,
        hterm S.val S.property⟩ : C)) s.attach
      simp only [ψHom, AddMonoidHom.mk'_apply, AddSubmonoid.coe_finsetSum] at h
      rwa [sum_attach s (fun S ↦ a S • unanimity S),
        sum_attach s (fun S ↦ ψ (a S • unanimity S))] at h
    rw [hsum, ← shapleyValueLinearMap_apply, map_sum]
    refine sum_congr rfl fun S hS ↦ by
      rw [shapleyValueLinearMap_apply]
      ext i
      rw [eq_div_card_of_eq_zero_of_const (S := S)
        (fun j hj ↦ null _ (hterm S hS) j fun T ↦ by simp [unanimity_insert_of_notMem hj])
        (fun j hj k hk ↦ symm _ (hterm S hS) j k fun T hjT hkT ↦ by
          simp [unanimity_insert_symm hj hk hjT hkT])
        (by simpa [unanimity_of_subset (subset_univ S)] using eff _ (hterm S hS)) i,
        shapleyValue_smul, Pi.smul_apply, smul_eq_mul, shapleyValue_unanimity]
      by_cases hi : i ∈ S <;> simp [hi, div_eq_mul_inv]
  obtain ⟨_, hψp⟩ := hagree (fun S ↦ max (dividend v S) 0) fun _ ↦ le_max_right _ _
  obtain ⟨hq_mem, hψq⟩ := hagree (fun S ↦ max (-dividend v S) 0) fun _ ↦ le_max_right _ _
  have hvq : v + ∑ S ∈ s, max (-dividend v S) 0 • unanimity S =
      ∑ S ∈ s, max (dividend v S) 0 • unanimity S := by
    conv_lhs =>
      arg 1
      rw [(eq_sum_nonempty_smul_unanimity_iff (hC v hv) (dividend v)).mpr fun _ _ ↦ rfl]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ ↦ by rw [← add_smul, max_neg_zero, add_neg_cancel_left]
  have hadd := add v hv _ hq_mem
  rw [hvq, hψp, hψq, ← hvq, shapleyValue_add] at hadd
  exact add_right_cancel hadd.symm

/-- **Shapley's uniqueness theorem (anonymity form).** Replacing equal treatment of symmetric
players with Shapley's anonymity axiom under permutations of `ι` still uniquely determines
`shapleyValue` on `C`. -/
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
  have hfix : v ∘ (Equiv.swap i j).finsetCongr = v :=
    (Finset.comp_finsetCongr_swap_eq_self_iff v i j).mpr hsymm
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

-- Normalization `∀ v ∈ C, v ∅ = 0` is necessary for both uniqueness theorems: on `Fin 1`, the
-- additive submonoid `C = {v | 0 ≤ v ∅ ∧ 2 * v ∅ ≤ v univ}` contains all nonnegative multiples of
-- nonempty unanimity games, and `ψ v _ = v univ` satisfies efficiency, anonymity, equal treatment,
-- null player, and additivity on `C`, yet disagrees with `shapleyValue`.
example :
    ∃ (C : AddSubmonoid (Finset (Fin 1) → ℝ)) (ψ : (Finset (Fin 1) → ℝ) → Fin 1 → ℝ),
      (∀ (c : ℝ) (S : Finset (Fin 1)), 0 ≤ c → S.Nonempty → c • unanimity S ∈ C) ∧
      (∀ v ∈ C, ∑ i, ψ v i = v univ) ∧
      (∀ v ∈ C, ∀ π : Equiv.Perm (Fin 1), v ∘ π.finsetCongr ∈ C →
        ∀ i, ψ (v ∘ π.finsetCongr) i = ψ v (π i)) ∧
      (∀ v ∈ C, ∀ i j,
        (∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j) ∧
      (∀ v ∈ C, ∀ i, (∀ S, v (insert i S) = v S) → ψ v i = 0) ∧
      (∀ v ∈ C, ∀ w ∈ C, ψ (v + w) = ψ v + ψ w) ∧
      ∃ v ∈ C, ψ v ≠ shapleyValue v := by
  let C : AddSubmonoid (Finset (Fin 1) → ℝ) :=
    { carrier := {v | 0 ≤ v ∅ ∧ 2 * v ∅ ≤ v univ}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw ↦ ⟨by simpa using add_nonneg hv.1 hw.1, by
        simp only [Pi.add_apply]; linarith [hv.2, hw.2]⟩ }
  let ψ : (Finset (Fin 1) → ℝ) → Fin 1 → ℝ := fun v _ ↦ v univ
  refine ⟨C, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c S hc hS
    refine ⟨by simp [unanimity_apply_empty_eq_zero_iff.mpr hS], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, unanimity_of_subset (subset_univ S),
      unanimity_apply_empty_eq_zero_iff.mpr hS, mul_zero, mul_one]
    exact hc
  · intro v _
    simp [ψ]
  · intro v _ π _ i
    simp [ψ, Subsingleton.elim π 1]
  · intro _ _ _ _ _
    rfl
  · intro v hv i hnull
    have h0 := hnull ∅
    have huniv : insert i ∅ = (univ : Finset (Fin 1)) := by fin_cases i; decide
    rw [huniv] at h0
    simp only [ψ]
    linarith [hv.1, hv.2, h0]
  · intro v _ w _
    ext i
    simp [ψ]
  · let v : Finset (Fin 1) → ℝ := fun S ↦ if S = ∅ then 1 else 2
    refine ⟨v, ⟨by norm_num [v], by norm_num [v]⟩, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    rw [shapleyValue_of_subsingleton] at h0
    norm_num [ψ, v] at h0

-- Containing nonnegative multiples of unanimity games is necessary for both uniqueness theorems:
-- on `Fin 2`, on `C = {c • v₀ | c : ℝ}` where `v₀ {0} = 0`, `v₀ {1} = 1`, `v₀ univ = 3`, the
-- value `ψ v i = if i = 0 then v univ else 0` satisfies efficiency, anonymity, equal treatment,
-- null player, and additivity on `C`, yet differs from `shapleyValue` at `v₀`.
example :
    ∃ (C : AddSubmonoid (Finset (Fin 2) → ℝ)) (ψ : (Finset (Fin 2) → ℝ) → Fin 2 → ℝ),
      (∀ v ∈ C, v ∅ = 0) ∧
      (∀ v ∈ C, ∑ i, ψ v i = v univ) ∧
      (∀ v ∈ C, ∀ π : Equiv.Perm (Fin 2), v ∘ π.finsetCongr ∈ C →
        ∀ i, ψ (v ∘ π.finsetCongr) i = ψ v (π i)) ∧
      (∀ v ∈ C, ∀ i j,
        (∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j) ∧
      (∀ v ∈ C, ∀ i, (∀ S, v (insert i S) = v S) → ψ v i = 0) ∧
      (∀ v ∈ C, ∀ w ∈ C, ψ (v + w) = ψ v + ψ w) ∧
      ∃ v ∈ C, ψ v ≠ shapleyValue v := by
  let v₀ : Finset (Fin 2) → ℝ := fun S ↦ if 2 ≤ S.card then 3 else if 1 ∈ S then 1 else 0
  let C : AddSubmonoid (Finset (Fin 2) → ℝ) :=
    { carrier := {v | ∃ c : ℝ, v = c • v₀}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (add_smul a b v₀).symm⟩ }
  let ψ : (Finset (Fin 2) → ℝ) → Fin 2 → ℝ := fun v i ↦ if i = 0 then v univ else 0
  refine ⟨C, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; simp [v₀]
  · intro v _
    simp [ψ]
  · rintro _ ⟨c, rfl⟩ π ⟨d, hd⟩ i
    by_cases hπ : π 0 = 0
    · have hπ1 : π 1 = 1 := by
        have hne : π 1 ≠ 0 := fun h ↦ absurd (π.injective (h.trans hπ.symm)) (by decide)
        omega
      have h1 : π = 1 := Equiv.ext fun x ↦ by fin_cases x <;> first | exact hπ | exact hπ1
      subst h1; simp [ψ]
    · have h0 := congrFun hd {0}
      simp only [Function.comp_apply, finsetCongr_apply, map_singleton, toEmbedding_apply,
        show π 0 = 1 by omega, Pi.smul_apply, smul_eq_mul, v₀] at h0
      have hc : c = 0 := by norm_num at h0; linarith
      subst hc; simp [ψ]
  · rintro _ ⟨c, rfl⟩ i j hsymm
    have h01 := hsymm ∅ (notMem_empty i) (notMem_empty j)
    fin_cases i <;> fin_cases j <;> simp [ψ, v₀] at h01 ⊢ <;> linarith
  · rintro _ ⟨c, rfl⟩ i hnull
    fin_cases i
    · have h := hnull {1}; simp [v₀] at h; simp [ψ, v₀]; linarith
    · simp [ψ]
  · intro v _ w _; ext i; fin_cases i <;> simp [ψ]
  · refine ⟨v₀, ⟨1, by simp⟩, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    rw [shapleyValue_of_pair v₀ (by decide : (0 : Fin 2) ≠ 1)
      (by decide : (univ : Finset (Fin 2)) = {0, 1})] at h0
    norm_num [ψ, v₀] at h0

end TauCeti
