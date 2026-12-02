/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.DirectSum.CompleteFiltration
import Mathlib.Tactic.Abel

/-!
# Extending linear maps from a filtered direct sum

A linear map on an algebraic direct sum extends to its energy completion if the
codomain has a complete separated filtration and every output cutoff admits one input cutoff
uniform over all finitely supported families. The extension is unique among uniformly
filtration-continuous linear extensions and preserves every individual cutoff bound of the
original map. The source filtrations need only be decreasing.
-/

public section

namespace TauCeti.FilteredDirectSum

variable {R ι N : Type*} {M : ι → Type*}
variable [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable [AddCommGroup N] [Module R N]
variable (F : ∀ i, ℕ → Submodule R (M i)) (hF : ∀ i, Antitone (F i))
variable {G : ℕ → Submodule R N} (hG : IsCompleteFiltration G)
variable (f : (Π₀ i, M i) →ₗ[R] N)
variable (hf : ∀ n, ∃ m, ∀ y, inclusion F y ∈ filtration F m → f y ∈ G n)

include hF hG hf

private theorem exists_approximation (x : filteredDirectSum F) :
    ∃ z : N, ∀ n m, (∀ y, inclusion F y ∈ filtration F m → f y ∈ G n) →
      ∀ y, x - inclusion F y ∈ filtration F m → z - f y ∈ G n := by
  classical
  let c (n : ℕ) := max n (Nat.find (hf n))
  have hc : Monotone c := by
    intro a b hab
    apply max_le_max hab
    apply Nat.find_min'
    intro y hy
    exact hG.antitone hab (Nat.find_spec (hf b) y hy)
  have hnc (n : ℕ) : n ≤ c n := le_max_left _ _
  have hfc (n : ℕ) : ∀ y, inclusion F y ∈ filtration F (c n) → f y ∈ G n := by
    intro y hy
    exact Nat.find_spec (hf n) y (filtration_antitone F hF (le_max_right _ _) hy)
  have he (n : ℕ) := sub_inclusion_truncate_mem_filtration F (c n) x
  obtain ⟨z, hz⟩ := hG.exists_limit (fun n ↦ f (truncate F (c n) x)) fun n ↦ by
    rw [← map_sub]
    apply hfc n
    rw [map_sub]
    convert sub_mem (he n) (filtration_antitone F hF (hc n.le_succ) (he (n + 1))) using 1
    abel
  refine ⟨z, fun n m hm y hy ↦ ?_⟩
  let k := max n m
  have hmk : m ≤ c k := (le_max_right n m).trans (hnc k)
  have hdiff : inclusion F (truncate F (c k) x - y) ∈ filtration F m := by
    rw [map_sub]
    convert sub_mem hy (filtration_antitone F hF hmk (he k)) using 1
    abel
  have hsum := add_mem (hG.antitone (le_max_left n m) (hz k)) (hm _ hdiff)
  simpa only [map_sub, sub_add_sub_cancel] using hsum

private noncomputable def liftValue (x : filteredDirectSum F) : N :=
  (exists_approximation F hF hG f hf x).choose

private theorem liftValue_sub_mem (x : filteredDirectSum F) (n m : ℕ)
    (hm : ∀ y, inclusion F y ∈ filtration F m → f y ∈ G n)
    (y : Π₀ i, M i) (hy : x - inclusion F y ∈ filtration F m) :
    liftValue F hF hG f hf x - f y ∈ G n :=
  (exists_approximation F hF hG f hf x).choose_spec n m hm y hy

/-- Extend a uniformly filtration-continuous linear map from the algebraic direct sum to its
energy completion, with values in a complete separated filtered module. -/
noncomputable def lift : filteredDirectSum F →ₗ[R] N where
  toFun := liftValue F hF hG f hf
  map_add' x y := by
    apply sub_eq_zero.1
    apply hG.eq_zero_of_forall_mem
    intro n
    obtain ⟨m, hm⟩ := hf n
    let a := truncate F m x
    let b := truncate F m y
    have ha := sub_inclusion_truncate_mem_filtration F m x
    have hb := sub_inclusion_truncate_mem_filtration F m y
    have hab : x + y - inclusion F (a + b) ∈ filtration F m := by
      rw [map_add]
      convert add_mem ha hb using 1
      abel
    have h := sub_mem (liftValue_sub_mem F hF hG f hf (x + y) n m hm (a + b) hab)
      (add_mem (liftValue_sub_mem F hF hG f hf x n m hm a ha)
        (liftValue_sub_mem F hF hG f hf y n m hm b hb))
    convert h using 1
    simp only [map_add]
    abel
  map_smul' r x := by
    apply sub_eq_zero.1
    apply hG.eq_zero_of_forall_mem
    intro n
    obtain ⟨m, hm⟩ := hf n
    let a := truncate F m x
    have ha := sub_inclusion_truncate_mem_filtration F m x
    have hra : r • x - inclusion F (r • a) ∈ filtration F m := by
      simpa only [map_smul, smul_sub] using (filtration F m).smul_mem r ha
    have h := sub_mem (liftValue_sub_mem F hF hG f hf (r • x) n m hm (r • a) hra)
      ((G n).smul_mem r (liftValue_sub_mem F hF hG f hf x n m hm a ha))
    simpa only [map_smul, RingHom.id_apply, smul_sub, sub_sub_sub_cancel_right] using h

/-- The extension respects approximation at every input/output cutoff bound of the original
map, independently of the cutoffs used to construct the extension. -/
theorem lift_sub_mem (x : filteredDirectSum F) (n m : ℕ)
    (hm : ∀ y, inclusion F y ∈ filtration F m → f y ∈ G n)
    (y : Π₀ i, M i) (hy : x - inclusion F y ∈ filtration F m) :
    lift F hF hG f hf x - f y ∈ G n := by
  simpa only [lift, LinearMap.coe_mk, AddHom.coe_mk] using
    liftValue_sub_mem F hF hG f hf x n m hm y hy

/-- The extension agrees with the original map on the algebraic direct sum. -/
@[simp]
theorem lift_inclusion (y : Π₀ i, M i) : lift F hF hG f hf (inclusion F y) = f y := by
  apply sub_eq_zero.1
  apply hG.eq_zero_of_forall_mem
  intro n
  obtain ⟨m, hm⟩ := hf n
  exact lift_sub_mem F hF hG f hf _ n m hm y (by simp)

/-- Every uniform cutoff bound for the original map also holds for its extension. -/
theorem lift_mem {n m : ℕ}
    (hm : ∀ y, inclusion F y ∈ filtration F m → f y ∈ G n)
    {x : filteredDirectSum F} (hx : x ∈ filtration F m) :
    lift F hF hG f hf x ∈ G n := by
  simpa using lift_sub_mem F hF hG f hf x n m hm 0 (by simpa using hx)

/-- A uniformly filtration-continuous linear extension from the dense algebraic direct sum is
unique. The competing map may use different cutoff bounds. -/
theorem lift_unique (g : filteredDirectSum F →ₗ[R] N)
    (hg : ∀ n, ∃ m, ∀ x, x ∈ filtration F m → g x ∈ G n)
    (hgf : ∀ y, g (inclusion F y) = f y) : g = lift F hF hG f hf := by
  ext x
  apply sub_eq_zero.1
  apply hG.eq_zero_of_forall_mem
  intro n
  obtain ⟨a, ha⟩ := hf n
  obtain ⟨b, hb⟩ := hg n
  let y := truncate F (max a b) x
  have hy := sub_inclusion_truncate_mem_filtration F (max a b) x
  have h₁ := hb _ (filtration_antitone F hF (le_max_right a b) hy)
  rw [map_sub, hgf] at h₁
  have h₂ := lift_sub_mem F hF hG f hf x n a ha y
    (filtration_antitone F hF (le_max_left a b) hy)
  simpa only [y, sub_sub_sub_cancel_right] using sub_mem h₁ h₂

end TauCeti.FilteredDirectSum
