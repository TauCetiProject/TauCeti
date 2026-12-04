/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Regrouping Dirichlet character sums by reduction fibers

A sum of character values over a finite set of natural numbers in a reduced class modulo `m`
regroups over the reduced classes modulo `N` above that class, each weighted by how many
members it contains. Members that are nonunits modulo `N` contribute zero.
-/

public section

open Finset

namespace DirichletCharacter

open scoped Classical in
/-- Regroup a finite sum of Dirichlet character values in a reduced class modulo `m` by the
unit classes modulo `N`. Terms at nonunits of the fine modulus are zero. -/
theorem sum_filter_natCast_eq_sum_unitsMap_fiber {R : Type*} [CommSemiring R]
    {m N : ℕ} [NeZero N] (χ : DirichletCharacter R N) (hd : m ∣ N) (a : (ZMod m)ˣ)
    (T : Finset ℕ) :
    ∑ p ∈ T.filter (fun p : ℕ ↦ (p : ZMod m) = a), χ p =
      ∑ b ∈ Finset.univ.filter (fun b ↦ ZMod.unitsMap hd b = a),
        ((T.filter (fun p : ℕ ↦ (p : ZMod N) = b)).card : R) * χ b := by
  classical
  let S := T.filter fun p : ℕ ↦ (p : ZMod m) = a ∧ IsUnit (p : ZMod N)
  let B := (univ : Finset (ZMod N)ˣ).filter fun b ↦ ZMod.unitsMap hd b = a
  let e : (ZMod N)ˣ ↪ ZMod N := ⟨Units.val, Units.val_injective⟩
  have hmaps (p : ℕ) (hp : p ∈ S) : (p : ZMod N) ∈ B.map e := by
    obtain ⟨_, hpa, hpU⟩ := mem_filter.mp hp
    refine mem_map.mpr ⟨hpU.unit, mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩, hpU.unit_spec⟩
    rw [ZMod.unitsMap_val, hpU.unit_spec, ZMod.cast_natCast hd, hpa]
  calc
    _ = ∑ p ∈ S, χ p := by
      simp only [S, sum_filter]
      exact sum_congr rfl fun p _ ↦ by
        by_cases hp : IsUnit (p : ZMod N) <;> simp [hp, χ.map_nonunit]
    _ = ∑ b ∈ B.map e, ∑ p ∈ S with ((p : ℕ) : ZMod N) = b, χ p :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      rw [sum_map]
      refine sum_congr rfl fun b hb ↦ ?_
      have hba : ZMod.unitsMap hd b = a := (mem_filter.mp hb).2
      have hS : S.filter (fun p : ℕ ↦ (p : ZMod N) = e b) =
          T.filter (fun p : ℕ ↦ (p : ZMod N) = b) := by
        ext p
        simp only [S, e, mem_filter, Function.Embedding.coeFn_mk]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hp, he⟩ ↦ ⟨⟨hp, ?_, he ▸ b.isUnit⟩, he⟩⟩
        exact (ZMod.cast_natCast (R := ZMod m) hd p).symm.trans (by
          rw [he, ← ZMod.unitsMap_val hd, hba])
      rw [hS, sum_congr rfl (fun p hp ↦ congrArg χ (mem_filter.mp hp).2), sum_const,
        ← Nat.cast_smul_eq_nsmul R, smul_eq_mul]

end DirichletCharacter
