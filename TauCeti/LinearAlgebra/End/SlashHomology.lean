/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Slash homology of a nilpotent differential

For a differential with `d ^ p = 0`, slash degree `j` records cycles of order `j + 1`
modulo cycles of order `j` and images of `d ^ (p - j - 1)`. The definition follows
Khovanov and Qi, *An approach to categorification of some small quantum groups*,
arXiv:1208.0616v3, §2, p. 14, before (18).

We use the underlying modules, so the construction also applies after forgetting a grading.
The quotient and its functoriality make sense for arbitrary endomorphisms by pulling the
denominator back to the cycles. For a p-complex this loses nothing.
`TauCeti.SlashHomology.map_eq_of_homotopy` proves homotopy invariance, and
`TauCeti.SlashHomology.forall_subsingleton_iff` reduces acyclicity to one lifting condition.
-/

public section

open LinearMap

namespace TauCeti

variable {R M N L : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

/-- Slash homology in degree `j` of the differential `d` with truncation order `p`. -/
abbrev SlashHomology (p : ℕ) (d : Module.End R M) (j : ℕ) :=
  ker (d ^ (j + 1)) ⧸
    (range (d ^ (p - j - 1)) ⊔ ker (d ^ j)).comap (ker (d ^ (j + 1))).subtype

namespace SlashHomology

variable {p j : ℕ} {d : Module.End R M} {e : Module.End R N} {b : Module.End R L}

/-- Both summands of the denominator are cycles for a p-complex. -/
theorem boundaries_le_cycles (hd : d ^ p = 0) :
    range (d ^ (p - j - 1)) ⊔ ker (d ^ j) ≤ ker (d ^ (j + 1)) := by
  refine sup_le ?_ (d.iterateKer.monotone (Nat.le_succ j))
  rintro _ ⟨x, rfl⟩
  rw [mem_ker, ← mul_apply_eq_comp, ← pow_add]
  rw [pow_eq_zero_of_le (by omega : p ≤ j + 1 + (p - j - 1)) hd, LinearMap.zero_apply]

/-- The canonical projection from cycles to slash homology. -/
def mk (p : ℕ) (d : Module.End R M) (j : ℕ) :
    ker (d ^ (j + 1)) →ₗ[R] SlashHomology p d j :=
  Submodule.mkQ _

theorem mk_surjective : Function.Surjective (mk p d j) :=
  Submodule.mkQ_surjective _

@[simp]
theorem mk_eq_zero_iff (x : ker (d ^ (j + 1))) :
    mk p d j x = 0 ↔ (x : M) ∈ range (d ^ (p - j - 1)) ⊔ ker (d ^ j) :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cycles represent the same class exactly when their difference is a boundary. -/
theorem mk_eq_mk_iff (x y : ker (d ^ (j + 1))) :
    mk p d j x = mk p d j y ↔
      (x : M) - (y : M) ∈ range (d ^ (p - j - 1)) ⊔ ker (d ^ j) :=
  Submodule.Quotient.eq _

/-- Slash homology vanishes exactly when the denominator contains all cycles. -/
theorem subsingleton_iff :
    Subsingleton (SlashHomology p d j) ↔
      ker (d ^ (j + 1)) ≤ range (d ^ (p - j - 1)) ⊔ ker (d ^ j) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff, ← Submodule.map_le_iff_le_comap]
  simp

/-- Vanishing in slash degree zero detects vanishing in all slash degrees.
This reduces the acyclicity test to lifting elements killed by `d` through `d ^ (p - 1)`. -/
theorem forall_subsingleton_iff :
    (∀ j ≤ p - 2, Subsingleton (SlashHomology p d j)) ↔ ker d ≤ range (d ^ (p - 1)) := by
  constructor
  · intro h
    simpa [subsingleton_iff, Module.End.one_eq_id] using h 0 (Nat.zero_le _)
  intro h j _
  rw [subsingleton_iff]
  intro x hx
  by_cases hp : p ≤ j + 1
  · simp [Module.End.one_eq_id, show p - j - 1 = 0 by omega]
  have hx' : (d ^ j) x ∈ ker d := by
    simpa only [mem_ker, pow_succ', mul_apply_eq_comp] using hx
  obtain ⟨y, hy⟩ := h hx'
  refine Submodule.mem_sup.mpr ⟨_, ⟨y, rfl⟩, x - (d ^ (p - j - 1)) y, ?_, by simp⟩
  rw [mem_ker, map_sub, ← mul_apply_eq_comp, ← pow_add]
  rw [show j + (p - j - 1) = p - 1 by omega, hy, sub_self]

variable {f g : M →ₗ[R] N}

/-- An intertwiner induces a map in each slash degree. -/
def map (p j : ℕ) (f : M →ₗ[R] N) (hf : Function.Semiconj f d e) :
    SlashHomology p d j →ₗ[R] SlashHomology p e j := by
  have cycles (n : ℕ) : ∀ x ∈ ker (d ^ n), f x ∈ ker (e ^ n) := by
    intro x hx
    simp only [mem_ker, pow_apply_eq_iterate] at hx ⊢
    rw [← hf.iterate_right, hx, map_zero]
  refine Submodule.mapQ _ _ (f.restrict (cycles (j + 1))) ?_
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  simp only [Submodule.mem_comap, Submodule.subtype_apply, coe_restrict_apply]
  obtain ⟨y, ⟨z, rfl⟩, w, hw, h⟩ := Submodule.mem_sup.mp hx
  rw [← h, map_add]
  refine Submodule.add_mem_sup ⟨f z, ?_⟩ (cycles j w hw)
  simp only [pow_apply_eq_iterate]
  exact (hf.iterate_right _ z).symm

@[simp]
theorem map_mk (hf : Function.Semiconj f d e) (x : ker (d ^ (j + 1))) :
    map p j f hf (mk p d j x) = mk p e j ⟨f x, by
      have hx := x.property
      simp only [mem_ker, pow_apply_eq_iterate] at hx ⊢
      rw [← hf.iterate_right, hx, map_zero]⟩ := by
  rfl

@[simp]
theorem map_id (d : Module.End R M) :
    map p j LinearMap.id (d := d) (e := d) Function.Semiconj.id_left = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  simp

theorem map_comp {u : N →ₗ[R] L} (hu : Function.Semiconj u e b)
    (hf : Function.Semiconj f d e) :
    map p j (u.comp f) (d := d) (e := b) (hu.comp_left hf) =
      (map p j u hu).comp (map p j f hf) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  simp

/-- Homotopic maps induce equal maps on slash homology. The formula is pointwise,
so a graded homotopy can be used after forgetting degrees. -/
theorem map_eq_of_homotopy (hf : Function.Semiconj f d e) (hg : Function.Semiconj g d e)
    (h : M →ₗ[R] N)
    (H : ∀ x, f x - g x = ∑ i ∈ Finset.range p, (e ^ i) (h ((d ^ (p - 1 - i)) x))) :
    map p j f hf = map p j g hg := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective x
  rw [map_mk, map_mk, mk_eq_mk_iff]
  simp only [H]
  apply Submodule.mem_sup_left
  apply Submodule.sum_mem
  intro i _
  by_cases hle : p - j - 1 ≤ i
  · exact (e.iterateRange.monotone hle : range (e ^ i) ≤ range (e ^ (p - j - 1)))
      (mem_range_self _ _)
  have hy : (y : M) ∈ ker (d ^ (p - 1 - i)) :=
    d.iterateKer.monotone (show j + 1 ≤ p - 1 - i by omega) y.property
  simp [mem_ker.mp hy]

end SlashHomology
end TauCeti
