/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.LinearMap.Index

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
  (ker (d ^ (j + 1))).Subquotient (range (d ^ (p - j - 1)) ⊔ ker (d ^ j))

namespace SlashHomology

variable {p j : ℕ} {d : Module.End R M} {e : Module.End R N} {b : Module.End R L}

/-- Both summands of the denominator are cycles for a p-complex. -/
theorem boundaries_le_cycles (hd : d ^ p = 0) :
    range (d ^ (p - j - 1)) ⊔ ker (d ^ j) ≤ ker (d ^ (j + 1)) := by
  refine sup_le ?_ (d.iterateKer.monotone (Nat.le_succ j))
  rintro _ ⟨x, rfl⟩
  rw [mem_ker, ← mul_apply_eq_comp, ← pow_add]
  rw [pow_eq_zero_of_le (by omega : p ≤ j + 1 + (p - j - 1)) hd, LinearMap.zero_apply]

/-- Vanishing in slash degree zero detects vanishing in all slash degrees.
This reduces the acyclicity test to lifting elements killed by `d` through `d ^ (p - 1)`. -/
theorem forall_subsingleton_iff :
    (∀ j ≤ p - 2, Subsingleton (SlashHomology p d j)) ↔ ker d ≤ range (d ^ (p - 1)) := by
  constructor
  · intro h
    simpa [SlashHomology, Submodule.Subquotient.subsingleton_iff, Module.End.one_eq_id]
      using h 0 (Nat.zero_le _)
  intro h j _
  rw [SlashHomology, Submodule.Subquotient.subsingleton_iff]
  by_cases hp : p ≤ j + 1
  · simp [Module.End.one_eq_id, show p - j - 1 = 0 by omega]
  have hexp : j + (p - j - 1) = p - 1 := by omega
  rw [← Submodule.comap_map_eq, ← range_comp, ← Module.End.mul_eq_comp, ← pow_add, hexp,
    Module.End.iterate_succ', ker_comp]
  exact Submodule.comap_mono h

variable {f g : M →ₗ[R] N}

private theorem intertwine_pow (hf : Function.Semiconj f d e) (n : ℕ) (x : M) :
    (e ^ n) (f x) = f ((d ^ n) x) := by
  simp only [pow_apply_eq_iterate]
  exact (hf.iterate_right n x).symm

/-- An intertwiner carries cycles of each order to cycles of the same order. -/
theorem cycles_le_comap (hf : Function.Semiconj f d e) (n : ℕ) :
    ker (d ^ n) ≤ (ker (e ^ n)).comap f :=
  ker_le_comap_ker_of_apply_eq (intertwine_pow hf n)

private theorem boundaries_le_comap (hf : Function.Semiconj f d e) (p j : ℕ) :
    range (d ^ (p - j - 1)) ⊔ ker (d ^ j) ≤
      (range (e ^ (p - j - 1)) ⊔ ker (e ^ j)).comap f :=
  sup_le ((range_le_comap_range_of_apply_eq (intertwine_pow hf _)).trans
    (Submodule.comap_mono le_sup_left))
    ((cycles_le_comap hf j).trans
      (Submodule.comap_mono le_sup_right))

/-- An intertwiner induces a map in each slash degree. -/
def map (p j : ℕ) (f : M →ₗ[R] N) (hf : Function.Semiconj f d e) :
    SlashHomology p d j →ₗ[R] SlashHomology p e j :=
  Submodule.Subquotient.map f (cycles_le_comap hf (j + 1))
    (boundaries_le_comap hf p j)

@[simp]
theorem map_mk (hf : Function.Semiconj f d e) (x : ker (d ^ (j + 1))) :
    map p j f hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (⟨f x, cycles_le_comap hf (j + 1) x.property⟩ :
        ker (e ^ (j + 1))) :=
  Submodule.Subquotient.map_mk f (cycles_le_comap hf (j + 1)) (boundaries_le_comap hf p j) x

@[simp]
theorem map_id (d : Module.End R M) :
    map p j LinearMap.id (d := d) (e := d) Function.Semiconj.id_left = LinearMap.id :=
  Submodule.Subquotient.map_id _ _

theorem map_comp {u : N →ₗ[R] L} (hu : Function.Semiconj u e b)
    (hf : Function.Semiconj f d e) :
    map p j (u.comp f) (d := d) (e := b) (hu.comp_left hf) =
      (map p j u hu).comp (map p j f hf) :=
  Submodule.Subquotient.map_comp f (cycles_le_comap hf (j + 1))
    (boundaries_le_comap hf p j) u (cycles_le_comap hu (j + 1))
    (boundaries_le_comap hu p j)

/-- Homotopic maps induce equal maps on slash homology. The formula is pointwise,
so a graded homotopy can be used after forgetting degrees. -/
theorem map_eq_of_homotopy (hf : Function.Semiconj f d e) (hg : Function.Semiconj g d e)
    (h : M →ₗ[R] N)
    (H : ∀ x, f x - g x = ∑ i ∈ Finset.range p, (e ^ i) (h ((d ^ (p - 1 - i)) x))) :
    map p j f hf = map p j g hg := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [map_mk, map_mk, Submodule.Subquotient.mk_eq_mk_iff]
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
