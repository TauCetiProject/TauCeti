/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.End.Basic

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
  -- The order map d.iterateKer evaluates at n to ker (d ^ n).
  refine sup_le ?_ (d.iterateKer.monotone (Nat.le_succ j))
  rw [range_le_ker_iff, ← Module.End.mul_eq_comp, ← pow_add]
  exact pow_eq_zero_of_le (by omega) hd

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
  have hcycles : ker (d ^ (j + 1)) = (ker d).comap (d ^ j) := by
    rw [Module.End.iterate_succ', ker_comp]
  have himage : (range (d ^ (p - j - 1))).map (d ^ j) = range (d ^ (p - 1)) := by
    rw [← range_comp, ← Module.End.mul_eq_comp, ← pow_add, hexp]
  rw [hcycles, ← Submodule.comap_map_eq, himage]
  exact Submodule.comap_mono h

variable {f g : M →ₗ[R] N}

/-- Intertwiners preserve the denominator of slash homology. -/
theorem boundaries_le_comap (hf : Function.Semiconj f d e) (p j : ℕ) :
    range (d ^ (p - j - 1)) ⊔ ker (d ^ j) ≤
      (range (e ^ (p - j - 1)) ⊔ ker (e ^ j)).comap f :=
  sup_le
    ((Module.End.range_pow_le_comap_range_pow hf _).trans (Submodule.comap_mono le_sup_left))
    ((Module.End.ker_pow_le_comap_ker_pow hf _).trans (Submodule.comap_mono le_sup_right))

/-- An intertwiner induces a map in each slash degree. -/
def map (p j : ℕ) (f : M →ₗ[R] N) (hf : Function.Semiconj f d e) :
    SlashHomology p d j →ₗ[R] SlashHomology p e j :=
  Submodule.Subquotient.map f (Module.End.ker_pow_le_comap_ker_pow hf (j + 1))
    (boundaries_le_comap hf p j)

/-- The induced map is the subquotient map on cycles modulo boundaries. -/
theorem map_def (hf : Function.Semiconj f d e) :
    map p j f hf = Submodule.Subquotient.map f (Module.End.ker_pow_le_comap_ker_pow hf (j + 1))
      (boundaries_le_comap hf p j) := by
  unfold map
  rfl

@[simp]
theorem map_mk (hf : Function.Semiconj f d e) (x : ker (d ^ (j + 1))) :
    map p j f hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (⟨f x, Module.End.ker_pow_le_comap_ker_pow hf (j + 1) x.property⟩ :
        ker (e ^ (j + 1))) :=
  Submodule.Subquotient.map_mk f (Module.End.ker_pow_le_comap_ker_pow hf (j + 1))
    (boundaries_le_comap hf p j) x

@[simp]
theorem map_id (d : Module.End R M) :
    map p j LinearMap.id (d := d) (e := d) Function.Semiconj.id_left = LinearMap.id :=
  Submodule.Subquotient.map_id _ _

@[simp]
theorem map_zero (d : Module.End R M) (e : Module.End R N) :
    map p j (0 : M →ₗ[R] N) (d := d) (e := e) (by intro x; simp) = 0 := by
  rw [map_def]
  exact Submodule.Subquotient.map_zero _ _ _ _

theorem map_add (hf : Function.Semiconj f d e) (hg : Function.Semiconj g d e) :
    map p j (f + g) (d := d) (e := e)
      (by intro x; simp only [LinearMap.add_apply, hf x, hg x, _root_.map_add]) =
        map p j f hf + map p j g hg := by
  rw [map_def, map_def hf, map_def hg]
  exact Submodule.Subquotient.map_add f _ _ g _ _

theorem map_comp {u : N →ₗ[R] L} (hu : Function.Semiconj u e b)
    (hf : Function.Semiconj f d e) :
    map p j (u.comp f) (d := d) (e := b) (hu.comp_left hf) =
      (map p j u hu).comp (map p j f hf) :=
  Submodule.Subquotient.map_comp f (Module.End.ker_pow_le_comap_ker_pow hf (j + 1))
    (boundaries_le_comap hf p j) u (Module.End.ker_pow_le_comap_ker_pow hu (j + 1))
    (boundaries_le_comap hu p j)

/-- Homotopic maps induce equal maps on slash homology. The formula is pointwise,
so a graded homotopy can be used after forgetting degrees. -/
theorem map_eq_of_homotopy (hf : Function.Semiconj f d e) (hg : Function.Semiconj g d e)
    (h : M →ₗ[R] N)
    (H : ∀ x, f x - g x = ∑ i ∈ Finset.range p, (e ^ i) (h ((d ^ (p - 1 - i)) x))) :
    map p j f hf = map p j g hg := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  rw [map_mk, map_mk, Submodule.Subquotient.mk_eq_mk_iff]
  simp only [H]
  apply Submodule.mem_sup_left
  apply Submodule.sum_mem
  intro i _
  by_cases hle : p - j - 1 ≤ i
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Module.End.pow_add_apply]
    exact mem_range_self _ _
  -- Evaluating iterateKer at both indices gives the inclusion of the two power kernels.
  have hy : (y : M) ∈ ker (d ^ (p - 1 - i)) :=
    d.iterateKer.monotone (show j + 1 ≤ p - 1 - i by omega) y.property
  simp [mem_ker.mp hy]

end SlashHomology
end TauCeti
