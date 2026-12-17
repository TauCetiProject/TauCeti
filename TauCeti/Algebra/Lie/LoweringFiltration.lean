/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Engel

/-!
# Filtrations for nilpotent left multiplication

Engel's theorem gives a common degree bound for products of elements
of a Lie subalgebra of nilpotent elements. The filtration is the lower
central series for the representation by left multiplication.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

/-- A Lie subalgebra of nilpotent elements of an associative algebra
lowers a finite filtration under left multiplication. -/
theorem LieSubalgebra.exists_lowering_filtration [IsNoetherian K R] (L : LieSubalgebra K R)
    (hn : ∀ x ∈ L, IsNilpotent x) :
    ∃ (F : ℕ → Submodule K R) (d : ℕ), F 0 = ⊤ ∧ F d = ⊥ ∧ Antitone F ∧
      ∀ x ∈ L, ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1) := by
  let A := Algebra.lmul K R
  let M := L.map A.toLieHom
  have hM : LieModule.IsNilpotent M R := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hx
    exact (hn y hy).map A
  obtain ⟨d, hd⟩ := (LieModule.isNilpotent_iff K M R).mp hM
  let F := LieModule.lowerCentralSeries K M R
  refine ⟨fun k ↦ (F k).toSubmodule, d, rfl, ?_, ?_, ?_⟩
  · -- F consists of Lie submodules. Here we forget the Lie action.
    change (F d).toSubmodule = ⊥
    rw [show F d = ⊥ from hd]
    rfl
  · exact fun _ _ h ↦ LieModule.antitone_lowerCentralSeries K M R h
  intro x hx k y hy
  let a : M := ⟨A x, (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩⟩
  change x * y ∈ LieModule.lowerCentralSeries K M R (k + 1)
  rw [LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (show a ∈ (⊤ : LieIdeal K M) from trivial)
    (show y ∈ F k from hy)

section

variable {S M : Type*} [Semiring S] [Semiring M] [Module S M]

/-- Powers of an operator that decreases a filtration decrease it by
the corresponding number of steps. -/
theorem Submodule.pow_mul_mem_filtration {F : ℕ → Submodule S M} {x : M}
    (hx : ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1)) (i : ℕ) {k : ℕ} {y : M} (hy : y ∈ F k) :
    x ^ i * y ∈ F (k + i) := by
  induction i with
  | zero => simpa only [pow_zero, one_mul, add_zero]
  | succ i hi =>
    rw [pow_succ', mul_assoc]
    exact hx _ _ hi

end
