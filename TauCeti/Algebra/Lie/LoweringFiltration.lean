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
  refine ⟨fun k ↦ (LieModule.lowerCentralSeries K M R k).toSubmodule, d, ?_, ?_, ?_, ?_⟩
  · exact (LieSubmodule.toSubmodule_eq_top _).mpr (LieModule.lowerCentralSeries_zero K M R)
  · exact (LieSubmodule.toSubmodule_eq_bot _).mpr hd
  · exact fun _ _ h ↦ LieModule.antitone_lowerCentralSeries K M R h
  intro x hx k y hy
  let a : M := ⟨A x, (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩⟩
  have ha : ⁅a, y⁆ = x * y := by
    rw [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply]
    simp only [a, A, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  rw [LieSubmodule.mem_toSubmodule] at hy ⊢
  rw [← ha, LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (show a ∈ (⊤ : LieIdeal K M) from trivial) hy
