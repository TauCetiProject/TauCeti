/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Lie.Engel

/-!
# Engel's filtration

A Lie algebra `𝔫` of nilpotent endomorphisms of a Noetherian module `V` acts nilpotently on `V`, by
Engel's theorem. So the upper central series of the `𝔫`-module `V` reaches `V`: the submodules
`F 0 = 0` and `F (k + 1) = {v | ∀ x ∈ 𝔫, x v ∈ F k}` increase to `V`.

## Main results

* `LieSubalgebra.exists_filtration_of_forall_isNilpotent`: this filtration.
-/

public section

open Module

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [IsNoetherian R V]

/-- **Engel's filtration.** For a Lie algebra `𝔫` of nilpotent endomorphisms of a Noetherian module
`V`, the submodules `F 0 = 0` and `F (k + 1) = {v | ∀ x ∈ 𝔫, x v ∈ F k}` increase to `V`. -/
theorem exists_filtration_of_forall_isNilpotent (𝔫 : LieSubalgebra R (End R V))
    (hnil : ∀ x ∈ 𝔫, IsNilpotent x) :
    ∃ F : ℕ → Submodule R V, F 0 = ⊥ ∧ (∀ {k v}, v ∈ F (k + 1) ↔ ∀ x ∈ 𝔫, x v ∈ F k) ∧
      Monotone F ∧ ∃ m, F m = ⊤ := by
  have hbr (x : 𝔫) (v : V) : ⁅x, v⁆ = (x : End R V) v := by
    rw [LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply]
  -- the upper central series of the `𝔫`-module `V`
  let F : ℕ → Submodule R V := fun k ↦ ((⊥ : LieSubmodule R 𝔫 V).ucs k).toSubmodule
  have hFs {k : ℕ} {v : V} : v ∈ F (k + 1) ↔ ∀ x ∈ 𝔫, x v ∈ F k := by
    simp only [F, LieSubmodule.mem_toSubmodule, LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer,
      hbr, Subtype.forall]
  have hFmono : Monotone F := monotone_nat_of_le_succ fun k ↦ by
    intro v hv
    refine hFs.2 fun x hx ↦ ?_
    have h := ((⊥ : LieSubmodule R 𝔫 V).ucs k).lie_mem (x := ⟨x, hx⟩) hv
    rwa [hbr] at h
  have : LieModule.IsNilpotent 𝔫 V :=
    (LieModule.isNilpotent_iff_forall' (R := R)).2 fun x ↦ by
      rw [LieSubalgebra.toEnd_eq, LieModule.toEnd_module_end, LieHom.id_apply]
      exact hnil x x.property
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top R).1 this
  have hF0 : F 0 = ⊥ := by
    simp only [F, LieSubmodule.ucs_zero, LieSubmodule.bot_toSubmodule]
  have hFm : F m = ⊤ := by
    simp only [F, hm, LieSubmodule.top_toSubmodule]
  exact ⟨F, hF0, hFs, hFmono, m, hFm⟩

end LieSubalgebra
