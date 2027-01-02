/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Lie.Engel
import TauCeti.LinearAlgebra.End.Nilpotent.Basic

/-!
# Engel's theorem

## The filtration

A Lie algebra `𝔫` of nilpotent endomorphisms of a Noetherian module `V` acts nilpotently on `V`, by
Engel's theorem. So the upper central series of the `𝔫`-module `V` reaches `V`: the submodules
`F 0 = 0` and `F (k + 1) = {v | ∀ x ∈ 𝔫, x v ∈ F k}` increase to `V`.

## A nilpotency criterion

Let `c` be a Lie subalgebra of `L` that is a Noetherian module, and let `V` be a representation of
`L` on which `c` acts faithfully. If every element of `c` is the sum of an element that acts
nilpotently on `V` and one that commutes with `c`, then `c` is nilpotent. Indeed, the adjoint action
of the sum on `c` is that of the first summand, so it is nilpotent, and Engel's theorem applies.

## Main results

* `LieSubalgebra.exists_filtration_of_forall_isNilpotent`: the filtration.
* `LieSubalgebra.exists_lowering_filtration`: left multiplication by elements of a Lie
  subalgebra of nilpotent elements lowers a finite filtration of the ambient algebra.
* `LieSubalgebra.isNilpotent_of_forall_exists_isNilpotent_toEnd_sub`: the nilpotency criterion.
-/

public section

open Module LieModule

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Filtration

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
    simpa only [F, LieSubmodule.ucs_succ, LieSubmodule.toSubmodule_le_toSubmodule] using
      LieSubmodule.le_normalizer _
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

variable {K S : Type*} [CommRing K] [Ring S] [Algebra K S]

/-- A Lie subalgebra of nilpotent elements of an associative algebra
lowers a finite filtration under left multiplication. -/
theorem exists_lowering_filtration [IsNoetherian K S] (L : LieSubalgebra K S)
    (hn : ∀ x ∈ L, IsNilpotent x) :
    ∃ (F : ℕ → Submodule K S) (d : ℕ), F 0 = ⊤ ∧ F d = ⊥ ∧ Antitone F ∧
      ∀ x ∈ L, ∀ k, ∀ y ∈ F k, x * y ∈ F (k + 1) := by
  let A := Algebra.lmul K S
  have hnil : ∀ x ∈ L.map A.toLieHom, IsNilpotent x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hx
    exact (hn y hy).map A
  obtain ⟨F, h0, hs, hmono, d, hd⟩ :=
    exists_filtration_of_forall_isNilpotent (L.map A.toLieHom) hnil
  refine ⟨fun k ↦ F (d - k), d, hd, ?_, fun _ _ h ↦ hmono (Nat.sub_le_sub_left h d), ?_⟩
  · simp only [Nat.sub_self, h0]
  intro x hx k y hy
  dsimp only at hy
  by_cases h : k < d
  · rw [show d - k = d - (k + 1) + 1 by omega] at hy
    have ha : A x ∈ L.map A.toLieHom := (LieSubalgebra.mem_map _ _ _).mpr ⟨x, hx, rfl⟩
    simpa only [A, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] using hs.mp hy (A x) ha
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt h), h0, Submodule.mem_bot] at hy
    rw [hy, mul_zero]
    exact Submodule.zero_mem _

end Filtration

variable {R L : Type*} (V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V]
  [Module R V] [LieRingModule L V] [LieModule R L V]

/-- **A nilpotency criterion for a Lie subalgebra.** Let `c` be a Lie subalgebra that is a
Noetherian module over the base ring, for example a finite-dimensional one over a field. Then `c` is
nilpotent if each of its elements is the sum of an element that commutes with `c` and an element
that acts nilpotently in a representation `V` on which `c` acts faithfully. The two summands need
not lie in `c`. -/
theorem isNilpotent_of_forall_exists_isNilpotent_toEnd_sub {c : LieSubalgebra R L}
    [IsNoetherian R c] [IsFaithful R c V]
    (h : ∀ a ∈ c, ∃ s, (∀ b ∈ c, ⁅s, b⁆ = 0) ∧ IsNilpotent (toEnd R L V (a - s))) :
    LieRing.IsNilpotent c := by
  refine (LieAlgebra.isNilpotent_iff_forall (R := R)).mpr fun a ↦ ?_
  obtain ⟨s, hs, hn⟩ := h a a.property
  -- On `c`, the adjoint action of `a` is that of the nilpotent `a - s`.
  have hcomp : (toEnd R c V : c →ₗ[R] End R V) ∘ₗ LieAlgebra.ad R c a =
      LieAlgebra.ad R (End R V) (toEnd R L V (a - s)) ∘ₗ (toEnd R c V : c →ₗ[R] End R V) := by
    ext1 b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      LieHom.coe_toLinearMap, LieHom.map_lie, toEnd_eq, toEnd_eq, ← LieHom.map_lie,
      ← LieHom.map_lie, sub_lie, hs b b.property, sub_zero]
  exact End.isNilpotent_of_comp_eq_comp IsFaithful.injective_toEnd hcomp
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := R) hn)

end LieSubalgebra
