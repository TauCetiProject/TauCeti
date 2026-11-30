/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle

/-!
# Finite families of primitive Dirichlet characters

There are finitely many primitive characters of bounded conductor. The characters of a fixed
modulus index exactly the primitive characters whose conductors divide that modulus. In
particular, sums over the characters of a modulus can be reindexed by their primitive sources.
-/

public section

open Set DirichletCharacter
open scoped BigOperators

namespace TauCeti.PrimitiveDirichletCharacter

/-- There are only finitely many primitive complex Dirichlet characters of bounded conductor. -/
theorem finite_setOf_level_le (Q : ℕ) :
    {ψ : PrimitiveDirichletCharacter | (ψ.level : ℕ) ≤ Q}.Finite := by
  classical
  let L := {n : ℕ+ | (n : ℕ) ≤ Q}
  let f : {ψ : PrimitiveDirichletCharacter // (ψ.level : ℕ) ≤ Q} →
      Σ n : L, DirichletCharacter ℂ n.val := fun ψ ↦
        ⟨⟨ψ.val.level, ψ.property⟩, ψ.val.character⟩
  have : Finite L := ((Set.finite_le_nat Q).preimage PNat.coe_injective.injOn).to_subtype
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f fun a b h ↦ Subtype.ext <| by
    obtain ⟨⟨n, χ, hχ⟩, hn⟩ := a
    obtain ⟨⟨m, ψ, hψ⟩, hm⟩ := b
    have he : n = m := congrArg (fun x ↦ x.fst.val) h
    subst m
    have hc : χ = ψ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst ψ
    rfl

/-- The primitive sources of the characters modulo `q` are exactly the primitive characters whose
conductors divide `q`. -/
theorem range_of_eq_setOf_level_dvd (q : ℕ) [NeZero q] :
    Set.range (of (N := q)) = {ψ : PrimitiveDirichletCharacter | (ψ.level : ℕ) ∣ q} := by
  ext ψ
  refine ⟨?_, fun h ↦ ⟨changeLevel h ψ.character, of_eq_iff.mpr ⟨h, rfl⟩⟩⟩
  rintro ⟨χ, rfl⟩
  exact level_of_dvd χ

/-- Summing a weight over the primitive sources of all characters modulo `q` gives the sum over
those primitive characters whose conductors divide `q`, each counted once. -/
theorem sum_comp_of_eq_finsum_setOf_level_dvd {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A]
    (w : PrimitiveDirichletCharacter → A) :
    ∑ χ : DirichletCharacter ℂ q, w (of χ) =
      ∑ᶠ ψ ∈ {ψ : PrimitiveDirichletCharacter | (ψ.level : ℕ) ∣ q}, w ψ := by
  classical
  let i : DirichletCharacter ℂ q ↪ PrimitiveDirichletCharacter := ⟨of, of_injective⟩
  have hmem (ψ : PrimitiveDirichletCharacter) : ψ ∈ Finset.univ.map i ↔ (ψ.level : ℕ) ∣ q := by
    simpa [i] using Set.ext_iff.mp (range_of_eq_setOf_level_dvd q) ψ
  calc
    _ = ∑ ψ ∈ Finset.univ.map i, w ψ := (Finset.sum_map _ _ _).symm
    _ = _ := (finsum_mem_eq_sum_of_subset w
      (fun ψ h ↦ (hmem ψ).2 h.1) (fun ψ h ↦ (hmem ψ).1 h)).symm

end TauCeti.PrimitiveDirichletCharacter
