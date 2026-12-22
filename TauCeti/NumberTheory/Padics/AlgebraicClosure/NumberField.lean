/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Data.Nat.Prime.Basic

/-!
# Realising algebraic `p`-adic numbers in one number field

Finitely many `p`-adic numbers algebraic over `ℚ` are images of elements of a common number
field under embeddings into the corresponding `PadicAlgCl p`. The splitting field of the
product of their minimal polynomials provides such a field.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Finitely many `p`-adic numbers algebraic over `ℚ`, at distinct primes, are the images of
elements of one number field `F` under `ℚ`-algebra maps from `F` to the algebraic closures of the
`ℚ_[p]`: take for `F` the splitting field of the product of their minimal polynomials. -/
theorem exists_numberField_algHom_padicAlgCl (S : Finset Nat.Primes)
    (a : (p : Nat.Primes) → ℚ_[p]) (ha : ∀ p ∈ S, IsAlgebraic ℚ (a p)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : (p : Nat.Primes) → F →ₐ[ℚ] PadicAlgCl p)
      (δ : Nat.Primes → F), ∀ p ∈ S, τ p (δ p) = (a p : PadicAlgCl p) := by
  classical
  let f : ℚ[X] := ∏ p ∈ S, minpoly ℚ (a p)
  have hf : f ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ minpoly.ne_zero (ha p hp).isIntegral
  let τ (p : Nat.Primes) : f.SplittingField →ₐ[ℚ] PadicAlgCl p :=
    SplittingField.lift f (IsAlgClosed.splits _)
  -- Every `a p` is a root of `f`, hence the image of a root of `f` in its splitting field.
  have hroot (p : Nat.Primes) (hp : p ∈ S) :
      ∃ δ : f.SplittingField, τ p δ = (a p : PadicAlgCl p) := by
    have hmem : (a p : PadicAlgCl p) ∈ (f.map (algebraMap ℚ (PadicAlgCl p))).roots := by
      rw [mem_roots (map_ne_zero hf), IsRoot, eval_map_algebraMap]
      obtain ⟨g, hg⟩ : minpoly ℚ (a p) ∣ f := dvd_prod_of_mem (fun p ↦ minpoly ℚ (a p)) hp
      rw [hg, map_mul, aeval_algebraMap_apply, minpoly.aeval, map_zero, zero_mul]
    have hroots := (SplittingField.splits f).roots_map (τ p : f.SplittingField →+* PadicAlgCl p)
    rw [Polynomial.map_map, AlgHom.comp_algebraMap] at hroots
    rw [hroots] at hmem
    obtain ⟨δ, -, hδ⟩ := Multiset.mem_map.mp hmem
    exact ⟨δ, hδ⟩
  choose! δ hδ using hroot
  exact ⟨f.SplittingField, inferInstance, {}, τ, δ, hδ⟩

end TauCeti
