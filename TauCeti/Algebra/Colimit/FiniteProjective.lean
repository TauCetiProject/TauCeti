/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.RingTheory.Subring.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Finite projective modules over directed unions of subrings

Let `R` be a commutative ring. A finite projective `R`-module is isomorphic to the range of an
idempotent matrix over `R`. Let `R` be the union (`⨆ i, S i = ⊤`) of a nonempty directed family of
subrings. Then the entries of the idempotent matrix lie in one member `S j`, and the matrix is
idempotent over `S j`, because the inclusion of `S j` into `R` is injective.

## Main results

* `Module.Projective.exists_isIdempotentElem_range`: a finite projective module is isomorphic to
  the range of an idempotent matrix.
* `TauCeti.DirectLimit.exists_isIdempotentElem_range_of_finite_projective`: over the union of a
  directed family of subrings, the idempotent matrix can have entries in one member of the family.

## References

* B. Poonen, *Rational Points on Varieties* (2017), Corollary 6.6.11.
-/

public section

/-- A finite projective module over a commutative ring is isomorphic to the range of an idempotent
matrix. -/
theorem Module.Projective.exists_isIdempotentElem_range (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (E : Matrix (Fin n) (Fin n) R),
      IsIdempotentElem E ∧ Nonempty (M ≃ₗ[R] LinearMap.range E.mulVecLin) := by
  obtain ⟨n, f, s, hf, hs, hfs⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, LinearMap.toMatrix' (s ∘ₗ f), ?_, ⟨(LinearEquiv.ofInjective s hs).trans
    (LinearEquiv.ofEq _ _ ?_)⟩⟩
  · rw [IsIdempotentElem, ← LinearMap.toMatrix'_comp, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc f, hfs, LinearMap.id_comp]
  · rw [LinearMap.mulVecLin_toMatrix',
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hf)]

namespace TauCeti.DirectLimit

/-- A finite projective module over the union of a nonempty directed family of subrings is
isomorphic to the range of an idempotent matrix whose entries lie in one member of the family. -/
theorem exists_isIdempotentElem_range_of_finite_projective {ι : Type*} [Nonempty ι] {R : Type*}
    [CommRing R] (S : ι → Subring R) (hS : Directed (· ≤ ·) S) (hcover : ⨆ i, S i = ⊤)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (i : ι) (n : ℕ) (e : Matrix (Fin n) (Fin n) (S i)),
      IsIdempotentElem e ∧
      Nonempty (M ≃ₗ[R] LinearMap.range (e.map (S i).subtype).mulVecLin) := by
  obtain ⟨n, E, hE, hM⟩ := Module.Projective.exists_isIdempotentElem_range R M
  -- The finitely many entries of `E` lie in one member `S j`.
  obtain ⟨j, hj⟩ := Subring.exists_forall_mem_of_directed hS fun p : Fin n × Fin n ↦
    (⟨E p.1 p.2, hcover ▸ Subring.mem_top _⟩ : ↥(⨆ i, S i))
  let e : Matrix (Fin n) (Fin n) (S j) := .of fun a b ↦ ⟨E a b, hj (a, b)⟩
  have he : e.map (S j).subtype = E := by ext; simp [e]
  refine ⟨j, n, e, Matrix.map_injective (S j).subtype_injective ?_, he ▸ hM⟩
  simp only [Matrix.map_mul, he, hE.eq]

end TauCeti.DirectLimit
