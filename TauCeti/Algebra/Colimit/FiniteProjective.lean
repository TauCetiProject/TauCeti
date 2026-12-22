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
import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic

/-!
# Finite projective modules over directed unions of subrings

Let `R` be the union (`⨆ i, S i = ⊤`) of a nonempty directed family of subrings. A finite projective
`R`-module is isomorphic to the range of an idempotent matrix
(`Module.Finite.exists_linearEquiv_range_vecMulLinear`). This file shows that the entries of the
matrix can be taken in one member `S j`, where the matrix is again idempotent.

This is the first step for spreading out a finite projective module, for example the module of an
Azumaya algebra, from a direct limit of rings to one of its stages. The idempotent over `S j`
defines a finite projective module over `S j`. This file does not identify its base change to `R`
with the given module.

## Main results

* `TauCeti.DirectLimit.exists_isIdempotentElem_range_of_finite_projective`: over the union of a
  directed family of subrings, a finite projective module is the range of an idempotent matrix with
  entries in one member of the family, up to isomorphism.
-/

public section

namespace TauCeti.DirectLimit

/-- A finite projective module over the union of a nonempty directed family of subrings is
isomorphic to the range of an idempotent matrix whose entries lie in one member of the family. -/
theorem exists_isIdempotentElem_range_of_finite_projective {ι : Type*} [Nonempty ι] {R : Type*}
    [Ring R] (S : ι → Subring R) (hS : Directed (· ≤ ·) S) (hcover : ⨆ i, S i = ⊤)
    (M : Type*) [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (i : ι) (n : ℕ) (e : Matrix (Fin n) (Fin n) (S i)),
      IsIdempotentElem e ∧
      Nonempty (M ≃ₗ[R] LinearMap.range (e.map (S i).subtype).vecMulLinear) := by
  obtain ⟨n, E, hE, hM⟩ := Module.Finite.exists_linearEquiv_range_vecMulLinear R M
  -- The finitely many entries of `E` lie in one member `S j`.
  obtain ⟨j, hj⟩ := Subring.exists_forall_mem_of_directed hS fun p : Fin n × Fin n ↦
    (⟨E p.1 p.2, hcover ▸ Subring.mem_top _⟩ : ↥(⨆ i, S i))
  let e : Matrix (Fin n) (Fin n) (S j) := .of fun a b ↦ ⟨E a b, hj (a, b)⟩
  have he : e.map (S j).subtype = E := by ext; simp [e]
  refine ⟨j, n, e, Matrix.map_injective (S j).subtype_injective ?_, he ▸ hM⟩
  simp only [Matrix.map_mul, he, hE.eq]

end TauCeti.DirectLimit
