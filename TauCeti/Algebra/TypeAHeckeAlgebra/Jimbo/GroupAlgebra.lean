/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic

/-!
# The Jimbo representation at the parameter one

At `q = 1` the type-A Hecke algebra is the group algebra of the symmetric group
(`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`), and a braid acts in the Jimbo representation by
permuting the letters of a word (`TauCeti.KnotTheory.jimbo_one_apply_single`). So the Jimbo
representation of the Hecke algebra on the q-tensor space is this permutation action: the basis
element `T_σ` sends the word `w` to `w ∘ σ⁻¹`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.jimbo_one_Tw_single`: at `q = 1` the element `T_σ` acts in the Jimbo
  representation by permuting the letters of a word.

## References

* M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*, Lett.
  Math. Phys. 11 (1986), 247-252.
-/

public section

open Finsupp

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- At `q = 1` the element `T_σ` acts in the Jimbo representation by permuting the letters of a
word. -/
@[simp]
theorem jimbo_one_Tw_single (σ : Equiv.Perm (Fin n)) (w : Fin n → ι) (c : R) :
    jimbo ι (1 : Rˣ) (Tw 1 (permCoxeterSystem n) σ) (single w c) = single (w ∘ ⇑σ⁻¹) c := by
  obtain ⟨b, rfl⟩ := BraidGroup.permHom_surjective n σ
  -- At `q = 1` the braid `b` is the basis element of its permutation.
  have h : Tw (1 : Rˣ) (permCoxeterSystem n) (BraidGroup.permHom n b) =
      (braidHom R 1 n b : TypeAHeckeAlgebra R 1 n) :=
    (groupAlgebraEquiv (permCoxeterSystem n) inv_one.symm).injective <| by
      rw [groupAlgebraEquiv_Tw, groupAlgebraEquiv_braidHom, BraidGroup.permHom_eq_toCoxeterGroup]
  rw [h, jimbo_braidHom, KnotTheory.jimbo_one_apply_single]

end TauCeti.TypeAHeckeAlgebra
