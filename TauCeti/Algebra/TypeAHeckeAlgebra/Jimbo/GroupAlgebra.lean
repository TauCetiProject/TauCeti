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
(`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`), and the Jimbo R-matrix exchanges two letters
(`TauCeti.KnotTheory.jimboGenerator_one_apply_single`). So the Jimbo representation of the Hecke
algebra on the q-tensor space is the permutation of the letters of a word: the basis element `T_σ`
sends the word `w` to `w ∘ σ⁻¹`.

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

/-- At `q = 1` the generator `T i` acts in the Jimbo representation by exchanging the letters at
the strands `i` and `i + 1`. -/
private theorem jimbo_one_T_single (i : Fin (n - 1)) (w : Fin n → ι) (c : R) :
    jimbo ι (1 : Rˣ) (T 1 i) (single w c) =
      single (w ∘ Equiv.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)) c := by
  simp

/-- At `q = 1` the element `T_σ` acts in the Jimbo representation by permuting the letters of a
word. -/
@[simp]
theorem jimbo_one_Tw_single (σ : Equiv.Perm (Fin n)) (w : Fin n → ι) (c : R) :
    jimbo ι (1 : Rˣ) (Tw 1 (permCoxeterSystem n) σ) (single w c) = single (w ∘ ⇑σ⁻¹) c := by
  induction σ using (permCoxeterSystem n).simple_induction_left with
  | one => simp
  | mul_simple_left σ i ih =>
    rw [← Tw_mul_Tw_of_eq_inv _ inv_one.symm, map_mul, mul_apply_eq_comp, ih, Tw_simple,
      jimbo_one_T_single]
    simp [BraidGroup.transposition_eq_swap, Equiv.Perm.coe_mul, Function.comp_assoc]

end TauCeti.TypeAHeckeAlgebra
