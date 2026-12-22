/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.PBW
public import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra

/-!
# The additive Jucys–Murphy elements at the group-algebra fibers

Under the canonical group-algebra comparison at `q = q⁻¹`, the additive element on
strand `k` is `q⁻¹` times the sum of the transpositions `(j,k)` for `j < k`. In particular,
at `q = 1` these are the ordinary Jucys–Murphy elements, not a specialization obtained by
dividing by `q² - 1`. At `q = -1` the same comparison gives their negatives.

The comparison is over an arbitrary commutative ring, including characteristic two.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), 492–513.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999).
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open BraidGroup

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- At `q = q⁻¹`, the additive Jucys–Murphy element is `q⁻¹` times the sum of the
transpositions joining its strand to each earlier strand. At `q = 1` this is the ordinary
Jucys–Murphy element; at `q = -1` it is its negative.

Use this comparison by rewriting: adding the hypothesis `q = q⁻¹` to a simp set can
rewrite the parameter repeatedly underneath inverses. -/
theorem groupAlgebraEquiv_additiveJucysMurphy (hq : q = q⁻¹) (k : Fin n) :
    groupAlgebraEquiv (permCoxeterSystem n) hq (additiveJucysMurphy q k) =
      ∑ j : Fin k.val, MonoidAlgebra.single
        (Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k) (↑q⁻¹ : R) := by
  rw [additiveJucysMurphy_eq_smul_sum_Tw_swap, map_smul, map_sum, Finset.smul_sum]
  simp only [groupAlgebraEquiv_Tw, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end TauCeti.TypeAHeckeAlgebra
