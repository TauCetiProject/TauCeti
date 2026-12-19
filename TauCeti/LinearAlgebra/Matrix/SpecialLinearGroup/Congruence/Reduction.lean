/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.SpecialLinear
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain

/-!
# Surjective reduction of special linear groups

`Ideal.specialLinearGroup_map_quotientMk_surjective` gives surjective congruence reduction when
every nonzero prime ideal is maximal, including over Dedekind domains. The first isomorphism
theorem therefore identifies the quotient by the principal congruence kernel with the full
special linear group over the quotient ring. When the latter is finite, its order gives
the index of the kernel.

For a nonzero ideal, `Ideal.krullDimLE_zero_quotient_of_ne_bot` and
`TauCeti.hasStableRangeLE_one_of_krullDimLE_zero` give the stable range bound needed by
`RingHom.specialLinearGroup_map_surjective_of_hasStableRangeLE_one`. At the zero ideal we use
Mathlib's `RingEquiv.quotientBot`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS 22 (1964), §4.
-/

public section

open Matrix Matrix.SpecialLinearGroup TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- Reduction of determinant-one matrices modulo any ideal of a commutative ring in which
every nonzero prime ideal is maximal is surjective. This applies to Dedekind domains. -/
theorem Ideal.specialLinearGroup_map_quotientMk_surjective [Ring.DimensionLEOne R] (I : Ideal R) :
    Function.Surjective (SpecialLinearGroup.map (n := n) (Ideal.Quotient.mk I)) := by
  by_cases hI : I = ⊥
  · subst I
    have h : Ideal.Quotient.mk (⊥ : Ideal R) =
        (↑(RingEquiv.quotientBot R).symm : R →+* R ⧸ (⊥ : Ideal R)) := by
      exact RingHom.ext fun x ↦ (RingEquiv.quotientBot_symm_mk x).symm
    rw [h, ← toMonoidHom_mapEquiv]
    exact (mapEquiv n (RingEquiv.quotientBot R).symm).surjective
  · have : Ring.KrullDimLE 0 (R ⧸ I) := I.krullDimLE_zero_quotient_of_ne_bot hI
    exact (Ideal.Quotient.mk I).specialLinearGroup_map_surjective_of_hasStableRangeLE_one
      Ideal.Quotient.mk_surjective (hasStableRangeLE_one_of_krullDimLE_zero _)
