/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.Minpoly.Dvd
import TauCeti.RingTheory.Ideal.Quotient.AlgHom

/-!
# Minimal-polynomial roots as values of algebra homomorphisms

For a commutative integral algebra `B` over an algebraically closed field `K`, the roots of
`minpoly K y` are precisely the values `χ y` for `K`-algebra homomorphisms `χ : B →ₐ[K] K`.
This permits testing conditions on the roots without choosing a presentation of `B`.
No reducedness or finite-dimensionality assumption on `B` is needed.

A root `r` makes `y - r` a nonunit, since `X - r` is a factor of positive degree of the minimal
polynomial (`minpoly.not_isUnit_aeval_of_dvd`), so some homomorphism takes the same value at `y`
and at `r` (`TauCeti.exists_algHom_apply_eq_of_sub_mem_nonunits`).

## References

* The Stacks Project, [Tag 09GU](https://stacks.math.columbia.edu/tag/09GU), for embeddings of
  algebraic field extensions into an algebraic closure.
-/

public section

namespace TauCeti

open Polynomial

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]
  [IsAlgClosed K] [Algebra.IsIntegral K B]

/-- In a commutative integral algebra over an algebraically closed field, a scalar is a root of
an element's minimal polynomial exactly when it is the value of an algebra homomorphism. -/
theorem isRoot_minpoly_iff_exists_algHom {y : B} {r : K} :
    (minpoly K y).IsRoot r ↔ ∃ χ : B →ₐ[K] K, χ y = r := by
  constructor
  · intro hr
    have hu : y - algebraMap K B r ∈ nonunits B := by
      simpa only [map_sub, aeval_X, aeval_C, mem_nonunits_iff] using
        minpoly.not_isUnit_aeval_of_dvd (Algebra.IsIntegral.isIntegral (R := K) y)
          (by rw [natDegree_X_sub_C]; exact one_pos) (dvd_iff_isRoot.mpr hr)
    obtain ⟨χ, hχ⟩ :=
      exists_algHom_apply_eq_of_sub_mem_nonunits (k := K) K (fun _ _ ↦ inferInstance) hu
    refine ⟨χ, ?_⟩
    simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using hχ
  · rintro ⟨χ, rfl⟩
    simpa only [IsRoot.def, coe_aeval_eq_eval] using
      minpoly.aeval_algHom K χ y

end TauCeti
