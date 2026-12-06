/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.FieldTheory.Minpoly.Dvd

/-!
# Minimal-polynomial roots as values of algebra homomorphisms

For a commutative integral algebra `B` over an algebraically closed field `K`, the roots of
`minpoly K y` are precisely the values `χ y` for `K`-algebra homomorphisms `χ : B →ₐ[K] K`.
This permits testing conditions on the roots without choosing a presentation of `B`.
No reducedness or finite-dimensionality assumption on `B` is needed.

The construction behind this is `Ideal.IsMaximal.exists_algHom_ker_eq`: every maximal ideal of a
commutative algebra over a field `k` with residue field integral over `k` is the kernel of a
`k`-algebra homomorphism into any algebraically closed extension of `k`.

A root `r` makes `y - r` a nonunit, since `X - r` is a factor of positive degree of the minimal
polynomial (`minpoly.not_isUnit_aeval_of_dvd`). A maximal ideal containing
`y - r` then gives the required homomorphism.

## References

* The Stacks Project, [Tag 09GU](https://stacks.math.columbia.edu/tag/09GU), for embeddings of
  algebraic field extensions into an algebraic closure.
-/

public section

/-- A maximal ideal `m` of a commutative algebra over a field `k`, with `A ⧸ m` integral over `k`,
is the kernel of a `k`-algebra homomorphism into any algebraically closed extension `K` of `k`. -/
theorem Ideal.IsMaximal.exists_algHom_ker_eq (k K : Type*) {A : Type*} [Field k] [Field K]
    [IsAlgClosed K] [Algebra k K] [CommRing A] [Algebra k A] {m : Ideal A}
    [Algebra.IsIntegral k (A ⧸ m)] (hm : m.IsMaximal) : ∃ χ : A →ₐ[k] K, RingHom.ker χ = m := by
  let := Ideal.Quotient.field m
  refine ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[k] K).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  rw [← RingHom.ker_coe_toRingHom, AlgHom.comp_toRingHom,
    RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.Quotient.mkₐ_ker]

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
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
    obtain ⟨χ, hχ⟩ := hm.exists_algHom_ker_eq K K
    refine ⟨χ, ?_⟩
    simpa only [← hχ, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero] using hmem
  · rintro ⟨χ, rfl⟩
    simpa only [IsRoot.def, coe_aeval_eq_eval] using
      minpoly.aeval_algHom K χ y

end TauCeti
