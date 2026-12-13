/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import TauCeti.FieldTheory.Minpoly.Dvd
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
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

Conversely, values of algebra homomorphisms count roots of the minimal polynomial. If an element
`x` of a finite-dimensional algebra `A` over a field `k` takes pairwise distinct values under at
least `dim A` algebra homomorphisms to a domain, its minimal polynomial has degree at least
`dim A`, so `x` generates `A` (`TauCeti.aeval_surjective_of_injective_algHom_apply`).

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

section Generator

variable {k A L ι : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A] [CommRing L]
  [IsDomain L] [Algebra k L]

/-- **A generator from separating algebra homomorphisms.** Let `A` be a finite-dimensional
algebra over a field `k`, and `φ` a family of `k`-algebra homomorphisms from `A` to a domain `L`
with at least `dim A` members. If the values `φ i x` are pairwise distinct, then `x` generates
`A` as a `k`-algebra: these values are distinct roots of the minimal polynomial of `x`, so its
degree is at least `dim A`. For a finite separable field extension, this is the reverse
implication of Mathlib's `Field.primitive_element_iff_algHom_eq_of_eval'`. -/
theorem aeval_surjective_of_injective_algHom_apply {x : A} (φ : ι → A →ₐ[k] L)
    (hcard : Module.finrank k A ≤ Nat.card ι) (hinj : Function.Injective fun i ↦ φ i x) :
    Function.Surjective (aeval (R := k) x) := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval,
    Algebra.adjoin_singleton_eq_top_iff_minpoly_natDegree_eq]
  refine le_antisymm (minpoly.natDegree_le x) (hcard.trans ?_)
  have hroot : (Set.range fun i ↦ φ i x) ⊆ (minpoly k x).rootSet L :=
    Set.range_subset_iff.mpr fun i ↦
      (minpoly.monic hx).mem_rootSet.mpr (minpoly.aeval_algHom k (φ i) x)
  calc Nat.card ι = (Set.range fun i ↦ φ i x).ncard := (Set.ncard_range_of_injective hinj).symm
    _ ≤ ((minpoly k x).rootSet L).ncard := Set.ncard_le_ncard hroot (rootSet_finite _ _)
    _ ≤ (minpoly k x).natDegree := ncard_rootSet_le _ _

end Generator

end TauCeti
