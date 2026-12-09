/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import TauCeti.Algebra.CharP.Frobenius.Range
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
import TauCeti.Algebra.CharP.Frobenius.TensorProduct

/-!
# The Frobenius image of an affine group over a perfect base

Let `H` be a commutative Hopf algebra over a perfect ring `k` of exponential characteristic `p`.
The subalgebra `TauCeti.iterateFrobeniusRange k H p n` of `p ^ n`-th powers is stable under
comultiplication and the antipode, so it satisfies `Subalgebra.IsHopfSubalgebra`: comultiplication
and the antipode are ring homomorphisms, so they commute with `p ^ n`-th powers.

The predicate `Subalgebra.IsHopfSubalgebra` only records this stability. The restricted Hopf
algebra structure `Subalgebra.IsHopfSubalgebra.hopfAlgebra` and the bundled object
`TauCeti.CommHopfAlgCat.ofHopfSubalgebra` also need `H` and the subalgebra to be flat over `k`, as
they are over a field. In that case the subalgebra of `p ^ n`-th powers is the coordinate ring of
an affine group, the scheme-theoretic image of the `n`-fold relative Frobenius of `Spec H`.

Every element of `H` has its `p ^ n`-th power in this subalgebra. For Noetherian `H` over a
field, the quotient map from `Spec H` onto the image of the relative Frobenius therefore has
infinitesimal kernel
(`TauCeti.CommHopfAlgCat.isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι`).
Together with the reducedness of the subalgebra of `p ^ n`-th powers for large `n`
(`TauCeti.exists_isReduced_iterateFrobeniusRange`), this presents an affine group of finite type
over a perfect field of characteristic `p > 1` as an extension of a reduced group by an
infinitesimal one.

## Main results

* `TauCeti.isHopfSubalgebra_iterateFrobeniusRange`: the subalgebra of `p ^ n`-th powers is stable
  under comultiplication and the antipode.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §14.2 and Exercise 14.5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, section on the Frobenius map.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace TauCeti

/-- The subalgebra of `p ^ n`-th powers of a commutative Hopf algebra over a perfect ring of
exponential characteristic `p` is stable under comultiplication and the antipode. The Hopf algebra
has exponential characteristic `p` because its unit map is injective, so no instance for it is
needed. -/
theorem isHopfSubalgebra_iterateFrobeniusRange (k : Type u) (H : Type v) [CommRing k] [CommRing H]
    [HopfAlgebra k H] (p n : ℕ) [ExpChar k p] [PerfectRing k p] :
    haveI : ExpChar H p :=
      expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := k) H) p
    (iterateFrobeniusRange k H p n).IsHopfSubalgebra := by
  have : ExpChar H p :=
    expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := k) H) p
  exact
    { comul_mem := fun x hx ↦ by
        obtain ⟨y, rfl⟩ := mem_iterateFrobeniusRange.mp hx
        have : ExpChar (H ⊗[k] H) p :=
          expChar_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := k) (H ⊗[k] H)) p
        rw [← Bialgebra.comulAlgHom_apply, map_pow]
        exact pow_mem_range_map_iterateFrobeniusRange _
      antipode_mem := fun _ hx ↦
        map_mem_iterateFrobeniusRange (HopfAlgebra.antipodeAlgHom k H) hx }

end TauCeti
