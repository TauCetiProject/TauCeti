/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular

/-!
# Coinvariants and induction from the trivial comodule

Let `N` be a closed subgroup of an affine group `G`. `TauCeti.HopfIdeal.coinvariants` consists of
the functions on `G` with `f (g n) = f g`, and the comodule induced from the trivial comodule of `N`
of the functions with `f (n g) = f g`. The antipode exchanges the two conditions.

## Main results

* `TauCeti.HopfIdeal.one_tmul_mem_inducedTrivial_iff_antipode_mem_coinvariants`: the antipode
  exchanges the induced comodule and the coinvariants.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

variable {R H K : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K] [HopfAlgebra R K]

/-- **The antipode exchanges left and right invariant functions.** The tensor `1 ⊗ c` lies in the
comodule induced from the trivial comodule of a closed subgroup exactly when the antipode of `c` is
a coinvariant of the subgroup. -/
theorem one_tmul_mem_inducedTrivial_iff_antipode_mem_coinvariants [Module.Flat R H]
    (i : H →ₐc[R] K) (hi : Function.Surjective i) {c : H} :
    (1 : R) ⊗ₜ[R] c ∈ Comodule.inducedTrivial i ↔
      HopfAlgebra.antipode R c ∈ (kerOfSurjective i hi).coinvariants := by
  rw [mem_coinvariants_kerOfSurjective_iff, Comodule.one_tmul_mem_inducedTrivial_iff]
  have h := GroupLike.antipode_mem_leftWeightSubcomodule_iff (ψ := (1 : GroupLike R K)) (q := i)
    (f := HopfAlgebra.antipode R c)
  rwa [HopfAlgebra.antipode_antipode, GroupLike.mem_leftWeightSubcomodule, inv_one,
    GroupLike.val_one] at h

end TauCeti.HopfIdeal
