/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Exponents
public import TauCeti.Algebra.Lie.SpecialLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# The exponents of `sl (Fin (r + 1))`

Let `L = sl (Fin (r + 1)) K` over a field `K` of characteristic zero, with its diagonal Cartan
subalgebra. This file computes the exponents of `L`, the eigenvalues of `ad ρ^∨` on the centralizer
of a principal nilpotent element (`IsSl2Triple.exponents`): they are `1, 2, …, r`, each once.

The computation goes through the heights of the roots. For `1 ≤ k ≤ r` the roots of height `k` for
the standard base are `εᵢ - εᵢ₊ₖ`, so there are `r + 1 - k` of them
(`TauCeti.natCard_height_specialLinearPositiveBase`), which is the number of members of
`{1, …, r}` that are at least `k`; and the numbers of roots of each height determine the exponents
(`IsSl2Triple.eq_exponents_iff`).

The result agrees with the list `TauCeti.DynkinType.exponents` attached to the Dynkin type `A_r`.
For `r = 1` the only exponent is `1`. For `r = 2` the exponents are `1` and `2`, whose sum `3` is
the number of positive roots.

## Main results

* `TauCeti.exponents_specialLinear`: the exponents of `sl (Fin (r + 1)) K` are those of the Dynkin
  type `A_r`, namely `1, 2, …, r`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate I.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.SpecialLinear

namespace TauCeti

variable {r : ℕ} {K : Type*} [Field K] [CharZero K]

/-- **The exponents of `sl (Fin (r + 1)) K` are `1, 2, …, r`**, the exponents of the Dynkin type
`A_r`, for every base of the root system of the diagonal Cartan subalgebra and every principal
triple. -/
theorem exponents_specialLinear {b : (rootSystem (specialLinearDiagonalCartan r K)).Base}
    {e f : sl (Fin (r + 1)) K}
    (t : IsSl2Triple ((twoWeylVector (rootSystem (specialLinearDiagonalCartan r K)).flip b.flip :
      specialLinearDiagonalCartan r K) : sl (Fin (r + 1)) K) e f) :
    t.exponents = (DynkinType.A r).exponents := by
  refine (t.eq_exponents_iff.2 ⟨by simp [Coxeter.aExponents_def], fun j hj ↦ ?_⟩).symm
  rw [b.natCard_height_eq_natCard_height (specialLinearPositiveBase r K),
    natCard_height_specialLinearPositiveBase hj, DynkinType.exponents_A, Coxeter.aExponents_def,
    ← Multiset.map_coe, Multiset.coe_range, Multiset.countP_map, ← Finset.range_val,
    ← Finset.filter_val, Finset.card_val]
  have h : (Finset.range r).filter (fun i ↦ j ≤ i + 1) = Finset.Ico (j - 1) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  omega

end TauCeti
