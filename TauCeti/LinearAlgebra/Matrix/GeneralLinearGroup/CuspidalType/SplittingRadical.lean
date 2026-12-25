/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.SplittingRadical

/-!
# Cuspidal types and the splitting radical

Let `(J, χ)` be a cuspidal type, with `J ≤ GL n R` read in a commutative `R`-algebra `K`, and let
`A ∈ M_n(K)` have a separable characteristic polynomial that is not irreducible. The idempotent
`Matrix.splittingIdempotent A` is then different from `0` and `1`, so `χ` is nontrivial
on the part of `J` that lies in the splitting radical of `A`, the range of
`Matrix.splittingRadicalHom A`.

## Main results

* `TauCeti.IsCuspidalType.exists_mem_range_splittingRadicalHom`: for `n` nonempty, `K` nontrivial
  and `A` whose characteristic polynomial is separable and not irreducible, a cuspidal type is
  nontrivial on the splitting radical of `A`.

## Provenance

`New.Variety.IsCuspidalType.exists_mem_range_splittingRadical` in
`Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), where it is stated over a field.
-/

public section

namespace TauCeti

open Matrix

/-- If the characteristic polynomial of `A ∈ M_n(K)` is separable and not irreducible, a cuspidal
type `(J, χ)`, with `J ≤ GL n R` read in the `R`-algebra `K`, has an element `j` whose image in
`GL n K` lies in the splitting radical of `A` and with `χ j ≠ 1`. -/
theorem IsCuspidalType.exists_mem_range_splittingRadicalHom {R K n M : Type*} [CommRing R]
    [CommRing K] [Nontrivial K] [Algebra R K] [Fintype n] [DecidableEq n] [Nonempty n]
    [MulOneClass M] {J : Subgroup (GL n R)} {χ : J →* M} (hχ : IsCuspidalType K χ)
    {A : Matrix n n K} (h_sep : A.charpoly.Separable) (h_red : ¬Irreducible A.charpoly) :
    ∃ j : J, GeneralLinearGroup.map (algebraMap R K) (j : GL n R) ∈
      (splittingRadicalHom A).range ∧ χ j ≠ 1 := by
  obtain ⟨j, ⟨Y, hY⟩, hχj⟩ := isCuspidalType_iff.1 hχ _ (isIdempotentElem_splittingIdempotent A)
    (splittingIdempotent_ne_zero h_sep h_red) (splittingIdempotent_ne_one h_sep h_red)
  refine ⟨j, ⟨.ofAdd Y, Units.ext ?_⟩, hχj⟩
  rw [coe_splittingRadicalHom, toAdd_ofAdd, ← hY]
  ext a b
  simp

end TauCeti
