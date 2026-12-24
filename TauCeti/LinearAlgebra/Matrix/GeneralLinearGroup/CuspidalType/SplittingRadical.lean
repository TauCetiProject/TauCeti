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
`g ∈ GL n K` have a separable characteristic polynomial that is not irreducible. The idempotent
`Matrix.GeneralLinearGroup.splittingIdempotent g` is then different from `0` and `1`, so `χ` is
nontrivial on the part of `J` that lies in the splitting radical of `g`, the range of
`Matrix.GeneralLinearGroup.splittingRadicalHom g`.

## Main results

* `TauCeti.IsCuspidalType.exists_mem_range_splittingRadicalHom`: for `n` nonempty, `K` nontrivial
  and `g` whose characteristic polynomial is separable and not irreducible, a cuspidal type is
  nontrivial on the splitting radical of `g`.

## Provenance

`New.Variety.IsCuspidalType.exists_mem_range_splittingRadical` in
`Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), where it is stated over a field.
-/

public section

namespace TauCeti

open Matrix Matrix.GeneralLinearGroup

/-- If the characteristic polynomial of `g ∈ GL n K` is separable and not irreducible, a cuspidal
type `(J, χ)`, with `J ≤ GL n R` read in the `R`-algebra `K`, has an element `j` whose image in
`GL n K` lies in the splitting radical of `g` and with `χ j ≠ 1`. -/
theorem IsCuspidalType.exists_mem_range_splittingRadicalHom {R K n M : Type*} [CommRing R]
    [CommRing K] [Nontrivial K] [Algebra R K] [Fintype n] [DecidableEq n] [Nonempty n]
    [MulOneClass M] {J : Subgroup (GL n R)} {χ : J →* M} (hχ : IsCuspidalType K χ) {g : GL n K}
    (h_sep : (g : Matrix n n K).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n K).charpoly) :
    ∃ j : J, map (algebraMap R K) (j : GL n R) ∈ (splittingRadicalHom g).range ∧ χ j ≠ 1 := by
  obtain ⟨j, ⟨Y, hY⟩, hχj⟩ := isCuspidalType_iff.1 hχ _ (isIdempotentElem_splittingIdempotent g)
    (splittingIdempotent_ne_zero h_sep h_red) (splittingIdempotent_ne_one h_sep h_red)
  refine ⟨j, ⟨.ofAdd Y, Units.ext ?_⟩, hχj⟩
  rw [coe_splittingRadicalHom, toAdd_ofAdd, ← hY]
  ext a b
  simp

end TauCeti
