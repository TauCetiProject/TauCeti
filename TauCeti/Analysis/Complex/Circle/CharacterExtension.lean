/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.GroupTheory.QuotientGroup.CharacterExtension

/-!
# Finiteness of circle-valued character extensions

For a fixed circle-valued character on a subgroup `H`, there are finitely many extensions
trivial on `N` when the quotient by the normal closure of `H ⊔ N` is finite. For example,
this holds if `H ⊔ N` has finite index. The *ratios* of the extensions factor through that
quotient even when the original character has infinite image, as it does for nonzero
archimedean weights of Hecke characters.

## References

* The proof abstracts the division-by-a-fixed-character argument in
  [`New.AutChar.finite_setOf_hasWeight`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/Basic.lean#L708-L724)
  in lsernau/grh-lean (Apache 2.0).
* For the Hecke character background, see A. Raghuram,
  [*Notes on the Arithmetic of Hecke L-Functions*](https://arxiv.org/abs/2207.03399), §4.
-/

public section

/-- A prescribed circle-valued character on `H` has finitely many extensions trivial on `N`
if the quotient by the normal closure of `H ⊔ N` is finite. No continuity is required. -/
theorem MonoidHom.finite_setOf_domRestrict_eq_of_finite_quotient {G : Type*} [Group G]
    {H N : Subgroup G} [Finite (G ⧸ Subgroup.normalClosure (↑(H ⊔ N) : Set G))]
    (χ : H →* Circle) : {ψ : G →* Circle | ψ.domRestrict H = χ ∧ N ≤ ψ.ker}.Finite :=
  MonoidHom.finite_setOf_domRestrict_eq_of_finite_quotient_hom χ
