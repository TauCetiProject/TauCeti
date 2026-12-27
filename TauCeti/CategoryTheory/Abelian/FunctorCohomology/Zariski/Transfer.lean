/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense.Transfer
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
import TauCeti.Algebra.Homology.Ext.Transfer

/-!
# Zariski descent for the transfer quotient and injectivity of pullback

Given a family of morphisms `f : J → (V' ⟶ V'')` of functors `C ⥤ Type w` over `V` (so
`f i ≫ p' = p` for `p : V' ⟶ V` and `p' : V'' ⟶ V`), `CategoryTheory.transferQuot` builds
the transfer quotient of `ℤ[V']` by the differences of permuted pairs, together with the descent
map `transferDescent f p : transferQuot f p ⟶ ℤ[V]` and, when `J` is finite, the norm map
`transferNorm f p : transferQuot f p ⟶ ℤ[V'']` satisfying
`transferNorm f p ≫ ℤ[p'] = |J| • transferDescent f p`.

For a category `C` equipped with a ring functor `ι : C ⥤ CommRingCat`, we prove that if the image
`Subfunctor.range p` and the permuted-pairs subfunctor `permutedPairs f p` are Zariski-locally
everything (`CategoryTheory.Subfunctor.IsZariskiLocallyTop ι`), then:

* `CategoryTheory.isExtEquivFor_transferDescent_of_isZariskiLocallyTop`: for every coefficient
  functor `F` with Zariski descent (`CategoryTheory.HasZariskiDescent ι F`),
  `transferDescent f p` is an `Ext`-equivalence for `F`. Zariski descent makes both subfunctors
  dense for `F`, so this is the density form
  `CategoryTheory.isExtEquivFor_transferDescent_of_isDenseFor`.
* `CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop`: for `F` with
  `HasZariskiDescent ι F`, when `J` is finite, `f i ≫ p' = p` for every `i`, and multiplication
  by `Fintype.card J` is injective on `Extⁿ(ℤ[V], F)`, pullback along `ℤ[p']` is injective on
  `Extⁿ(-, F)`.

## References

* A. Suslin and V. Voevodsky, *Singular homology of abstract algebraic varieties*, Invent. Math.
  123 (1996), 61–94, §§4–6.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.exists_transfer_map`) and
`src/Lib/Cohomology/PointClass/ProjectiveSpace.lean`
(`New.Variety.injective_H_map_of_comp_eq_nsmul`).
-/

public section

open CategoryTheory Limits Abelian

universe t w w' v u

namespace CategoryTheory

section ZariskiTransfer

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w'})

/-- **Zariski descent for the transfer map.** If `Subfunctor.range p` and `permutedPairs f p` are
Zariski-locally everything for `ι`, then `transferDescent f p` is an `Ext`-equivalence for every
coefficient functor `F` with Zariski descent. -/
theorem isExtEquivFor_transferDescent_of_isZariskiLocallyTop
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι)
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} F (transferDescent f p) :=
  isExtEquivFor_transferDescent_of_isDenseFor f p ((hasZariskiDescent_iff ι F).1 hF _ hsurj)
    ((hasZariskiDescent_iff ι F).1 hF _ hperm)

/-- **Injectivity of pullback via Zariski transfer.** Given a finite family `f : J → (V' ⟶ V'')`
with `f i ≫ p' = p` for every `i`, if `F` has Zariski descent for `ι`, `Subfunctor.range p` and
`permutedPairs f p` are Zariski-locally everything, and `Fintype.card J • ·` is injective on
`Extⁿ(ℤ[V], F)`, then pullback along `ℤ[p']` is injective on `Extⁿ(-, F)`. -/
theorem precomp_free_injective_of_isZariskiLocallyTop
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} [Fintype J]
    (f : J → (V' ⟶ V'')) (p : V' ⟶ V) {p' : V'' ⟶ V} (hf : ∀ i : J, f i ≫ p' = p)
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι)
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) (n : ℕ)
    (hcard : Function.Injective
      (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦ Fintype.card J • x)) :
    Function.Injective ((Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).precomp F
      (zero_add n)) :=
  Ext.precomp_mk₀_injective_of_comp_eq_nsmul (transferNorm_comp_free f p hf)
    ((isExtEquivFor_transferDescent_of_isZariskiLocallyTop ι hF f p hsurj hperm).bijective
      n).injective hcard

end ZariskiTransfer

end CategoryTheory
