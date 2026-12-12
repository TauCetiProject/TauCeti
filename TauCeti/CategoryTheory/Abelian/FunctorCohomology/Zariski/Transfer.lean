/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Transfer
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Zariski descent for the transfer quotient and injectivity of pullback

Given a family of morphisms `f : J → (V' ⟶ V'')` of functors `C ⥤ Type w` over `V` (so
`f i ≫ p' = p` for `p : V' ⟶ V` and `p' : V'' ⟶ V`), `CategoryTheory.transferQuot` builds
the transfer quotient of `ℤ[V']` by the differences of permuted pairs, together with the descent
map `transferDescent f p : transferQuot f p ⟶ ℤ[V]` and the norm map
`transferNorm f p : transferQuot f p ⟶ ℤ[V'']` satisfying
`transferNorm f p ≫ ℤ[p'] = |J| • transferDescent f p`.

For a category `C` equipped with a ring functor `ι : C ⥤ CommRingCat`, we prove that if the image
`Subfunctor.range p` and the permuted-pairs subfunctor `permutedPairs f p` are Zariski-locally
everything (`CategoryTheory.Subfunctor.IsZariskiLocallyTop ι`), then:

* `CategoryTheory.isZariskiLocallyZero_cokernel_transferDescent` and
  `CategoryTheory.isZariskiLocallyZero_kernel_transferDescent`: the cokernel and kernel of
  `transferDescent f p` are Zariski-locally zero.
* `CategoryTheory.isExtEquivFor_transferDescent_of_isZariskiLocallyTop`: for every coefficient
  functor `F` with Zariski descent (`CategoryTheory.HasZariskiDescent ι F`),
  `transferDescent f p` is an `Ext`-equivalence for `F`.
* `CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop`: when `J` is finite and
  multiplication by `Fintype.card J` is injective on `Extⁿ(ℤ[V], F)`, pullback along `ℤ[p']` is
  injective on `Extⁿ(-, F)`.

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
variable {V V' V'' : C ⥤ Type w} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)

/-- If `Subfunctor.range p` is Zariski-locally everything, then the cokernel of
`transferDescent f p` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_transferDescent
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (transferDescent f p)) :=
  isZariskiLocallyZero_cokernel_of_epi_free ι (transferDescent f p)
    (𝟙 (V ⋙ AddCommGrpCat.free)) (Subfunctor.range p) hsurj fun d y hy ↦ by
      obtain ⟨z, hz⟩ := mem_range_transferDescent_of_mem_range f p hy
      rw [NatTrans.id_app, ConcreteCategory.id_apply, AddCommGrpCat.freeMk_eq_of, ← hz]
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (cokernel.condition (transferDescent f p)) d) z
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
        AddCommGrpCat.zero_apply] using hcond

/-- If `permutedPairs f p` is Zariski-locally everything, then two generators of `ℤ[V'(c)]` with
the same image under `p` have difference in `zariskiLocallyZeroSubgroup` after `transferProj`. -/
theorem transferProj_sub_mem_zariskiLocallyZeroSubgroup
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι)
    {c : C} {w₀ w₁ : V'.obj c} (hw : p.app c w₀ = p.app c w₁) :
    (transferProj f p).app c (AddCommGrpCat.freeMk w₀ - AddCommGrpCat.freeMk w₁) ∈
      zariskiLocallyZeroSubgroup ι (transferQuot f p) c :=
  mem_zariskiLocallyZeroSubgroup_of_isZariskiLocallyTop ι hperm
    (⟨(w₀, w₁), hw⟩ : (fiberPairFunctor p).obj c) _ fun d g hg ↦ by
      rw [AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.freeMk_eq_of]
      exact transferProj_sub_map_eq_zero_of_mem_permutedPairs f p ⟨(w₀, w₁), hw⟩ g hg

/-- If `permutedPairs f p` is Zariski-locally everything, then the kernel of `transferDescent f p`
is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_transferDescent
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (kernel (transferDescent f p)) :=
  isZariskiLocallyZero_kernel_of_factor ι (transferDescent f p) fun c ↦ by
    obtain ⟨ψ, hfac, _⟩ := exists_freeDesc_mod_zariskiLocallyZero ι p c ((transferProj f p).app c)
      fun w₀ w₁ hw ↦ by
        rw [← map_sub]
        exact transferProj_sub_mem_zariskiLocallyZeroSubgroup ι f p hperm hw
    refine ⟨ψ, (cancel_epi ((transferProj f p).app c)).mp ?_⟩
    rw [← Category.assoc, ← NatTrans.comp_app, transferProj_comp_transferDescent]
    exact hfac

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
  isExtEquivFor_of_isZariskiLocallyZero ι hF (transferDescent f p)
    (isZariskiLocallyZero_kernel_transferDescent ι f p hperm)
    (isZariskiLocallyZero_cokernel_transferDescent ι f p hsurj)

/-- **Injectivity of pullback via Zariski transfer.** If `F` has Zariski descent for `ι`,
`Subfunctor.range p` and `permutedPairs f p` are Zariski-locally everything, and
`Fintype.card J • ·` is injective on `Extⁿ(ℤ[V], F)`, then pullback along `ℤ[p']` is injective
on `Extⁿ(-, F)`. -/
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
  precomp_free_injective_of_transfer f p hf n
    ((isExtEquivFor_transferDescent_of_isZariskiLocallyTop ι hF f p hsurj hperm).bijective
      n).injective hcard

end ZariskiTransfer

end CategoryTheory
