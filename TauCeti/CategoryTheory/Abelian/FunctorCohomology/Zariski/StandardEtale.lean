/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.StandardEtale.RootPairs
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision

/-!
# Leray–Hirsch excision for standard étale root pairs

* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_relFree_basicOpen_iff_prodLine`:
  for a standard étale pair evaluated on absolutely integrally closed algebras and coefficients
  with Zariski descent, the relative finite Leray–Hirsch property agrees on the polynomial
  basic open and the projective-line product when their boundaries contain the `f`-unit and
  infinity loci respectively and have the same inverse image on root pairs.

## Provenance

Adapted from the two excision steps of
`New.Variety.ComparedTheory.isFiniteLerayHirsch_standard_etale` in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Duality/GoodPairs.lean`.
-/

public section

open CategoryTheory Limits Abelian

open MonoidalCategory
open TauCeti (IsAbsolutelyIntegrallyClosed projLine)
open TauCeti.CommAlgCat (basicOpen rootPairs rootPairsToProdLine rootPairsToProdLine_app_injective
  isZariskiLocallyTop_range_rootPairs_snd_sup isZariskiLocallyTop_range_rootPairsToProdLine_sup
  isZariskiLocallyTop_sameClassLocus_rootPairs_snd)

universe t t' w v u v' u' uI a

namespace CategoryTheory.Abelian.TotalExt

/-- For a standard étale pair `(f, g)` and a functor `G` to absolutely integrally closed algebras,
the relative finite Leray–Hirsch property transfers between the basic open of `g` in `Spec R[X]`
and the product of the standard étale chart with `ℙ¹`. The coefficients on the base and along
`H` satisfy Zariski descent. The boundaries `U` and `V` contain the `f`-unit locus and infinity
chart respectively and have the same inverse image on the root pairs. -/
theorem isFiniteLerayHirsch_relFree_basicOpen_iff_prodLine
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {A R : Type a} [CommRing A] [CommRing R] [Algebra A R]
    (G : C ⥤ CommAlgCat.{a} A) (P : StandardEtalePair R)
    (hG : ∀ c, IsAbsolutelyIntegrallyClosed (G.obj c)) (H : C' ⥤ C)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max a u v u' v' w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{max a u v u' v' w})]
    {I : Type uI} {L : C ⥤ AddCommGrpCat.{max a u v u' v' w}}
    {F : C' ⥤ AddCommGrpCat.{max a u v u' v' w}}
    (hL : HasZariskiDescent.{t} (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) L)
    (hF : HasZariskiDescent.{t'} (H ⋙ G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) F)
    (θ : I → TotalExt.{t'} (H ⋙ L) F)
    {U : Subfunctor (basicOpen.{max a u v u' v' w} G P.g).toFunctor}
    {V : Subfunctor ((basicOpen.{max a u v u' v' w} G (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
      (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a} ⋙ projLine ⋙
        uliftFunctor.{max a u v u' v' w}))}
    (hU : (basicOpen.{max a u v u' v' w} G P.f).preimage (basicOpen G P.g).ι ≤ U)
    (hV : projLine.sndInftyChart (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) _ ≤ V)
    (hUV : U.preimage ((rootPairs G P).ι ≫ CartesianMonoidalCategory.snd _ _) =
      V.preimage (rootPairsToProdLine G P)) :
    IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj H) θ
        (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)) ↔
      IsFiniteLerayHirsch ((Functor.whiskeringLeft C' C _).obj H) θ
        (cokernel (Functor.whiskerRight V.ι AddCommGrpCat.free)) := by
  have hmono : Mono (rootPairsToProdLine.{max a u v u' v' w} G P) :=
    (NatTrans.mono_iff_mono_app _).2 fun c ↦
      (CategoryTheory.mono_iff_injective _).2 (rootPairsToProdLine_app_injective G P c)
  have h₁ := isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop.{t, t', max a w, a, v, u,
    v', u', uI} H (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) hL hF θ
    ((rootPairs G P).ι ≫ CartesianMonoidalCategory.snd _ _) U
    ((isZariskiLocallyTop_range_rootPairs_snd_sup P hG).mono (sup_le_sup_left hU _))
    (isZariskiLocallyTop_sameClassLocus_rootPairs_snd P hU)
  have h₂ := isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop.{t, t', max a w, a, v, u,
    v', u', uI} H (G ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) hL hF θ
    (rootPairsToProdLine G P) V
    ((isZariskiLocallyTop_range_rootPairsToProdLine_sup P).mono (sup_le_sup_left hV _))
    (by rw [Subfunctor.sameClassLocus_eq_top_of_mono]; exact Subfunctor.isZariskiLocallyTop_top)
  rw [← hUV] at h₂
  exact h₁.symm.trans h₂

end CategoryTheory.Abelian.TotalExt
