/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ZariskiDescent

/-!
# Coefficient maps supported on the points of a functor

Let `X : C ⥤ Type w` be a functor and `β : F ⟶ G` a morphism of coefficient functors
`F, G : C ⥤ AddCommGrpCat.{w}`. If `β.app c` is bijective at every object `c : C` where `X.obj c`
is nonempty, then `(Elements.π X).whiskerLeft β` is an isomorphism on `X.Elements`. Passing through
the slice cohomology bijections of `TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements`
gives bijectivity of pushforward along `β` on `Extⁿ(ℤ[X], -)`, on relative cohomology
`Extⁿ(ℤ[X] / ℤ[U], -)`, and on `Extⁿ(N ⊗ ℤ[X], -)`. Applying this to `0 : F ⟶ F` shows that
cohomology vanishes whenever `F` vanishes at all objects where `X` has a point (in particular, when
`F` has partitions and `ι` produces the zero ring wherever `X` has a point).

## Main results

* `CategoryTheory.Functor.isIso_whiskerLeft_elementsπ_of_points`: if `β.app c` is bijective
  whenever `X.obj c` is nonempty, then `(Elements.π X).whiskerLeft β` is an isomorphism.
* `CategoryTheory.Functor.bijective_postcomp_of_extComparison_bijective`: general transfer of
  bijectivity of `Ext` pushforward along a natural comparison with isomorphic pulled-back
  coefficients.
* `CategoryTheory.Functor.bijective_postcomp_free_of_points`: `β` induces bijections
  `Extⁿ(ℤ[X], F) → Extⁿ(ℤ[X], G)` in every degree `n`.
* `CategoryTheory.Functor.bijective_postcomp_relFree_of_points` and
  `CategoryTheory.Functor.bijective_postcomp_tensor_free_of_points`: the relative and tensor
  variants.
* `CategoryTheory.Functor.subsingleton_ext_free_of_subsingleton_points` and
  `CategoryTheory.HasPartitions.subsingleton_ext_free_of_subsingleton_ring`: vanishing of
  `Extⁿ(ℤ[X], F)` when `F` (or the ring `ι`) is subsingleton at all objects with a point of `X`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/Cohomology/Etale/DenseSubfunctors.lean`
  (`New.Variety.H.push_bijective_of_points`, `New.Variety.HasPartitions.eq_zero_of_zero_ring`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Proved here via the category of elements rather than
  universal points.
-/

public section

open CategoryTheory Abelian Limits

universe t t' w w' v u v' u'

namespace CategoryTheory.Functor

section Transfer

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]

/-- If `φ : C' ⥤ C` and `α : N' ⟶ φ ⋙ N` induce bijective comparison maps on `F` and `G`, and
`φ.whiskerLeft β` is an isomorphism, then pushforward along `β` on `Extⁿ(N, -)` is bijective. -/
theorem bijective_postcomp_of_extComparison_bijective (φ : C' ⥤ C)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} (α : N' ⟶ φ ⋙ N)
    {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G) [IsIso (φ.whiskerLeft β)] (n : ℕ)
    (hF : Function.Bijective (extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n))
    (hG : Function.Bijective (extComparison.{t, t'} φ (𝟙 (φ ⋙ G)) α n)) :
    Function.Bijective ((Ext.mk₀ β).postcomp N (add_zero n)) := by
  have hcomm : extComparison.{t, t'} φ (𝟙 (φ ⋙ G)) α n ∘ (Ext.mk₀ β).postcomp N (add_zero n) =
      (Ext.mk₀ (φ.whiskerLeft β)).postcomp N' (add_zero n) ∘
        extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n := by
    ext x
    exact extComparison_comp_mk₀ φ (by simp) α x
  have hpost_eq : (extComparison.{t', t'} (𝟭 C') (φ.whiskerLeft β) (𝟙 N') n : _ → _) =
      (Ext.mk₀ (φ.whiskerLeft β)).postcomp N' (add_zero n) := by
    ext x
    simp [extComparison_id_apply, Ext.postcomp]
  have hpost : Function.Bijective ((Ext.mk₀ (φ.whiskerLeft β)).postcomp N' (add_zero n)) :=
    hpost_eq ▸ (isExtComparisonBijective_id_of_isIso (φ.whiskerLeft β) (𝟙 N')).bijective n
  exact (hG.of_comp_iff' _).mp (hcomm ▸ hpost.comp hF)

end Transfer

section Points

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- If `β : F ⟶ G` is bijective at every object `c` where `X.obj c` is nonempty, then
`(Elements.π X).whiskerLeft β` is an isomorphism. -/
theorem isIso_whiskerLeft_elementsπ_of_points {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G)
    (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) :
    IsIso ((Elements.π X).whiskerLeft β) := by
  have : ∀ p : X.Elements, IsIso (((Elements.π X).whiskerLeft β).app p) :=
    fun p ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (hβ p.obj p.val)
  exact NatIso.isIso_of_isIso_app _

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]

/-- **Pushforward bijectivity from points.** If `β : F ⟶ G` is bijective at every object `c` at
which `X` has a point, then `β` induces bijections `Extⁿ(ℤ[X], F) → Extⁿ(ℤ[X], G)` for all `n`. -/
theorem bijective_postcomp_free_of_points {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G)
    (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n)) := by
  have := isIso_whiskerLeft_elementsπ_of_points X β hβ
  exact bijective_postcomp_of_extComparison_bijective (Elements.π X) _ β n
    (bijective_extComparison_tautologicalSection X F n)
    (bijective_extComparison_tautologicalSection X G n)

/-- Relative version of `bijective_postcomp_free_of_points` for `ℤ[X] / ℤ[U]`. -/
theorem bijective_postcomp_relFree_of_points (U : Subfunctor X) {F G : C ⥤ AddCommGrpCat.{w}}
    (β : F ⟶ G) (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) (n : ℕ) :
    Function.Bijective
      ((Ext.mk₀ β).postcomp (cokernel (whiskerRight U.ι AddCommGrpCat.free)) (add_zero n)) := by
  have := isIso_whiskerLeft_elementsπ_of_points X β hβ
  exact bijective_postcomp_of_extComparison_bijective (Elements.π X) _ β n
    (bijective_extComparison_relTautologicalSection X U F n)
    (bijective_extComparison_relTautologicalSection X U G n)

/-- Tensor version of `bijective_postcomp_free_of_points` for `N ⊗ ℤ[X]`. -/
theorem bijective_postcomp_tensor_free_of_points (N : C ⥤ AddCommGrpCat.{w})
    {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G)
    (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) (n : ℕ) :
    Function.Bijective
      ((Ext.mk₀ β).postcomp (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free))
        (add_zero n)) := by
  have := isIso_whiskerLeft_elementsπ_of_points X β hβ
  exact bijective_postcomp_of_extComparison_bijective (Elements.π X) _ β n
    (bijective_extComparison_tensorTautologicalSection X N F n)
    (bijective_extComparison_tensorTautologicalSection X N G n)

/-- If `F.obj c` is subsingleton at every object `c` where `X` has a point, then `Extⁿ(ℤ[X], F)` is
subsingleton for every `n`. -/
theorem subsingleton_ext_free_of_subsingleton_points {F : C ⥤ AddCommGrpCat.{w}}
    (hF : ∀ c : C, X.obj c → Subsingleton (F.obj c)) (n : ℕ) :
    Subsingleton (Ext.{t} (X ⋙ AddCommGrpCat.free) F n) := by
  have hbij := bijective_postcomp_free_of_points X (0 : F ⟶ F)
    (fun c hc ↦ have := hF c hc; Function.bijective_of_subsingleton _) n
  refine subsingleton_of_forall_eq 0 fun x ↦ hbij.injective ?_
  simp [Ext.postcomp, Ext.mk₀_zero]

end Points

end CategoryTheory.Functor

namespace CategoryTheory.HasPartitions

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}} {F : C ⥤ AddCommGrpCat.{w}}

/-- If `F` has partitions for `ι` and `ι.obj c` is the zero ring whenever `X.obj c` is nonempty,
then `Extⁿ(ℤ[X], F)` vanishes for every `n`. -/
theorem subsingleton_ext_free_of_subsingleton_ring (hF : HasPartitions ι F) (X : C ⥤ Type w)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (hzero : ∀ c : C, X.obj c → Subsingleton (ι.obj c)) (n : ℕ) :
    Subsingleton (Ext.{t} (X ⋙ AddCommGrpCat.free) F n) :=
  Functor.subsingleton_ext_free_of_subsingleton_points X
    (fun c hc ↦ have := hzero c hc; hF.subsingleton) n

end CategoryTheory.HasPartitions
