/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
public import TauCeti.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented

/-!
# The quotient sheaf of a product of equivalence relations

Let `J` be a subcanonical Grothendieck topology on a category `C` with binary products, and let
`(t, s)` and `(t', s')` be equivalence relations on `U` and on `U'`. This file shows that the
natural map `(U × U')/(R × R') ⟶ U/R × U'/R'` from the quotient sheaf of the product pair
`(t × t', s × s')` to the product of the two quotient sheaves is an isomorphism. This is the
binary product formula for quotients by equivalence relations, used to form products of
quotients from products of their presentations (Scholze, *Étale cohomology of diamonds*, §11).

The proof applies `TauCeti.CategoryTheory.quotientSheaf.isIso_desc_of_isKernelPair` to the
product `π × π'` of the two quotient projections. It needs two general facts, proved here: a
product of epimorphisms is an epimorphism when epimorphisms are stable under base change, and a
product of kernel pairs is the kernel pair of the product map.

## Main definitions

* `TauCeti.CategoryTheory.quotientSheaf.prodπ`: the map `h_{U × U'} ⟶ U/R × U'/R'` sending a point
  of `U × U'` to the pair of the classes of its components.
* `TauCeti.CategoryTheory.quotientSheaf.toProd`: the comparison map
  `(U × U')/(R × R') ⟶ U/R × U'/R'`, the factorisation of `prodπ` through the quotient sheaf.

## Main results

* `CategoryTheory.Limits.epi_prod_map`: a product of two epimorphisms is an epimorphism, when
  epimorphisms are stable under base change.
* `CategoryTheory.IsKernelPair.prodMap`: the product of two kernel pairs is the kernel pair of the
  product map.
* `TauCeti.CategoryTheory.quotientSheaf.π_toProd`: `toProd` commutes with the quotient
  projection and `prodπ`; `π_toProd_fst` and `π_toProd_snd` give the two components.
* `TauCeti.CategoryTheory.quotientSheaf.isKernelPair_prodπ`: for equivalence relations, the
  product relation is the kernel pair of `prodπ`.
* `TauCeti.CategoryTheory.quotientSheaf.isIso_toProd`: for equivalence relations, `toProd` is an
  isomorphism.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), §11, Proposition 11.4.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

section Epi

variable {D : Type u} [Category.{v} D] [HasBinaryProducts D]

/-- In a category with binary products whose epimorphisms are stable under base change, a product
of two epimorphisms is an epimorphism. -/
theorem Limits.epi_prod_map [(MorphismProperty.epimorphisms D).IsStableUnderBaseChange]
    {A B A' B' : D} (f : A ⟶ B) (f' : A' ⟶ B') [Epi f] [Epi f'] : Epi (prod.map f f') := by
  have h₁ : Epi (prod.map f (𝟙 A')) := (prod.functor.flip.obj A').map_epi f
  have h₂ : Epi (prod.map (𝟙 B) f') := (prod.functor.obj B).map_epi f'
  have h : prod.map f f' = prod.map f (𝟙 A') ≫ prod.map (𝟙 B) f' := by ext <;> simp
  rw [h]
  infer_instance

end Epi

namespace IsKernelPair

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {R R' X X' Y Y' : C}
  {f : X ⟶ Y} {a b : R ⟶ X} {f' : X' ⟶ Y'} {a' b' : R' ⟶ X'}

/-- The product of two kernel pairs is the kernel pair of the product map. -/
theorem prodMap (h : IsKernelPair f a b) (h' : IsKernelPair f' a' b') :
    IsKernelPair (prod.map f f') (prod.map a a') (prod.map b b') := by
  refine IsPullback.mk' ?_ ?_ ?_
  · ext <;> simp [h.w, h'.w]
  · intro T φ φ' h₁ h₂
    have e₁ := congrArg (· ≫ prod.fst) h₁
    have e₂ := congrArg (· ≫ prod.snd) h₁
    have e₃ := congrArg (· ≫ prod.fst) h₂
    have e₄ := congrArg (· ≫ prod.snd) h₂
    simp only [Category.assoc, prod.map_fst, prod.map_snd] at e₁ e₂ e₃ e₄
    apply prod.hom_ext
    · exact IsPullback.hom_ext h (by simpa using e₁) (by simpa using e₃)
    · exact IsPullback.hom_ext h' (by simpa using e₂) (by simpa using e₄)
  · intro T x y hxy
    have h₁ : (x ≫ prod.fst) ≫ f = (y ≫ prod.fst) ≫ f := by
      simpa using congrArg (· ≫ prod.fst) hxy
    have h₂ : (x ≫ prod.snd) ≫ f' = (y ≫ prod.snd) ≫ f' := by
      simpa using congrArg (· ≫ prod.snd) hxy
    refine ⟨prod.lift (h.lift _ _ h₁) (h'.lift _ _ h₂), ?_, ?_⟩
    · ext <;> simp
    · ext <;> simp

end IsKernelPair

end CategoryTheory

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] (J : GrothendieckTopology C)
  [J.Subcanonical] [HasSheafify J (Type (max v w))] {R R' U U' : C} (s t : R ⟶ U)
  (s' t' : R' ⟶ U')

/-- The map `h_{U × U'} ⟶ U/R × U'/R'` sending a point of `U × U'` to the pair of the classes of
its two components: the product of the two quotient projections, after the identification of
`h_{U × U'}` with `h_U × h_{U'}`. -/
noncomputable def quotientSheaf.prodπ :
    J.uliftYoneda.{w}.obj (U ⨯ U') ⟶ quotientSheaf.{w} J s t ⨯ quotientSheaf.{w} J s' t' :=
  prodComparison J.uliftYoneda.{w} U U' ≫
    prod.map (quotientSheaf.π.{w} J s t) (quotientSheaf.π.{w} J s' t')

/-- The definition of `prodπ`: the product of the two quotient projections, after the
identification of `h_{U × U'}` with `h_U × h_{U'}`. -/
theorem quotientSheaf.prodπ_def :
    quotientSheaf.prodπ.{w} J s t s' t' =
      prodComparison J.uliftYoneda.{w} U U' ≫
        prod.map (quotientSheaf.π.{w} J s t) (quotientSheaf.π.{w} J s' t') :=
  (rfl)

/-- The first component of `prodπ` is the projection onto `U`, followed by the quotient
projection. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.prodπ_fst :
    quotientSheaf.prodπ.{w} J s t s' t' ≫ prod.fst =
      J.uliftYoneda.{w}.map (prod.fst : U ⨯ U' ⟶ U) ≫ quotientSheaf.π.{w} J s t := by
  simp [quotientSheaf.prodπ_def]

/-- The second component of `prodπ` is the projection onto `U'`, followed by the quotient
projection. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.prodπ_snd :
    quotientSheaf.prodπ.{w} J s t s' t' ≫ prod.snd =
      J.uliftYoneda.{w}.map (prod.snd : U ⨯ U' ⟶ U') ≫ quotientSheaf.π.{w} J s' t' := by
  simp [quotientSheaf.prodπ_def]

/-- The map `prodπ` is invariant under the product pair `(t × t', s × s')`. -/
theorem quotientSheaf.prodπ_condition :
    J.uliftYoneda.{w}.map (prod.map t t') ≫ quotientSheaf.prodπ.{w} J s t s' t' =
      J.uliftYoneda.{w}.map (prod.map s s') ≫ quotientSheaf.prodπ.{w} J s t s' t' := by
  refine prod.hom_ext ?_ ?_
  · simp only [Category.assoc, quotientSheaf.prodπ_fst, ← Functor.map_comp_assoc, prod.map_fst]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition]
  · simp only [Category.assoc, quotientSheaf.prodπ_snd, ← Functor.map_comp_assoc, prod.map_snd]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition]

/-- The comparison map `(U × U')/(R × R') ⟶ U/R × U'/R'` from the quotient sheaf of the product
pair `(t × t', s × s')` to the product of the quotient sheaves: the factorisation of `prodπ`
through the quotient sheaf. -/
noncomputable def quotientSheaf.toProd :
    quotientSheaf.{w} J (prod.map s s') (prod.map t t') ⟶
      quotientSheaf.{w} J s t ⨯ quotientSheaf.{w} J s' t' :=
  quotientSheaf.desc (quotientSheaf.prodπ.{w} J s t s' t')
    (quotientSheaf.prodπ_condition.{w} J s t s' t')

/-- The comparison map `toProd` commutes with the projections: its composite with the projection
onto `(U × U')/(R × R')` is `prodπ`. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_toProd :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫ quotientSheaf.toProd.{w} J s t s' t' =
      quotientSheaf.prodπ.{w} J s t s' t' :=
  quotientSheaf.π_desc _ _

/-- Along the projection onto `(U × U')/(R × R')`, the first component of `toProd` is the
projection onto `U`, followed by the quotient projection. -/
@[reassoc]
theorem quotientSheaf.π_toProd_fst :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫
        quotientSheaf.toProd.{w} J s t s' t' ≫ prod.fst =
      J.uliftYoneda.{w}.map (prod.fst : U ⨯ U' ⟶ U) ≫ quotientSheaf.π.{w} J s t := by
  rw [quotientSheaf.π_toProd_assoc, quotientSheaf.prodπ_fst]

/-- Along the projection onto `(U × U')/(R × R')`, the second component of `toProd` is the
projection onto `U'`, followed by the quotient projection. -/
@[reassoc]
theorem quotientSheaf.π_toProd_snd :
    quotientSheaf.π.{w} J (prod.map s s') (prod.map t t') ≫
        quotientSheaf.toProd.{w} J s t s' t' ≫ prod.snd =
      J.uliftYoneda.{w}.map (prod.snd : U ⨯ U' ⟶ U') ≫ quotientSheaf.π.{w} J s' t' := by
  rw [quotientSheaf.π_toProd_assoc, quotientSheaf.prodπ_snd]

/-- The map `prodπ` is an epimorphism of `J`-sheaves. -/
instance quotientSheaf.epi_prodπ : Epi (quotientSheaf.prodπ.{w} J s t s' t') := by
  rw [quotientSheaf.prodπ_def]
  have := epi_prod_map (quotientSheaf.π.{w} J s t) (quotientSheaf.π.{w} J s' t')
  infer_instance

/-- For equivalence relations `(t, s)` on `U` and `(t', s')` on `U'`, the product pair
`(t × t', s × s')` gives the kernel pair `h_{R × R'} ⇉ h_{U × U'}` of `prodπ`. -/
theorem quotientSheaf.isKernelPair_prodπ (h : IsEquivalenceRelation t s)
    (h' : IsEquivalenceRelation t' s') :
    IsKernelPair (quotientSheaf.prodπ.{w} J s t s' t')
      (J.uliftYoneda.{w}.map (prod.map t t')) (J.uliftYoneda.{w}.map (prod.map s s')) := by
  have hk : IsKernelPair (quotientSheaf.π.{w} J s t)
      (J.uliftYoneda.{w}.map t) (J.uliftYoneda.{w}.map s) := quotientSheaf.kernelPair h
  have hk' : IsKernelPair (quotientSheaf.π.{w} J s' t')
      (J.uliftYoneda.{w}.map t') (J.uliftYoneda.{w}.map s') := quotientSheaf.kernelPair h'
  exact IsPullback.of_iso' (hk.prodMap hk')
    (asIso (prodComparison J.uliftYoneda.{w} R R')) (asIso (prodComparison J.uliftYoneda.{w} U U'))
    (asIso (prodComparison J.uliftYoneda.{w} U U')) (Iso.refl _)
    (prodComparison_natural J.uliftYoneda.{w} t t').symm
    (prodComparison_natural J.uliftYoneda.{w} s s').symm
    (by simp [quotientSheaf.prodπ_def]) (by simp [quotientSheaf.prodπ_def])

/-- **Binary products of quotient sheaves.** For equivalence relations `(t, s)` on `U` and
`(t', s')` on `U'`, the natural map `(U × U')/(R × R') ⟶ U/R × U'/R'` is an isomorphism. -/
theorem quotientSheaf.isIso_toProd (h : IsEquivalenceRelation t s)
    (h' : IsEquivalenceRelation t' s') : IsIso (quotientSheaf.toProd.{w} J s t s' t') :=
  quotientSheaf.isIso_desc_of_isKernelPair _ (quotientSheaf.isKernelPair_prodπ J s t s' t' h h')

end TauCeti.CategoryTheory
