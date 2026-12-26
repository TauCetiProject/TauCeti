/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ShortComplex.Limit

/-!
# Products in the homotopy category

Let `C` be a preadditive category. Products of homological complexes are computed degreewise,
and homotopies between maps into a product can be chosen on each factor and glued
(`Homotopy.ofIsLimit`, in `TauCeti.Algebra.Homology.Homotopy`). Hence the quotient functor from
complexes to the homotopy category preserves products, and the homotopy category has all
products that `C` has. This is dual to `TauCeti.Algebra.Homology.HomotopyCategory.Coproduct`.
If `C` is abelian and products are exact in `C`, then quasi-isomorphisms in the homotopy category
are stable under products.

The derived category also has these products when they are exact in `C`, see
`TauCeti.Algebra.Homology.DerivedCategory.Product`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {J : Type w} {K : Discrete J ⥤ HomologicalComplex C c} {s : Cone K}

namespace HomotopyCategory

/-- The image in the homotopy category of a product of complexes which is computed degreewise
is a product. -/
def isLimitMapConeQuotient (hs : ∀ i, IsLimit ((HomologicalComplex.eval C c i).mapCone s)) :
    IsLimit ((quotient C c).mapCone s) where
  lift t := ((quotient C c).objObjPreimageIso t.pt).inv ≫
    (quotient C c).map ((HomologicalComplex.isLimitOfEval K s hs).lift
      (Cone.mk ((quotient C c).objPreimage t.pt) (Discrete.natTrans fun j ↦ (quotient C c).preimage
        (((quotient C c).objObjPreimageIso t.pt).hom ≫ t.π.app j))))
  fac t j := by
    rw [Functor.mapCone_π_app, Category.assoc, ← Functor.map_comp,
      (HomologicalComplex.isLimitOfEval K s hs).fac]
    simp
  uniq t m hm := by
    rw [Iso.eq_inv_comp]
    obtain ⟨m', hm'⟩ :=
      (quotient C c).map_surjective (((quotient C c).objObjPreimageIso t.pt).hom ≫ m)
    rw [← hm']
    -- two maps into the product whose components agree up to homotopy are homotopic
    refine eq_of_homotopy _ _ (Homotopy.ofIsLimit hs fun j ↦ homotopyOfEq _ _ ?_)
    rw [Functor.map_comp, Functor.map_comp, hm', Category.assoc, ← Functor.mapCone_π_app, hm j,
      Functor.mapCone_π_app, ← Functor.map_comp, (HomologicalComplex.isLimitOfEval K s hs).fac]
    simp

variable [HasLimitsOfShape (Discrete J) C]

/-- The quotient functor from complexes to the homotopy category preserves products. -/
instance : PreservesLimitsOfShape (Discrete J) (quotient C c) where
  preservesLimit {K} := preservesLimit_of_preserves_limit_cone (limit.isLimit K)
    (isLimitMapConeQuotient fun _ ↦ isLimitOfPreserves _ (limit.isLimit K))

/-- The homotopy category has the products which exist in `C`. -/
instance : HasLimitsOfShape (Discrete J) (HomotopyCategory C c) where
  has_limit G := by
    let K : Discrete J ⥤ HomologicalComplex C c := Discrete.functor fun j ↦ (G.obj ⟨j⟩).as
    have : HasLimit (K ⋙ quotient C c) :=
      ⟨⟨⟨_, isLimitOfPreserves (quotient C c) (limit.isLimit K)⟩⟩⟩
    exact hasLimit_of_iso (Discrete.natIso fun j ↦ Iso.refl _ : K ⋙ quotient C c ≅ G)

/-- If products indexed by `J` are exact in `C`, quasi-isomorphisms in the homotopy category are
stable under these products. -/
instance {C : Type u} [Category.{v} C] [Abelian C] {c : ComplexShape ι}
    [HasLimitsOfShape (Discrete J) C] [HasExactLimitsOfShape (Discrete J) C] :
    (quasiIso C c).IsStableUnderProductsOfShape J := by
  refine .mk _ _ fun X Y _ _ f hf ↦ ?_
  choose X' hX' using fun j ↦ quotient_obj_surjective (X j)
  obtain rfl : (fun j ↦ (quotient C c).obj (X' j)) = X := funext hX'
  choose Y' hY' using fun j ↦ quotient_obj_surjective (Y j)
  obtain rfl : (fun j ↦ (quotient C c).obj (Y' j)) = Y := funext hY'
  choose g hg using fun j ↦ (quotient C c).map_surjective (f j)
  obtain rfl : (fun j ↦ (quotient C c).map (g j)) = f := funext hg
  have h : quasiIso C c ((quotient C c).map (Limits.Pi.map g)) :=
    (quotient_map_mem_quasiIso_iff _).2 <|
      TauCeti.quasiIso_pi_map g fun j ↦ (quotient_map_mem_quasiIso_iff _).1 (hf j)
  refine ((quasiIso C c).arrow_mk_iso_iff (Arrow.isoMk (PreservesProduct.iso (quotient C c) X')
    (PreservesProduct.iso (quotient C c) Y') (Pi.hom_ext _ _ fun j ↦ ?_))).1 h
  simp [← Functor.map_comp]

end HomotopyCategory
