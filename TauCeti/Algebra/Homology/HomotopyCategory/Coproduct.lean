/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Localization
public import TauCeti.Algebra.Homology.Homotopy

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.CategoryTheory.MorphismProperty.Colimits

/-!
# Coproducts in the homotopy category

Let `C` be a preadditive category. Coproducts of homological complexes are computed degreewise,
and homotopies between maps out of a coproduct can be chosen on each summand and glued
(`Homotopy.ofIsColimit`, in `TauCeti.Algebra.Homology.Homotopy`). Hence the quotient functor from
complexes to the homotopy category preserves coproducts, and the homotopy category has all
coproducts that `C` has (`HomotopyCategory.quotient` preserves colimits of every discrete shape
`Discrete J` for which `C` has colimits).

If coproducts in an abelian category are exact, homology preserves these coproducts for
any complex shape. In particular, coproducts of quasi-isomorphisms are quasi-isomorphisms.

A finite biproduct of contractible complexes is contractible
(`HomologicalComplex.nonempty_homotopy_id_zero_biproduct`), since its image in the homotopy
category is a biproduct of zero objects.

Together with K-injective resolutions, this gives coproducts in unbounded derived categories,
see `TauCeti.Algebra.Homology.DerivedCategory.Coproduct`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {J : Type w} {K : Discrete J ⥤ HomologicalComplex C c} {s : Cocone K}

namespace HomotopyCategory

/-- The image in the homotopy category of a coproduct of complexes which is computed degreewise
is a coproduct. -/
def isColimitMapCoconeQuotient (hs : IsColimit s)
    (hs' : ∀ i, IsColimit ((HomologicalComplex.eval C c i).mapCocone s)) :
    IsColimit ((quotient C c).mapCocone s) where
  desc t := (quotient C c).map (hs.desc (Cocone.mk ((quotient C c).objPreimage t.pt)
      (Discrete.natTrans fun j ↦ (quotient C c).preimage
        (t.ι.app j ≫ ((quotient C c).objObjPreimageIso t.pt).inv)))) ≫
    ((quotient C c).objObjPreimageIso t.pt).hom
  fac t j := by
    rw [Functor.mapCocone_ι_app, ← Functor.map_comp_assoc, hs.fac]
    simp
  uniq t m hm := by
    rw [← Iso.comp_inv_eq]
    obtain ⟨m', hm'⟩ :=
      (quotient C c).map_surjective (m ≫ ((quotient C c).objObjPreimageIso t.pt).inv)
    rw [← hm']
    -- two maps out of the coproduct which agree on the summands up to homotopy are homotopic
    refine eq_of_homotopy _ _ (Homotopy.ofIsColimit hs' fun j ↦ homotopyOfEq _ _ ?_)
    rw [Functor.map_comp, Functor.map_comp, hm', ← Functor.mapCocone_ι_app, reassoc_of% (hm j),
      Functor.mapCocone_ι_app, ← Functor.map_comp, hs.fac]
    simp

variable [HasColimitsOfShape (Discrete J) C]

/-- The quotient functor from complexes to the homotopy category preserves coproducts. -/
instance : PreservesColimitsOfShape (Discrete J) (quotient C c) where
  preservesColimit {K} := preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
    (isColimitMapCoconeQuotient (colimit.isColimit K)
      (fun _ ↦ isColimitOfPreserves _ (colimit.isColimit K)))

/-- The homotopy category has the coproducts which exist in `C`. -/
instance : HasColimitsOfShape (Discrete J) (HomotopyCategory C c) where
  has_colimit G := by
    let K : Discrete J ⥤ HomologicalComplex C c := Discrete.functor fun j ↦ (G.obj ⟨j⟩).as
    have : HasColimit (K ⋙ quotient C c) :=
      ⟨⟨⟨_, isColimitOfPreserves (quotient C c) (colimit.isColimit K)⟩⟩⟩
    exact hasColimit_of_iso (Discrete.natIso fun j ↦ Iso.refl _ : G ≅ K ⋙ quotient C c)

section

open MorphismProperty

variable {A : Type u} [Category.{v} A] [Abelian A] [HasColimitsOfShape (Discrete J) A]
  [HasExactColimitsOfShape (Discrete J) A]

/-- Homology on the homotopy category preserves exact coproducts. -/
instance (n : ι) : PreservesColimitsOfShape (Discrete J) (homologyFunctor A c n) := by
  have : PreservesColimitsOfShape (Discrete J) (quotient A c ⋙ homologyFunctor A c n) :=
    preservesColimitsOfShape_of_natIso (homologyFunctorFactors A c n).symm
  exact TauCeti.preservesColimitsOfShape_discrete_of_essSurj (quotient A c) _

/-- Exact coproducts preserve quasi-isomorphisms in the homotopy category. -/
instance : (quasiIso A c).IsStableUnderCoproductsOfShape J := by
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ J ?_
  intro X Y _ _ f hf n
  let H := homologyFunctor A c n
  exact ((isomorphisms A).inverseImage H).sigmaMap_mem (f := f) fun j ↦ hf j n

end

end HomotopyCategory

namespace HomologicalComplex

/-- **If coproducts in an abelian category are exact, homology preserves these coproducts for
any complex shape. In particular, coproducts of quasi-isomorphisms are quasi-isomorphisms.

A finite biproduct of contractible complexes is contractible.** -/
theorem nonempty_homotopy_id_zero_biproduct {J : Type*} [Finite J]
    (F : J → HomologicalComplex C c) [HasBiproduct F]
    (h : ∀ j, Nonempty (Homotopy (𝟙 (F j)) 0)) : Nonempty (Homotopy (𝟙 (⨁ F)) 0) := by
  have := Fintype.ofFinite J
  rw [← HomotopyCategory.isZero_quotient_obj_iff, IsZero.iff_id_eq_zero,
    ← (HomotopyCategory.quotient C c).map_id, ← biproduct.total, Functor.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Functor.map_comp, ((HomotopyCategory.isZero_quotient_obj_iff _).2 (h j)).eq_of_tgt
    ((HomotopyCategory.quotient C c).map (biproduct.π F j)) 0, zero_comp]

end HomologicalComplex
