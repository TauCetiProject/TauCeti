/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

/-!
# Pullback of the cohomology of an ideal sheaf to its closed subscheme

Let `I` be an ideal sheaf on a scheme `X` and `f : Y ⟶ X` a morphism that factors through `V(I)`,
that is, `I ≤ ker f`. Then the image in `Hⁿ(X, 𝒪_X)` of a class in `Hⁿ(X, I)` pulls back to zero
along `f`
(`AlgebraicGeometry.Scheme.IdealSheafData.cohomologyPullback_cohomologyMap_sheafι_eq_zero`): the
inclusion `I ⟶ 𝒪_X` pulls back through the ideal sheaf `I.comap f`, which is zero.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The image in `Hⁿ(X, 𝒪)` of a class in `Hⁿ(X, I)` pulls back to zero along every morphism that
factors through `V(I)`. -/
theorem cohomologyPullback_cohomologyMap_sheafι_eq_zero {Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : I ≤ f.ker) (n : ℕ) (c : Cohomology I.sheaf n) :
    f.cohomologyPullback _ n (cohomologyMap I.sheafι n c) = 0 := by
  have hz : Limits.IsZero (I.comap f).sheaf := (le_ker_iff_comap_eq_bot I f).1 hf ▸ isZero_sheaf_bot
  have := subsingleton_cohomology_of_isZero hz n
  have h : (Scheme.Modules.pullback f).map I.sheafι =
      I.pullbackSheafHom f ≫ (I.comap f).sheafι ≫ (Scheme.Modules.pullbackObjUnitIso f).inv := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Iso.eq_comp_inv _).2 (I.pullbackSheafHom_sheafι f).symm
  refine (f.cohomologyPullback_cohomologyMap I.sheafι n c).trans ?_
  rw [h, cohomologyMap_eq, Functor.map_comp]
  refine (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).trans ?_
  refine (congrArg _ ((cohomologyMap_eq (I.pullbackSheafHom f) n ▸
    Subsingleton.elim (cohomologyMap (I.pullbackSheafHom f) n _) 0 :))).trans ?_
  exact map_zero _

end AlgebraicGeometry.Scheme.IdealSheafData
