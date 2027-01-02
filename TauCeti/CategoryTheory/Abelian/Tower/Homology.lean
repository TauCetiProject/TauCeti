/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Limit
public import TauCeti.CategoryTheory.Abelian.Tower.MittagLeffler
import TauCeti.CategoryTheory.Abelian.SerreClass.Artinian

/-!
# Homology of limits of towers

Limits of towers are not exact, so the homology of the limit of a tower of complexes is not in
general the limit of the homologies. This file shows that it is when two derived limits vanish.
For a morphism `φ : F ⟶ G` of towers with `lim¹ F = 0` and `lim¹ (ker φ) = 0`, the cokernel of
`lim F ⟶ lim G` is `lim (coker φ)`: then `lim F ⟶ lim (im φ)` is an epimorphism, and
`lim¹ (im φ) = 0` as `im φ` is a quotient of `F`. Since `lim` preserves kernels, it preserves the
homology of every short complex of towers whose first morphism satisfies these two conditions.

In a replete abelian category with countable products, both conditions hold when the terms of `F`
are Artinian objects, such as finite groups or finite-dimensional vector spaces. This is the
exactness of countable inverse limits of compact terms which is used to take the limit of a tower
of Adams spectral sequences of finite type. No Artinian hypothesis is needed on the other terms.

## Main results

* `CategoryTheory.Functor.preservesColimit_parallelPair_lim`: `lim` preserves the cokernel of a
  morphism `φ : F ⟶ G` of towers with `lim¹ F = 0` and `lim¹ (ker φ) = 0`.
* `CategoryTheory.ShortComplex.preservesLeftHomologyOf_lim` and
  `CategoryTheory.ShortComplex.preservesRightHomologyOf_lim`: `lim` preserves the homology of a
  short complex of towers whose first morphism satisfies these conditions.
* `CategoryTheory.ShortComplex.preservesLimit_homologyFunctor_of_isArtinianObject`: homology of
  short complexes preserves the limit of a tower with Artinian first terms.
* `HomologicalComplex.preservesLimit_homologyFunctor_of_isArtinianObject`: homology in degree `q`
  preserves the limit of a tower of complexes with Artinian terms in the degree before `q`.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Math. 17
  (2012), 861–909, proof of Proposition 2.2.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite TauCeti

variable {C : Type*} [Category* C] [Abelian C] [HasCountableProducts C]

section Vanishing

variable [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Limits of towers preserve some cokernels.** If `φ : F ⟶ G` is a morphism of towers with
`lim¹ F = 0` and `lim¹ (ker φ) = 0`, the limit functor preserves the cokernel of `φ`. -/
theorem Functor.preservesColimit_parallelPair_lim {F G : ℕᵒᵖ ⥤ C} (φ : F ⟶ G)
    (hF : IsZero F.towerLimOne) (hK : IsZero (Limits.kernel φ).towerLimOne) :
    PreservesColimit (parallelPair φ 0) (lim : (ℕᵒᵖ ⥤ C) ⥤ C) := by
  -- the short exact sequences `0 ⟶ ker φ ⟶ F ⟶ im φ ⟶ 0` and `0 ⟶ im φ ⟶ G ⟶ coker φ ⟶ 0`
  have hS₁ : (ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ)
      (by simp [← cancel_mono (Abelian.image.ι φ)])).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _
        (isKernelOfComp _ _ (kernelIsKernel φ) _ (Abelian.image.fac φ)) }
  have hS₂ : (ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have hI : IsZero (Abelian.image φ).towerLimOne :=
    have := hS₁.epi_towerLimOneMap
    IsZero.of_epi (Functor.towerLimOneMap (Abelian.factorThruImage φ)) hF
  have hepi : Epi (Functor.towerLimMap (Abelian.factorThruImage φ)) :=
    hS₁.epi_towerLimMap_of_isZero_towerLimOne hK
  have hlim := hS₂.towerLim_shortExact_of_isZero_towerLimOne hI
  have := hlim.epi_g
  let S : ShortComplex (ℕᵒᵖ ⥤ C) := .mk φ (cokernel.π φ) (cokernel.condition φ)
  let α : S.towerLim ⟶ (ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ)
      (kernel.condition _)).towerLim :=
    { τ₁ := Functor.towerLimMap (Abelian.factorThruImage φ)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        simp [ShortComplex.towerLim, S, ← Functor.towerLimMap_comp]
      comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  have : Epi α.τ₁ := hepi
  have : IsIso α.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono α.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have hS : S.towerLim.Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 hlim.exact
  have : Epi S.towerLim.g := hlim.epi_g
  have : (Functor.towerLimFunctor C).PreservesZeroMorphisms := ⟨fun _ _ ↦ Functor.towerLimMap_zero⟩
  have : PreservesColimit (parallelPair φ 0) (Functor.towerLimFunctor C) :=
    preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel φ)
      ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hS.gIsCokernel)
  exact preservesColimit_of_natIso _ (Functor.towerLimFunctorIsoLim C)

/-- The limit functor of towers preserves the homology of a short complex of towers whose first
morphism `f` has `lim¹ X₁ = 0` and `lim¹ (ker f) = 0`. -/
theorem ShortComplex.preservesLeftHomologyOf_lim (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h₁ : IsZero S.X₁.towerLimOne) (hK : IsZero (kernel S.f).towerLimOne) :
    (lim : (ℕᵒᵖ ⥤ C) ⥤ C).PreservesLeftHomologyOf S where
  isPreservedBy h :=
    { g := inferInstance
      f' := Functor.preservesColimit_parallelPair_lim h.f' h₁ <| hK.of_iso <|
        Functor.towerLimOneMapIso <| (kernelIsoOfEq h.f'_i.symm ≪≫ kernelCompMono _ _).symm }

/-- The dual form of `ShortComplex.preservesLeftHomologyOf_lim`, for right homology data: the limit
functor of towers preserves those of a short complex of towers whose first morphism `f` has
`lim¹ X₁ = 0` and `lim¹ (ker f) = 0`. -/
theorem ShortComplex.preservesRightHomologyOf_lim (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h₁ : IsZero S.X₁.towerLimOne) (hK : IsZero (kernel S.f).towerLimOne) :
    (lim : (ℕᵒᵖ ⥤ C) ⥤ C).PreservesRightHomologyOf S where
  isPreservedBy _ :=
    { f := Functor.preservesColimit_parallelPair_lim S.f h₁ hK
      g' := inferInstance }

end Vanishing

section Artinian

variable [IsReplete C]

/-- **Homology commutes with limits of towers of short complexes with Artinian first terms.** -/
theorem ShortComplex.preservesLimit_homologyFunctor_of_isArtinianObject
    (F : ℕᵒᵖ ⥤ ShortComplex C) (hF : ∀ n : ℕ, IsArtinianObject (F.obj (Opposite.op n)).X₁) :
    PreservesLimit F (ShortComplex.homologyFunctor C) := by
  have := Functor.hasLimitsOfShape_nat_op C
  have hX : ∀ n : ℕ, IsArtinianObject
      (((functorEquivalence ℕᵒᵖ C).inverse.obj F).X₁.obj (Opposite.op n)) := hF
  have h₁ := (Functor.isMittagLefflerTower_of_isArtinianObject hX).isZero_towerLimOne
  have hK := (Functor.isMittagLefflerTower_of_isArtinianObject fun n ↦ isArtinianObject_of_mono
    ((kernel.ι ((functorEquivalence ℕᵒᵖ C).inverse.obj F).f).app
      (Opposite.op n))).isZero_towerLimOne
  have := preservesLeftHomologyOf_lim _ h₁ hK
  have := preservesRightHomologyOf_lim _ h₁ hK
  exact preservesLimit_shortComplexHomologyFunctor F

/-- **Homology commutes with limits of towers of complexes with Artinian terms.** Only the terms
in the degree before `q` have to be Artinian. -/
theorem _root_.HomologicalComplex.preservesLimit_homologyFunctor_of_isArtinianObject
    {ι : Type*} {c : ComplexShape ι} (q : ι) (F : ℕᵒᵖ ⥤ HomologicalComplex C c)
    (hF : ∀ n, IsArtinianObject ((F.obj (op n)).X (c.prev q))) :
    PreservesLimit F (HomologicalComplex.homologyFunctor C c q) := by
  have := Functor.hasLimitsOfShape_nat_op C
  have := ShortComplex.preservesLimit_homologyFunctor_of_isArtinianObject
    (F ⋙ HomologicalComplex.shortComplexFunctor C c q) hF
  exact preservesLimit_of_natIso _ (HomologicalComplex.homologyFunctorIso C c q).symm

end Artinian

end CategoryTheory
