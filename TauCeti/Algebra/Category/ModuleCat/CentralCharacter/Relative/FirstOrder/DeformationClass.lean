/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Reduction
public import TauCeti.Algebra.Category.ModuleCat.FirstOrderFamily.DerivationClass

/-!
# Extension classes of deformations under functors which preserve the reduction

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, and let `f : R ⟶ S`
be a first-order thickening of commutative `k`-algebras, with parameter `e`. For a character
`χ : Z → R` let `C(χ)` be the category of modules over `R ⊗[k] Λ` which are discrete over `Λ` and on
which `Z` acts through `χ`.

Let `E : C(χ) ⥤ C(χ')` be an exact `R`-linear functor, with an isomorphism `ρ` between the
reductions along `f` of `E M` and of `M`, natural in `M`. Then `E` carries a first-order deformation
`M` of a discrete `Λ`-module `N` to a deformation of `N`, which has a class in `Ext¹(N, N)`. This
file defines this class, and proves that it is natural in `M` and compatible with composition of
functors. If `E M` is identified with the restriction of scalars of `M` along `1 + e D`, for a
continuous derivation `D` of `Λ`, compatibly with the reductions, the class of `E M` is the sum of
those of `M` and of the self-extension of `N` given by `D`.

The transport functors of equivariant lifts along arrows which are trivial over `S` are of this
kind, see `TauCeti.RelativeEquivariantLift.transportExtClass`.

## Main definitions

* `CommAlgCat.IsFirstOrderThickening.mapDeformationClass`: the class of `E M`.

## Main results

* `TauCeti.IsFlatToFirstOrder.map_characterFiber`: `E` preserves flatness to first order.
* `CommAlgCat.IsFirstOrderThickening.mapDeformationClass_naturality`,
  `CommAlgCat.IsFirstOrderThickening.mapDeformationClass_eq_deformationClass` and
  `CommAlgCat.IsFirstOrderThickening.mapDeformationClass_comp`: naturality in the deformation, and
  compatibility with identities and composition.
* `CommAlgCat.IsFirstOrderThickening.mapDeformationClass_eq_add_extClass` and
  `CommAlgCat.IsFirstOrderThickening.mapDeformationClass_eq_add_extClass_of_firstOrderTransport`:
  the sum formula.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4: the self-extensions of modules at the critical level which are given by
  outer derivations of the completed enveloping algebra.
-/

public section

universe w' w v u

open CategoryTheory Abelian CommAlgCat TauCeti
open scoped TensorProduct ModuleCat.Algebra

section Flat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R : CommAlgCat.{u} k} {χ χ' : Subalgebra.center k Λ →ₐ[k] R}

/-- An exact `R`-linear functor between character fibers over `R` preserves flatness to first
order. -/
theorem TauCeti.IsFlatToFirstOrder.map_characterFiber {e : R} {he : e * e = 0}
    {M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory}
    (hM : IsFlatToFirstOrder he M.obj)
    (E : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{u} χ').FullSubcategory)
    [E.PreservesZeroMorphisms] [E.PreservesHomology] [E.Linear R] :
    IsFlatToFirstOrder he (E.obj M).obj :=
  (((isFlatToFirstOrder_map_iff he (relativeDiscreteCentralCharacterModules.{u} χ).ι).1
    hM).map E).map (relativeDiscreteCentralCharacterModules.{u} χ').ι

end Flat

namespace CommAlgCat.IsFirstOrderThickening

section Class

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R S : CommAlgCat.{u} k} {f : R ⟶ S} {e : R} (h : IsFirstOrderThickening f e)
  {χ χ' χ'' : Subalgebra.center k Λ →ₐ[k] R}
  (E : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory ⥤
    (relativeDiscreteCentralCharacterModules.{u} χ').FullSubcategory)
  [E.PreservesZeroMorphisms] [E.PreservesHomology] [E.Linear R]
  (ρ : E ⋙ relativeDiscreteCentralCharacterModulesInclusion χ' ⋙ discreteReduction Λ f ≅
    relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f)
  {M M' : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory}
  {N N' : (discreteModules.{u} Λ).FullSubcategory}
  [HasExt.{w'} (discreteModules.{u} Λ).FullSubcategory]

/-- **The extension class of the image of a deformation.** Let `E` be an exact `R`-linear functor
between character fibers over `R`, with an isomorphism `ρ` between the reductions of a family and of
its image. If `M` is a first-order deformation of `N`, so is `E M`. This is its class in
`Ext¹(N, N)`. -/
noncomputable def mapDeformationClass (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N) :
    Ext.{w'} N N 1 :=
  h.deformationClass (Y := (relativeDiscreteCentralCharacterModulesInclusion χ').obj (E.obj M))
    (hM.map_characterFiber E) (ρ.app M ≪≫ θ)

/-- The class of the image of a deformation `M` of `N` is the class of `E M`, as a deformation of
`N` by the isomorphism of the reductions. -/
theorem mapDeformationClass_def (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N) :
    h.mapDeformationClass E ρ hM θ = h.deformationClass
      (Y := (relativeDiscreteCentralCharacterModulesInclusion χ').obj (E.obj M))
      (hM.map_characterFiber E) (ρ.app M ≪≫ θ) :=
  (rfl)

/-- The class of the image of a deformation is natural in the deformation. -/
theorem mapDeformationClass_naturality (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (hM' : IsFlatToFirstOrder h.mul_self M'.obj)
    {θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N}
    {θ' : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M' ≅ N'}
    (φ : M ⟶ M') {α : N ⟶ N'}
    (hφ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).map φ ≫
      θ'.hom = θ.hom ≫ α) :
    (h.mapDeformationClass E ρ hM θ).comp (Ext.mk₀ α) (add_zero 1) =
      (Ext.mk₀ α).comp (h.mapDeformationClass E ρ hM' θ') (zero_add 1) := by
  refine h.deformationClass_naturality _ _
    ((relativeDiscreteCentralCharacterModulesInclusion χ').map (E.map φ)) ?_
  have hρ := ρ.hom.naturality_assoc φ θ'.hom
  rw [hφ] at hρ
  simpa using hρ

variable {E ρ} in
/-- A morphism between the images of `M` under two functors which is compatible with the
isomorphisms of the reductions identifies the classes. -/
theorem mapDeformationClass_eq_of_hom
    {E' : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{u} χ').FullSubcategory}
    [E'.PreservesZeroMorphisms] [E'.PreservesHomology] [E'.Linear R]
    {ρ' : E' ⋙ relativeDiscreteCentralCharacterModulesInclusion χ' ⋙ discreteReduction Λ f ≅
      relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f}
    (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N)
    (τ : E.obj M ⟶ E'.obj M)
    (hτ : (relativeDiscreteCentralCharacterModulesInclusion χ' ⋙ discreteReduction Λ f).map τ ≫
      ρ'.hom.app M = ρ.hom.app M) :
    h.mapDeformationClass E ρ hM θ = h.mapDeformationClass E' ρ' hM θ := by
  refine h.deformationClass_eq_of_hom _ _
    ((relativeDiscreteCentralCharacterModulesInclusion χ').map τ) ?_
  simpa using congrArg (· ≫ θ.hom) hτ

/-- If the image of `M` under an endofunctor is related to `M` by a morphism which induces the given
isomorphism of the reductions, the two deformations have the same class. -/
theorem mapDeformationClass_eq_deformationClass
    {E : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory}
    [E.PreservesZeroMorphisms] [E.PreservesHomology] [E.Linear R]
    {ρ : E ⋙ relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f ≅
      relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f}
    (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N)
    (τ : E.obj M ⟶ M)
    (hτ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).map τ =
      ρ.hom.app M) :
    h.mapDeformationClass E ρ hM θ = h.deformationClass
      (Y := (relativeDiscreteCentralCharacterModulesInclusion χ).obj M) hM θ := by
  refine h.deformationClass_eq_of_hom _ _
    ((relativeDiscreteCentralCharacterModulesInclusion χ).map τ) ?_
  simpa using congrArg (· ≫ θ.hom) hτ

variable {E ρ} in
/-- **Composition.** Let `E''` be related to the composite of `E` and `E'` at `M` by a morphism
which is compatible with the isomorphisms of the reductions. The class of `E'' M` is that of the
image under `E'` of the deformation `E M`. -/
theorem mapDeformationClass_comp
    {E' : (relativeDiscreteCentralCharacterModules.{u} χ').FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{u} χ'').FullSubcategory}
    [E'.PreservesZeroMorphisms] [E'.PreservesHomology] [E'.Linear R]
    {ρ' : E' ⋙ relativeDiscreteCentralCharacterModulesInclusion χ'' ⋙ discreteReduction Λ f ≅
      relativeDiscreteCentralCharacterModulesInclusion χ' ⋙ discreteReduction Λ f}
    {E'' : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{u} χ'').FullSubcategory}
    [E''.PreservesZeroMorphisms] [E''.PreservesHomology] [E''.Linear R]
    {ρ'' : E'' ⋙ relativeDiscreteCentralCharacterModulesInclusion χ'' ⋙ discreteReduction Λ f ≅
      relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f}
    (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N)
    (τ : E'.obj (E.obj M) ⟶ E''.obj M)
    (hτ : (relativeDiscreteCentralCharacterModulesInclusion χ'' ⋙ discreteReduction Λ f).map τ ≫
      ρ''.hom.app M = ρ'.hom.app (E.obj M) ≫ ρ.hom.app M) :
    h.mapDeformationClass E'' ρ'' hM θ =
      h.mapDeformationClass E' ρ' (hM.map_characterFiber E) (ρ.app M ≪≫ θ) := by
  refine (h.deformationClass_eq_of_hom _ _
    ((relativeDiscreteCentralCharacterModulesInclusion χ'').map τ) ?_).symm
  simpa using congrArg (· ≫ θ.hom) hτ

end Class

section Derivation

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  [SeparatelyContinuousAdd Λ]
  {R S : CommAlgCat.{max v u} k} {f : R ⟶ S} {e : R} (h : IsFirstOrderThickening f e)
  {χ χ' : Subalgebra.center k Λ →ₐ[k] R}
  {E : (relativeDiscreteCentralCharacterModules.{max v u} χ).FullSubcategory ⥤
    (relativeDiscreteCentralCharacterModules.{max v u} χ').FullSubcategory}
  [E.PreservesZeroMorphisms] [E.PreservesHomology] [E.Linear R]
  {ρ : E ⋙ relativeDiscreteCentralCharacterModulesInclusion χ' ⋙ discreteReduction Λ f ≅
    relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f}
  {M : (relativeDiscreteCentralCharacterModules.{max v u} χ).FullSubcategory}
  {N : (discreteModules.{max v u} Λ).FullSubcategory}
  {D : derivationLieAlgebra k Λ} (hD : Continuous (D : Module.End k Λ))

/-- **The sum formula.** Let `M` be a first-order deformation of `N`, and let `i` be a morphism from
the restriction of `M` along `1 + e D` to `E M`, which induces the identity of the reduction of `M`.
Then the class of `E M` is the sum of the class of `M` and of the class of the self-extension of `N`
given by `D`. -/
theorem mapDeformationClass_eq_add_extClass (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N)
    (i : (discreteFirstOrderRestriction h.mul_self hD).obj
        ((relativeDiscreteCentralCharacterModulesInclusion χ).obj M) ⟶
      (relativeDiscreteCentralCharacterModulesInclusion χ').obj (E.obj M))
    (hi : (discreteReductionRestrictionIso h.mul_self h.map_eq_zero hD).hom.app
          ((relativeDiscreteCentralCharacterModulesInclusion χ).obj M) ≫
        (discreteReduction Λ f).map i ≫ ρ.hom.app M = 𝟙 _) :
    h.mapDeformationClass E ρ hM θ =
      h.deformationClass (Y := (relativeDiscreteCentralCharacterModulesInclusion χ).obj M) hM θ +
        DerivationExtension.extClass.{v, u} hD N := by
  refine h.deformationClass_eq_add_extClass hD hM _ i ?_
  simpa using congrArg (· ≫ θ.hom) hi

/-- **The sum formula, for a comparison with first-order transport.** Let `D` carry the character
`χ` to `χ'`, and let `j` be a morphism to `E M` from the transport of `M` along `D`, between the
character fibers. If `j` is compatible with the identifications of the reductions of both with that
of `M`, the class of `E M` is the sum of the class of `M` and of the class of the self-extension of
`N` given by `D`. -/
theorem mapDeformationClass_eq_add_extClass_of_firstOrderTransport
    (hM : IsFlatToFirstOrder h.mul_self M.obj)
    (θ : (relativeDiscreteCentralCharacterModulesInclusion χ ⋙ discreteReduction Λ f).obj M ≅ N)
    (hχ : (derivationLieAlgebra.restrictCenter k Λ D).firstOrderCharacter e h.mul_self χ = χ')
    (j : (derivationLieAlgebra.firstOrderTransport.{max v u} e h.mul_self hD hχ).functor.obj M ⟶
      E.obj M)
    (hj : (relativeDiscreteCentralCharacterModulesInclusion χ' ⋙ discreteReduction Λ f).map j ≫
        ρ.hom.app M =
      (derivationLieAlgebra.firstOrderTransportReductionIso h.mul_self h.map_eq_zero hD
        hχ).hom.app M) :
    h.mapDeformationClass E ρ hM θ =
      h.deformationClass (Y := (relativeDiscreteCentralCharacterModulesInclusion χ).obj M) hM θ +
        DerivationExtension.extClass.{v, u} hD N := by
  let σ := derivationLieAlgebra.firstOrderTransportReductionIso h.mul_self h.map_eq_zero hD hχ
  -- First-order transport followed by the inclusion of the character fiber is the inclusion
  -- followed by `discreteFirstOrderRestriction`, by definition.
  refine h.mapDeformationClass_eq_add_extClass hD hM θ
    ((relativeDiscreteCentralCharacterModulesInclusion χ').map j) ?_
  -- `σ.inv` is `discreteReductionRestrictionIso`.
  rw [← derivationLieAlgebra.firstOrderTransportReductionIso_inv_app h.mul_self h.map_eq_zero hD hχ
    M]
  exact (congrArg (σ.inv.app M ≫ ·) hj).trans (σ.inv_hom_id_app M)

end Derivation

end CommAlgCat.IsFirstOrderThickening
