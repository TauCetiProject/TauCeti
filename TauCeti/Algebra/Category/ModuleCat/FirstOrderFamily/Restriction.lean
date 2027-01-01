/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Basic
public import TauCeti.CategoryTheory.Linear.FlatToFirstOrder
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.BaseChange

/-!
# Restriction of a first-order family along the flow of a derivation

Let `D` be a derivation of a `k`-algebra `Λ`, and let `e` be an element of a commutative `k`-algebra
`R` with `e * e = 0`. Then `1 + e D` is an automorphism of the `R`-algebra `R ⊗[k] Λ`, and
restriction of scalars along it is a functor on the families `Y` of `Λ`-modules over `R`. The
restricted family has the same elements and the same action of `R`, but `l` in `Λ` acts by
`(1 ⊗ l) + e (1 ⊗ D l)`.

Restriction preserves and reflects flatness to first order. If `f : R ⟶ S` is a morphism with
`f e = 0`, for example a first-order thickening with parameter `e`, then `1 + e D` becomes the
identity over `S`, so the restricted family has the same reduction `S ⊗[R] Y` as `Y`, by
`s ⊗ y ↦ s ⊗ y`. This is the compatibility of restriction with base change along `f`, where the
parameter `e` becomes zero. For a topological algebra `Λ` and a continuous derivation `D`,
restriction preserves the families which are discrete over `Λ`.

On the families with a prescribed central character, restriction is the equivalence
`TauCeti.derivationLieAlgebra.firstOrderTransport`, which moves the character
(`CommAlgCat.firstOrderTransport_functor_obj_obj_eq_firstOrderRestriction`).

For the constant family over the dual numbers of `k`, the underlying `Λ`-module of the restriction
is described in `TauCeti.Algebra.Category.ModuleCat.DerivationExtension.FirstOrder`. Constant
families over other bases are treated in
`TauCeti.Algebra.Category.ModuleCat.DerivationExtension.ConstantFamily.Basic`.

## Main definitions

* `CommAlgCat.firstOrderRestriction he D`: restriction along `1 + e D`, and
  `CommAlgCat.discreteFirstOrderRestriction he hD`: the same for families which are discrete over
  `Λ`.
* `CommAlgCat.toFirstOrderRestriction he D`: the identity map from `Y` to its restriction.
* `CommAlgCat.reductionRestrictionIso he hfe D` and
  `CommAlgCat.discreteReductionRestrictionIso he hfe hD`: the isomorphism of the reductions.

## Main results

* `CommAlgCat.isFlatToFirstOrder_firstOrderRestriction_iff`: flatness to first order of the
  restriction.
* `CommAlgCat.reductionRestrictionIso_hom_app_hom_tmul` and
  `CommAlgCat.reductionRestrictionIso_inv_app_hom_tmul`: the isomorphism of the reductions is the
  identity on tensors.
* `CommAlgCat.firstOrderTransport_functor_obj_obj_eq_firstOrderRestriction` and
  `CommAlgCat.firstOrderTransport_functor_map_hom_eq_firstOrderRestriction`: transport of strict
  character fibers is this restriction.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), for the infinitesimal
  deformation of modules by outer derivations.
-/

public section

universe w v u

open CategoryTheory Limits Abelian TauCeti
open scoped TensorProduct ModuleCat.Algebra

namespace CommAlgCat

section Restriction

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] {R : CommAlgCat.{u} k}
  {e : R} (he : e * e = 0) (D : derivationLieAlgebra k Λ)

/-- Restriction of modules over `R ⊗[k] Λ` along the automorphism `1 + e D`, for a derivation `D` of
`Λ` and an element `e` of `R` with `e * e = 0`. -/
-- The body is exposed because the comparison of maps with those of
-- `derivationLieAlgebra.firstOrderTransport` is only type-correct once the functor unfolds.
@[expose] noncomputable def firstOrderRestriction :
    ModuleCat.{u} (R ⊗[k] Λ) ⥤ ModuleCat.{u} (R ⊗[k] Λ) :=
  ModuleCat.restrictScalars (derivationLieAlgebra.firstOrderAlgEquiv e he
    (derivationLieAlgebra.baseChange R D)).toRingHom

/-- Restriction along `1 + e D` is restriction of scalars along
`TauCeti.derivationLieAlgebra.firstOrderAlgEquiv`. -/
theorem firstOrderRestriction_def :
    firstOrderRestriction (R := R) he D =
      ModuleCat.restrictScalars (derivationLieAlgebra.firstOrderAlgEquiv e he
        (derivationLieAlgebra.baseChange R D)).toRingHom :=
  rfl

/-- The identity map from `Y` to its restriction along `1 + e D`, as an additive equivalence. -/
def toFirstOrderRestriction {Y : ModuleCat.{u} (R ⊗[k] Λ)} :
    Y ≃+ (firstOrderRestriction he D).obj Y := AddEquiv.refl Y

/-- The map from `Y` to its restriction is the identity on elements. In this statement, the
restriction is unfolded to a module with the same elements as `Y`. -/
theorem toFirstOrderRestriction_apply {Y : ModuleCat.{u} (R ⊗[k] Λ)} (y : Y) :
    toFirstOrderRestriction he D y = y :=
  (rfl)

variable {he D}

/-- An element `x` of `R ⊗[k] Λ` acts on the restriction as its image under `1 + e D` acts on the
original module. -/
theorem toFirstOrderRestriction_firstOrderAlgEquiv_smul {Y : ModuleCat.{u} (R ⊗[k] Λ)}
    (x : R ⊗[k] Λ) (y : Y) :
    toFirstOrderRestriction he D (derivationLieAlgebra.firstOrderAlgEquiv e he
      (derivationLieAlgebra.baseChange R D) x • y) = x • toFirstOrderRestriction he D y :=
  -- `toFirstOrderRestriction` is the identity on elements, which is the identification used in the
  -- statement of `ModuleCat.restrictScalars.smul_def'`.
  (ModuleCat.restrictScalars.smul_def' (derivationLieAlgebra.firstOrderAlgEquiv e he
    (derivationLieAlgebra.baseChange R D)).toRingHom x y).symm

/-- An element `l` of `Λ` acts on the restriction by `(1 ⊗ l) + e (1 ⊗ D l)`. -/
@[simp]
theorem one_tmul_smul_toFirstOrderRestriction {Y : ModuleCat.{u} (R ⊗[k] Λ)} (l : Λ) (y : Y) :
    ((1 : R) ⊗ₜ[k] l) • toFirstOrderRestriction he D y =
      toFirstOrderRestriction he D (((1 : R) ⊗ₜ[k] l) • y +
        e • ((1 : R) ⊗ₜ[k] (D : Module.End k Λ) l) • y) := by
  rw [← toFirstOrderRestriction_firstOrderAlgEquiv_smul,
    derivationLieAlgebra.firstOrderAlgEquiv_apply, derivationLieAlgebra.baseChange_tmul, add_smul,
    smul_assoc]

/-- The action of `R` on the restriction is the original one. -/
@[simp]
theorem smul_toFirstOrderRestriction {Y : ModuleCat.{u} (R ⊗[k] Λ)} (r : R) (y : Y) :
    r • toFirstOrderRestriction he D y = toFirstOrderRestriction he D (r • y) := by
  rw [← algebraMap_smul (R ⊗[k] Λ) r (toFirstOrderRestriction he D y),
    ← toFirstOrderRestriction_firstOrderAlgEquiv_smul, AlgEquiv.commutes, algebraMap_smul]

/-- Restriction does not change the underlying maps. -/
@[simp]
theorem firstOrderRestriction_map_hom_toFirstOrderRestriction {Y Z : ModuleCat.{u} (R ⊗[k] Λ)}
    (φ : Y ⟶ Z) (y : Y) :
    ((firstOrderRestriction he D).map φ).hom (toFirstOrderRestriction he D y) =
      toFirstOrderRestriction he D (φ.hom y) :=
  ModuleCat.restrictScalars.map_apply _ φ y

/-- Restriction along `1 + e D` preserves and reflects flatness to first order along `e`. -/
@[simp]
theorem isFlatToFirstOrder_firstOrderRestriction_iff {Y : ModuleCat.{u} (R ⊗[k] Λ)} :
    IsFlatToFirstOrder he ((firstOrderRestriction he D).obj Y) ↔ IsFlatToFirstOrder he Y := by
  simp only [isFlatToFirstOrder_moduleCat_iff, (toFirstOrderRestriction he D).surjective.forall,
    (toFirstOrderRestriction he D).surjective.exists, smul_toFirstOrderRestriction,
    EmbeddingLike.map_eq_zero_iff, EmbeddingLike.apply_eq_iff_eq]

end Restriction

section Reduction

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] {R S : CommAlgCat.{u} k}
  {f : R ⟶ S} {e : R} (he : e * e = 0) (hfe : f.hom e = 0) (D : derivationLieAlgebra k Λ)

/-- Restriction along `1 + 0 D` does not change the underlying `Λ`-module. -/
private noncomputable def forgetFirstOrderRestrictionIso (h₀ : (0 : S) * 0 = 0) :
    forgetCoefficients Λ S ≅ firstOrderRestriction h₀ D ⋙ forgetCoefficients Λ S :=
  ModuleCat.restrictScalarsComp' _ _ _ (RingHom.ext fun l ↦ by simp)

/-- If `f e = 0`, a family and its restriction along `1 + e D` have the same base change along `f`
as `Λ`-modules, by `s ⊗ y ↦ s ⊗ y`, naturally in the family. -/
noncomputable def reductionRestrictionIso :
    moduleCatBaseChange Λ f ⋙ forgetCoefficients Λ S ≅
      firstOrderRestriction he D ⋙ moduleCatBaseChange Λ f ⋙ forgetCoefficients Λ S :=
  Functor.isoWhiskerLeft (moduleCatBaseChange Λ f)
      (forgetFirstOrderRestrictionIso D (mul_zero 0)) ≪≫
    Functor.isoWhiskerRight (moduleCatBaseChangeCompFirstOrder f he hfe
      (derivationLieAlgebra.map_baseChange_apply f.hom D)) (forgetCoefficients Λ S)

/-- The inverse of the isomorphism of the reductions sends `s ⊗ y` to `s ⊗ y`.

Not a simp lemma: `simp` first rewrites the objects `(F ⋙ G).obj Y` in the types of the linear maps
to `G.obj (F.obj Y)`, after which the left-hand side no longer matches. -/
theorem reductionRestrictionIso_inv_app_hom_tmul (Y : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (y : Y) :
    ((reductionRestrictionIso he hfe D).inv.app Y).hom
        (moduleCatBaseChangeTmul Λ f s (toFirstOrderRestriction he D y)) =
      moduleCatBaseChangeTmul Λ f s y :=
  -- The component is that of `moduleCatBaseChangeCompFirstOrder` followed by that of
  -- `forgetFirstOrderRestrictionIso`, which is the identity on elements by
  -- `ModuleCat.restrictScalarsComp'App_inv_apply`. The composite cannot be rewritten: its middle
  -- object is a `firstOrderRestriction` for one map and a `ModuleCat.restrictScalars` for the
  -- other.
  moduleCatBaseChangeCompFirstOrder_inv_app_hom_tmul f he hfe
    (derivationLieAlgebra.map_baseChange_apply f.hom D) Y s y

/-- The isomorphism of the reductions sends `s ⊗ y` to `s ⊗ y`.

Not a simp lemma, for the same reason as `reductionRestrictionIso_inv_app_hom_tmul`. -/
theorem reductionRestrictionIso_hom_app_hom_tmul (Y : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (y : Y) :
    ((reductionRestrictionIso he hfe D).hom.app Y).hom (moduleCatBaseChangeTmul Λ f s y) =
      moduleCatBaseChangeTmul Λ f s (toFirstOrderRestriction he D y) :=
  -- As above, with `ModuleCat.restrictScalarsComp'App_hom_apply`.
  moduleCatBaseChangeCompFirstOrder_hom_app_hom_tmul f he hfe
    (derivationLieAlgebra.map_baseChange_apply f.hom D) Y s y

end Reduction

section Discrete

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {D : derivationLieAlgebra k Λ}

/-- `CommAlgCat.firstOrderRestriction` for families which are discrete over `Λ` and a continuous
derivation `D`. -/
-- The body is exposed because `discreteFirstOrderRestriction_map_hom` and the lemmas on
-- `discreteReductionRestrictionIso` are only type-correct once the functor unfolds.
@[expose] noncomputable def discreteFirstOrderRestriction {R : CommAlgCat.{u} k}
    {e : R} (he : e * e = 0) (hD : Continuous (D : Module.End k Λ)) :
    (relativeDiscreteModules.{u} k Λ R).FullSubcategory ⥤
      (relativeDiscreteModules.{u} k Λ R).FullSubcategory :=
  (relativeDiscreteModules k Λ R).lift
    ((relativeDiscreteModules k Λ R).ι ⋙ firstOrderRestriction he D)
    fun Y ↦ (derivationLieAlgebra.relativeDiscreteModules_restrictScalars_firstOrderAlgEquiv_iff
      e he hD Y.obj).2 Y.property

/-- The module underlying `discreteFirstOrderRestriction` is the restriction along `1 + e D`. -/
@[simp]
theorem discreteFirstOrderRestriction_obj_obj {R : CommAlgCat.{u} k} {e : R} (he : e * e = 0)
    (hD : Continuous (D : Module.End k Λ))
    (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory) :
    ((discreteFirstOrderRestriction he hD).obj Y).obj = (firstOrderRestriction he D).obj Y.obj :=
  rfl

/-- The map underlying `discreteFirstOrderRestriction` is the restriction along `1 + e D`. -/
@[simp]
theorem discreteFirstOrderRestriction_map_hom {R : CommAlgCat.{u} k} {e : R} (he : e * e = 0)
    (hD : Continuous (D : Module.End k Λ))
    {Y Z : (relativeDiscreteModules.{u} k Λ R).FullSubcategory} (φ : Y ⟶ Z) :
    ((discreteFirstOrderRestriction he hD).map φ).hom = (firstOrderRestriction he D).map φ.hom :=
  rfl

section Transport

variable {R : CommAlgCat.{u} k} {e : R} (he : e * e = 0) (hD : Continuous (D : Module.End k Λ))
  {χ χ' : Subalgebra.center k Λ →ₐ[k] R}
  (h : (derivationLieAlgebra.restrictCenter k Λ D).firstOrderCharacter e he χ = χ')

-- Not simp lemmas: `simp` rewrites the transport to a restriction of scalars.
/-- The module underlying the transport of `M` between strict character fibers is the restriction of
`M` along `1 + e D`. -/
theorem firstOrderTransport_functor_obj_obj_eq_firstOrderRestriction
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    ((derivationLieAlgebra.firstOrderTransport e he hD h).functor.obj M).obj =
      (firstOrderRestriction he D).obj M.obj := by
  rw [derivationLieAlgebra.firstOrderTransport_functor_obj_obj, firstOrderRestriction_def]

/-- The map underlying the transport of `φ` between strict character fibers is the restriction of
`φ` along `1 + e D`. -/
theorem firstOrderTransport_functor_map_hom_eq_firstOrderRestriction
    {M N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory} (φ : M ⟶ N) :
    ((derivationLieAlgebra.firstOrderTransport e he hD h).functor.map φ).hom =
      (firstOrderRestriction he D).map φ.hom :=
  derivationLieAlgebra.firstOrderTransport_functor_map_hom e he hD h φ

end Transport

variable {R S : CommAlgCat.{u} k} {f : R ⟶ S} {e : R} (he : e * e = 0) (hfe : f.hom e = 0)

/-- `CommAlgCat.reductionRestrictionIso` as an isomorphism of discrete `Λ`-modules. -/
noncomputable def discreteReductionRestrictionIso (hD : Continuous (D : Module.End k Λ)) :
    discreteReduction Λ f ≅ discreteFirstOrderRestriction he hD ⋙ discreteReduction Λ f :=
  ((discreteModules.{u} Λ).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteModules k Λ R).ι (reductionRestrictionIso he hfe D))

/-- The isomorphism of the reductions in discrete modules is that of all modules. -/
@[simp]
theorem discreteReductionRestrictionIso_hom_app_hom (hD : Continuous (D : Module.End k Λ))
    (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory) :
    ((discreteReductionRestrictionIso he hfe hD).hom.app Y).hom =
      (reductionRestrictionIso he hfe D).hom.app Y.obj :=
  (rfl)

/-- The inverse isomorphism of the reductions in discrete modules is that of all modules. -/
@[simp]
theorem discreteReductionRestrictionIso_inv_app_hom (hD : Continuous (D : Module.End k Λ))
    (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory) :
    ((discreteReductionRestrictionIso he hfe hD).inv.app Y).hom =
      (reductionRestrictionIso he hfe D).inv.app Y.obj :=
  (rfl)

/-- The isomorphism of the reductions in discrete modules has the values of that of all modules. -/
theorem discreteReductionRestrictionIso_hom_app_hom_hom_apply
    (hD : Continuous (D : Module.End k Λ)) (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory)
    (n : (moduleCatBaseChange Λ f).obj Y.obj) :
    ((discreteReductionRestrictionIso he hfe hD).hom.app Y).hom.hom n =
      ((reductionRestrictionIso he hfe D).hom.app Y.obj).hom n :=
  congrArg (fun g ↦ g.hom n) (discreteReductionRestrictionIso_hom_app_hom he hfe hD Y)

/-- The inverse isomorphism of the reductions in discrete modules has the values of that of all
modules. -/
theorem discreteReductionRestrictionIso_inv_app_hom_hom_apply
    (hD : Continuous (D : Module.End k Λ)) (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory)
    (n : (moduleCatBaseChange Λ f).obj ((firstOrderRestriction he D).obj Y.obj)) :
    ((discreteReductionRestrictionIso he hfe hD).inv.app Y).hom.hom n =
      ((reductionRestrictionIso he hfe D).inv.app Y.obj).hom n :=
  congrArg (fun g ↦ g.hom n) (discreteReductionRestrictionIso_inv_app_hom he hfe hD Y)

end Discrete

end CommAlgCat
