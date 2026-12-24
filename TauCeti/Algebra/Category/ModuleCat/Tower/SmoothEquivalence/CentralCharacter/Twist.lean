/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Action
public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence.CentralCharacter.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence.Twist

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Twisting smooth modules with a central character of the completion

Let `A` be an algebra over a commutative ring `R` with a decreasing family of left ideals `Jₙ`
satisfying the right-shift estimate, `Â = lim A ⧸ Jₙ` its completion, `ι : A → Â` the canonical map,
and `χ` a character of the center of `Â`. Smooth `A`-modules on which the center of `Â` acts through
`χ` are the discrete `Â`-modules with strict central character `χ`
(`TauCeti.ModuleTower.smoothCentralCharacterModulesEquivalence`). This file proves that the twists
of the two categories correspond, so the categories of modules with a fixed central character and
their twists may be computed in either presentation.

* **One isomorphism of the completions.** Let `B` be another `R`-algebra with such a family of left
  ideals `Iₙ`, let `f : B → A` be a homomorphism of algebras, and let `β : Â ≃ B̂` be an isomorphism
  of algebras with `β⁻¹ ∘ ι = ι ∘ f` and `β⁻¹` continuous. For instance `f` is the inverse of an
  isomorphism `A ≃ B` compatible with `β`. Restriction of scalars along `f` carries the smooth
  `A`-modules with central character `χ` to the smooth `B`-modules with central character `χ ∘ β⁻¹`
  (`TauCeti.ModuleTower.smoothCentralCharacterTwist`). It corresponds to the twist
  `TauCeti.discreteCentralCharacterTwist` of discrete modules over the completions, in both
  directions, by isomorphisms with identity components
  (`TauCeti.ModuleTower.smoothCentralCharacterTwistFunctorIso`,
  `TauCeti.ModuleTower.smoothCentralCharacterTwistInverseIso`). These restrict to the character
  fibers the isomorphisms `TauCeti.ModuleTower.smoothModulesToDiscreteRestrictScalarsIso` and
  `TauCeti.ModuleTower.discreteModulesToSmoothRestrictScalarsIso` for all smooth modules. The twist
  is `R`-linear and preserves finite limits, finite colimits and direct sums.
* **An action preserving the character.** If a monoid `H` acts on `A` and `Â` by compatible
  automorphisms, with continuous inverses on `Â`, and preserves `χ`, for instance because it fixes
  the center of `Â` pointwise (`Subalgebra.comp_centerCongr_symm_of_forall_apply_eq`), then it acts
  coherently on the smooth modules with central character `χ`
  (`TauCeti.ModuleTower.smoothCentralCharacterMonoidalLeftAction`), and the equivalence is
  equivariant for this action and `MonoidHom.discreteCentralCharacterMonoidalLeftAction`, in both
  directions, with identity lineators
  (`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceFunctor`,
  `TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceInverse`). Its unit and
  counit are equivariant too
  (`TauCeti.ModuleTower.isLeftLinear_smoothCentralCharacterModulesEquivalence_unit`,
  `TauCeti.ModuleTower.isLeftLinear_smoothCentralCharacterModulesEquivalence_counit`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §1.3.4–1.3.6, for the twisting actions of
  groups of automorphisms on categories of smooth modules and their subcategories with a fixed
  central character, and §10.1, for these subcategories at the critical level.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

universe w u

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] {J : ℕ → Submodule A A}
  {hJ : Antitone J} (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
  (χ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    Subalgebra.center R (quotients J hJ).lim →ₐ[R] R)

/-! ### The twist by one isomorphism of the completions -/

section Twist

variable {B : Type*} [Ring B] [Algebra R B] {I : ℕ → Submodule B B} {hI : Antitone I}
  (hIr : ∀ (b : B) (n : ℕ), ∃ m, ∀ c ∈ I m, c * b ∈ I n)
  (f : B →ₐ[R] A)
  (β : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    (quotients J hJ).lim ≃ₐ[R] (quotients I hI).lim)
  (hfβ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    ∀ y, β.symm (toLimQuotients I hI y) = toLimQuotients J hJ (f y))
  (hβ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    Continuous β.symm)

include hfβ hβ in
/-- **Twisting a smooth module moves its central character.** Let `f : B → A` be a homomorphism
and `β : Â ≃ B̂` an isomorphism of algebras with `β⁻¹ ∘ ι = ι ∘ f` and `β⁻¹` continuous. If the
center of `Â` acts on a smooth `A`-module through `χ`, then the center of `B̂` acts on the
restriction of scalars along `f` through `χ ∘ β⁻¹`. -/
theorem smoothCentralCharacterModules_restrictScalars {M : ModuleCat.{w} A}
    (hM : smoothCentralCharacterModules hJr χ M) :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    smoothCentralCharacterModules hIr (χ.comp (Subalgebra.centerCongr β.symm).toAlgHom)
      ((ModuleCat.restrictScalars f.toRingHom).obj M) := by
  let := limRing (hJ := hJ) hJr; let := limAlgebra (hJ := hJ) hJr R
  let := limRing (hJ := hI) hIr; let := limAlgebra (hJ := hI) hIr R
  obtain ⟨hM, hz⟩ := (smoothCentralCharacterModules_iff hJr χ).1 hM
  have hM' := smoothModules_restrictScalars f.toRingHom
    (exists_le_comap_of_continuous hβ hfβ) hM
  refine (smoothCentralCharacterModules_iff hIr _).2 ⟨hM', fun z m ↦ ?_⟩
  refine (limSmul_restrictScalars (f := f.toRingHom) hβ hfβ hM hM' z m).trans ?_
  -- `β⁻¹ z` is central in `Â`, so it acts on `M` by `χ (β⁻¹ z)`, and `f` is `R`-linear.
  -- Restriction of scalars has by definition the same carrier as `M`; the annotation
  -- `show M from m` selects the action of `A` on it rather than the restricted action of `B`.
  rw [ModuleCat.restrictScalars.smul_def, AlgHom.comp_apply]
  exact (congrArg (limSmul hM · m) (Subalgebra.centerCongr_symm_apply_coe β z)).symm.trans <|
    (hz (Subalgebra.centerCongr β.symm z) m).trans
      (congrArg (· • (show M from m)) (f.commutes _).symm)

/-- **The twist of smooth modules with a central character.** For a homomorphism
`f : B → A` and an isomorphism `β : Â ≃ B̂` of algebras with `β⁻¹ ∘ ι = ι ∘ f` and `β⁻¹` continuous,
restriction of scalars along `f` carries the smooth `A`-modules with central character `χ` to the
smooth `B`-modules with central character `χ ∘ β⁻¹`. -/
-- Exposed so that the underlying restricted module is available in the types of the component
-- formulas, as for `discreteCentralCharacterTwist`.
@[expose]
def smoothCentralCharacterTwist :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory ⥤
      (smoothCentralCharacterModules.{w} hIr
        (χ.comp (Subalgebra.centerCongr β.symm).toAlgHom)).FullSubcategory :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  (smoothCentralCharacterModules hIr _).lift
    ((smoothCentralCharacterModules hJr χ).ι ⋙ ModuleCat.restrictScalars f.toRingHom)
    fun M ↦ smoothCentralCharacterModules_restrictScalars hJr χ hIr f β hfβ hβ M.property

/-- The underlying module of a twist is the restriction of scalars along `f`. -/
@[simp]
theorem smoothCentralCharacterTwist_obj_obj
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) :
    ((smoothCentralCharacterTwist hJr χ hIr f β hfβ hβ).obj M).obj =
      (ModuleCat.restrictScalars f.toRingHom).obj M.obj :=
  rfl

/-- Twisting does not change the underlying maps of modules. -/
@[simp]
theorem smoothCentralCharacterTwist_map_hom
    {M N : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory} (φ : M ⟶ N) :
    ((smoothCentralCharacterTwist hJr χ hIr f β hfβ hβ).map φ).hom =
      (ModuleCat.restrictScalars f.toRingHom).map φ.hom :=
  rfl

/-- The inclusion of a twisted fiber is restriction of scalars after the inclusion of the
fiber. -/
@[simp]
theorem smoothCentralCharacterTwist_comp_ι :
    smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ ⋙
        (smoothCentralCharacterModules hIr _).ι =
      (smoothCentralCharacterModules hJr χ).ι ⋙ ModuleCat.restrictScalars f.toRingHom :=
  rfl

/-- Twisting smooth modules with a central character is additive. -/
instance additive_smoothCentralCharacterTwist :
    (smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ).Additive :=
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

open ModuleCat.Algebra in
/-- Twisting smooth modules with a central character is linear over the coefficient ring. -/
instance linear_smoothCentralCharacterTwist :
    (smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ).Linear R :=
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  inferInstanceAs ((ObjectProperty.lift _ _ _).Linear R)

/-- Twisting smooth modules with a central character preserves finite limits, in particular
kernels. -/
instance preservesFiniteLimits_smoothCentralCharacterTwist :
    PreservesFiniteLimits (smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ) where
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  preservesFiniteLimits _ _ _ :=
    inferInstanceAs (PreservesLimitsOfShape _ (ObjectProperty.lift _ _ _))

/-- Twisting smooth modules with a central character preserves the colimits of every shape which
exist for abelian groups, in particular direct sums. -/
instance preservesColimitsOfShape_smoothCentralCharacterTwist (K : Type*) [Category* K]
    [HasColimitsOfShape K AddCommGrpCat.{w}] :
    PreservesColimitsOfShape K (smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ) :=
  -- The twist is defined as `ObjectProperty.lift` of restriction of scalars.
  inferInstanceAs (PreservesColimitsOfShape K (ObjectProperty.lift _ _ _))

/-- Twisting smooth modules with a central character preserves finite colimits, in particular
cokernels. -/
instance preservesFiniteColimits_smoothCentralCharacterTwist :
    PreservesFiniteColimits (smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ) where
  preservesFiniteColimits _ _ _ := inferInstance

/-- **Twisting commutes with extension to the completion**: extending to `B̂` a smooth module
twisted by `f` is twisting its extension to `Â` by `β`. The components are identity maps
(`TauCeti.ModuleTower.smoothCentralCharacterTwistFunctorIso_hom_app_hom_apply`). -/
def smoothCentralCharacterTwistFunctorIso :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    smoothCentralCharacterTwist.{w} hJr χ hIr f β hfβ hβ ⋙
        (smoothCentralCharacterModulesEquivalence hIr _).functor ≅
      (smoothCentralCharacterModulesEquivalence hJr χ).functor ⋙
        discreteCentralCharacterTwist χ β hβ :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  -- By definition, the two functors are those of
  -- `TauCeti.ModuleTower.smoothModulesToDiscreteRestrictScalarsIso` on the character fibers.
  Functor.fullyFaithfulCancelRight
    (ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules _))
    (Functor.isoWhiskerLeft
      (ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ))
      (smoothModulesToDiscreteRestrictScalarsIso hJr hIr f.toRingHom β.symm.toRingHom hβ hfβ))

/-- **Twisting commutes with restriction from the completion**: restricting to `B` a discrete
`Â`-module twisted by `β` is twisting its restriction to `A` by `f`. The components are identity
maps (`TauCeti.ModuleTower.smoothCentralCharacterTwistInverseIso_hom_app_hom_apply`). -/
def smoothCentralCharacterTwistInverseIso :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    discreteCentralCharacterTwist.{w} χ β hβ ⋙
        (smoothCentralCharacterModulesEquivalence hIr _).inverse ≅
      (smoothCentralCharacterModulesEquivalence hJr χ).inverse ⋙
        smoothCentralCharacterTwist hJr χ hIr f β hfβ hβ :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  -- By definition, the two functors are those of
  -- `TauCeti.ModuleTower.discreteModulesToSmoothRestrictScalarsIso` on the character fibers.
  Functor.fullyFaithfulCancelRight
    (ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hIr _))
    (Functor.isoWhiskerLeft
      (ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ))
      (discreteModulesToSmoothRestrictScalarsIso hJr hIr f.toRingHom β.symm.toRingHom hβ hfβ))

/-- The comparison of twisting with extension to the completion is the identity on the underlying
abelian group. -/
@[simp]
theorem smoothCentralCharacterTwistFunctorIso_hom_app_hom_apply
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory)
    (m : ((smoothCentralCharacterModulesEquivalence hIr _).functor.obj
        ((smoothCentralCharacterTwist hJr χ hIr f β hfβ hβ).obj M)).obj) :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    dsimp% ((smoothCentralCharacterTwistFunctorIso hJr χ hIr f β hfβ hβ).hom.app M).hom m =
      show M.obj from m :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  by
    rw [smoothCentralCharacterTwistFunctorIso]
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.hom_ext_iff.1 (Functor.fullyFaithfulCancelRight_hom_app _ M))) m).trans ?_
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.ιOfLE_preimage_hom _ _)) m).trans ?_
    -- A whiskered isomorphism has at `M` the component of the original one at the image of `M`.
    exact smoothModulesToDiscreteRestrictScalarsIso_hom_app_hom_apply hJr hIr
      f.toRingHom β.symm.toRingHom hβ hfβ
      ((ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ)).obj M) m

/-- The inverse of the comparison of twisting with extension to the completion is the identity on
the underlying abelian group. -/
@[simp]
theorem smoothCentralCharacterTwistFunctorIso_inv_app_hom_apply :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    ∀ (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory)
      (m : ((discreteCentralCharacterTwist χ β hβ).obj
        ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M)).obj),
      dsimp% ((smoothCentralCharacterTwistFunctorIso hJr χ hIr f β hfβ hβ).inv.app M).hom m =
        show M.obj from m :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  fun M m ↦ by
    rw [smoothCentralCharacterTwistFunctorIso]
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.hom_ext_iff.1 (Functor.fullyFaithfulCancelRight_inv_app _ M))) m).trans ?_
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.ιOfLE_preimage_hom _ _)) m).trans ?_
    -- A whiskered isomorphism has at `M` the component of the original one at the image of `M`.
    exact smoothModulesToDiscreteRestrictScalarsIso_inv_app_hom_apply hJr hIr
      f.toRingHom β.symm.toRingHom hβ hfβ
      ((ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ)).obj M) m

/-- The comparison of twisting with restriction from the completion is the identity on the
underlying abelian group. -/
@[simp]
theorem smoothCentralCharacterTwistInverseIso_hom_app_hom_apply :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory)
      (m : ((smoothCentralCharacterModulesEquivalence hIr _).inverse.obj
        ((discreteCentralCharacterTwist χ β hβ).obj M)).obj),
      dsimp% ((smoothCentralCharacterTwistInverseIso hJr χ hIr f β hfβ hβ).hom.app M).hom m =
        show M.obj from m :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  fun M m ↦ by
    rw [smoothCentralCharacterTwistInverseIso]
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.hom_ext_iff.1 (Functor.fullyFaithfulCancelRight_hom_app _ M))) m).trans ?_
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.ιOfLE_preimage_hom _ _)) m).trans ?_
    -- A whiskered isomorphism has at `M` the component of the original one at the image of `M`.
    exact discreteModulesToSmoothRestrictScalarsIso_hom_app_hom_apply hJr hIr
      f.toRingHom β.symm.toRingHom hβ hfβ
      ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M) m

/-- The inverse of the comparison of twisting with restriction from the completion is the identity
on the underlying abelian group. -/
@[simp]
theorem smoothCentralCharacterTwistInverseIso_inv_app_hom_apply :
    letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory)
      (m : ((smoothCentralCharacterTwist hJr χ hIr f β hfβ hβ).obj
        ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj M)).obj),
      dsimp% ((smoothCentralCharacterTwistInverseIso hJr χ hIr f β hfβ hβ).inv.app M).hom m =
        show M.obj from m :=
  letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
  letI := limRing (hJ := hI) hIr; letI := limAlgebra (hJ := hI) hIr R
  fun M m ↦ by
    rw [smoothCentralCharacterTwistInverseIso]
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.hom_ext_iff.1 (Functor.fullyFaithfulCancelRight_inv_app _ M))) m).trans ?_
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (ObjectProperty.ιOfLE_preimage_hom _ _)) m).trans ?_
    -- A whiskered isomorphism has at `M` the component of the original one at the image of `M`.
    exact discreteModulesToSmoothRestrictScalarsIso_inv_app_hom_apply hJr hIr
      f.toRingHom β.symm.toRingHom hβ hfβ
      ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M) m

end Twist

/-! ### Actions on a fiber -/

section Action

variable {H : Type*} [Monoid H] (α : H →* (A ≃ₐ[R] A))
  (β : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    H →* ((quotients J hJ).lim ≃ₐ[R] (quotients J hJ).lim))
  (hαβ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    ∀ h x, β h (toLimQuotients J hJ x) = toLimQuotients J hJ (α h x))
  (hβ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    ∀ h, Continuous (β h).symm)
  (hχ : letI := limRing (hJ := hJ) hJr; letI := limAlgebra (hJ := hJ) hJr R
    ∀ h, χ.comp (Subalgebra.centerCongr (β h).symm).toAlgHom = χ)

/-- The automorphisms `α h` of `A` as ring automorphisms. -/
local notation "αR" => MonoidHom.comp (MulSemiringAction.toRingEquiv (A ≃ₐ[R] A) A) α

/-- The automorphisms `β h` of the completion as ring automorphisms. -/
local notation "βR" => MonoidHom.comp (MulSemiringAction.toRingEquiv
  (ModuleTower.lim (quotients J hJ) ≃ₐ[R] ModuleTower.lim (quotients J hJ))
  (ModuleTower.lim (quotients J hJ))) β

include hαβ hβ hχ in
/-- Compatible twists of `A` and of its completion which preserve the character `χ` preserve the
smooth `A`-modules with central character `χ`. -/
theorem isStableUnderLeftAction_smoothCentralCharacterModules :
    letI := (αR).restrictScalarsMonoidalLeftAction.{w}
    (smoothCentralCharacterModules.{w} hJr χ).IsStableUnderLeftAction (Discrete H) :=
  MonoidHom.isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff.2 fun h M hM ↦ by
    let := limRing (hJ := hJ) hJr
    let := limAlgebra (hJ := hJ) hJr R
    have := smoothCentralCharacterModules_restrictScalars hJr χ hJr (α h).symm.toAlgHom (β h)
      -- The underlying bijections of `(α h).symm` and `(β h).symm` are by definition the inverses.
      (symm_toLimQuotients (φ := (α h).toEquiv) (ψ := (β h).toEquiv) (hαβ h)) (hβ h) hM
    rw [hχ] at this
    -- `h` twists along `((αR) h).symm`, by definition the ring homomorphism of `(α h).symm`.
    exact this

/-- **The coherent twisting action on the smooth modules with a central character.** Let a monoid
`H` act on `A` and on its completion `Â` by compatible algebra automorphisms `α h` and `β h`, with
`(β h)⁻¹` continuous, preserving the character `χ` of the center of `Â`. Then `h` twists a smooth
`A`-module with central character `χ` by restricting its scalars along `(α h)⁻¹`. The unit and
associator are those of `MonoidHom.restrictScalarsMonoidalLeftAction`, with identity underlying
maps. -/
-- Exposed so that the action is definitionally the restriction of the twisting action on all
-- `A`-modules, as the statements about twisted modules and their lineators require.
@[expose, instance_reducible]
def smoothCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete H) (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory :=
  letI := (αR).restrictScalarsMonoidalLeftAction.{w}
  letI := isStableUnderLeftAction_smoothCentralCharacterModules.{w} hJr χ α β hαβ hβ hχ
  inferInstance

/-- An element `h` twists a smooth module with central character `χ` by restricting its scalars
along `(α h)⁻¹`. -/
lemma smoothCentralCharacterMonoidalLeftAction_actionObj_obj (h : Discrete H)
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) :
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    (h ⊙ₗ M).obj = (ModuleCat.restrictScalars (α h.as).symm.toRingHom).obj M.obj :=
  (rfl)

/-- An element `h` twists a morphism of smooth modules with central character `χ` by restricting its
scalars along `(α h)⁻¹`. -/
lemma smoothCentralCharacterMonoidalLeftAction_actionHomRight_hom (h : Discrete H)
    {M N : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory} (f : M ⟶ N) :
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    (h ⊴ₗ f).hom = (ModuleCat.restrictScalars (α h.as).symm.toRingHom).map f.hom :=
  (rfl)

/-- Forgetting the twist of a smooth module with central character `χ` is restricting scalars after
forgetting the fiber. -/
@[simp]
lemma smoothCentralCharacterMonoidalLeftAction_actionLeft_comp_ι (h : Discrete H) :
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    actionLeft (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory h ⋙
        (smoothCentralCharacterModules hJr χ).ι =
      (smoothCentralCharacterModules hJr χ).ι ⋙
        ModuleCat.restrictScalars (α h.as).symm.toRingHom :=
  (rfl)

/-- The unit cell of the twisting action on a character fiber is the comparison isomorphism
`ModuleCat.restrictScalarsId'App` of restriction of scalars. -/
lemma smoothCentralCharacterMonoidalLeftAction_unit
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) :
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    (smoothCentralCharacterModules hJr χ).ι.mapIso (λₗ[Discrete H] M) =
      ModuleCat.restrictScalarsId'App (α 1).symm.toRingHom
        (by ext; simp [← AlgEquiv.aut_inv]) M.obj :=
  (rfl)

/-- The product cell of the twisting action on a character fiber is the comparison isomorphism
`ModuleCat.restrictScalarsComp'App` of restriction of scalars, in the order
`T_(g * h) ≅ T_h ⋙ T_g`. -/
lemma smoothCentralCharacterMonoidalLeftAction_assoc (g h : H)
    (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) :
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    (smoothCentralCharacterModules hJr χ).ι.mapIso (αₗ (Discrete.mk g) (Discrete.mk h) M) =
      ModuleCat.restrictScalarsComp'App (α g).symm.toRingHom (α h).symm.toRingHom
        (α (g * h)).symm.toRingHom
        (by ext; simp [← AlgEquiv.aut_inv, mul_inv_rev]) M.obj :=
  (rfl)

/-- The inclusion of the smooth modules with central character `χ` in all `A`-modules is equivariant
for the twisting actions. -/
instance leftLinearInclusionSmoothCentralCharacterMonoidalLeftAction :
    letI := (αR).restrictScalarsMonoidalLeftAction.{w}
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    (smoothCentralCharacterModules.{w} hJr χ).ι.LeftLinear (Discrete H) :=
  letI := (αR).restrictScalarsMonoidalLeftAction.{w}
  letI := isStableUnderLeftAction_smoothCentralCharacterModules.{w} hJr χ α β hαβ hβ hχ
  inferInstance

open ModuleCat.Algebra in
/-- Each twist of the smooth modules with central character `χ` is linear over the coefficient
ring. -/
instance linear_actionLeft_smoothCentralCharacterMonoidalLeftAction (h : Discrete H) :
    letI := smoothCentralCharacterMonoidalLeftAction hJr χ α β hαβ hβ hχ
    (actionLeft (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory h).Linear R := by
  let := (αR).restrictScalarsMonoidalLeftAction.{w}
  let := isStableUnderLeftAction_smoothCentralCharacterModules.{w} hJr χ α β hαβ hβ hχ
  let : (actionLeft (ModuleCat.{w} A) h).Linear R :=
    MonoidHom.linear_actionLeft_restrictScalarsMonoidalLeftAction (αR) R
      (fun h r ↦ (α h).commutes r) h
  infer_instance

/-- **Extension to the completion is equivariant on character fibers**: the equivalence between
smooth `A`-modules and discrete modules over the completion with central character `χ` commutes with
the twisting actions of `H` through `α` and through `β`, with identity lineators
(`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceFunctor_μₗ_hom_apply`). -/
@[instance_reducible]
def leftLinearSmoothCentralCharacterModulesEquivalenceFunctor :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    (smoothCentralCharacterModulesEquivalence.{w} hJr χ).functor.LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  letI := (αR).restrictScalarsMonoidalLeftAction.{w}
  letI := (βR).restrictScalarsMonoidalLeftAction.{w}
  letI := isStableUnderLeftAction_smoothCentralCharacterModules.{w} hJr χ α β hαβ hβ hχ
  letI := β.isStableUnderLeftAction_discreteCentralCharacterModules.{w} χ hβ hχ
  letI := (αR).isStableUnderLeftAction_smoothModules.{w} J
    (exists_le_comap_symm hJr (αR) (βR) hαβ hβ)
  letI := (βR).isStableUnderLeftAction_discreteModules.{w} hβ
  letI := leftLinearSmoothModulesToDiscrete.{u, w} hJr (αR) (βR) hαβ hβ
  -- `smoothCentralCharacterModulesEquivalence` is a composite of comparisons of full subcategories
  -- with `smoothModulesEquivalence`. By definition, its functor is the lift of the composite below
  -- through `discreteCentralCharacterModules χ`, so it is linear when the lift is.
  ObjectProperty.leftLinearLift _
    (ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules.{w} hJr χ) ⋙
      smoothModulesToDiscrete hJr ⋙ (discreteModules _).ι)
    fun M ↦ ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M).property

/-- **Restriction from the completion is equivariant on character fibers**, for the twisting actions
of `H` through `β` and through `α`, with identity lineators
(`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceInverse_μₗ_hom_apply`). -/
@[instance_reducible]
def leftLinearSmoothCentralCharacterModulesEquivalenceInverse :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    (smoothCentralCharacterModulesEquivalence.{w} hJr χ).inverse.LeftLinear (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  letI := (αR).restrictScalarsMonoidalLeftAction.{w}
  letI := (βR).restrictScalarsMonoidalLeftAction.{w}
  letI := isStableUnderLeftAction_smoothCentralCharacterModules.{w} hJr χ α β hαβ hβ hχ
  letI := β.isStableUnderLeftAction_discreteCentralCharacterModules.{w} χ hβ hχ
  letI := (αR).isStableUnderLeftAction_smoothModules.{w} J
    (exists_le_comap_symm hJr (αR) (βR) hαβ hβ)
  letI := (βR).isStableUnderLeftAction_discreteModules.{w} hβ
  letI := leftLinearDiscreteModulesToSmooth.{u, w} hJr (αR) (βR) hαβ hβ
  -- `smoothCentralCharacterModulesEquivalence` is a composite of comparisons of full subcategories
  -- with `smoothModulesEquivalence`. By definition, its inverse is the lift of the composite below
  -- through `smoothCentralCharacterModules hJr χ`, so it is linear when the lift is.
  ObjectProperty.leftLinearLift _
    (ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules.{w} χ) ⋙
      discreteModulesToSmooth hJr ⋙ (smoothModules _).ι)
    fun M ↦ ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj M).property

/-- The lax lineators of
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceFunctor` are identity
maps. -/
lemma leftLinearSmoothCentralCharacterModulesEquivalenceFunctor_μₗ_hom_apply
    (c : Discrete H) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceFunctor.{w} hJr χ α β hαβ hβ hχ
    ∀ (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) (x : M.obj),
      (μₗ (smoothCentralCharacterModulesEquivalence.{w} hJr χ).functor c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- The lineator is that of `smoothModulesToDiscrete`, composed with the identity lineators of the
  -- inclusions of full subcategories.
  fun M x ↦ leftLinearSmoothModulesToDiscrete_μₗ_hom_apply hJr (αR) (βR) hαβ hβ c
    ((ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ)).obj M) x

/-- The oplax lineators of
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceFunctor` are identity
maps. -/
lemma leftLinearSmoothCentralCharacterModulesEquivalenceFunctor_δₗ_hom_apply
    (c : Discrete H) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceFunctor.{w} hJr χ α β hαβ hβ hχ
    ∀ (M : (smoothCentralCharacterModules.{w} hJr χ).FullSubcategory) (x : M.obj),
      (δₗ (smoothCentralCharacterModulesEquivalence.{w} hJr χ).functor c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- The lineator is that of `smoothModulesToDiscrete`, composed with the identity lineators of the
  -- inclusions of full subcategories.
  fun M x ↦ leftLinearSmoothModulesToDiscrete_δₗ_hom_apply hJr (αR) (βR) hαβ hβ c
    ((ObjectProperty.ιOfLE (smoothCentralCharacterModules_le_smoothModules hJr χ)).obj M) x

/-- The lax lineators of
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceInverse` are identity
maps. -/
lemma leftLinearSmoothCentralCharacterModulesEquivalenceInverse_μₗ_hom_apply
    (c : Discrete H) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceInverse.{w} hJr χ α β hαβ hβ hχ
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj),
      (μₗ (smoothCentralCharacterModulesEquivalence.{w} hJr χ).inverse c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- The lineator is that of `discreteModulesToSmooth`, composed with the identity lineators of the
  -- inclusions of full subcategories.
  fun M x ↦ leftLinearDiscreteModulesToSmooth_μₗ_hom_apply hJr (αR) (βR) hαβ hβ c
    ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M) x

/-- The oplax lineators of
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceInverse` are identity
maps. -/
lemma leftLinearSmoothCentralCharacterModulesEquivalenceInverse_δₗ_hom_apply
    (c : Discrete H) :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceInverse.{w} hJr χ α β hαβ hβ hχ
    ∀ (M : (discreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj),
      (δₗ (smoothCentralCharacterModulesEquivalence.{w} hJr χ).inverse c M).hom x = x :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  -- The lineator is that of `discreteModulesToSmooth`, composed with the identity lineators of the
  -- inclusions of full subcategories.
  fun M x ↦ leftLinearDiscreteModulesToSmooth_δₗ_hom_apply hJr (αR) (βR) hαβ hβ c
    ((ObjectProperty.ιOfLE (discreteCentralCharacterModules_le_discreteModules χ)).obj M) x

/-- The unit of `TauCeti.ModuleTower.smoothCentralCharacterModulesEquivalence` is equivariant for
the twisting actions, with the linear structures
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceFunctor` and
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceInverse`. -/
theorem isLeftLinear_smoothCentralCharacterModulesEquivalence_unit :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceFunctor.{w} hJr χ α β hαβ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceInverse.{w} hJr χ α β hαβ hβ hχ
    NatTrans.IsLeftLinear (smoothCentralCharacterModulesEquivalence.{w} hJr χ).unit (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
  letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
  letI := leftLinearSmoothCentralCharacterModulesEquivalenceFunctor.{w} hJr χ α β hαβ hβ hχ
  letI := leftLinearSmoothCentralCharacterModulesEquivalenceInverse.{w} hJr χ α β hαβ hβ hχ
  -- On elements, the unit and the action of `c` on it are identity maps by definition, and so are
  -- the lineators by their formulas.
  ⟨fun c M ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    ((leftLinearSmoothCentralCharacterModulesEquivalenceFunctor_μₗ_hom_apply hJr χ α β hαβ hβ hχ c
      M _).trans (leftLinearSmoothCentralCharacterModulesEquivalenceInverse_μₗ_hom_apply hJr χ α β
        hαβ hβ hχ c ((smoothCentralCharacterModulesEquivalence hJr χ).functor.obj M) x)).symm⟩

/-- The counit of `TauCeti.ModuleTower.smoothCentralCharacterModulesEquivalence` is equivariant for
the twisting actions, with the linear structures
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceFunctor` and
`TauCeti.ModuleTower.leftLinearSmoothCentralCharacterModulesEquivalenceInverse`. -/
theorem isLeftLinear_smoothCentralCharacterModulesEquivalence_counit :
    letI := limRing (hJ := hJ) hJr
    letI := limAlgebra (hJ := hJ) hJr R
    letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
    letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceFunctor.{w} hJr χ α β hαβ hβ hχ
    letI := leftLinearSmoothCentralCharacterModulesEquivalenceInverse.{w} hJr χ α β hαβ hβ hχ
    NatTrans.IsLeftLinear (smoothCentralCharacterModulesEquivalence.{w} hJr χ).counit
      (Discrete H) :=
  letI := limRing (hJ := hJ) hJr
  letI := limAlgebra (hJ := hJ) hJr R
  letI := smoothCentralCharacterMonoidalLeftAction.{w} hJr χ α β hαβ hβ hχ
  letI := β.discreteCentralCharacterMonoidalLeftAction.{w} χ hβ hχ
  letI := leftLinearSmoothCentralCharacterModulesEquivalenceFunctor.{w} hJr χ α β hαβ hβ hχ
  letI := leftLinearSmoothCentralCharacterModulesEquivalenceInverse.{w} hJr χ α β hαβ hβ hχ
  -- On elements, the counit and the action of `c` on it are identity maps by definition, and so are
  -- the lineators by their formulas.
  ⟨fun c M ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (leftLinearSmoothCentralCharacterModulesEquivalenceInverse_μₗ_hom_apply hJr χ α β hαβ hβ hχ c
      M _).trans (leftLinearSmoothCentralCharacterModulesEquivalenceFunctor_μₗ_hom_apply hJr χ α β
        hαβ hβ hχ c ((smoothCentralCharacterModulesEquivalence hJr χ).inverse.obj M) x)⟩

end Action

end TauCeti.ModuleTower
