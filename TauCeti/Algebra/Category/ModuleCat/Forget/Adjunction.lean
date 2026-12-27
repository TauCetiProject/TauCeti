/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Category.Grp.TorsionFree
import TauCeti.Algebra.Category.ModuleCat.BalancedExtension

/-!
# The adjoints of the functor forgetting a module structure

Let `Λ` be a ring, not necessarily commutative. The functor from `Λ`-modules to abelian groups which
forgets the module structure has a left adjoint, the extension of scalars `A ↦ Λ ⊗ A` along
`ℤ ⟶ Λ`, and a right adjoint, `A ↦ Hom(Λ, A)`. Up to the equivalence of abelian groups with
`ℤ`-modules, they are `TauCeti.BalancedExtension.functor` and Mathlib's
`ModuleCat.coextendScalars` for the ring homomorphism `ℤ ⟶ Λ`.

Extension of scalars does not preserve injective maps, but it preserves the inclusion of the kernel
of a morphism to a torsion-free abelian group.

## Main declarations

* `CategoryTheory.isLeftAdjoint_forget₂_moduleCat`,
  `CategoryTheory.isRightAdjoint_forget₂_moduleCat`: `forget₂ (ModuleCat R) AddCommGrpCat` is a left
  and a right adjoint.
* `ModuleCat.mono_leftAdjoint_forget₂_map`: the left adjoint preserves the injectivity of kernels of
  morphisms to torsion-free abelian groups.
-/

public section

noncomputable section

open CategoryTheory

universe w

namespace CategoryTheory

/-- Extension of scalars along `ℤ ⟶ Λ`, regarded as a functor on abelian groups, is left adjoint to
the functor forgetting the module structure. -/
private def balancedExtensionAdjForget₂ (Λ : Type w) [Ring Λ] :
    (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv ⋙
        TauCeti.BalancedExtension.functor.{0, w, w} (Int.castRingHom Λ) ⊣
      forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} :=
  ((forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.symm.toAdjunction.comp
    (TauCeti.BalancedExtension.adjunction.{0, w, w} (Int.castRingHom Λ))).ofNatIsoRight
      (NatIso.ofComponents fun _ ↦ Iso.refl _)

/-- The functor forgetting the module structure is a left adjoint: its right adjoint is
`M ↦ Hom(R, M)`. -/
instance isLeftAdjoint_forget₂_moduleCat (R : Type w) [Ring R] :
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).IsLeftAdjoint :=
  ((ModuleCat.restrictCoextendScalarsAdj.{w} (Int.castRingHom R)).comp
    (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.toAdjunction).ofNatIsoLeft
      (NatIso.ofComponents fun _ ↦ Iso.refl _) |>.isLeftAdjoint

/-- The functor forgetting the module structure is a right adjoint: its left adjoint is the
extension of scalars `A ↦ R ⊗ A`. -/
instance isRightAdjoint_forget₂_moduleCat (R : Type w) [Ring R] :
    (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).IsRightAdjoint :=
  (balancedExtensionAdjForget₂ R).isRightAdjoint

end CategoryTheory

namespace ModuleCat

/-- If `N ⟶ N' ⟶ N''` is an exact sequence of `ℤ`-modules with `N ⟶ N'` injective and `N''`
torsion-free, then `Λ ⊗ N ⟶ Λ ⊗ N'` is injective: the image of `N' ⟶ N''` is torsion-free, hence
flat. -/
private lemma balancedExtension_map_injective (Λ : Type w) [Ring Λ] {N N' N'' : Type w}
    [AddCommGroup N] [Module ℤ N] [AddCommGroup N'] [Module ℤ N'] [AddCommGroup N''] [Module ℤ N'']
    {f : N →ₗ[ℤ] N'} (g : N' →ₗ[ℤ] N'') (hf : Function.Injective f) (h : Function.Exact f g)
    (h' : @Module.IsTorsionFree ℤ N'' _ _ (AddCommGroup.toIntModule N'')) :
    Function.Injective (TauCeti.BalancedExtension.map (Int.castRingHom Λ) f) := by
  -- An abelian group has only one structure of a `ℤ`-module.
  obtain rfl := Subsingleton.elim ‹Module ℤ N''› (AddCommGroup.toIntModule N'')
  have hf' : Function.Injective (f.baseChange Λ) :=
    LinearMap.lTensor_injective_of_exact_of_flat g.rangeRestrict g.surjective_rangeRestrict f hf
      (fun x ↦ Subtype.ext_iff.trans (h x)) Λ
  refine Function.Injective.of_comp
    (f := TauCeti.BalancedExtension.tensorProductEquiv ℤ Λ N') ?_
  have hc := congrArg DFunLike.coe
    (TauCeti.BalancedExtension.tensorProductEquiv_comp_map ℤ Λ N f)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at hc
  exact hc ▸ hf'.comp (TauCeti.BalancedExtension.tensorProductEquiv ℤ Λ N).injective

/-- If `f : X₁ ⟶ X₂` is injective and is the kernel of a morphism to a torsion-free abelian group,
then the left adjoint `A ↦ Λ ⊗ A` of the functor forgetting the module structure sends `f` to an
injective map. -/
lemma mono_leftAdjoint_forget₂_map (Λ : Type w) [Ring Λ] {S : ShortComplex AddCommGrpCat.{w}}
    (hS : S.Exact) [Mono S.f] (h : ObjectProperty.torsionFree _ S.X₃) :
    Mono ((forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).leftAdjoint.map S.f) := by
  let E := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv
  let e := (Adjunction.ofIsRightAdjoint
    (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).leftAdjointUniq (balancedExtensionAdjForget₂ Λ)
  have : (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.functor.Additive :=
    inferInstanceAs (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).Additive
  have : E.Additive := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.inverse_additive
  have h' := (ObjectProperty.torsionFree_addCommGrpCat_iff _).1
    ((h.map E).map (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}))
  have hE :=
    (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.map E)
  have : Mono ((TauCeti.BalancedExtension.functor.{0, w, w} (Int.castRingHom Λ)).map
      (E.map S.f)) :=
    (ModuleCat.mono_iff_injective _).2 (balancedExtension_map_injective Λ (E.map S.g).hom
      ((ModuleCat.mono_iff_injective (E.map S.f)).1 inferInstance) hE h')
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk S.f))).2 this

end ModuleCat
