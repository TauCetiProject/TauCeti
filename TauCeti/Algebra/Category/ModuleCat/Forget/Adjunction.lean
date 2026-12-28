/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.Grp.TorsionFree
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact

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

* `TauCeti.BalancedExtension.adjunctionForget₂`: extension of scalars along `ℤ ⟶ Λ`, as a functor on
  abelian groups, is left adjoint to `forget₂ (ModuleCat Λ) AddCommGrpCat`. The unit is `a ↦ 1 ⊗ a`
  (`TauCeti.BalancedExtension.adjunctionForget₂_unit_app_apply`).
* `TauCeti.BalancedExtension.leftAdjointForget₂Iso`: the functor `Functor.leftAdjoint` of the
  forgetful functor is extension of scalars.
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

namespace TauCeti.BalancedExtension

variable (Λ : Type w) [Ring Λ]

/-- Extension of scalars along `ℤ ⟶ Λ`, regarded as a functor on abelian groups, is left adjoint to
the functor forgetting the module structure. An abelian group is made into a `ℤ`-module by the
inverse of the equivalence `forget₂ (ModuleCat ℤ) AddCommGrpCat`. -/
def adjunctionForget₂ :
    (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv ⋙ functor.{0, w, w} (Int.castRingHom Λ) ⊣
      forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} :=
  ((forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.symm.toAdjunction.comp
    (adjunction.{0, w, w} (Int.castRingHom Λ))).ofNatIsoRight
      (NatIso.ofComponents fun _ ↦ Iso.refl _)

/-- The adjunction between extension of scalars along `ℤ ⟶ Λ` and the functor forgetting the module
structure sends `φ : Λ ⊗ A ⟶ N` to `a ↦ φ (1 ⊗ a)`. Here `a` is regarded as an element of the
`ℤ`-module corresponding to `A`. -/
theorem adjunctionForget₂_homEquiv_apply {A : AddCommGrpCat.{w}} {N : ModuleCat.{w} Λ}
    (φ : (functor.{0, w, w} (Int.castRingHom Λ)).obj
      ((forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv.obj A) ⟶ N) (a : A) :
    (adjunctionForget₂ Λ).homEquiv A N φ a =
      φ (tmul (P := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv.obj A) (Int.castRingHom Λ) 1
        ((forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.counitInv.app A a)) :=
  adjunction_homEquiv_apply (Int.castRingHom Λ) φ _

/-- The unit of the adjunction between extension of scalars along `ℤ ⟶ Λ` and the functor forgetting
the module structure is `a ↦ 1 ⊗ a`. Here `a` is regarded as an element of the `ℤ`-module
corresponding to `A`. -/
theorem adjunctionForget₂_unit_app_apply (A : AddCommGrpCat.{w}) (a : A) :
    (adjunctionForget₂ Λ).unit.app A a =
      tmul (P := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv.obj A) (Int.castRingHom Λ) 1
        ((forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.counitInv.app A a) := by
  rw [← Adjunction.homEquiv_id]
  exact adjunctionForget₂_homEquiv_apply Λ (𝟙 _) a

end TauCeti.BalancedExtension

namespace CategoryTheory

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
  (TauCeti.BalancedExtension.adjunctionForget₂ R).isRightAdjoint

end CategoryTheory

namespace TauCeti.BalancedExtension

variable (Λ : Type w) [Ring Λ]

/-- The left adjoint of the functor forgetting the module structure is the extension of scalars
along `ℤ ⟶ Λ`. -/
def leftAdjointForget₂Iso :
    (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).leftAdjoint ≅
      (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv ⋙
        functor.{0, w, w} (Int.castRingHom Λ) :=
  (Adjunction.ofIsRightAdjoint _).leftAdjointUniq (adjunctionForget₂ Λ)

/-- The identification of the left adjoint of the forgetful functor with extension of scalars is
compatible with the units of the adjunctions. -/
theorem unit_leftAdjointForget₂Iso_hom
    :
    (Adjunction.ofIsRightAdjoint (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})).unit ≫
        Functor.whiskerRight (leftAdjointForget₂Iso Λ).hom _ = (adjunctionForget₂ Λ).unit :=
  Adjunction.unit_leftAdjointUniq_hom _ _

end TauCeti.BalancedExtension

namespace ModuleCat

/-- If `f : X₁ ⟶ X₂` is injective and is the kernel of a morphism to a torsion-free abelian group,
then the left adjoint `A ↦ Λ ⊗ A` of the functor forgetting the module structure sends `f` to an
injective map. -/
lemma mono_leftAdjoint_forget₂_map (Λ : Type w) [Ring Λ] {S : ShortComplex AddCommGrpCat.{w}}
    (hS : S.Exact) [Mono S.f] (h : ObjectProperty.torsionFree _ S.X₃) :
    Mono ((forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).leftAdjoint.map S.f) := by
  let E := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).inv
  have : (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.functor.Additive :=
    inferInstanceAs (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).Additive
  have : E.Additive := (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence.inverse_additive
  have h' : Module.IsTorsionFree ℤ (E.obj S.X₃) := by
    -- An abelian group has only one structure of a `ℤ`-module.
    rw [Subsingleton.elim (ModuleCat.isModule (E.obj S.X₃)) (AddCommGroup.toIntModule _)]
    exact (ObjectProperty.torsionFree_addCommGrpCat_iff _).1
      ((h.map E).map (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}))
  have hE :=
    (CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.map E)
  have : Mono ((TauCeti.BalancedExtension.functor.{0, w, w} (Int.castRingHom Λ)).map
      (E.map S.f)) :=
    (ModuleCat.mono_iff_injective _).2
      (TauCeti.BalancedExtension.map_injective_of_exact_of_isTorsionFree (R := ℤ) (S := Λ)
        ((ModuleCat.mono_iff_injective (E.map S.f)).1 inferInstance) hE)
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (TauCeti.BalancedExtension.leftAdjointForget₂Iso Λ)).app
      (Arrow.mk S.f))).2 this

end ModuleCat
