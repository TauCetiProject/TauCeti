/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The projection formula for an affine morphism

Let `f : X ⟶ Y` be an affine morphism of schemes, `M` a quasi-coherent `𝒪_Y`-module and `N` a
quasi-coherent `𝒪_X`-module. The projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`
(`AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom`) is an isomorphism.

Over an affine open `V` of `Y`, with `A = Γ(Y, V)` and `B = Γ(X, f⁻¹ V)`, the sections of the source
are `Γ(M, V) ⊗[A] Γ(N, f⁻¹ V)` and those of the target are `Γ(f^* M, f⁻¹ V) ⊗[B] Γ(N, f⁻¹ V)`,
since tensor products of quasi-coherent modules are computed on sections over affine opens
(`AlgebraicGeometry.Scheme.Modules.bijective_μ_sectionsFunctor`). On these, the projection
morphism sends `m ⊗ n` to `f^* m ⊗ n`
(`AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_app_tmulRight`).
As `Γ(f^* M, f⁻¹ V)` is the base change `B ⊗[A] Γ(M, V)`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE`), this map is bijective
(`IsBaseChange.cancelBaseChange`). The affine opens of `Y` form a basis, so the projection
morphism is an isomorphism.

For a finite locally free `M` and an arbitrary morphism `f` this is
`AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom`; for a closed immersion it is
`AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom_of_isClosedImmersion`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom_of_isAffineHom`: the projection formula
  for an affine morphism and quasi-coherent modules.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.1(d), the projection formula for an arbitrary
  morphism of ringed spaces and a locally free `M` of finite rank; here `M` is only
  quasi-coherent, and `f` is affine.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- Over an affine open `V` of `Y`, the map `m ⊗ n ↦ f^* m ⊗ n` from
`Γ(M, V) ⊗[Γ(Y, V)] Γ(f_* N, V)` to `Γ(f^* M, f⁻¹ V) ⊗[Γ(X, f⁻¹ V)] Γ(N, f⁻¹ V)` is an additive
equivalence, since `Γ(f^* M, f⁻¹ V)` is the base change of `Γ(M, V)`. -/
private theorem exists_addEquiv_tensor_pullbackSections (M : Y.Modules) [M.IsQuasicoherent]
    (N : X.Modules) {V : Y.Opens} (hV : IsAffineOpen V) :
    ∃ g : Γ(M, V) ⊗[Γ(Y, V)] Γ((pushforward f).obj N, V) ≃+
        Γ((pullback f).obj M, f ⁻¹ᵁ V) ⊗[Γ(X, f ⁻¹ᵁ V)] Γ(N, f ⁻¹ᵁ V),
      ∀ m (n : Γ(N, f ⁻¹ᵁ V)), g (m ⊗ₜ n) = f.pullbackSections M V m ⊗ₜ n := by
  have hV' : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  have := IsSeparated.of_isAffineHom (f := f)
  -- The base change description of the sections of `f^* M` over `f⁻¹ V`. The scalar actions of
  -- `Γ(Y, V)` are through `f`, as on the sections of a direct image.
  let := (f.app V).hom.toAlgebra
  let := Module.compHom Γ((pullback f).obj M, f ⁻¹ᵁ V) (f.app V).hom
  let := IsScalarTower.of_compHom Γ(Y, V) Γ(X, f ⁻¹ᵁ V) Γ((pullback f).obj M, f ⁻¹ᵁ V)
  have hbc := f.isBaseChange_pullbackSectionsLE M hV hV' le_rfl
    (fun r ↦ by rw [appLE_eq_app, RingHom.algebraMap_toAlgebra])
    ((f.pullbackSections M V).toLinearMapOfCompHom fun _ _ ↦ rfl)
    (fun s ↦ by rw [LinearMap.coe_toLinearMapOfCompHom, pullbackSectionsLE_self])
  let := Module.compHom Γ(N, f ⁻¹ᵁ V) (f.app V).hom
  have : IsScalarTower Γ(Y, V) Γ(X, f ⁻¹ᵁ V) Γ(N, f ⁻¹ᵁ V) :=
    IsScalarTower.of_compHom Γ(Y, V) Γ(X, f ⁻¹ᵁ V) Γ(N, f ⁻¹ᵁ V)
  let e := hbc.cancelBaseChange Γ(X, f ⁻¹ᵁ V) Γ(N, f ⁻¹ᵁ V)
  -- The sections of `f_* N` over `V` are those of `N` over `f⁻¹ V`.
  let ι : Γ((pushforward f).obj N, V) ≃ₗ[Γ(Y, V)] Γ(N, f ⁻¹ᵁ V) :=
    { AddEquiv.refl _ with map_smul' := TauCeti.AlgebraicGeometry.pushforward_obj_smul f N }
  -- `ι` is built from `AddEquiv.refl`, so it is the identity on elements.
  have hι (n : Γ((pushforward f).obj N, V)) : ι n = n := rfl
  refine ⟨((LinearEquiv.lTensor Γ(M, V) ι ≪≫ₗ TensorProduct.comm _ _ _).toAddEquiv.trans
    e.symm.toAddEquiv).trans (TensorProduct.comm _ _ _).toAddEquiv, fun m n ↦ ?_⟩
  -- `n` is read as a section of `f_* N` on the left and of `N` on the right, so the rewrites
  -- with `lTensor_tmul` and `hι` name it explicitly.
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_toAddEquiv, AddEquiv.coe_toAddEquiv,
    AddEquiv.coe_toAddEquiv, AddEquiv.coe_toAddEquiv, LinearEquiv.trans_apply,
    LinearEquiv.lTensor_tmul _ ι m n, TensorProduct.comm_tmul,
    IsBaseChange.cancelBaseChange_symm_tmul, LinearMap.coe_toLinearMapOfCompHom,
    TensorProduct.comm_tmul, hι n]

/-- Over an affine open `V` of `Y`, the projection morphism is bijective on sections. -/
private theorem bijective_tensorPushforwardHom_app (M : Y.Modules) [M.IsQuasicoherent]
    (N : X.Modules) [N.IsQuasicoherent] {V : Y.Opens} (hV : IsAffineOpen V) :
    Function.Bijective ((f.tensorPushforwardHom M N).app V) := by
  have hV' : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  obtain ⟨g, hgt⟩ := f.exists_addEquiv_tensor_pullbackSections M N hV
  have hμ₁ := bijective_μ_sectionsFunctor M ((pushforward f).obj N) hV
  have hμ₂ := bijective_μ_sectionsFunctor ((pullback f).obj M) N hV'
  have key₁ (m : Γ(M, V)) (n : Γ((pushforward f).obj N, V)) :
      (f.tensorPushforwardHom M N).app V
        (Functor.LaxMonoidal.μ (sectionsFunctor V) M ((pushforward f).obj N) (m ⊗ₜ n)) =
      Functor.LaxMonoidal.μ (sectionsFunctor (f ⁻¹ᵁ V)) ((pullback f).obj M) N (g (m ⊗ₜ n)) := by
    rw [← tmulRight_apply, tensorPushforwardHom_app_tmulRight]
    exact (tmulRight_apply _ _ _).trans (congrArg _ (hgt m n).symm)
  have key (x : Γ(M, V) ⊗[Γ(Y, V)] Γ((pushforward f).obj N, V)) :
      (f.tensorPushforwardHom M N).app V
        (Functor.LaxMonoidal.μ (sectionsFunctor V) M ((pushforward f).obj N) x) =
      Functor.LaxMonoidal.μ (sectionsFunctor (f ⁻¹ᵁ V)) ((pullback f).obj M) N (g x) := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => exact key₁ m n
    | add x y hx hy =>
      -- The sum is formed in `Γ(M, V) ⊗ Γ(f_* N, V)`, the source of the tensor map of sections,
      -- so additivity is applied to the bundled maps.
      refine ((congrArg _ ((ConcreteCategory.hom
        (Functor.LaxMonoidal.μ (sectionsFunctor V) M ((pushforward f).obj N))).map_add x y)).trans
        ((ConcreteCategory.hom ((f.tensorPushforwardHom M N).app V)).map_add _ _)).trans ?_
      rw [hx, hy]
      exact ((ConcreteCategory.hom (Functor.LaxMonoidal.μ (sectionsFunctor (f ⁻¹ᵁ V))
        ((pullback f).obj M) N)).map_add _ _).symm.trans (congrArg _ (map_add g x y).symm)
  have hcomp : (f.tensorPushforwardHom M N).app V ∘
      Functor.LaxMonoidal.μ (sectionsFunctor V) M ((pushforward f).obj N) =
      Functor.LaxMonoidal.μ (sectionsFunctor (f ⁻¹ᵁ V)) ((pullback f).obj M) N ∘ g :=
    funext key
  have h := hcomp ▸ hμ₂.comp g.bijective
  exact (Function.Bijective.of_comp_iff _ hμ₁).mp h

/-- **The projection formula for an affine morphism.** For an affine morphism `f : X ⟶ Y`, a
quasi-coherent `𝒪_Y`-module `M` and a quasi-coherent `𝒪_X`-module `N`, the projection morphism
`M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)` is an isomorphism. -/
instance isIso_tensorPushforwardHom_of_isAffineHom (M : Y.Modules) [M.IsQuasicoherent]
    (N : X.Modules) [N.IsQuasicoherent] : IsIso (f.tensorPushforwardHom M N) :=
  Scheme.Modules.Hom.isIso_of_isBasis _ Y.isBasis_range_affineOpens fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (f.bijective_tensorPushforwardHom_app M N V.property)

end AlgebraicGeometry.Scheme.Hom
