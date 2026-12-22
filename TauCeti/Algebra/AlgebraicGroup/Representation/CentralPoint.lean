/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# The action of a central point on the category of representations

Let `G` be an affine group scheme over a commutative ring `R`, with coordinate Hopf algebra `H`,
and let `g` be an `R`-point of `G`. It acts on every representation `M` of `G`, that is on every
`H`-comodule, by a linear map. If `g` is central, then this map is a morphism of representations. It
is natural in `M` and compatible with tensor products, so `g` gives a monoidal natural automorphism
of the identity functor of `TauCeti.FGComoduleCat R H`.

## Main declarations

* `TauCeti.HopfAlgebra.IsCentralPoint.lid_rTensor_comul`: both contractions of the comultiplication
  with a central point agree.
* `TauCeti.Comodule.centralPointHom`: the action of a central point on a comodule, as a morphism of
  comodules.
* `TauCeti.FGComoduleCat.centralPointNatIso`: the action of a central point as a natural
  automorphism of the identity functor. It is monoidal.
* `TauCeti.FGComoduleCat.centralPointNatIso_one`,
  `TauCeti.FGComoduleCat.centralPointNatIso_mul`: compatibility with the product of points.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v

namespace HopfAlgebra

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H]

/-- For a central point `g`, both contractions of the comultiplication with `g` agree. This is
the hypothesis of `LinearMap.coactComponentEndOfCentral`. -/
theorem IsCentralPoint.lid_rTensor_comul {g : WithConv (H →ₐ[R] R)} (hg : IsCentralPoint g) :
    (TensorProduct.lid R H).toLinearMap ∘ₗ g.ofConv.toLinearMap.rTensor H ∘ₗ Coalgebra.comul =
      LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ Coalgebra.comul := by
  have h₁ (z : H ⊗[R] H) : TensorProduct.lid R H (g.ofConv.toLinearMap.rTensor H z) =
      TensorProduct.lid R H (Algebra.TensorProduct.map g.ofConv (AlgHom.id R H) z) := by
    induction z with
    | tmul x y => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have h₂ (z : H ⊗[R] H) : LinearMap.tensorComponent g.ofConv.toLinearMap z =
      TensorProduct.lid R H (Algebra.TensorProduct.map g.ofConv (AlgHom.id R H)
        (TensorProduct.comm R H H z)) := by
    induction z with
    | tmul x y => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, h₁, h₂,
    (isCentralPoint_iff_forall_map_comul_eq g).mp hg]

end HopfAlgebra

namespace Comodule

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

variable (M) in
/-- **The action of a central point is a morphism of comodules.** -/
noncomputable def centralPointHom (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g) :
    Hom R H M M :=
  LinearMap.coactComponentEndOfCentral g.ofConv.toLinearMap hg.lid_rTensor_comul

@[simp]
theorem centralPointHom_apply (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g)
    (m : M) : centralPointHom M g hg m = basePointsRepresentation (H := H) M g m :=
  (LinearMap.coactComponentEndOfCentral_apply _ _ m).trans <| (coactComponent_apply _ m).trans
    (basePointsRepresentation_apply_eq_tensorComponent g m).symm

end Comodule

namespace FGComoduleCat

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- **The action of a central point on all representations**, as a natural automorphism of the
identity functor. -/
noncomputable def centralPointNatIso (g : WithConv (H →ₐ[R] R))
    (hg : HopfAlgebra.IsCentralPoint g) :
    𝟭 (FGComoduleCat.{u, v, u} R H) ≅ 𝟭 (FGComoduleCat.{u, v, u} R H) :=
  NatIso.ofComponents
    (fun M ↦
      { hom := ⟨Comodule.centralPointHom M g hg⟩
        inv := ⟨Comodule.centralPointHom M g⁻¹ hg.inv⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun m ↦
          ((Comodule.centralPointHom_apply _ hg.inv _).trans
            (congrArg _ (Comodule.centralPointHom_apply g hg m))).trans <|
              Representation.inv_self_apply (Comodule.basePointsRepresentation (H := H) M) g m
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun m ↦
          ((Comodule.centralPointHom_apply _ hg _).trans
            (congrArg _ (Comodule.centralPointHom_apply g⁻¹ hg.inv m))).trans <|
              Representation.self_inv_apply (Comodule.basePointsRepresentation (H := H) M) g m })
    fun f ↦ ConcreteCategory.hom_ext _ _ fun m ↦
      (Comodule.centralPointHom_apply _ hg _).trans <|
        (Comodule.Hom.map_basePointsRepresentation f.hom g m).symm.trans
          (congrArg (⇑f.hom) (Comodule.centralPointHom_apply g hg m).symm)

theorem centralPointNatIso_hom_app_apply (g : WithConv (H →ₐ[R] R))
    (hg : HopfAlgebra.IsCentralPoint g) (M : FGComoduleCat.{u, v, u} R H) (m : M) :
    (centralPointNatIso g hg).hom.app M m =
      Comodule.basePointsRepresentation (H := H) M g m :=
  Comodule.centralPointHom_apply g hg m

/-- The action of a central point is compatible with tensor products. -/
instance (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g) :
    NatTrans.IsMonoidal (centralPointNatIso g hg).hom where
  unit := ConcreteCategory.hom_ext _ _ fun r ↦ by
    let _ := Comodule.trivial (R := R) (C := H) (M := R)
    exact (Comodule.centralPointHom_apply g hg r).trans <|
      Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one r (Comodule.trivial_coact_apply r) g
  tensor M N := hom_ext_toLinearMap <| TensorProduct.ext' fun m n ↦
    ((centralPointNatIso_hom_app_apply g hg (M ⊗ N) (m ⊗ₜ[R] n)).trans <|
      Comodule.basePointsRepresentation_tensor_tmul g m n).trans <| congrArg₂ (· ⊗ₜ[R] ·)
        (Comodule.centralPointHom_apply g hg m).symm (Comodule.centralPointHom_apply g hg n).symm

/-- The unit point acts by the identity. -/
@[simp]
theorem centralPointNatIso_one :
    centralPointNatIso (1 : WithConv (H →ₐ[R] R)) HopfAlgebra.isCentralPoint_one =
      Iso.refl (𝟭 (FGComoduleCat.{u, v, u} R H)) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [centralPointNatIso_hom_app_apply, map_one]
  rfl

/-- The product of two central points acts by the composite of their actions. -/
theorem centralPointNatIso_mul (g g' : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g)
    (hg' : HopfAlgebra.IsCentralPoint g') :
    centralPointNatIso (g * g') (hg.mul hg') =
      (centralPointNatIso g' hg' ≪≫ centralPointNatIso g hg :
        𝟭 (FGComoduleCat.{u, v, u} R H) ≅ 𝟭 (FGComoduleCat.{u, v, u} R H)) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [centralPointNatIso_hom_app_apply, map_mul]
  exact ((centralPointNatIso_hom_app_apply g hg M _).trans
    (congrArg _ (centralPointNatIso_hom_app_apply g' hg' M m))).symm

end FGComoduleCat

end TauCeti
