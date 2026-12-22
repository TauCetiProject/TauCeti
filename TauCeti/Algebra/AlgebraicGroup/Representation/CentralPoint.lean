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
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint.Contraction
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

* `TauCeti.Comodule.centralPointHom`: the action of a central point on a comodule, as a morphism of
  comodules.
* `TauCeti.FGComoduleCat.centralPointNatIso`: the action of a central point as a natural
  automorphism of the identity functor. It is monoidal.
* `TauCeti.FGComoduleCat.centralPointNatIso_hom_app`,
  `TauCeti.FGComoduleCat.centralPointNatIso_inv_app`: its components.
* `TauCeti.FGComoduleCat.centralPointNatIso_one`, `TauCeti.FGComoduleCat.centralPointNatIso_mul`,
  `TauCeti.FGComoduleCat.centralPointNatIso_inv`: compatibility with the product and the inverse of
  points.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace Comodule

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

variable (M) in
/-- **The action of a central point is a morphism of comodules.** -/
noncomputable def centralPointHom (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g) :
    Hom R H M M :=
  LinearMap.coactComponentEndOfCentral g.ofConv.toLinearMap hg.lid_rTensor_comp_comul

@[simp]
theorem centralPointHom_apply (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g)
    (m : M) : centralPointHom M g hg m = basePointsRepresentation (H := H) M g m :=
  (LinearMap.coactComponentEndOfCentral_apply _ _ m).trans <| (coactComponent_apply _ m).trans
    (basePointsRepresentation_apply_eq_tensorComponent g m).symm

end Comodule

namespace FGComoduleCat

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

section NatIso

variable (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g)
  (M : FGComoduleCat.{u, v, w} R H)

private noncomputable def centralPointMor : M ⟶ M :=
  ofHom (Comodule.centralPointHom M g hg)

private theorem centralPointMor_apply (m : M) :
    centralPointMor g hg M m = Comodule.basePointsRepresentation (H := H) M g m :=
  (ofHom_apply _ m).trans (Comodule.centralPointHom_apply g hg m)

/-- The action of a central point on one representation, as an isomorphism. -/
private noncomputable def centralPointIso : M ≅ M where
  hom := centralPointMor g hg M
  inv := centralPointMor g⁻¹ hg.inv M
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun m ↦ by
    rw [ConcreteCategory.comp_apply, centralPointMor_apply, centralPointMor_apply,
      Representation.inv_self_apply, ConcreteCategory.id_apply]
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun m ↦ by
    rw [ConcreteCategory.comp_apply, centralPointMor_apply, centralPointMor_apply,
      Representation.self_inv_apply, ConcreteCategory.id_apply]

variable {M} in
private theorem comp_centralPointMor {N : FGComoduleCat.{u, v, w} R H} (f : M ⟶ N) :
    f ≫ centralPointMor g hg N = centralPointMor g hg M ≫ f :=
  ConcreteCategory.hom_ext _ _ fun m ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, centralPointMor_apply,
      centralPointMor_apply]
    exact (Comodule.Hom.map_basePointsRepresentation f.hom g m).symm

/-- **The action of a central point on all representations**, as a natural automorphism of the
identity functor. -/
noncomputable def centralPointNatIso :
    𝟭 (FGComoduleCat.{u, v, w} R H) ≅ 𝟭 (FGComoduleCat.{u, v, w} R H) :=
  NatIso.ofComponents (fun M ↦ centralPointIso g hg M) fun f ↦ comp_centralPointMor g hg f

private theorem centralPointNatIso_hom_app_eq_mor :
    (centralPointNatIso g hg).hom.app M = centralPointMor g hg M :=
  NatIso.ofComponents_hom_app _ _ M

private theorem centralPointNatIso_inv_app_eq_mor :
    (centralPointNatIso g hg).inv.app M = centralPointMor g⁻¹ hg.inv M :=
  NatIso.ofComponents_inv_app _ _ M

/-- On each representation, the automorphism is the morphism `Comodule.centralPointHom` of the
point. -/
@[simp]
theorem centralPointNatIso_hom_app :
    (centralPointNatIso g hg).hom.app M = ofHom (Comodule.centralPointHom M g hg) := by
  rw [centralPointNatIso_hom_app_eq_mor, centralPointMor]

/-- On each representation, the inverse automorphism is the morphism `Comodule.centralPointHom` of
the inverse point. -/
@[simp]
theorem centralPointNatIso_inv_app :
    (centralPointNatIso g hg).inv.app M = ofHom (Comodule.centralPointHom M g⁻¹ hg.inv) := by
  rw [centralPointNatIso_inv_app_eq_mor, centralPointMor]

-- Not `@[simp]`: `Functor.id_obj` rewrites the left-hand side.
/-- The automorphism acts on the elements of a representation as the point does. -/
theorem centralPointNatIso_hom_app_apply (m : M) :
    (centralPointNatIso g hg).hom.app M m = Comodule.basePointsRepresentation (H := H) M g m := by
  rw [centralPointNatIso_hom_app_eq_mor]
  exact centralPointMor_apply g hg M m

-- Not `@[simp]`: `Functor.id_obj` rewrites the left-hand side.
/-- The inverse automorphism acts on the elements of a representation as the inverse point does. -/
theorem centralPointNatIso_inv_app_apply (m : M) :
    (centralPointNatIso g hg).inv.app M m = Comodule.basePointsRepresentation (H := H) M g⁻¹ m := by
  rw [centralPointNatIso_inv_app_eq_mor]
  exact centralPointMor_apply g⁻¹ hg.inv M m

/-- The unit point acts by the identity. -/
@[simp]
theorem centralPointNatIso_one :
    centralPointNatIso (1 : WithConv (H →ₐ[R] R)) HopfAlgebra.isCentralPoint_one =
      Iso.refl (𝟭 (FGComoduleCat.{u, v, w} R H)) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [centralPointNatIso_hom_app_apply, map_one, one_apply_eq_self, Iso.refl_hom,
    NatTrans.id_app, ConcreteCategory.id_apply]

/-- The product of two central points acts by the composite of their actions. -/
theorem centralPointNatIso_mul (g' : WithConv (H →ₐ[R] R)) (hg' : HopfAlgebra.IsCentralPoint g') :
    centralPointNatIso (g * g') (hg.mul hg') =
      (centralPointNatIso g' hg' ≪≫ centralPointNatIso g hg :
        𝟭 (FGComoduleCat.{u, v, w} R H) ≅ 𝟭 (FGComoduleCat.{u, v, w} R H)) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [centralPointNatIso_hom_app_apply, map_mul, mul_apply_eq_comp, Iso.trans_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, centralPointNatIso_hom_app_apply,
    centralPointNatIso_hom_app_apply]

/-- The inverse of a central point acts by the inverse. -/
theorem centralPointNatIso_inv :
    centralPointNatIso g⁻¹ hg.inv =
      (centralPointNatIso g hg :
        𝟭 (FGComoduleCat.{u, v, w} R H) ≅ 𝟭 (FGComoduleCat.{u, v, w} R H)).symm := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [centralPointNatIso_hom_app_apply, Iso.symm_hom, centralPointNatIso_inv_app_apply]

end NatIso

section Monoidal

variable (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g)

private theorem centralPointMor_tensorUnit :
    centralPointMor g hg (𝟙_ (FGComoduleCat.{u, v, u} R H)) = 𝟙 _ :=
  ConcreteCategory.hom_ext _ _ fun r ↦ by
    rw [centralPointMor_apply, ConcreteCategory.id_apply]
    -- The coaction of the unit object is the trivial one, by definition.
    let _ := Comodule.trivial (R := R) (C := H) (M := R)
    exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one r
      (Comodule.trivial_coact_apply r) g

private theorem centralPointMor_tensorObj (M N : FGComoduleCat.{u, v, u} R H) :
    centralPointMor g hg (M ⊗ N) = centralPointMor g hg M ⊗ₘ centralPointMor g hg N := by
  refine hom_ext_toLinearMap (TensorProduct.ext' fun m n ↦ ?_)
  rw [hom_toLinearMap_apply, hom_toLinearMap_apply, tensorHom_tmul, centralPointMor_apply,
    centralPointMor_apply, centralPointMor_apply]
  -- The coaction of `M ⊗ N` is the one of `Comodule.tensor`, by definition.
  exact Comodule.basePointsRepresentation_tensor_tmul g m n

/-- The action of a central point is compatible with tensor products. -/
instance : NatTrans.IsMonoidal
    (centralPointNatIso g hg : 𝟭 (FGComoduleCat.{u, v, u} R H) ≅ 𝟭 _).hom where
  unit := by
    rw [Functor.LaxMonoidal.id_ε, centralPointNatIso_hom_app_eq_mor, centralPointMor_tensorUnit]
    exact Category.id_comp _
  tensor M N := by
    rw [Functor.LaxMonoidal.id_μ, centralPointNatIso_hom_app_eq_mor,
      centralPointNatIso_hom_app_eq_mor, centralPointNatIso_hom_app_eq_mor]
    exact (Category.id_comp _).trans
      ((centralPointMor_tensorObj g hg M N).trans (Category.comp_id _).symm)

end Monoidal

end FGComoduleCat

end TauCeti
