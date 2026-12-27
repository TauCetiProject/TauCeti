/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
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

Conversely, a point of `G` with values in any `R`-algebra that acts on a faithful representation by
a scalar is central.

## Main declarations

* `TauCeti.HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul`: a point that acts on a
  faithful representation by a scalar is central.
* `TauCeti.HopfAlgebra.IsCentralPoint.comoduleHom`: the action of a central point on a comodule, as
  a morphism of comodules.
* `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso`: the action of a central point as a natural
  automorphism of the identity functor. It is monoidal.
* `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_hom_app`,
  `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_inv_app`: its components.
* `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_hom_app_eq_smul_id`,
  `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_hom_app_eq_smul_id_of_endOfPoint`: the
  component at a representation on which the point acts by a scalar.
* `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_one`,
  `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_mul`,
  `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_symm`: compatibility with the product and the
  inverse of points.
* `TauCeti.HopfAlgebra.IsCentralPoint.comoduleNatIso_hom_comp_hom_of_mul_self_eq_one`: a central
  point of square one gives an automorphism of square one.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v w

/-- **A point that acts on a faithful representation by a scalar is central.** Here `g` is a point
with values in an algebra `A`, and it acts on `A ⊗[R] V` as multiplication by `a : A`. -/
theorem isCentralPoint_of_endOfPoint_one_tmul_eq_tmul {R H V : Type u} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [AddCommMonoid V] [Module R V] [Comodule R H V]
    (hV : Comodule.IsFaithful (k := R) (H := H) (V := V)) {A : Type w} [CommRing A] [Algebra R A]
    {g : WithConv (H →ₐ[R] A)} {a : A}
    (hg : ∀ v : V, Comodule.endOfPoint V g.ofConv (1 ⊗ₜ v) = a ⊗ₜ v) : IsCentralPoint g := by
  refine (isCentralPoint_def g).mpr fun B _ _ φ h ↦ ?_
  -- After change of scalars `g` acts by `φ a`, which commutes with the linear action of `h`.
  have hφ : Comodule.endOfPoint V (AlgHom.mapValue φ g).ofConv = φ a • LinearMap.id := by
    ext v
    have h := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint V φ g.ofConv) (1 ⊗ₜ v)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hg, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one] at h
    simpa [TensorProduct.smul_tmul', AlgHom.mapValue_apply] using h.symm
  refine Comodule.pointsAction_injective_of_isFaithful hV (LinearEquiv.toLinearMap_injective ?_)
  simp only [Comodule.pointsAction_toLinearMap, Comodule.endOfPoint_convMul, hφ,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]

namespace IsCentralPoint

section Comodule

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]
  {g : WithConv (H →ₐ[R] R)}

variable (M) in
/-- **The action of a central point is a morphism of comodules.** -/
noncomputable def comoduleHom (hg : IsCentralPoint g) : Comodule.Hom R H M M :=
  LinearMap.coactComponentEndOfCentral g.ofConv.toLinearMap hg.lid_rTensor_comp_comul

@[simp]
theorem comoduleHom_apply (hg : IsCentralPoint g) (m : M) :
    hg.comoduleHom M m = Comodule.basePointsRepresentation (H := H) M g m :=
  (LinearMap.coactComponentEndOfCentral_apply _ _ m).trans <|
    (Comodule.coactComponent_apply _ m).trans
      (Comodule.basePointsRepresentation_apply_eq_tensorComponent g m).symm

/-- The underlying linear map of `comoduleHom` is the action of the point. -/
@[simp]
theorem comoduleHom_toLinearMap (hg : IsCentralPoint g) :
    (hg.comoduleHom M).toLinearMap = Comodule.basePointsRepresentation (H := H) M g :=
  LinearMap.ext hg.comoduleHom_apply

end Comodule

section FGComoduleCat

open FGComoduleCat

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

section NatIso

variable {g : WithConv (H →ₐ[R] R)} (hg : IsCentralPoint g)
  (M : FGComoduleCat.{u, v, w} R H)

/-- The action of a central point on one representation, as an isomorphism. -/
private noncomputable def comoduleIso : M ≅ M where
  hom := ofHom (hg.comoduleHom M)
  inv := ofHom (hg.inv.comoduleHom M)
  hom_inv_id := ConcreteCategory.hom_ext _ _ fun m ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
    exact (hg.inv.comoduleHom_apply _).trans <|
      (congrArg _ (hg.comoduleHom_apply m)).trans
        (Representation.inv_self_apply _ g m)
  inv_hom_id := ConcreteCategory.hom_ext _ _ fun m ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply]
    exact (hg.comoduleHom_apply _).trans <|
      (congrArg _ (hg.inv.comoduleHom_apply m)).trans
        (Representation.self_inv_apply _ g m)

variable {M} in
private theorem comp_ofHom_comoduleHom {N : FGComoduleCat.{u, v, w} R H} (f : M ⟶ N) :
    f ≫ ofHom (hg.comoduleHom N) = ofHom (hg.comoduleHom M) ≫ f :=
  ConcreteCategory.hom_ext _ _ fun m ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact (hg.comoduleHom_apply _).trans <|
      (Comodule.Hom.map_basePointsRepresentation f.hom g m).symm.trans
        (congrArg f (hg.comoduleHom_apply m).symm)

/-- **The action of a central point on all representations**, as a natural automorphism of the
identity functor. -/
noncomputable def comoduleNatIso :
    𝟭 (FGComoduleCat.{u, v, w} R H) ≅ 𝟭 (FGComoduleCat.{u, v, w} R H) :=
  NatIso.ofComponents (fun M ↦ hg.comoduleIso M) fun f ↦ comp_ofHom_comoduleHom hg f

/-- On each representation, the automorphism is the action `comoduleHom` of the point. -/
@[simp]
theorem comoduleNatIso_hom_app : hg.comoduleNatIso.hom.app M = ofHom (hg.comoduleHom M) :=
  NatIso.ofComponents_hom_app _ _ M

/-- On each representation, the inverse automorphism is the action `comoduleHom` of the inverse
point. -/
@[simp]
theorem comoduleNatIso_inv_app :
    hg.comoduleNatIso.inv.app M = ofHom (hg.inv.comoduleHom M) :=
  NatIso.ofComponents_inv_app _ _ M

-- Not `@[simp]`: `Functor.id_obj` rewrites the left-hand side.
/-- The automorphism acts on the elements of a representation as the point does. -/
theorem comoduleNatIso_hom_app_apply (m : M) :
    hg.comoduleNatIso.hom.app M m = Comodule.basePointsRepresentation (H := H) M g m := by
  rw [comoduleNatIso_hom_app]
  exact (ofHom_apply _ m).trans (hg.comoduleHom_apply m)

-- Not `@[simp]`: `Functor.id_obj` rewrites the left-hand side.
/-- The inverse automorphism acts on the elements of a representation as the inverse point does. -/
theorem comoduleNatIso_inv_app_apply (m : M) :
    hg.comoduleNatIso.inv.app M m = Comodule.basePointsRepresentation (H := H) M g⁻¹ m := by
  rw [comoduleNatIso_inv_app]
  exact (ofHom_apply _ m).trans (hg.inv.comoduleHom_apply m)

variable {M} in
/-- If a central point acts on `M` by the scalar `c`, then the automorphism is `c • 𝟙 M` on `M`. -/
theorem comoduleNatIso_hom_app_eq_smul_id {c : R}
    (hM : ∀ m : M, Comodule.basePointsRepresentation (H := H) M g m = c • m) :
    hg.comoduleNatIso.hom.app M = c • 𝟙 M := by
  rw [comoduleNatIso_hom_app]
  refine hom_ext_toLinearMap (LinearMap.ext fun m ↦ ?_)
  rw [ofHom_hom, comoduleHom_toLinearMap, hM, hom_smul, ComoduleCat.toLinearMap_smul,
    toLinearMap_id, LinearMap.smul_apply, LinearMap.id_apply]

variable {M} in
/-- If a central point acts on `R ⊗[R] M` by the scalar `c`, then the automorphism is `c • 𝟙 M` on
`M`. -/
theorem comoduleNatIso_hom_app_eq_smul_id_of_endOfPoint {c : R}
    (hM : Comodule.endOfPoint M g.ofConv = c • LinearMap.id) :
    hg.comoduleNatIso.hom.app M = c • 𝟙 M :=
  hg.comoduleNatIso_hom_app_eq_smul_id fun m ↦ by
    rw [Comodule.basePointsRepresentation_apply, hM, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, TensorProduct.lid_tmul, one_smul]

/-- The unit point acts by the identity. -/
@[simp]
theorem comoduleNatIso_one :
    (isCentralPoint_one : IsCentralPoint (1 : WithConv (H →ₐ[R] R))).comoduleNatIso =
      Iso.refl (𝟭 (FGComoduleCat.{u, v, w} R H)) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [comoduleNatIso_hom_app_apply, map_one, one_apply_eq_self, Iso.refl_hom,
    NatTrans.id_app, ConcreteCategory.id_apply]

/-- The product of two central points acts by the composite of their actions. -/
theorem comoduleNatIso_mul {g' : WithConv (H →ₐ[R] R)} (hg' : IsCentralPoint g') :
    (hg.mul hg').comoduleNatIso =
      (hg'.comoduleNatIso ≪≫ hg.comoduleNatIso :
        𝟭 (FGComoduleCat.{u, v, w} R H) ≅ 𝟭 (FGComoduleCat.{u, v, w} R H)) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [comoduleNatIso_hom_app_apply, map_mul, mul_apply_eq_comp, Iso.trans_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, comoduleNatIso_hom_app_apply,
    comoduleNatIso_hom_app_apply]

/-- If the square of a central point is the unit point, then the square of its action is the
identity. -/
theorem comoduleNatIso_hom_comp_hom_of_mul_self_eq_one (h : g * g = 1) :
    (hg.comoduleNatIso : 𝟭 (FGComoduleCat.{u, v, w} R H) ≅ _).hom ≫ hg.comoduleNatIso.hom =
      𝟙 _ := by
  have h1 {g' : WithConv (H →ₐ[R] R)} (hg' : IsCentralPoint g') (h' : g' = 1) :
      hg'.comoduleNatIso = Iso.refl (𝟭 (FGComoduleCat.{u, v, w} R H)) := by
    subst h'
    exact comoduleNatIso_one
  rw [← Iso.trans_hom, ← comoduleNatIso_mul, h1 _ h, Iso.refl_hom]

/-- The inverse of the action of a central point is the action of the inverse point. -/
theorem comoduleNatIso_symm :
    (hg.comoduleNatIso :
        𝟭 (FGComoduleCat.{u, v, w} R H) ≅ 𝟭 (FGComoduleCat.{u, v, w} R H)).symm =
      hg.inv.comoduleNatIso := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ConcreteCategory.hom_ext _ _ fun m ↦ ?_))
  rw [comoduleNatIso_hom_app_apply, Iso.symm_hom, comoduleNatIso_inv_app_apply]

end NatIso

section Monoidal

variable {g : WithConv (H →ₐ[R] R)} (hg : IsCentralPoint g)

private theorem ofHom_comoduleHom_tensorUnit :
    ofHom (hg.comoduleHom (𝟙_ (FGComoduleCat.{u, v, u} R H) :)) = 𝟙 _ :=
  ConcreteCategory.hom_ext _ _ fun r ↦ by
    rw [ofHom_apply, comoduleHom_apply, ConcreteCategory.id_apply]
    -- The coaction of the unit object is the trivial one, by definition.
    let _ := Comodule.trivial (R := R) (C := H) (M := R)
    exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one r
      (Comodule.trivial_coact_apply r) g

private theorem ofHom_comoduleHom_tensorObj (M N : FGComoduleCat.{u, v, u} R H) :
    ofHom (hg.comoduleHom (M ⊗ N :)) =
      ofHom (hg.comoduleHom M) ⊗ₘ ofHom (hg.comoduleHom N) := by
  refine hom_ext_toLinearMap (TensorProduct.ext' fun m n ↦ ?_)
  rw [hom_toLinearMap_apply, hom_toLinearMap_apply, tensorHom_tmul, ofHom_apply, ofHom_apply,
    ofHom_apply, comoduleHom_apply, comoduleHom_apply, comoduleHom_apply]
  -- The coaction of `M ⊗ N` is the one of `Comodule.tensor`, by definition.
  exact Comodule.basePointsRepresentation_tensor_tmul g m n

/-- The action of a central point is compatible with tensor products. -/
instance : NatTrans.IsMonoidal
    (hg.comoduleNatIso : 𝟭 (FGComoduleCat.{u, v, u} R H) ≅ 𝟭 _).hom where
  unit := by
    rw [Functor.LaxMonoidal.id_ε, comoduleNatIso_hom_app, ofHom_comoduleHom_tensorUnit]
    exact Category.id_comp _
  tensor M N := by
    rw [Functor.LaxMonoidal.id_μ, comoduleNatIso_hom_app,
      comoduleNatIso_hom_app, comoduleNatIso_hom_app]
    exact (Category.id_comp _).trans
      ((ofHom_comoduleHom_tensorObj hg M N).trans (Category.comp_id _).symm)

end Monoidal

end FGComoduleCat

end IsCentralPoint

end TauCeti.HopfAlgebra
