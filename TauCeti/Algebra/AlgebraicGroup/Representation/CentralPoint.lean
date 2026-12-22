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

* `TauCeti.Comodule.basePointsHom`: the action of a central point on a comodule, as a morphism of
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

namespace Comodule

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Coacting after contracting with `φ` contracts the last factor of the iterated coaction. -/
private theorem coact_tensorComponent_coact (φ : H →ₗ[R] R) (m : M) :
    coact (R := R) (C := H) (LinearMap.tensorComponent φ (coact (R := R) (C := H) m)) =
      (LinearMap.tensorComponent φ ∘ₗ Coalgebra.comul).lTensor M (coact (R := R) (C := H) m) := by
  have h (s : M ⊗[R] H) (c : H) :
      (LinearMap.tensorComponent φ).lTensor M (TensorProduct.assoc R M H H (s ⊗ₜ[R] c)) =
        φ c • s := by
    induction s with
    | tmul x d => simp
    | add s s' hs hs' => rw [TensorProduct.add_tmul, map_add, map_add, hs, hs', smul_add]
  have h' (t : M ⊗[R] H) : coact (R := R) (C := H) (LinearMap.tensorComponent φ t) =
      (LinearMap.tensorComponent φ).lTensor M (TensorProduct.assoc R M H H
        ((coact (R := R) (C := H) (M := M)).rTensor H t)) := by
    induction t with
    | tmul x c => rw [LinearMap.tensorComponent_tmul, map_smul, LinearMap.rTensor_tmul, h]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  rw [h', coassoc_apply, LinearMap.lTensor_comp_apply]

/-- Contracting the comodule factor of a coaction with `φ` contracts the middle factor of the
iterated coaction. -/
private theorem rTensor_tensorComponent_coact (φ : H →ₗ[R] R) (m : M) :
    (LinearMap.tensorComponent φ ∘ₗ coact (R := R) (C := H) (M := M)).rTensor H
        (coact (R := R) (C := H) m) =
      ((TensorProduct.lid R H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ Coalgebra.comul).lTensor M
        (coact (R := R) (C := H) m) := by
  have h (s : M ⊗[R] H) (c : H) :
      ((TensorProduct.lid R H).toLinearMap ∘ₗ φ.rTensor H).lTensor M
          (TensorProduct.assoc R M H H (s ⊗ₜ[R] c)) = LinearMap.tensorComponent φ s ⊗ₜ[R] c := by
    induction s with
    | tmul x d => simp [TensorProduct.smul_tmul]
    | add s s' hs hs' =>
      rw [TensorProduct.add_tmul, map_add, map_add, hs, hs', map_add, TensorProduct.add_tmul]
  have h' (t : M ⊗[R] H) :
      (LinearMap.tensorComponent φ ∘ₗ coact (R := R) (C := H) (M := M)).rTensor H t =
        ((TensorProduct.lid R H).toLinearMap ∘ₗ φ.rTensor H).lTensor M
          (TensorProduct.assoc R M H H ((coact (R := R) (C := H) (M := M)).rTensor H t)) := by
    induction t with
    | tmul x c => rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h, LinearMap.comp_apply]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  rw [h', coassoc_apply, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc]

/-- For a central point `g`, both contractions of the comultiplication with `g` agree. -/
private theorem lid_rTensor_comul {g : WithConv (H →ₐ[R] R)} (hg : HopfAlgebra.IsCentralPoint g) :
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
    (HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq g).mp hg]

variable (M) in
/-- **The action of a central point is a morphism of comodules.** -/
noncomputable def basePointsHom (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g) :
    Hom R H M M where
  toLinearMap := basePointsRepresentation (H := H) M g
  map_coact := by
    have h : basePointsRepresentation (H := H) M g =
        LinearMap.tensorComponent g.ofConv.toLinearMap ∘ₗ coact (R := R) (C := H) (M := M) :=
      LinearMap.ext fun m ↦ basePointsRepresentation_apply_eq_tensorComponent g m
    refine LinearMap.ext fun m ↦ ?_
    rw [h, LinearMap.comp_apply, ← LinearMap.rTensor_def, rTensor_tensorComponent_coact,
      lid_rTensor_comul hg, LinearMap.comp_apply, LinearMap.comp_apply, coact_tensorComponent_coact]

@[simp]
theorem basePointsHom_apply (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g)
    (m : M) : basePointsHom M g hg m = basePointsRepresentation (H := H) M g m := (rfl)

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
      { hom := ⟨Comodule.basePointsHom M g hg⟩
        inv := ⟨Comodule.basePointsHom M g⁻¹ hg.inv⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun m ↦
          Representation.inv_self_apply (Comodule.basePointsRepresentation (H := H) M) g m
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun m ↦
          Representation.self_inv_apply (Comodule.basePointsRepresentation (H := H) M) g m })
    fun f ↦ ConcreteCategory.hom_ext _ _ fun m ↦
      (Comodule.Hom.map_basePointsRepresentation f.hom g m).symm

theorem centralPointNatIso_hom_app_apply (g : WithConv (H →ₐ[R] R))
    (hg : HopfAlgebra.IsCentralPoint g) (M : FGComoduleCat.{u, v, u} R H) (m : M) :
    (centralPointNatIso g hg).hom.app M m =
      Comodule.basePointsRepresentation (H := H) M g m := (rfl)

/-- The action of a central point is compatible with tensor products. -/
instance (g : WithConv (H →ₐ[R] R)) (hg : HopfAlgebra.IsCentralPoint g) :
    NatTrans.IsMonoidal (centralPointNatIso g hg).hom where
  unit := ConcreteCategory.hom_ext _ _ fun r ↦ by
    let _ := Comodule.trivial (R := R) (C := H) (M := R)
    exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one r
      (Comodule.trivial_coact_apply r) g
  tensor M N := hom_ext_toLinearMap <| TensorProduct.ext' fun m n ↦
    Comodule.basePointsRepresentation_tensor_tmul g m n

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
  rfl

end FGComoduleCat

end TauCeti
