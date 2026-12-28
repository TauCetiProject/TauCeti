/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation

/-!
# Extension of scalars for homomorphisms that are not defined over the ground ring

Let `k → K → L` be commutative rings and let `G` and `G'` be affine groups over `k`. A homomorphism
`G_K → G'_K` over `K`, which need not be defined over `k`, extends to a homomorphism `G_L → G'_L`
over `L`. This file constructs the extension on coordinate Hopf algebras, together with the map
`G(K) → G(L)` on points, and proves that they are compatible with composition, with the maps on
points, with inner automorphisms, and with automorphisms of `K` and `L` over `k`.

For example, `k` is a nonarchimedean local field, `K` its maximal unramified extension, and `L` the
completion of `K`, with the Frobenius automorphisms of `K` and `L`.

## Main definitions

* `TauCeti.CommHopfAlgCat.extendScalars L f`: the extension to `L` of a homomorphism `f` over `K`.
* `TauCeti.CommHopfAlgCat.extendScalarsIso L e`: the same for isomorphisms.
* `TauCeti.GaloisPoints.extendScalars k K L H`: the map `G(K) → G(L)`.

## Main results

* `TauCeti.CommHopfAlgCat.scalarConj_extendScalars`: compatibility with automorphisms of `K`
  and `L`.
* `TauCeti.GaloisPoints.extendScalars_conjIso_hom`: the extension of the inner automorphism of a
  point of `G(K)` is the inner automorphism of its image in `G(L)`.
* `TauCeti.GaloisPoints.extendScalars_ofRational`: the composite `G(k) → G(K) → G(L)`.
* `TauCeti.GaloisPoints.mapOver_extendScalars`: compatibility with the maps on points.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

variable {k K : Type u} (L : Type u) [CommRing k] [CommRing K] [CommRing L] [Algebra k K]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] {H G G' : _root_.CommHopfAlgCat.{u} k}

namespace CommHopfAlgCat

/-- The extension to `L` of a morphism `K ⊗[k] H ⟶ K ⊗[k] G` over `K`. In terms of the affine groups
this extends a homomorphism over `K`, which need not be defined over `k`, to `L`. -/
noncomputable def extendScalars (f : baseChange (K := K) H ⟶ baseChange (K := K) G) :
    baseChange (K := L) H ⟶ baseChange (K := L) G :=
  (baseChangeTowerIso k L H).inv ≫ baseChangeMap (K := L) f ≫ (baseChangeTowerIso k L G).hom

/-- The value of the extension at `1 ⊗ a` is the image in `L ⊗[k] G` of the value of the original
morphism. This determines the extension. -/
@[simp]
theorem extendScalars_hom_one_tmul (f : baseChange (K := K) H ⟶ baseChange (K := K) G) (a : H) :
    (extendScalars L f).hom (1 ⊗ₜ a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k G)
        (f.hom (1 ⊗ₜ a)) := by
  rw [extendScalars, _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, BialgHom.comp_apply, baseChangeTowerIso_inv_apply,
    baseChangeMap_apply_tmul, baseChangeTowerIso_hom_one_tmul]

/-- The extension of the identity is the identity. -/
@[simp]
theorem extendScalars_id :
    extendScalars L (𝟙 (baseChange (K := K) H)) = 𝟙 (baseChange (K := L) H) := by
  rw [extendScalars, ← baseChangeFunctor_map, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- The extension of a composite is the composite of the extensions. -/
@[reassoc]
theorem extendScalars_comp (f : baseChange (K := K) H ⟶ baseChange (K := K) G)
    (g : baseChange (K := K) G ⟶ baseChange (K := K) G') :
    extendScalars L (f ≫ g) = extendScalars L f ≫ extendScalars L g := by
  have h : baseChangeMap (K := L) (f ≫ g) =
      baseChangeMap (K := L) f ≫ baseChangeMap (K := L) g := by
    rw [← baseChangeFunctor_map, CategoryTheory.Functor.map_comp, baseChangeFunctor_map,
      baseChangeFunctor_map]
  simp only [extendScalars, h, Category.assoc, Iso.hom_inv_id_assoc]

/-- The extension of a morphism defined over `k` is its scalar extension to `L`. -/
@[simp]
theorem extendScalars_baseChangeMap (f : H ⟶ G) :
    extendScalars L (baseChangeMap (K := K) f) = baseChangeMap (K := L) f := by
  rw [extendScalars, Iso.inv_comp_eq,
    _root_.CommHopfAlgCat.Hom.baseChangeTowerIso_hom_naturality]

/-- The extension to `L` of an isomorphism over `K`. -/
noncomputable def extendScalarsIso (e : baseChange (K := K) H ≅ baseChange (K := K) G) :
    baseChange (K := L) H ≅ baseChange (K := L) G where
  hom := extendScalars L e.hom
  inv := extendScalars L e.inv
  hom_inv_id := by rw [← extendScalars_comp, e.hom_inv_id, extendScalars_id]
  inv_hom_id := by rw [← extendScalars_comp, e.inv_hom_id, extendScalars_id]

/-- The morphism underlying the extension of an isomorphism is the extension of the morphism. -/
@[simp]
theorem extendScalarsIso_hom (e : baseChange (K := K) H ≅ baseChange (K := K) G) :
    (extendScalarsIso L e).hom = extendScalars L e.hom :=
  (rfl)

/-- The inverse of the extension of an isomorphism is the extension of the inverse. -/
@[simp]
theorem extendScalarsIso_inv (e : baseChange (K := K) H ≅ baseChange (K := K) G) :
    (extendScalarsIso L e).inv = extendScalars L e.inv :=
  (rfl)

/-- If `σ` is the restriction to `K` of the automorphism `τ` of `L`, then extension of scalars
intertwines conjugation by `σ` and by `τ`. -/
theorem scalarConj_extendScalars {σ : K ≃ₐ[k] K} {τ : L ≃ₐ[k] L}
    (h : ∀ x, τ (algebraMap K L x) = algebraMap K L (σ x))
    (f : baseChange (K := K) H ⟶ baseChange (K := K) G) :
    (extendScalars L f).hom.scalarConj τ =
      (extendScalars L (_root_.CommHopfAlgCat.ofHom (f.hom.scalarConj σ))).hom := by
  have key (x : K ⊗[k] G) :
      τ • Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k G) x =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k G) (σ • x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp [ScalarAut.smul_tmul, h]
    | add x y hx hy => rw [map_add, ScalarAut.smul_add_tensor, hx, hy, ScalarAut.smul_add_tensor,
        map_add]
  rw [← _root_.CommHopfAlgCat.hom_ofHom ((extendScalars L f).hom.scalarConj τ)]
  refine congrArg _ (baseChange_hom_ext fun a ↦ ?_)
  rw [_root_.CommHopfAlgCat.hom_ofHom, BialgHom.scalarConj_one_tmul, extendScalars_hom_one_tmul,
    extendScalars_hom_one_tmul, _root_.CommHopfAlgCat.hom_ofHom, BialgHom.scalarConj_one_tmul, key]

end CommHopfAlgCat

namespace GaloisPoints

open TauCeti.CommHopfAlgCat

section Points

/- The map on points needs neither inverses in the rings nor commutativity of the coordinate Hopf
algebra. -/

variable {k K : Type*} (L : Type*) [CommSemiring k] [CommSemiring K] [CommSemiring L] [Algebra k K]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] {H : Type*} [Semiring H] [HopfAlgebra k H]

variable (k K H) in
/-- The map `G(K) → G(L)` on the points of an affine group `G = Spec H` over `k`, for a tower
`k → K → L`. -/
noncomputable def extendScalars : GaloisPoints k H K →* GaloisPoints k H L :=
  (equiv k H L).toMonoidHom.comp <|
    (AlgHom.mapValue (IsScalarTower.toAlgHom k K L)).comp (equiv k H K).symm.toMonoidHom

/-- The point of `G(L)` given by `g ∈ G(K)` is the composite of `g` with `K → L`. -/
theorem equiv_symm_extendScalars (g : GaloisPoints k H K) :
    (equiv k H L).symm (extendScalars k K L H g) =
      AlgHom.mapValue (IsScalarTower.toAlgHom k K L) ((equiv k H K).symm g) := by
  simp [extendScalars, -AlgHom.mapValue_apply]

/-- The values of the image in `G(L)` of a point of `G(K)`. -/
@[simp]
theorem equiv_symm_extendScalars_apply (g : GaloisPoints k H K) (a : H) :
    ((equiv k H L).symm (extendScalars k K L H g)).ofConv a =
      algebraMap K L (((equiv k H K).symm g).ofConv a) := by
  rw [equiv_symm_extendScalars]
  simp

/-- If `K → L` is injective, then `G(K) → G(L)` is injective. -/
theorem extendScalars_injective (h : Function.Injective (algebraMap K L)) :
    Function.Injective (extendScalars k K L H) :=
  (equiv k H L).injective.comp <|
    (AlgHom.mapValue_injective (φ := IsScalarTower.toAlgHom k K L) h).comp
      (equiv k H K).symm.injective

/-- The composite `G(k) → G(K) → G(L)` is the extension of scalars `G(k) → G(L)`. -/
@[simp]
theorem extendScalars_ofRational (x : WithConv (H →ₐ[k] k)) :
    extendScalars k K L H (ofRational k H K x) = ofRational k H L x := by
  rw [← (equiv k H L).symm.injective.eq_iff, equiv_symm_extendScalars, ofRational_apply,
    ofRational_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    AlgHom.mapValue_mapValue_ofId]

/-- If `σ` is the restriction to `K` of the automorphism `τ` of `L`, then `G(K) → G(L)` intertwines
their actions. -/
theorem smul_extendScalars {σ : K ≃ₐ[k] K} {τ : L ≃ₐ[k] L}
    (h : ∀ x, τ (algebraMap K L x) = algebraMap K L (σ x)) (g : GaloisPoints k H K) :
    τ • extendScalars k K L H g = extendScalars k K L H (σ • g) := by
  ext a
  simp [h]

/-- The homomorphisms `K ⊗[k] H → K` and `L ⊗[k] H → L` given by a point of `G(K)` and by its image
in `G(L)` are compatible with `K → L`. -/
theorem baseChangeEquiv_extendScalars_map (g : GaloisPoints k H K) (x : K ⊗[k] H) :
    (baseChangeEquiv k L H (extendScalars k K L H g)).ofConv
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K L) (AlgHom.id k H) x) =
      algebraMap K L ((baseChangeEquiv k K H g).ofConv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Points

/-- The maps on points of a homomorphism over `K` and of its extension to `L` agree on `G(K)`. -/
@[simp]
theorem mapOver_extendScalars (f : baseChange (K := K) G ⟶ baseChange (K := K) H)
    (g : GaloisPoints k H K) :
    mapOver (CommHopfAlgCat.extendScalars L f) (extendScalars k K L H g) =
      extendScalars k K L G (mapOver f g) := by
  ext a
  rw [equiv_symm_mapOver_apply, extendScalars_hom_one_tmul, baseChangeEquiv_extendScalars_map,
    equiv_symm_extendScalars_apply, equiv_symm_mapOver_apply]

/-- The extension to `L` of the inner automorphism `Ad(g)` of `G_K`, for `g ∈ G(K)`, is the inner
automorphism of `G_L` given by the image of `g` in `G(L)`. -/
@[simp]
theorem extendScalars_conjIso_hom (g : GaloisPoints k H K) :
    CommHopfAlgCat.extendScalars L (conjIso g).hom =
      (conjIso (extendScalars k K L H g)).hom := by
  -- The inner automorphism over `K` is that of a `K`-rational point of `G_K`.
  let p := ofRational K (baseChange (K := K) H) L (baseChangeEquiv k K H g)
  have hp : (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (baseChangeTowerIso k L H).inv).app
      (.of L L) (baseChangeEquiv K L _ p) = baseChangeEquiv k L H (extendScalars k K L H g) := by
    apply (baseChangeEquiv k L H).symm.injective
    ext a
    rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      equiv_symm_baseChangeEquiv_symm_apply, MulEquiv.symm_apply_apply,
      equiv_symm_extendScalars_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      baseChangeTowerIso_inv_apply]
    simp [p, AlgHom.pointsBaseChange_apply_tmul]
  rw [CommHopfAlgCat.extendScalars, conjIso_def g, ← conjIso_ofRational, conjIso_def, conjIso_def,
    ← hp, ← _root_.CommHopfAlgCat.Hom.innerConjugationIso_hom_comp_assoc, Iso.inv_hom_id,
    Category.comp_id]

end GaloisPoints

end TauCeti
