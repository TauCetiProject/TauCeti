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
over `L`. This file constructs the extension on coordinate Hopf algebras, and proves that it is
compatible with composition, with the maps on points, with inner automorphisms, and with
automorphisms of `K` and `L` over `k`. The map `G(K) → G(L)` on points is
`TauCeti.GaloisPoints.mapValue`.

For example, `k` is a nonarchimedean local field, `K` its maximal unramified extension, and `L` the
completion of `K`, with the Frobenius automorphisms of `K` and `L`.

## Main definitions

* `TauCeti.CommHopfAlgCat.extendScalars L f`: the extension to `L` of a homomorphism `f` over `K`.
* `TauCeti.CommHopfAlgCat.extendScalarsIso L e`: the same for isomorphisms.

## Main results

* `TauCeti.CommHopfAlgCat.scalarConj_extendScalars`: compatibility with automorphisms of `K`
  and `L`.
* `TauCeti.GaloisPoints.extendScalars_conjIso_hom`: the extension of the inner automorphism of a
  point of `G(K)` is the inner automorphism of its image in `G(L)`.
* `TauCeti.GaloisPoints.mapOver_extendScalars`: compatibility with the maps on points.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

variable {k : Type u} {K : Type v} (L : Type w) [CommRing k] [CommRing K] [CommRing L] [Algebra k K]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] {H G G' : _root_.CommHopfAlgCat.{v} k}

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
  simp only [extendScalars, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  rw [baseChangeTowerIso_inv_apply, baseChangeMap_apply_tmul, baseChangeTowerIso_hom_one_tmul]

/-- The extension of the identity is the identity. -/
@[simp]
theorem extendScalars_id :
    extendScalars L (𝟙 (baseChange (K := K) H)) = 𝟙 (baseChange (K := L) H) := by
  rw [extendScalars, baseChangeMap_id, Category.id_comp, Iso.inv_hom_id]

/-- The extension of a composite is the composite of the extensions. -/
@[simp, reassoc]
theorem extendScalars_comp (f : baseChange (K := K) H ⟶ baseChange (K := K) G)
    (g : baseChange (K := K) G ⟶ baseChange (K := K) G') :
    extendScalars L (f ≫ g) = extendScalars L f ≫ extendScalars L g := by
  simp only [extendScalars, baseChangeMap_comp, Category.assoc, Iso.hom_inv_id_assoc]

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

/-- The extension of the identity isomorphism is the identity isomorphism. -/
@[simp]
theorem extendScalarsIso_refl :
    extendScalarsIso L (Iso.refl (baseChange (K := K) H)) = Iso.refl (baseChange (K := L) H) :=
  Iso.ext (extendScalars_id L)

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
  simp only [_root_.CommHopfAlgCat.hom_ofHom, BialgHom.scalarConj_one_tmul]
  rw [extendScalars_hom_one_tmul, key, extendScalars_hom_one_tmul]
  simp only [_root_.CommHopfAlgCat.hom_ofHom, BialgHom.scalarConj_one_tmul]

end CommHopfAlgCat

namespace GaloisPoints

open TauCeti.CommHopfAlgCat

variable {k K : Type u} (L : Type u) [CommRing k] [CommRing K] [CommRing L] [Algebra k K]
  [Algebra k L] [Algebra K L] [IsScalarTower k K L] {H G : _root_.CommHopfAlgCat.{u} k}

/-- The maps on points of a homomorphism over `K` and of its extension to `L` agree on `G(K)`. -/
@[simp]
theorem mapOver_extendScalars (f : baseChange (K := K) G ⟶ baseChange (K := K) H)
    (g : GaloisPoints k H K) :
    mapOver (extendScalars L f) (mapValue H (IsScalarTower.toAlgHom k K L) g) =
      mapValue G (IsScalarTower.toAlgHom k K L) (mapOver f g) := by
  ext a
  rw [equiv_symm_mapOver_apply, extendScalars_hom_one_tmul, baseChangeEquiv_mapValue_map,
    equiv_symm_mapValue_apply, equiv_symm_mapOver_apply]

/-- The extension to `L` of the inner automorphism `Ad(g)` of `G_K`, for `g ∈ G(K)`, is the inner
automorphism of `G_L` given by the image of `g` in `G(L)`. -/
@[simp]
theorem extendScalars_conjIso_hom (g : GaloisPoints k H K) :
    extendScalars L (conjIso g).hom =
      (conjIso (mapValue H (IsScalarTower.toAlgHom k K L) g)).hom := by
  -- The inner automorphism over `K` is that of a `K`-rational point of `G_K`.
  let p := ofRational K (baseChange (K := K) H) L (baseChangeEquiv k K H g)
  have hext : baseChangeMap (K := L) (conjIso g).hom = (conjIso p).hom := by
    rw [conjIso_def g, conjIso_ofRational]
  -- The tower comparison carries this point to the image of `g` in `G(L)`.
  have hp : (_root_.CommHopfAlgCat.Hom.mapPointsFunctor (baseChangeTowerIso k L H).inv).app
      (.of L L) (baseChangeEquiv K L _ p) =
        baseChangeEquiv k L H (mapValue H (IsScalarTower.toAlgHom k K L) g) := by
    refine WithConv.ext (Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ ?_))
    have h := _root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply
      (baseChangeTowerIso k L H).inv (.of L L) (baseChangeEquiv K L _ p) (1 ⊗ₜ a)
    rw [baseChangeTowerIso_inv_apply] at h
    exact h.trans (by simp [p, AlgHom.pointsBaseChange_apply_tmul])
  -- So the comparison intertwines the two inner automorphisms, by naturality.
  have hnat := _root_.CommHopfAlgCat.Hom.innerConjugationIso_hom_comp
    (baseChangeTowerIso k L H).inv (baseChangeEquiv K L _ p)
  rw [hp, ← conjIso_def, ← conjIso_def] at hnat
  rw [extendScalars, hext, ← reassoc_of% hnat, Iso.inv_hom_id, Category.comp_id]

end GaloisPoints

end TauCeti
