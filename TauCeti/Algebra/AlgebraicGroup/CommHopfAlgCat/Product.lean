/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.Tensor.Product

import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic

/-!
# Tensor products of commutative Hopf algebras

For commutative Hopf algebras `H` and `K` over `R`, the tensor product `H ⊗[R] K` is the coordinate
Hopf algebra of the direct product `Spec H × Spec K` of affine group schemes. This file collects
constructions on these tensor products in `CommHopfAlgCat R`.

For `H : CommHopfAlgCat R`, `CommHopfAlgCat.swapEnd H` swaps the two factors of `H ⊗[R] H`,
representing `(g₁, g₂) ↦ (g₂, g₁)` on `Spec H × Spec H`. For isomorphisms `e : H ≅ H'` and
`f : K ≅ K'`, `CommHopfAlgCat.tensorProductCongr e f` is the isomorphism `H ⊗[R] K ≅ H' ⊗[R] K'`
given by the tensor product of the two maps, representing the product `e × f` of the induced
isomorphisms of group schemes.

## Main declarations

* `CommHopfAlgCat.tensorProductDesc` and `CommHopfAlgCat.tensorProduct_hom_ext`: a map out of
  the tensor product is uniquely determined by the maps on its two factors.
* `CommHopfAlgCat.map_tensorProductDesc_range_mapIncl`: the image of `S ⊗ T` under this map is the
  product of the images of `S` and `T`.

* `CommHopfAlgCat.swapEnd`, `swapEnd_comp_swapEnd`, `swapEnd_comp_mulBialgHom`: the factor-swap
  endomorphism, its involutivity, and its invariance on multiplication `H ⊗[R] H ⟶ H`.
* `CommHopfAlgCat.tensorProductCongr`: the tensor product of two isomorphisms, with
  `tensorProductCongr_refl`, `tensorProductCongr_symm` and `tensorProductCongr_trans`, and
  `tensorProductCongr_hom_comp_self_eq_id_iff`: `e ⊗ f` is an involution exactly when `e` and `f`
  are. `includeLeft_comp_tensorProductCongr_hom` and `includeRight_comp_tensorProductCongr_hom`
  describe it on the two factors. The construction and its basic API generalize those of
  `TauCeti.FiniteTypeCommHopfAlgCat.tensorProductCongr` to all of `CommHopfAlgCat R`; the
  finite-type isomorphism is defined as the lift of this one.
-/

public section

open CategoryTheory TensorProduct

universe u v

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{v} R)

/-- The factor-swapping endomorphism `x ⊗ₜ y ↦ y ⊗ₜ x` of `H ⊗[R] H`. -/
noncomputable def swapEnd : CommHopfAlgCat.of R (H ⊗[R] H) ⟶ CommHopfAlgCat.of R (H ⊗[R] H) :=
  CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.comm R H H).toBialgHom

/-- Underlying bialgebra morphism of `swapEnd H`. -/
@[simp]
theorem swapEnd_hom : (swapEnd H).hom = (Bialgebra.TensorProduct.comm R H H).toBialgHom :=
  CommHopfAlgCat.hom_ofHom _

/-- Swapping the two tensor factors twice is the identity. -/
@[reassoc (attr := simp)]
theorem swapEnd_comp_swapEnd : swapEnd H ≫ swapEnd H = 𝟙 (CommHopfAlgCat.of R (H ⊗[R] H)) :=
  CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl

/-- Multiplication `H ⊗[R] H →ₐc[R] H` is invariant under `swapEnd H`. -/
@[reassoc (attr := simp)]
theorem swapEnd_comp_mulBialgHom :
    swapEnd H ≫ CommHopfAlgCat.ofHom (Bialgebra.mulBialgHom R H) =
      CommHopfAlgCat.ofHom (Bialgebra.mulBialgHom R H) :=
  CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    Algebra.TensorProduct.ext' fun x y ↦ mul_comm y x

section Coproduct

variable {H K L : CommHopfAlgCat.{v} R}

/-- The left coproduct injection of commutative Hopf algebras. -/
noncomputable abbrev includeLeft (H K : CommHopfAlgCat.{v} R) :
    H ⟶ of R (H ⊗[R] K) :=
  ofHom (TauCeti.Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H) (H₂ := K))

/-- The right coproduct injection of commutative Hopf algebras. -/
noncomputable abbrev includeRight (H K : CommHopfAlgCat.{v} R) :
    K ⟶ of R (H ⊗[R] K) :=
  ofHom (TauCeti.Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H) (H₂ := K))

/-- The map from the tensor product induced by a pair of commutative Hopf algebra maps. -/
noncomputable def tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) : of R (H ⊗[R] K) ⟶ L :=
  ofHom ((Bialgebra.mulBialgHom R L).comp (Bialgebra.TensorProduct.map f.hom g.hom))

/-- The underlying bialgebra map of the coproduct morphism. -/
theorem tensorProductDesc_hom (f : H ⟶ L) (g : K ⟶ L) :
    (tensorProductDesc f g).hom =
      (Bialgebra.mulBialgHom R L).comp (Bialgebra.TensorProduct.map f.hom g.hom) :=
  hom_ofHom _

/-- The induced morphism multiplies the images of a pure tensor's two factors. -/
@[simp↓] theorem tensorProductDesc_apply_tmul (f : H ⟶ L) (g : K ⟶ L) (x : H) (y : K) :
    (tensorProductDesc f g).hom (x ⊗ₜ[R] y) = f.hom x * g.hom y := by
  rw [tensorProductDesc_hom, BialgHom.comp_apply]
  simp

/-- The morphism out of `H ⊗ K` given by `f` and `g` maps the image of `S ⊗ T` to the product of
the images of `S` and `T`. -/
theorem map_tensorProductDesc_range_mapIncl (f : H ⟶ L) (g : K ⟶ L) (S : Submodule R H)
    (T : Submodule R K) :
    (LinearMap.range (TensorProduct.mapIncl S T)).map
        (tensorProductDesc f g).hom.toAlgHom.toLinearMap =
      S.map f.hom.toAlgHom.toLinearMap * T.map g.hom.toAlgHom.toLinearMap := by
  rw [TensorProduct.range_mapIncl, Submodule.map_map₂, Submodule.mul_eq_map₂,
    Submodule.map₂_map_map]
  exact congrArg (Submodule.map₂ · S T) <| LinearMap.ext₂ fun x y ↦
    tensorProductDesc_apply_tmul f g x y

/-- Restriction of the induced morphism to the left factor. -/
@[reassoc (attr := simp)] theorem includeLeft_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    includeLeft H K ≫ tensorProductDesc f g = f := by
  apply hom_ext
  ext x
  simp only [hom_comp, BialgHom.comp_apply, includeLeft, hom_ofHom,
    TauCeti.Bialgebra.TensorProduct.includeLeft_apply]
  rw [tensorProductDesc_apply_tmul f g, map_one, mul_one]

/-- Restriction of the induced morphism to the right factor. -/
@[reassoc (attr := simp)] theorem includeRight_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    includeRight H K ≫ tensorProductDesc f g = g := by
  apply hom_ext
  ext x
  simp only [hom_comp, BialgHom.comp_apply, includeRight, hom_ofHom,
    TauCeti.Bialgebra.TensorProduct.includeRight_apply]
  rw [tensorProductDesc_apply_tmul f g, map_one, one_mul]

/-- Two morphisms from a tensor product agree if they agree on both factors. -/
theorem tensorProduct_hom_ext {f g : of R (H ⊗[R] K) ⟶ L}
    (hl : includeLeft H K ≫ f = includeLeft H K ≫ g)
    (hr : includeRight H K ≫ f = includeRight H K ≫ g) : f = g := by
  apply hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext
  · simpa only [includeLeft, hom_comp, hom_ofHom, BialgHom.comp_toAlgHom,
      TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom] using
      congrArg (fun h ↦ h.hom.toAlgHom) hl
  · have hr' := congrArg (fun h ↦ h.hom.toAlgHom) hr
    simp only [includeRight, hom_comp, hom_ofHom, BialgHom.comp_toAlgHom,
      TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom] at hr'
    apply AlgHom.ext
    intro x
    simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] using DFunLike.congr_fun hr' x

/-- The factor maps exhibit the tensor product as a binary coproduct. -/
noncomputable def tensorProductIsColimit (H K : CommHopfAlgCat.{v} R) :
    Limits.IsColimit (Limits.BinaryCofan.mk (includeLeft H K) (includeRight H K)) :=
  Limits.BinaryCofan.IsColimit.mk _ tensorProductDesc
    includeLeft_tensorProductDesc includeRight_tensorProductDesc fun f g _ hl hr ↦
      tensorProduct_hom_ext (hl.trans (includeLeft_tensorProductDesc f g).symm)
        (hr.trans (includeRight_tensorProductDesc f g).symm)

end Coproduct

section TensorProductCongr

variable {H H' H'' K K' K'' : CommHopfAlgCat.{v} R}

/-- The tensor product of the inverses of `e` and `f` is a left inverse of the tensor product of
`e` and `f`. Applied to `e` and `f` and to their inverses, this gives both inverse laws of
`tensorProductCongr`. -/
private theorem map_inv_comp_map_hom (e : H ≅ H') (f : K ≅ K') :
    (Bialgebra.TensorProduct.map e.inv.hom f.inv.hom).comp
        (Bialgebra.TensorProduct.map e.hom.hom f.hom.hom) = BialgHom.id R (H ⊗[R] K) := by
  simp only [TauCeti.Bialgebra.TensorProduct.map_comp_map_eq_id_iff, ← CommHopfAlgCat.hom_comp,
    Iso.hom_inv_id, TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id, and_self]

/-- **The tensor product of two isomorphisms of commutative Hopf algebras**: for `e : H ≅ H'`
and `f : K ≅ K'`, the isomorphism `H ⊗[R] K ≅ H' ⊗[R] K'` sending `x ⊗ₜ y` to `e x ⊗ₜ f y`. Its
inverse is the tensor product of the inverses. On affine group schemes it is the product of the
two isomorphisms. The finite-type isomorphism `TauCeti.FiniteTypeCommHopfAlgCat.tensorProductCongr`
is lifted from this construction. -/
noncomputable def tensorProductCongr (e : H ≅ H') (f : K ≅ K') :
    CommHopfAlgCat.of R (H ⊗[R] K) ≅ CommHopfAlgCat.of R (H' ⊗[R] K') where
  hom := CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map e.hom.hom f.hom.hom)
  inv := CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map e.inv.hom f.inv.hom)
  hom_inv_id := by
    simpa only [CommHopfAlgCat.ofHom_comp, CommHopfAlgCat.ofHom_id] using
      congrArg CommHopfAlgCat.ofHom (map_inv_comp_map_hom e f)
  inv_hom_id := by
    simpa only [Iso.symm_hom, Iso.symm_inv, CommHopfAlgCat.ofHom_comp, CommHopfAlgCat.ofHom_id]
      using congrArg CommHopfAlgCat.ofHom (map_inv_comp_map_hom e.symm f.symm)

/-- The bialgebra map underlying `tensorProductCongr e f` is the tensor product of the bialgebra
maps underlying `e` and `f`. -/
@[simp]
theorem tensorProductCongr_hom_hom (e : H ≅ H') (f : K ≅ K') :
    (tensorProductCongr e f).hom.hom = Bialgebra.TensorProduct.map e.hom.hom f.hom.hom :=
  CommHopfAlgCat.hom_ofHom _

/-- The bialgebra map underlying the inverse of `tensorProductCongr e f` is the tensor product of
the bialgebra maps underlying the inverses of `e` and `f`. -/
@[simp]
theorem tensorProductCongr_inv_hom (e : H ≅ H') (f : K ≅ K') :
    (tensorProductCongr e f).inv.hom = Bialgebra.TensorProduct.map e.inv.hom f.inv.hom :=
  CommHopfAlgCat.hom_ofHom _

/-- A tensor product of isomorphisms carries the left inclusion to the left inclusion. -/
@[reassoc (attr := simp)]
theorem includeLeft_comp_tensorProductCongr_hom (e : H ≅ H') (f : K ≅ K') :
    includeLeft H K ≫ (tensorProductCongr e f).hom = e.hom ≫ includeLeft H' K' := by
  apply hom_ext
  simp only [hom_comp, tensorProductCongr_hom_hom, hom_ofHom,
    TauCeti.Bialgebra.TensorProduct.map_comp_includeLeft]

/-- A tensor product of isomorphisms carries the right inclusion to the right inclusion. -/
@[reassoc (attr := simp)]
theorem includeRight_comp_tensorProductCongr_hom (e : H ≅ H') (f : K ≅ K') :
    includeRight H K ≫ (tensorProductCongr e f).hom = f.hom ≫ includeRight H' K' := by
  apply hom_ext
  simp only [hom_comp, tensorProductCongr_hom_hom, hom_ofHom,
    TauCeti.Bialgebra.TensorProduct.map_comp_includeRight]

/-- The inverse of a tensor product of isomorphisms is the tensor product of the inverses. -/
@[simp]
theorem tensorProductCongr_symm (e : H ≅ H') (f : K ≅ K') :
    (tensorProductCongr e f).symm = tensorProductCongr e.symm f.symm :=
  (rfl)

/-- The tensor product of two identity isomorphisms is the identity. -/
@[simp]
theorem tensorProductCongr_refl (H K : CommHopfAlgCat.{v} R) :
    tensorProductCongr (Iso.refl H) (Iso.refl K) = Iso.refl (CommHopfAlgCat.of R (H ⊗[R] K)) := by
  ext : 2
  rw [tensorProductCongr_hom_hom]
  apply BialgHom.coe_toAlgHom_injective
  rw [Bialgebra.TensorProduct.map_toAlgHom]
  exact Algebra.TensorProduct.map_id

/-- Tensor products of isomorphisms compose factorwise. -/
theorem tensorProductCongr_trans (e : H ≅ H') (e' : H' ≅ H'') (f : K ≅ K') (f' : K' ≅ K'') :
    tensorProductCongr e f ≪≫ tensorProductCongr e' f' =
      tensorProductCongr (e ≪≫ e') (f ≪≫ f') := by
  ext : 2
  simp only [Iso.trans_hom, CommHopfAlgCat.hom_comp, tensorProductCongr_hom_hom,
    TauCeti.Bialgebra.TensorProduct.map_comp]

/-- **Products of involutions.** The tensor product `e ⊗ f` of two automorphisms squares to the
identity if and only if both `e` and `f` do. -/
@[simp]
theorem tensorProductCongr_hom_comp_self_eq_id_iff (e : H ≅ H) (f : K ≅ K) :
    (tensorProductCongr e f).hom ≫ (tensorProductCongr e f).hom =
        𝟙 (CommHopfAlgCat.of R (H ⊗[R] K)) ↔
      e.hom ≫ e.hom = 𝟙 H ∧ f.hom ≫ f.hom = 𝟙 K := by
  simp only [CommHopfAlgCat.hom_ext_iff, CommHopfAlgCat.hom_comp, tensorProductCongr_hom_hom]
  exact TauCeti.Bialgebra.TensorProduct.map_comp_map_eq_id_iff

end TensorProductCongr

end CommHopfAlgCat
