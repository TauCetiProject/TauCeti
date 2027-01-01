/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Products of finite-type commutative Hopf algebras

This file packages the tensor product of two finite-type commutative Hopf algebras as another
object of `FiniteTypeCommHopfAlgCat`. On affine group schemes this is the coordinate algebra
of the direct product. The Hopf-algebra structure is Mathlib's tensor-product Hopf algebra;
the finite-type input is Mathlib's stability of finite type under base change, followed by
transitivity of finite type along `R → H₁ → H₁ ⊗[R] H₂`.

The coordinate inclusions `H₁ → H₁ ⊗[R] H₂` and `H₂ → H₁ ⊗[R] H₂` are also bundled as
morphisms in `FiniteTypeCommHopfAlgCat`. The points of the finite-type product are identified
with pairs of points by the existing product-points equivalence from
`TauCeti.Algebra.AlgebraicGroup.Product`.

The coordinate inclusions are injective over any commutative base ring by
`Bialgebra.TensorProduct.includeLeft_injective` and
`Bialgebra.TensorProduct.includeRight_injective`. Over a field,
`HopfIdeal.eq_augmentation_of_comap_includeLeft_of_comap_includeRight` shows that a closed
subgroup of a product is trivial when both projection images are trivial, by identifying its
Hopf ideal with the augmentation ideal.

Affine group schemes of finite type remain finite type under products.

The binary tensor product has the coproduct universal property in the coordinate category.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti

universe u v w

namespace FiniteTypeCommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The tensor product of two finite-type commutative algebras is finite type over the base. -/
theorem tensorProduct_finiteType (A B : Type v) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A] [Algebra.FiniteType R B] :
    Algebra.FiniteType R (A ⊗[R] B) :=
  Algebra.FiniteType.trans (R := R) (S := A) (A := A ⊗[R] B) inferInstance inferInstance

/-- The tensor product of two finite-type commutative Hopf algebras, bundled as a finite-type
commutative Hopf algebra.

Contravariantly, this is the coordinate-Hopf-algebra model for the product of the represented
affine group schemes. -/
noncomputable abbrev tensorProduct (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    FiniteTypeCommHopfAlgCat.{u, v} R :=
  letI : Algebra.FiniteType R (H ⊗[R] K) := tensorProduct_finiteType (R := R) H K
  of R (H ⊗[R] K)

/-- Tensor products preserve isomorphisms of finite-type commutative Hopf algebras: the
isomorphism and its inverse are the tensor products of the maps of the two factors. This is the
lift of `CommHopfAlgCat.tensorProductCongr` to the full subcategory. -/
noncomputable def tensorProductCongr
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    tensorProduct H K ≅ tensorProduct H' K' :=
  ObjectProperty.isoMk _ <| _root_.CommHopfAlgCat.tensorProductCongr
    ((finiteTypeCommHopfAlgProperty R).ι.mapIso e) ((finiteTypeCommHopfAlgProperty R).ι.mapIso f)

/-- Forgetting the finite-type condition sends `tensorProductCongr e f` to the tensor product
`CommHopfAlgCat.tensorProductCongr` of the underlying isomorphisms. -/
@[simp]
theorem ι_mapIso_tensorProductCongr
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    (finiteTypeCommHopfAlgProperty R).ι.mapIso (tensorProductCongr e f) =
      _root_.CommHopfAlgCat.tensorProductCongr ((finiteTypeCommHopfAlgProperty R).ι.mapIso e)
        ((finiteTypeCommHopfAlgProperty R).ι.mapIso f) :=
  (rfl)

/-- The morphism of commutative Hopf algebras underlying `tensorProductCongr e f`. -/
theorem ι_map_tensorProductCongr_hom
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    (finiteTypeCommHopfAlgProperty R).ι.map (tensorProductCongr e f).hom =
      (_root_.CommHopfAlgCat.tensorProductCongr ((finiteTypeCommHopfAlgProperty R).ι.mapIso e)
        ((finiteTypeCommHopfAlgProperty R).ι.mapIso f)).hom :=
  congrArg Iso.hom (ι_mapIso_tensorProductCongr e f)

/-- The bialgebra map underlying `tensorProductCongr e f` is the tensor product of the bialgebra
maps underlying `e` and `f`. -/
@[simp]
theorem toBialgHom_tensorProductCongr_hom
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    toBialgHom (tensorProductCongr e f).hom =
      Bialgebra.TensorProduct.map (toBialgHom e.hom) (toBialgHom f.hom) :=
  _root_.CommHopfAlgCat.tensorProductCongr_hom_hom _ _

/-- The bialgebra map underlying the inverse of `tensorProductCongr e f` is the tensor product of
the bialgebra maps underlying the inverses of `e` and `f`. -/
@[simp]
theorem toBialgHom_tensorProductCongr_inv
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    toBialgHom (tensorProductCongr e f).inv =
      Bialgebra.TensorProduct.map (toBialgHom e.inv) (toBialgHom f.inv) :=
  _root_.CommHopfAlgCat.tensorProductCongr_inv_hom _ _

/-- The inverse of a tensor-product isomorphism is the tensor product of the inverses. -/
@[simp]
theorem tensorProductCongr_symm
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    (tensorProductCongr e f).symm = tensorProductCongr e.symm f.symm :=
  (finiteTypeCommHopfAlgProperty R).ι.mapIso_injective <| by
    simp only [Functor.mapIso_symm, ι_mapIso_tensorProductCongr,
      _root_.CommHopfAlgCat.tensorProductCongr_symm]

/-- The tensor product of two identity isomorphisms is the identity isomorphism. -/
@[simp]
theorem tensorProductCongr_refl (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    tensorProductCongr (Iso.refl H) (Iso.refl K) = Iso.refl (tensorProduct H K) :=
  (finiteTypeCommHopfAlgProperty R).ι.mapIso_injective <| by
    simp only [Functor.mapIso_refl, ι_mapIso_tensorProductCongr,
      _root_.CommHopfAlgCat.tensorProductCongr_refl]
    rfl

/-- Tensor-product isomorphisms compose factorwise. -/
theorem tensorProductCongr_trans
    {H H' H'' K K' K'' : FiniteTypeCommHopfAlgCat.{u, v} R}
    (e : H ≅ H') (e' : H' ≅ H'') (f : K ≅ K') (f' : K' ≅ K'') :
    tensorProductCongr e f ≪≫ tensorProductCongr e' f' =
      tensorProductCongr (e ≪≫ e') (f ≪≫ f') :=
  (finiteTypeCommHopfAlgProperty R).ι.mapIso_injective <| by
    simp only [Functor.mapIso_trans, ι_mapIso_tensorProductCongr,
      _root_.CommHopfAlgCat.tensorProductCongr_trans]

/-- The left coordinate inclusion `H → H ⊗[R] K`, bundled in the finite-type commutative
Hopf-algebra category. On points this is the first projection from product points. -/
noncomputable abbrev includeLeft (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    H ⟶ tensorProduct H K :=
  letI : Algebra.FiniteType R (H ⊗[R] K) := tensorProduct_finiteType (R := R) H K
  ofHom (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H) (H₂ := K))

/-- The right coordinate inclusion `K → H ⊗[R] K`, bundled in the finite-type commutative
Hopf-algebra category. On points this is the second projection from product points. -/
noncomputable abbrev includeRight (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    K ⟶ tensorProduct H K :=
  letI : Algebra.FiniteType R (H ⊗[R] K) := tensorProduct_finiteType (R := R) H K
  ofHom (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H) (H₂ := K))

/-- The left coordinate inclusion sends `h` to `h ⊗ 1`. -/
@[simp]
theorem includeLeft_apply (H K : FiniteTypeCommHopfAlgCat.{u, v} R) (h : H) :
    toBialgHom (includeLeft H K) h = h ⊗ₜ[R] (1 : K) :=
  Bialgebra.TensorProduct.includeLeft_apply h

/-- The right coordinate inclusion sends `k` to `1 ⊗ k`. -/
@[simp]
theorem includeRight_apply (H K : FiniteTypeCommHopfAlgCat.{u, v} R) (k : K) :
    toBialgHom (includeRight H K) k = (1 : H) ⊗ₜ[R] k :=
  Bialgebra.TensorProduct.includeRight_apply k

/-- A tensor-product isomorphism carries the left coordinate inclusion to the left coordinate
inclusion. -/
@[reassoc (attr := simp)]
theorem includeLeft_comp_tensorProductCongr_hom
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    includeLeft H K ≫ (tensorProductCongr e f).hom = e.hom ≫ includeLeft H' K' :=
  (finiteTypeCommHopfAlgProperty R).ι.map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, ι_map_tensorProductCongr_hom]
    -- By definition, the inclusion of the finite-type category carries `includeLeft` to
    -- `CommHopfAlgCat.includeLeft`.
    exact _root_.CommHopfAlgCat.includeLeft_comp_tensorProductCongr_hom
      ((finiteTypeCommHopfAlgProperty R).ι.mapIso e) ((finiteTypeCommHopfAlgProperty R).ι.mapIso f)

/-- A tensor-product isomorphism carries the right coordinate inclusion to the right coordinate
inclusion. -/
@[reassoc (attr := simp)]
theorem includeRight_comp_tensorProductCongr_hom
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    includeRight H K ≫ (tensorProductCongr e f).hom = f.hom ≫ includeRight H' K' :=
  (finiteTypeCommHopfAlgProperty R).ι.map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, ι_map_tensorProductCongr_hom]
    -- By definition, the inclusion of the finite-type category carries `includeRight` to
    -- `CommHopfAlgCat.includeRight`.
    exact _root_.CommHopfAlgCat.includeRight_comp_tensorProductCongr_hom
      ((finiteTypeCommHopfAlgProperty R).ι.mapIso e) ((finiteTypeCommHopfAlgProperty R).ι.mapIso f)

/-- The inverse of a tensor-product isomorphism carries the left coordinate inclusion to the
left coordinate inclusion. -/
@[reassoc (attr := simp)]
theorem includeLeft_comp_tensorProductCongr_inv
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    includeLeft H' K' ≫ (tensorProductCongr e f).inv = e.inv ≫ includeLeft H K := by
  simpa only [← tensorProductCongr_symm, Iso.symm_hom] using
    includeLeft_comp_tensorProductCongr_hom e.symm f.symm

/-- The inverse of a tensor-product isomorphism carries the right coordinate inclusion to the
right coordinate inclusion. -/
@[reassoc (attr := simp)]
theorem includeRight_comp_tensorProductCongr_inv
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    includeRight H' K' ≫ (tensorProductCongr e f).inv = f.inv ≫ includeRight H K := by
  simpa only [← tensorProductCongr_symm, Iso.symm_hom] using
    includeRight_comp_tensorProductCongr_hom e.symm f.symm

variable (A : CommAlgCat.{w} R)

/-- The product-points equivalence for the finite-type tensor-product object. -/
noncomputable def pointsMulEquiv (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    HopfAlgebra.points (R := R) (H := tensorProduct H K) A ≃*
      HopfAlgebra.points (R := R) (H := H) A × HopfAlgebra.points (R := R) (H := K) A :=
  AffineGroup.Product.pointsMulEquiv (R := R) (H₁ := H) (H₂ := K) (A := A)

/-- The first component of `pointsMulEquiv` is induced by the left coordinate inclusion. -/
@[simp]
theorem pointsMulEquiv_fst
    (H K : FiniteTypeCommHopfAlgCat.{u, v} R)
    (f : HopfAlgebra.points (R := R) (H := tensorProduct H K) A) :
    (pointsMulEquiv A H K f).1 =
      (((pointsFunctor (R := R)).map (includeLeft H K).op).app A f) := by
  apply WithConv.ofConv_injective
  ext h
  rw [pointsMulEquiv, AffineGroup.Product.pointsMulEquiv_apply,
    BialgHom.mapDomain_apply_apply]
  exact (pointsFunctor_map_app_apply_apply (R := R) (φ := (includeLeft H K).op) A f h).symm

/-- The second component of `pointsMulEquiv` is induced by the right coordinate inclusion. -/
@[simp]
theorem pointsMulEquiv_snd
    (H K : FiniteTypeCommHopfAlgCat.{u, v} R)
    (f : HopfAlgebra.points (R := R) (H := tensorProduct H K) A) :
    (pointsMulEquiv A H K f).2 =
      (((pointsFunctor (R := R)).map (includeRight H K).op).app A f) := by
  apply WithConv.ofConv_injective
  ext k
  rw [pointsMulEquiv, AffineGroup.Product.pointsMulEquiv_apply,
    BialgHom.mapDomain_apply_apply]
  exact (pointsFunctor_map_app_apply_apply (R := R) (φ := (includeRight H K).op) A f k).symm

/-- The inverse of `pointsMulEquiv` is Mathlib's tensor-product product map. -/
@[simp]
theorem pointsMulEquiv_symm_apply (H K : FiniteTypeCommHopfAlgCat.{u, v} R)
    (p : HopfAlgebra.points (R := R) (H := H) A × HopfAlgebra.points (R := R) (H := K) A) :
    (pointsMulEquiv A H K).symm p =
      toConv (Algebra.TensorProduct.productMap p.1.ofConv p.2.ofConv) :=
  AffineGroup.Product.pointsMulEquiv_symm_apply (R := R) (H₁ := H) (H₂ := K) (A := A) p

variable {B : CommAlgCat.{w} R}

/-- The product-points equivalence is natural in the value algebra: post-composing a point of
the product by `φ`, then splitting it into its two factor points, agrees with splitting first
and then post-composing each factor point by `φ`. -/
theorem pointsMulEquiv_mapValue (H K : FiniteTypeCommHopfAlgCat.{u, v} R) (φ : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := tensorProduct H K) A) :
    pointsMulEquiv B H K (AlgHom.mapValue (H := tensorProduct H K) φ f) =
      (AlgHom.mapValue (H := H) φ (pointsMulEquiv A H K f).1,
        AlgHom.mapValue (H := K) φ (pointsMulEquiv A H K f).2) :=
  AffineGroup.Product.pointsMulEquiv_mapValue (R := R) (H₁ := H) (H₂ := K) φ f

/-- First-component form of `pointsMulEquiv_mapValue`. -/
theorem pointsMulEquiv_mapValue_fst (H K : FiniteTypeCommHopfAlgCat.{u, v} R) (φ : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := tensorProduct H K) A) :
    (pointsMulEquiv B H K (AlgHom.mapValue (H := tensorProduct H K) φ f)).1 =
      AlgHom.mapValue (H := H) φ (pointsMulEquiv A H K f).1 :=
  AffineGroup.Product.pointsMulEquiv_mapValue_fst (R := R) (H₁ := H) (H₂ := K) φ f

/-- Second-component form of `pointsMulEquiv_mapValue`. -/
theorem pointsMulEquiv_mapValue_snd (H K : FiniteTypeCommHopfAlgCat.{u, v} R) (φ : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := tensorProduct H K) A) :
    (pointsMulEquiv B H K (AlgHom.mapValue (H := tensorProduct H K) φ f)).2 =
      AlgHom.mapValue (H := K) φ (pointsMulEquiv A H K f).2 :=
  AffineGroup.Product.pointsMulEquiv_mapValue_snd (R := R) (H₁ := H) (H₂ := K) φ f

/-- The inverse product-points map is natural in the value algebra: assembling an `A`-valued
product point from a pair of factor points and post-composing by `φ` is the same as
post-composing both factor points by `φ` and then assembling the resulting `B`-valued point. -/
theorem mapValue_pointsMulEquiv_symm_apply (H K : FiniteTypeCommHopfAlgCat.{u, v} R)
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := H) A × HopfAlgebra.points (R := R) (H := K) A) :
    AlgHom.mapValue (H := tensorProduct H K) φ ((pointsMulEquiv A H K).symm p) =
      (pointsMulEquiv B H K).symm
        (AlgHom.mapValue (H := H) φ p.1, AlgHom.mapValue (H := K) φ p.2) :=
  AffineGroup.Product.mapValue_pointsMulEquiv_symm_apply (R := R) (H₁ := H) (H₂ := K) φ p

section Coproduct

variable {H K L : FiniteTypeCommHopfAlgCat.{u, v} R}

/-- The morphism out of the tensor product determined by a morphism on each factor. -/
noncomputable def tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) : tensorProduct H K ⟶ L :=
  ObjectProperty.homMk (_root_.CommHopfAlgCat.tensorProductDesc f.hom g.hom)

/-- The underlying bialgebra map of the induced morphism multiplies the images of both factors. -/
theorem toBialgHom_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    toBialgHom (tensorProductDesc f g) =
      (Bialgebra.mulBialgHom R L).comp
        (Bialgebra.TensorProduct.map (toBialgHom f) (toBialgHom g)) :=
  _root_.CommHopfAlgCat.tensorProductDesc_hom f.hom g.hom

/-- The morphism induced by a pair of maps sends a pure tensor to the product of its images. -/
@[simp↓] theorem tensorProductDesc_apply_tmul (f : H ⟶ L) (g : K ⟶ L) (x : H) (y : K) :
    toBialgHom (tensorProductDesc f g) (x ⊗ₜ[R] y) = toBialgHom f x * toBialgHom g y :=
  _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul f.hom g.hom x y

/-- Restricting the induced morphism to the left tensor factor recovers its left input. -/
@[reassoc (attr := simp)] theorem includeLeft_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    includeLeft H K ≫ tensorProductDesc f g = f := by
  apply (finiteTypeCommHopfAlgProperty R).ι.map_injective
  exact _root_.CommHopfAlgCat.includeLeft_tensorProductDesc f.hom g.hom

/-- Restricting the induced morphism to the right tensor factor recovers its right input. -/
@[reassoc (attr := simp)] theorem includeRight_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    includeRight H K ≫ tensorProductDesc f g = g := by
  apply (finiteTypeCommHopfAlgProperty R).ι.map_injective
  exact _root_.CommHopfAlgCat.includeRight_tensorProductDesc f.hom g.hom

/-- A morphism out of the tensor product is determined by its restrictions to the factors. -/
@[ext] theorem tensorProduct_hom_ext {f g : tensorProduct H K ⟶ L}
    (hl : includeLeft H K ≫ f = includeLeft H K ≫ g)
    (hr : includeRight H K ≫ f = includeRight H K ≫ g) : f = g := by
  apply (finiteTypeCommHopfAlgProperty R).ι.map_injective
  exact _root_.CommHopfAlgCat.tensorProduct_hom_ext (congrArg (fun h ↦ h.hom) hl)
    (congrArg (fun h ↦ h.hom) hr)

/-- The factor maps exhibit the tensor product as a binary coproduct, by reflection
along the fully faithful inclusion into all commutative Hopf algebras. -/
noncomputable def tensorProductIsColimit (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    Limits.IsColimit (Limits.BinaryCofan.mk (includeLeft H K) (includeRight H K)) :=
  Limits.isColimitOfReflectsOfMapIsColimit (finiteTypeCommHopfAlgProperty R).ι
    (includeLeft H K) (includeRight H K)
    (_root_.CommHopfAlgCat.tensorProductIsColimit H.obj K.obj)

end Coproduct

end FiniteTypeCommHopfAlgCat

namespace HopfIdeal

variable {k : Type u} [Field k]

/-- A closed subgroup of a direct product is trivial if both projection images are trivial.
Equivalently, a Hopf ideal whose inverse images along both coordinate inclusions are the
augmentation ideals is itself the augmentation ideal. -/
theorem eq_augmentation_of_comap_includeLeft_of_comap_includeRight
    {H K : FiniteTypeCommHopfAlgCat.{u, v} k}
    (I : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H K))
    (hH : I.comap (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.includeLeft H K)) = augmentation k H)
    (hK : I.comap (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.includeRight H K)) = augmentation k K) :
    I = augmentation k (FiniteTypeCommHopfAlgCat.tensorProduct H K) := by
  let P := FiniteTypeCommHopfAlgCat.tensorProduct H K
  let Q := FiniteTypeCommHopfAlgCat.quotient P I
  let q := (CommHopfAlgCat.mkQuotient P.obj I).hom.toAlgHom
  have hqH (x : H) : q (x ⊗ₜ[k] (1 : K)) = algebraMap k Q (Coalgebra.counit x) := by
    exact AlgHom.apply_eq_counit_of_augmentation_le_ker
      (q.comp Algebra.TensorProduct.includeLeft) (fun x hx ↦ by
        have hx' := mem_comap.mp (hH ▸ mem_toIdeal.mp hx)
        rw [FiniteTypeCommHopfAlgCat.includeLeft_apply] at hx'
        exact (CommHopfAlgCat.mkQuotient_eq_zero_iff P.obj I _).mpr hx') x
  have hqK (y : K) : q ((1 : H) ⊗ₜ[k] y) = algebraMap k Q (Coalgebra.counit y) := by
    exact AlgHom.apply_eq_counit_of_augmentation_le_ker
      (q.comp Algebra.TensorProduct.includeRight) (fun y hy ↦ by
        have hy' := mem_comap.mp (hK ▸ mem_toIdeal.mp hy)
        rw [FiniteTypeCommHopfAlgCat.includeRight_apply] at hy'
        exact (CommHopfAlgCat.mkQuotient_eq_zero_iff P.obj I _).mpr hy') y
  have hq : q = (Algebra.ofId k Q).comp (Bialgebra.counitAlgHom k P) := by
    apply Algebra.TensorProduct.ext
    · ext x
      simpa [P, Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul] using hqH x
    · ext y
      simpa [P, Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul] using hqK y
  apply le_antisymm (le_augmentation k P I)
  intro x hx
  apply (CommHopfAlgCat.mkQuotient_eq_zero_iff P.obj I x).mp
  have hx0 := (mem_augmentation k P).mp hx
  have h := DFunLike.congr_fun hq x
  simpa only [q, AlgHom.comp_apply, Algebra.ofId_apply, Bialgebra.counitAlgHom_apply,
    BialgHom.coe_toAlgHom, hx0, map_zero] using h

end HopfIdeal

end TauCeti
