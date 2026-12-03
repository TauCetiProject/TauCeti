/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Equiv.Pi
import TauCeti.Algebra.Group.Pi.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation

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

The coordinate inclusions are injective over any commutative base ring, since the counit
projections retract them. Over a field,
`HopfIdeal.eq_augmentation_of_comap_includeLeft_of_comap_includeRight` shows that a closed
subgroup of a product is trivial when both projection images are trivial, by identifying its
Hopf ideal with the augmentation ideal.

Affine group schemes of finite type remain finite type under products.

For arbitrary finite factor families, `iteratedTensorProduct` iterates the binary
`tensorProduct`. Each `includeFactor` is built from `includeLeft` and `includeRight`,
and `finiteProductPointsMulEquiv` uses the binary `pointsMulEquiv`. The induced map
`iteratedTensorProductDesc` is uniquely determined by its restrictions to the factors.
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
  hom_ext <| by
    rw [toBialgHom_comp, toBialgHom_tensorProductCongr_hom]
    exact Bialgebra.TensorProduct.map_comp_includeLeft (toBialgHom e.hom) (toBialgHom f.hom)

/-- A tensor-product isomorphism carries the right coordinate inclusion to the right coordinate
inclusion. -/
@[reassoc (attr := simp)]
theorem includeRight_comp_tensorProductCongr_hom
    {H H' K K' : FiniteTypeCommHopfAlgCat.{u, v} R} (e : H ≅ H') (f : K ≅ K') :
    includeRight H K ≫ (tensorProductCongr e f).hom = f.hom ≫ includeRight H' K' :=
  hom_ext <| by
    rw [toBialgHom_comp, toBialgHom_tensorProductCongr_hom]
    exact Bialgebra.TensorProduct.map_comp_includeRight (toBialgHom e.hom) (toBialgHom f.hom)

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

/-- The left coordinate inclusion is injective over any commutative base ring: applying
the counit to the right tensor factor gives a retraction. -/
theorem includeLeft_injective (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    Function.Injective (toBialgHom (includeLeft H K)) := by
  apply Function.LeftInverse.injective
    (g := Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H) (H₂ := K))
  intro x
  exact DFunLike.congr_fun
    (Bialgebra.TensorProduct.projectLeft_comp_includeLeft
      (R := R) (H₁ := H) (H₂ := K)) x

/-- The right coordinate inclusion is injective over any commutative base ring: applying
the counit to the left tensor factor gives a retraction. -/
theorem includeRight_injective (H K : FiniteTypeCommHopfAlgCat.{u, v} R) :
    Function.Injective (toBialgHom (includeRight H K)) := by
  apply Function.LeftInverse.injective
    (g := Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H) (H₂ := K))
  intro x
  exact DFunLike.congr_fun
    (Bialgebra.TensorProduct.projectRight_comp_includeRight
      (R := R) (H₁ := H) (H₂ := K)) x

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
  letI : Algebra.FiniteType R (H ⊗[R] K) := tensorProduct_finiteType (R := R) H K
  ofHom ((Bialgebra.mulBialgHom R L).comp
      (Bialgebra.TensorProduct.map (toBialgHom f) (toBialgHom g)))

/-- Restricting the induced morphism to the left tensor factor recovers its left input. -/
@[simp] theorem includeLeft_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    includeLeft H K ≫ tensorProductDesc f g = f := by
  apply hom_ext
  ext x
  rw [toBialgHom_comp, BialgHom.comp_apply, includeLeft_apply]
  change Bialgebra.mulBialgHom R L (Bialgebra.TensorProduct.map (toBialgHom f) (toBialgHom g)
    (x ⊗ₜ[R] (1 : K))) = _
  simp

/-- Restricting the induced morphism to the right tensor factor recovers its right input. -/
@[simp] theorem includeRight_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) :
    includeRight H K ≫ tensorProductDesc f g = g := by
  apply hom_ext
  ext x
  rw [toBialgHom_comp, BialgHom.comp_apply, includeRight_apply]
  change Bialgebra.mulBialgHom R L (Bialgebra.TensorProduct.map (toBialgHom f) (toBialgHom g)
    ((1 : H) ⊗ₜ[R] x)) = _
  simp

/-- A morphism out of the tensor product is determined by its restrictions to the factors. -/
theorem tensorProduct_hom_ext {f g : tensorProduct H K ⟶ L}
    (hl : includeLeft H K ≫ f = includeLeft H K ≫ g)
    (hr : includeRight H K ≫ f = includeRight H K ≫ g) : f = g := by
  apply hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    have hx := congrArg (fun h => toBialgHom h x) hl
    simp only [toBialgHom_comp, BialgHom.comp_apply] at hx
    rw [includeLeft_apply H K x] at hx
    exact hx
  · apply AlgHom.ext
    intro x
    have hx := congrArg (fun h => toBialgHom h x) hr
    simp only [toBialgHom_comp, BialgHom.comp_apply] at hx
    rw [includeRight_apply H K x] at hx
    exact hx

end Coproduct

namespace FinTensor

/-- The tensor product of the coordinate algebras of a finite family of affine group schemes. -/
noncomputable def finiteProduct (R : Type u) [CommRing R] :
    {n : ℕ} → (Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) → FiniteTypeCommHopfAlgCat.{u, u} R
  | 0, _ => of R R
  | n + 1, H => tensorProduct (H 0)
      (finiteProduct R (fun i : Fin n => H i.succ))

/-- The tensor product of an empty family has coordinate algebra the ground ring. -/
theorem finiteProduct_zero (R : Type u) [CommRing R]
    (H : Fin 0 → FiniteTypeCommHopfAlgCat.{u, u} R) :
    finiteProduct R H = of R R := by
  rfl

/-- Prepending a factor forms the binary tensor product with the remaining factors. -/
theorem finiteProduct_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → FiniteTypeCommHopfAlgCat.{u, u} R) :
    finiteProduct R H = tensorProduct (H 0) (finiteProduct R (fun j => H j.succ)) := by
  rfl

/-- The points of the iterated tensor product form the product of its factors' point groups. -/
private noncomputable def finiteProductPointsMulEquiv (R : Type u) [CommRing R]
    (A : CommAlgCat.{v} R) :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) →
      HopfAlgebra.points (R := R) (H := finiteProduct R H) A ≃*
        (∀ i, HopfAlgebra.points (R := R) (H := H i) A)
  | 0, _ => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 1
      left_inv := fun _ => WithConv.ofConv_injective (Subsingleton.elim (α := R →ₐ[R] A) _ _)
      right_inv := fun _ => funext (fun i => Fin.elim0 i)
      map_mul' := fun _ _ => funext (fun i => Fin.elim0 i) }
  | n + 1, H =>
      let T := fun i : Fin n => H i.succ
      (FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) (finiteProduct R T)).trans
        (((MulEquiv.refl _).prodCongr (finiteProductPointsMulEquiv R A T)).trans
          (Fin.consMulEquiv (fun i => HopfAlgebra.points (R := R) (H := H i) A)))

/-- The coordinate map contravariantly representing projection to factor i. -/
private noncomputable def includeFactor (R : Type u) [CommRing R] :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) → (i : Fin n) →
      H i ⟶ finiteProduct R H
  | 0, _, i => Fin.elim0 i
  | n + 1, H, i =>
    let T := fun j : Fin n => H j.succ
    Fin.cases (includeLeft (H 0) (finiteProduct R T))
      (fun j => includeFactor R T j ≫ includeRight (H 0) (finiteProduct R T)) i

private theorem includeFactor_succ (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin (n + 1) → FiniteTypeCommHopfAlgCat.{u, u} R) (j : Fin n) :
    includeFactor R H j.succ = includeFactor R (fun i => H i.succ) j ≫
      includeRight (H 0) (finiteProduct R (fun i => H i.succ)) := rfl

/-- The algebra morphism specified on the factors of a finite tensor product. -/
private noncomputable def finiteProductDesc (R : Type u) [CommRing R]
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} :
    {n : ℕ} → (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) →
      ((i : Fin n) → H i ⟶ L) → (finiteProduct R H ⟶ L)
  | 0, _, _ => ofHom (Bialgebra.unitBialgHom R L)
  | n + 1, H, f => tensorProductDesc (f 0)
      (finiteProductDesc R (fun i : Fin n => H i.succ) (fun i => f i.succ))

/-- The induced morphism restricts to the prescribed morphism on every factor. -/
private theorem includeFactor_finiteProductDesc (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) {L : FiniteTypeCommHopfAlgCat.{u, u} R}
    (f : ∀ i, H i ⟶ L) (i : Fin n) : includeFactor R H i ≫ finiteProductDesc R H f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact includeLeft_tensorProductDesc _ _
    · let T := fun i : Fin n => H i.succ
      let g := finiteProductDesc R T (fun i => f i.succ)
      change (includeFactor R T j ≫ includeRight (H 0) (finiteProduct R T)) ≫
        tensorProductDesc (f 0) g = _
      rw [Category.assoc, includeRight_tensorProductDesc]
      exact ih _ _ j

/-- Two maps out of a finite tensor product agree if they agree on each factor. -/
private theorem finiteProduct_hom_ext (R : Type u) [CommRing R] {n : ℕ}
    (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R) {L : FiniteTypeCommHopfAlgCat.{u, u} R}
    {f g : finiteProduct R H ⟶ L} (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) :
    f = g := by
  induction n with
  | zero =>
    apply hom_ext
    apply BialgHom.coe_toAlgHom_injective
    exact Subsingleton.elim (α := R →ₐ[R] L) _ _
  | succ n ih =>
    apply tensorProduct_hom_ext
    · exact h 0
    · apply ih
      intro j
      have hj := h j.succ
      let T := fun i : Fin n => H i.succ
      let r := includeRight (H 0) (finiteProduct R T)
      change (includeFactor R T j ≫ r) ≫ (f : tensorProduct (H 0) (finiteProduct R T) ⟶ L) =
        (includeFactor R T j ≫ r) ≫ (g : tensorProduct (H 0) (finiteProduct R T) ⟶ L) at hj
      exact (Category.assoc (includeFactor R T j) r f).symm.trans
        (hj.trans (Category.assoc (includeFactor R T j) r g))

private theorem finiteProductPointsMulEquiv_succ_apply (R : Type u) [CommRing R]
    (A : CommAlgCat.{v} R) {n : ℕ} (H : Fin (n + 1) → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := finiteProduct R H) A) :
    finiteProductPointsMulEquiv R A H p =
      let T := fun i : Fin n => H i.succ
      let q := FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) (finiteProduct R T) p
      Fin.cons q.1 (finiteProductPointsMulEquiv R A T q.2) :=
  Fin.consMulEquiv_apply _ _

/-- A product point restricts to its factor along the corresponding coordinate morphism. -/
private theorem finiteProductPointsMulEquiv_apply (R : Type u) [CommRing R] (A : CommAlgCat.{v} R)
    {n : ℕ} (H : Fin n → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := finiteProduct R H) A) (i : Fin n) :
    finiteProductPointsMulEquiv R A H p i =
      ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let T := fun j : Fin n => H j.succ
    let B := finiteProduct R T
    let q := FiniteTypeCommHopfAlgCat.pointsMulEquiv A (H 0) B p
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finiteProductPointsMulEquiv_succ_apply]
      exact FiniteTypeCommHopfAlgCat.pointsMulEquiv_fst A (H 0) B p
    · rw [finiteProductPointsMulEquiv_succ_apply, includeFactor_succ]
      change finiteProductPointsMulEquiv R A T q.2 j =
        ((pointsFunctor (R := R)).map (includeFactor R T j ≫ includeRight (H 0) B).op).app A p
      rw [ih T q.2 j]
      rw [op_comp, Functor.map_comp, NatTrans.comp_app]
      exact congrArg
        (fun z : HopfAlgebra.points (R := R) (H := B) A =>
          ((pointsFunctor (R := R)).map (includeFactor R T j).op).app A z)
        (FiniteTypeCommHopfAlgCat.pointsMulEquiv_snd A (H 0) B p)

end FinTensor

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι]

/-- The finite tensor product of coordinate Hopf algebras represents the product of their groups. -/
noncomputable def iteratedTensorProduct (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    FiniteTypeCommHopfAlgCat.{u, u} R :=
  FinTensor.finiteProduct R (fun j => H ((Finite.equivFin ι).symm j))

/-- A finite tensor product is computed by enumerating the indices. -/
theorem iteratedTensorProduct_def (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    iteratedTensorProduct R H =
      FinTensor.finiteProduct R (fun j => H ((Finite.equivFin ι).symm j)) := by
  rfl

/-- The coordinate inclusion of one factor into a finite tensor product. -/
noncomputable def includeFactor (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    (i : ι) → H i ⟶ iteratedTensorProduct R H :=
  Equiv.piCongrLeft (fun i => H i ⟶ iteratedTensorProduct R H) (Finite.equivFin ι).symm
    (FinTensor.includeFactor R _)

private theorem includeFactor_equivFin (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    (j : Fin (Nat.card ι)) : includeFactor R H ((Finite.equivFin ι).symm j) =
      FinTensor.includeFactor R (fun a => H ((Finite.equivFin ι).symm a)) j :=
  Equiv.piCongrLeft_apply_apply (fun i => H i ⟶ iteratedTensorProduct R H)
    (Finite.equivFin ι).symm _ j

/-- The map out of a finite tensor product determined by the maps on its factors. -/
noncomputable def iteratedTensorProductDesc (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} (f : ∀ i, H i ⟶ L) : iteratedTensorProduct R H ⟶ L :=
  FinTensor.finiteProductDesc R _ (fun j => f ((Finite.equivFin ι).symm j))

/-- Restricting the induced morphism to a factor recovers the prescribed morphism. -/
@[simp] theorem includeFactor_iteratedTensorProductDesc (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} (f : ∀ i, H i ⟶ L) (i : ι) :
    includeFactor R H i ≫ iteratedTensorProductDesc R H f = f i := by
  obtain ⟨j, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  rw [includeFactor_equivFin]
  exact FinTensor.includeFactor_finiteProductDesc R _ _ j

/-- Two maps out of a finite tensor product agree if they agree on every factor. -/
theorem iteratedTensorProduct_hom_ext (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    {L : FiniteTypeCommHopfAlgCat.{u, u} R} {f g : iteratedTensorProduct R H ⟶ L}
    (h : ∀ i, includeFactor R H i ≫ f = includeFactor R H i ≫ g) : f = g := by
  apply FinTensor.finiteProduct_hom_ext R _
  intro j
  have hj := h ((Finite.equivFin ι).symm j)
  rwa [includeFactor_equivFin] at hj

/-- Evaluating a point of the represented product gives a tuple of points of its factors. -/
noncomputable def finiteProductPointsMulEquiv (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R) :
    HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A ≃*
      (∀ i, HopfAlgebra.points (R := R) (H := H i) A) :=
  (FinTensor.finiteProductPointsMulEquiv R A _).trans
    (MulEquiv.piCongrLeft (fun i => HopfAlgebra.points (R := R) (H := H i) A)
      (Finite.equivFin ι).symm)

/-- Evaluating the tuple at one factor is restriction along the corresponding coordinate
inclusion. -/
@[simp] theorem finiteProductPointsMulEquiv_apply (A : CommAlgCat.{v} R)
    (H : ι → FiniteTypeCommHopfAlgCat.{u, u} R)
    (p : HopfAlgebra.points (R := R) (H := iteratedTensorProduct R H) A) (i : ι) :
    finiteProductPointsMulEquiv R A H p i =
      ((pointsFunctor (R := R)).map (includeFactor R H i).op).app A p := by
  obtain ⟨j, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  rw [includeFactor_equivFin]
  let e := (Finite.equivFin ι).symm
  let q := FinTensor.finiteProductPointsMulEquiv R A (fun j => H (e j)) p
  change MulEquiv.piCongrLeft (fun i => HopfAlgebra.points (R := R) (H := H i) A) e q (e j) = _
  rw [MulEquiv.coe_piCongrLeft]
  exact (Equiv.piCongrLeft_apply_apply (fun i => HopfAlgebra.points (R := R) (H := H i) A)
    e q j).trans (FinTensor.finiteProductPointsMulEquiv_apply R A _ p j)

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
