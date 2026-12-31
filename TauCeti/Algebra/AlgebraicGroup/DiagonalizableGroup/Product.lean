/-
Copyright (c) 2026 Robert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-!
# Products of diagonalizable groups

The coordinate Hopf algebra of `D(G × H)` is the tensor product of the coordinate Hopf
algebras of `D(G)` and `D(H)`. This bundles the group-algebra product equivalence
`TauCeti.MonoidAlgebra.prodTensorBialgEquiv` in the finite-type category. The same holds for finite
products (`TauCeti.DiagonalizableGroup.piCoordinateRingIso`), and for the group algebras of
commutative groups that need not be finitely generated
(`TauCeti.DiagonalizableGroup.piMonoidAlgebraIso`). On points this isomorphism is the description of
a character of a product by its restrictions to the factors
(`TauCeti.DiagonalizableGroup.pointsMulEquiv_mapDomainMulEquiv_piMonoidAlgebraIso`). Over a field,
it follows that a product of diagonalizable groups is diagonalizable.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.DiagonalizableGroup

universe u v w

/-- The coordinate Hopf algebra of the product character group is the tensor product
of the two coordinate Hopf algebras. -/
noncomputable def productCoordinateRingIso (R : Type u) [CommRing R]
    (G H : FGCommGrpCat.{v}) :
    coordinateRing R (FGCommGrpCat.of (G × H)) ≅
      FiniteTypeCommHopfAlgCat.tensorProduct (coordinateRing R G) (coordinateRing R H) :=
  ObjectProperty.isoMk _ <| _root_.CommHopfAlgCat.isoMk <|
    MonoidAlgebra.prodTensorBialgEquiv R

/-- A scalar multiple of a character of the product maps to the pure tensor of its two
characters, the scalar being carried by the second factor. -/
@[simp]
theorem productCoordinateRingIso_hom_single (R : Type u) [CommRing R]
    (G H : FGCommGrpCat.{v}) (p : G × H) (r : R) :
    FiniteTypeCommHopfAlgCat.toBialgHom (productCoordinateRingIso R G H).hom
        (_root_.MonoidAlgebra.single p r) =
      _root_.MonoidAlgebra.single p.1 1 ⊗ₜ[R] _root_.MonoidAlgebra.single p.2 r :=
  MonoidAlgebra.prodTensorBialgEquiv_single R p r

/-- A pure tensor of scalar multiples of two characters maps back to the corresponding scalar
multiple of the character of the product. -/
@[simp]
theorem productCoordinateRingIso_inv_single_tmul_single (R : Type u) [CommRing R]
    (G H : FGCommGrpCat.{v}) (g : G) (h : H) (r s : R) :
    FiniteTypeCommHopfAlgCat.toBialgHom (productCoordinateRingIso R G H).inv
        (_root_.MonoidAlgebra.single g r ⊗ₜ[R] _root_.MonoidAlgebra.single h s) =
      _root_.MonoidAlgebra.single (g, h) (r * s) :=
  MonoidAlgebra.prodTensorBialgEquiv_symm_single_tmul_single R g h r s

/-- The product isomorphism carries the coordinate map of the first inclusion of character
groups to the left coordinate inclusion. -/
@[reassoc]
theorem coordinateMap_inl_comp_productCoordinateRingIso_hom (R : Type u) [CommRing R]
    (G H : FGCommGrpCat.{v}) :
    coordinateMap R (FGCommGrpCat.ofHom (MonoidHom.inl G H)) ≫
        (productCoordinateRingIso R G H).hom =
      FiniteTypeCommHopfAlgCat.includeLeft (coordinateRing R G) (coordinateRing R H) := by
  apply FiniteTypeCommHopfAlgCat.hom_ext
  apply _root_.MonoidAlgebra.bialgHom_ext
  · intro g
    rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply, coordinateMap_single,
      FGCommGrpCat.hom_hom_ofHom, MonoidHom.inl_apply, productCoordinateRingIso_hom_single,
      FiniteTypeCommHopfAlgCat.includeLeft_apply, _root_.MonoidAlgebra.one_def]
  · exact Subsingleton.elim _ _

/-- The product isomorphism carries the coordinate map of the second inclusion of character
groups to the right coordinate inclusion. -/
@[reassoc]
theorem coordinateMap_inr_comp_productCoordinateRingIso_hom (R : Type u) [CommRing R]
    (G H : FGCommGrpCat.{v}) :
    coordinateMap R (FGCommGrpCat.ofHom (MonoidHom.inr G H)) ≫
        (productCoordinateRingIso R G H).hom =
      FiniteTypeCommHopfAlgCat.includeRight (coordinateRing R G) (coordinateRing R H) := by
  apply FiniteTypeCommHopfAlgCat.hom_ext
  apply _root_.MonoidAlgebra.bialgHom_ext
  · intro h
    rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply, coordinateMap_single,
      FGCommGrpCat.hom_hom_ofHom, MonoidHom.inr_apply, productCoordinateRingIso_hom_single,
      FiniteTypeCommHopfAlgCat.includeRight_apply, _root_.MonoidAlgebra.one_def]
  · exact Subsingleton.elim _ _

section Pi

section MonoidAlgebra

variable (R : Type u) [CommRing R] {κ : Type*} [Finite κ] [DecidableEq κ] {G : κ → Type v}
  [∀ k, CommGroup (G k)] {G' : Type v} [CommGroup G'] (e : (∀ k, G k) ≃* G')

/-- The coordinate map underlying `piMonoidAlgebraIso`. -/
private noncomputable def piMonoidAlgebraMap :
    _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R
        (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) ⟶
      .of R (_root_.MonoidAlgebra R G') :=
  _root_.CommHopfAlgCat.iteratedTensorProductDesc.{u, v} R _ fun k ↦
    _root_.CommHopfAlgCat.ofHom (_root_.MonoidAlgebra.mapDomainBialgHom R
      ((e : (∀ k, G k) →* G').comp (MonoidHom.mulSingle G k)))

private theorem piMonoidAlgebraMap_includeFactor_single (k : κ) (χ : G k) (a : R) :
    (piMonoidAlgebraMap R e).hom ((_root_.CommHopfAlgCat.includeFactor.{u, v} R
      (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) k).hom (_root_.MonoidAlgebra.single χ a)) =
      _root_.MonoidAlgebra.single (e (Pi.mulSingle k χ)) a :=
  (_root_.CommHopfAlgCat.iteratedTensorProductDesc_includeFactor_apply R _ _ k _).trans
    (by simp)

private theorem piMonoidAlgebraMap_prod_includeFactor_single {κ : Type*} [Fintype κ]
    [DecidableEq κ] {G : κ → Type v} [∀ k, CommGroup (G k)] (e : (∀ k, G k) ≃* G') (χ : G') :
    (piMonoidAlgebraMap R e).hom (∏ k, (_root_.CommHopfAlgCat.includeFactor.{u, v} R
      (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) k).hom
        (_root_.MonoidAlgebra.single (e.symm χ k) 1)) =
      _root_.MonoidAlgebra.single χ 1 := by
  refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun k _ ↦
    piMonoidAlgebraMap_includeFactor_single R e k (e.symm χ k) 1).trans ?_)
  simp only [← _root_.MonoidAlgebra.of_apply, ← map_prod, Finset.univ_prod_mulSingle,
    MulEquiv.apply_symm_apply]

private theorem piMonoidAlgebraMap_bijective :
    Function.Bijective (piMonoidAlgebraMap R e).hom := by
  have := Fintype.ofFinite κ
  let F : κ → _root_.CommHopfAlgCat.{max u v} R := fun k ↦ .of R (_root_.MonoidAlgebra R (G k))
  let c (k : κ) : G k →* _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R F :=
    ((_root_.CommHopfAlgCat.includeFactor.{u, v} R F k).hom : _ →* _).comp
      (_root_.MonoidAlgebra.of R (G k))
  have hc (k : κ) (χ : G k) : c k χ = (_root_.CommHopfAlgCat.includeFactor.{u, v} R F k).hom
      (_root_.MonoidAlgebra.single χ 1) := by
    simp [c]
  let g : _root_.MonoidAlgebra R G' →ₐ[R] _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R F :=
    _root_.MonoidAlgebra.lift R _ G'
      ((∏ k, (c k).comp (Pi.evalMonoidHom G k)).comp (e.symm : G' →* ∀ k, G k))
  have hg (χ : G') : g (_root_.MonoidAlgebra.single χ 1) = ∏ k, c k (e.symm χ k) := by
    simp [g]
  have hF (k : κ) (χ : G k) : (piMonoidAlgebraMap R e).hom (c k χ) =
      _root_.MonoidAlgebra.single (e (Pi.mulSingle k χ)) 1 := by
    rw [hc, piMonoidAlgebraMap_includeFactor_single]
  have hleft : g.comp (piMonoidAlgebraMap R e).hom = AlgHom.id R _ :=
    _root_.CommHopfAlgCat.iteratedTensorProduct_algHom_ext.{u, max u v, v}
        fun k (x : _root_.MonoidAlgebra R (G k)) ↦ by
      let inc : _root_.MonoidAlgebra R (G k) →ₐ[R]
          _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R F :=
        (_root_.CommHopfAlgCat.includeFactor.{u, v} R F k).hom
      suffices h : (g.comp (piMonoidAlgebraMap R e).hom).comp inc = inc from DFunLike.congr_fun h x
      refine _root_.MonoidAlgebra.algHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)
      refine (congrArg g (hF k χ)).trans ((hg _).trans ?_)
      rw [MulEquiv.symm_apply_apply, Fintype.prod_eq_single k fun j hj ↦ by
        rw [Pi.mulSingle_eq_of_ne hj, map_one], Pi.mulSingle_eq_same]
      exact hc k χ
  have hright : ((piMonoidAlgebraMap R e).hom : _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v}
      R F →ₐ[R] _root_.MonoidAlgebra R G').comp g = AlgHom.id R _ :=
    _root_.MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _) fun χ ↦
      (congrArg (piMonoidAlgebraMap R e).hom
        ((hg χ).trans (Finset.prod_congr rfl fun k _ ↦ hc k _))).trans
          (piMonoidAlgebraMap_prod_includeFactor_single R e χ)
  exact ⟨Function.LeftInverse.injective (g := g) fun x ↦ DFunLike.congr_fun hleft x,
    Function.RightInverse.surjective (g := g) fun x ↦ DFunLike.congr_fun hright x⟩

/-- **The group algebra of a finite product.** If the commutative group `G'` is the product of the
groups `G k`, then the Hopf algebra `R[G']` is the tensor product of the Hopf algebras `R[G k]`. The
groups need not be finitely generated. For the bundled coordinate rings of diagonalizable groups of
finite type see `piCoordinateRingIso`. -/
noncomputable def piMonoidAlgebraIso :
    _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R
        (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) ≅
      .of R (_root_.MonoidAlgebra R G') :=
  _root_.CommHopfAlgCat.isoMk (BialgEquiv.ofBijective (piMonoidAlgebraMap R e).hom
    (piMonoidAlgebraMap_bijective R e))

/-- On the factor `k` the product isomorphism is the map of group algebras of the inclusion of `G k`
in the product. -/
@[reassoc (attr := simp)]
theorem includeFactor_piMonoidAlgebraIso_hom (k : κ) :
    _root_.CommHopfAlgCat.includeFactor.{u, v} R (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) k ≫
        (piMonoidAlgebraIso R e).hom =
      _root_.CommHopfAlgCat.ofHom (_root_.MonoidAlgebra.mapDomainBialgHom R
        ((e : (∀ k, G k) →* G').comp (MonoidHom.mulSingle G k))) :=
  _root_.CommHopfAlgCat.includeFactor_iteratedTensorProductDesc.{u, v} R _ _ k

/-- The product isomorphism sends the monomial of an element `χ` of the factor `k` to the monomial
of the element that is `χ` at `k` and trivial at the other factors. -/
@[simp]
theorem piMonoidAlgebraIso_hom_includeFactor_single (k : κ) (χ : G k) (a : R) :
    (piMonoidAlgebraIso R e).hom.hom ((_root_.CommHopfAlgCat.includeFactor.{u, v} R
      (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) k).hom (_root_.MonoidAlgebra.single χ a)) =
      _root_.MonoidAlgebra.single (e (Pi.mulSingle k χ)) a :=
  piMonoidAlgebraMap_includeFactor_single R e k χ a

/-- The inverse of the product isomorphism sends the monomial of an element of the product to the
product of the monomials of its components. -/
@[simp]
theorem piMonoidAlgebraIso_inv_single_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : κ → Type v} [∀ k, CommGroup (G k)] (e : (∀ k, G k) ≃* G') (χ : G') :
    (piMonoidAlgebraIso R e).inv.hom (_root_.MonoidAlgebra.single χ 1) =
      ∏ k, (_root_.CommHopfAlgCat.includeFactor.{u, v} R
        (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) k).hom
          (_root_.MonoidAlgebra.single (e.symm χ k) 1) := by
  have h : (piMonoidAlgebraIso R e).hom.hom (∏ k, (_root_.CommHopfAlgCat.includeFactor.{u, v} R
      (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) k).hom
        (_root_.MonoidAlgebra.single (e.symm χ k) 1)) = _root_.MonoidAlgebra.single χ 1 :=
    piMonoidAlgebraMap_prod_includeFactor_single R e χ
  rw [← h]
  simp

/-- **The points of a finite product of diagonalizable groups.** The product isomorphism turns a
point `p` of `D(G')` into the family of points of the groups `D(G k)` whose member at `k` sends `χ`
to the value of `p` at the element that is `χ` at `k` and trivial at the other factors. -/
@[simp↓]
theorem pointsMulEquiv_mapDomainMulEquiv_piMonoidAlgebraIso {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (_root_.MonoidAlgebra R G' →ₐ[R] A)) (k : κ) (χ : G k) :
    pointsMulEquiv (R := R) (_root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, w, v} R
      (CommAlgCat.of R A) (fun k ↦ .of R (_root_.MonoidAlgebra R (G k)))
        ((_root_.CommHopfAlgCat.ofIso (piMonoidAlgebraIso R e)).mapDomainMulEquiv p) k) χ =
      pointsMulEquiv p (e (Pi.mulSingle k χ)) := by
  rw [BialgEquiv.mapDomainMulEquiv_apply,
    _root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply,
    ← TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map]
  ext
  simp only [pointsMulEquiv_apply, charOfPoint_apply_coe, BialgHom.mapDomain_apply_apply,
    BialgEquiv.coe_toBialgHom]
  rw [_root_.CommHopfAlgCat.ofIso_apply]
  exact congrArg p.ofConv (piMonoidAlgebraIso_hom_includeFactor_single R e k χ 1)

/-- The point of `D(G')` attached to a family of points of the groups `D(G k)` sends an element of
`G'` to the product of the values of the members at its components. -/
@[simp↓]
theorem pointsMulEquiv_mapDomainMulEquiv_piMonoidAlgebraIso_symm {κ : Type*} [Fintype κ]
    [DecidableEq κ] {G : κ → Type v} [∀ k, CommGroup (G k)] (e : (∀ k, G k) ≃* G')
    {A : Type w} [CommRing A] [Algebra R A]
    (q : WithConv (_root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R
      (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) →ₐ[R] A)) (χ : G') :
    pointsMulEquiv
        ((_root_.CommHopfAlgCat.ofIso (piMonoidAlgebraIso R e)).mapDomainMulEquiv.symm q) χ =
      ∏ k, pointsMulEquiv (R := R)
        (_root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv.{u, w, v} R (CommAlgCat.of R A)
          (fun k ↦ .of R (_root_.MonoidAlgebra R (G k))) q k) (e.symm χ k) := by
  obtain ⟨p, rfl⟩ :=
    (_root_.CommHopfAlgCat.ofIso (piMonoidAlgebraIso R e)).mapDomainMulEquiv.surjective q
  rw [MulEquiv.symm_apply_apply]
  simp only [↓pointsMulEquiv_mapDomainMulEquiv_piMonoidAlgebraIso R e]
  rw [← map_prod, ← map_prod, Finset.univ_prod_mulSingle, MulEquiv.apply_symm_apply]

end MonoidAlgebra

variable (R : Type u) [CommRing R] {κ : Type*} [Finite κ] [DecidableEq κ] {G : κ → FGCommGrpCat.{v}}
  {G' : FGCommGrpCat.{v}} (e : (∀ k, G k) ≃* G')

/-- **A finite product of diagonalizable groups is diagonalizable.** If the character group `G'` is
the product of the groups `G k`, then the coordinate Hopf algebra of `D(G')` is the tensor product
of those of the groups `D(G k)`. The product decomposition of `G'` is an arbitrary isomorphism `e`,
so that `G'` can be a standard lattice. This is `piMonoidAlgebraIso` for the bundled coordinate
rings. -/
noncomputable def piCoordinateRingIso :
    _root_.CommHopfAlgCat.iteratedTensorProduct.{u, v} R (fun k ↦ (coordinateRing R (G k)).obj) ≅
      (coordinateRing R G').obj :=
  piMonoidAlgebraIso R e

/-- On the factor `k` the product isomorphism is the coordinate map of the inclusion of `G k` in the
product of the character groups. -/
@[reassoc (attr := simp)]
theorem includeFactor_piCoordinateRingIso_hom (k : κ) :
    _root_.CommHopfAlgCat.includeFactor.{u, v} R (fun k ↦ (coordinateRing R (G k)).obj) k ≫
        (piCoordinateRingIso R e).hom =
      (coordinateMap R (FGCommGrpCat.ofHom
        ((e : (∀ k, G k) →* G').comp (MonoidHom.mulSingle (fun k ↦ G k) k)) : G k ⟶ G')).hom :=
  -- `coordinateMap` is by definition the map of group algebras, see `toBialgHom_coordinateMap`
  includeFactor_piMonoidAlgebraIso_hom R e k

/-- The product isomorphism sends the monomial of a character `χ` of the factor `k` to the monomial
of the character that is `χ` at `k` and trivial at the other factors. -/
@[simp]
theorem piCoordinateRingIso_hom_includeFactor_single (k : κ) (χ : G k) (a : R) :
    (piCoordinateRingIso R e).hom.hom ((_root_.CommHopfAlgCat.includeFactor.{u, v} R
      (fun k ↦ (coordinateRing R (G k)).obj) k).hom (_root_.MonoidAlgebra.single χ a)) =
      _root_.MonoidAlgebra.single (e (Pi.mulSingle k χ)) a :=
  piMonoidAlgebraIso_hom_includeFactor_single R e k χ a

/-- The inverse of the product isomorphism sends the monomial of a character of the product to the
product of the monomials of its components. -/
@[simp]
theorem piCoordinateRingIso_inv_single_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : κ → FGCommGrpCat.{v}} (e : (∀ k, G k) ≃* G') (χ : G') :
    (piCoordinateRingIso R e).inv.hom (_root_.MonoidAlgebra.single χ 1) =
      ∏ k, (_root_.CommHopfAlgCat.includeFactor.{u, v} R (fun k ↦ (coordinateRing R (G k)).obj)
        k).hom (_root_.MonoidAlgebra.single (e.symm χ k) 1) :=
  piMonoidAlgebraIso_inv_single_one R e χ

/-- The coordinate map of the projection of the product of the character groups to the factor `k` is
the coordinate map of the embedding of the factor `k`. -/
@[reassoc]
theorem piCoordinateRingIso_hom_coordinateMap (k : κ) :
    (piCoordinateRingIso R e).hom ≫ (coordinateMap R (FGCommGrpCat.ofHom
        ((Pi.evalMonoidHom (fun k ↦ G k) k).comp (e.symm : G' →* ∀ k, G k)) : G' ⟶ G k)).hom =
      _root_.CommHopfAlgCat.projectFactor.{u, v} R (fun k ↦ (coordinateRing R (G k)).obj) k := by
  refine _root_.CommHopfAlgCat.iteratedTensorProduct_hom_ext.{u, v} R _ fun j ↦ ?_
  rw [includeFactor_piCoordinateRingIso_hom_assoc]
  refine _root_.CommHopfAlgCat.hom_ext
    (_root_.MonoidAlgebra.bialgHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _))
  refine (congrArg _ (coordinateMap_single R _ χ 1)).trans
    ((coordinateMap_single R _ _ 1).trans ?_)
  have hχ : ((Pi.evalMonoidHom (fun k ↦ G k) k).comp (e.symm : G' →* ∀ k, G k))
      (((e : (∀ k, G k) →* G').comp (MonoidHom.mulSingle (fun k ↦ G k) j)) χ) =
        (Pi.mulSingle j χ : ∀ k, G k) k := by
    simp
  refine (congrArg (_root_.MonoidAlgebra.single · (1 : R)) hχ).trans ?_
  obtain rfl | h := eq_or_ne j k
  · rw [_root_.CommHopfAlgCat.includeFactor_projectFactor_self, Pi.mulSingle_eq_same,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.id_apply]
  · rw [_root_.CommHopfAlgCat.includeFactor_projectFactor_of_ne.{u, v} R _ h,
      Pi.mulSingle_eq_of_ne h.symm]
    -- Both sides are the constant function `1`: the trivial character is sent to `counit χ = 1`.
    refine Eq.symm ((congrArg (algebraMap R (_root_.MonoidAlgebra R (G k)))
      (_root_.MonoidAlgebra.counit_single χ (1 : R))).trans ?_)
    simp

end Pi

/-- Products of finite-type diagonalizable groups over a field are diagonalizable: the tensor
product of two finite-type commutative Hopf algebras spanned by their group-like elements is
spanned by its group-like elements. -/
theorem groupLikeSpannedProperty.tensorProduct (k : Type u) [Field k]
    (H K : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : groupLikeSpannedProperty k H) (hK : groupLikeSpannedProperty k K) :
    groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.tensorProduct H K) := by
  rw [← essImage_coordinateRingFunctor] at hH hK ⊢
  obtain ⟨G, ⟨e⟩⟩ := hH
  obtain ⟨G', ⟨f⟩⟩ := hK
  exact ⟨FGCommGrpCat.of (G × G'), ⟨productCoordinateRingIso k G G' ≪≫
    FiniteTypeCommHopfAlgCat.tensorProductCongr e f⟩⟩

end TauCeti.DiagonalizableGroup
