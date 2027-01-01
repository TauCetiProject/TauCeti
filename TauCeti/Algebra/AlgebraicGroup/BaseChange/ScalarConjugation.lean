/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.Bialgebra.GaloisDescent
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
public import TauCeti.Algebra.Bialgebra.SemilinearAut
public import TauCeti.Algebra.TensorProduct.ScalarConj.Basic
public import TauCeti.CategoryTheory.Aut.Basic

/-!
# Scalar automorphisms and conjugacy after base change

On points over a scalar-extended algebra, scalar conjugation is postcomposition by the
scalar automorphism after restricting the point to the original coordinate algebra. This
description preserves the convolution product and hence transports group conjugation. On points
with values in the scalars, scalar conjugation is the automorphism of the points induced by the
standard semilinear automorphism, `(TauCeti.SemilinearAut.standard H σ).toPointsAut`. The base
change of a point with values in the ground ring commutes with the scalar automorphisms
(`TauCeti.AlgHom.pointsBaseChange_smul`). For points with values in the scalars, or in algebras
over the scalars with a homomorphism which acts on them by the scalar automorphism, see
`AlgEquiv.baseChangePointsMulEquiv_mapValue_smul`.

The scalar automorphisms act by conjugation on the automorphism group of a scalar extension
(`TauCeti.CommHopfAlgCat.autMulDistribMulAction`), and the map to the automorphisms of the
coordinate algebra is equivariant (`AlgEquiv.autToAlgEquiv_smul`).

For a composite of two isomorphisms after base change,
`CategoryTheory.Iso.inv_comp_scalarConj_trans` computes the transport of scalar conjugation.

If the ground field is the fixed field of the scalar automorphisms, for instance over a Galois
extension of fields, an isomorphism of scalar extensions fixed by all scalar conjugations is defined
over the ground field (`TauCeti.CommHopfAlgCat.galoisDescendIso`).
-/

public section

open CategoryTheory WithConv TauCeti
open scoped TensorProduct

namespace TauCeti.AlgHom

/-- Let `φ : R → R'` be a homomorphism over `k` of `K`-algebras which acts on the scalars `K` by
`σ`. For a point `g` with values in `R`, the value of the point `φ ∘ g` of the extended group at
`σ • x` is `φ` applied to the value of `g` at `x`. -/
theorem _root_.AlgEquiv.baseChangePointsMulEquiv_mapValue_smul {k K A R R' : Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring A] [_root_.Bialgebra k A]
    [CommSemiring R] [Algebra K R] [Algebra k R] [IsScalarTower k K R] [CommSemiring R']
    [Algebra K R'] [Algebra k R'] [IsScalarTower k K R'] (σ : K ≃ₐ[k] K) {φ : R →ₐ[k] R'}
    (hφ : ∀ s, φ (algebraMap K R s) = algebraMap K R' (σ s)) (g : WithConv (A →ₐ[k] R))
    (x : K ⊗[k] A) :
    (baseChangePointsMulEquiv (K := K) (AlgHom.mapValue φ g)).ofConv (σ • x) =
      φ ((baseChangePointsMulEquiv g).ofConv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp [Algebra.smul_def, hφ]
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]

/-- The base change of a point with values in the ground ring commutes with the scalar
automorphisms: its value at `σ • x` is `σ` applied to its value at `x`. -/
@[simp]
theorem pointsBaseChange_smul {k K A : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
    [Semiring A] [_root_.Bialgebra k A] (σ : K ≃ₐ[k] K) (f : WithConv (A →ₐ[k] k)) (x : K ⊗[k] A) :
    pointsBaseChange K f (σ • x) = σ (pointsBaseChange K f x) := by
  have h := σ.baseChangePointsMulEquiv_mapValue_smul (φ := (σ : K →ₐ[k] K)) (fun _ ↦ rfl)
    (AlgHom.mapValue (Algebra.ofId k K) f) x
  rw [AlgHom.mapValue_mapValue_ofId] at h
  rwa [pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

end TauCeti.AlgHom

namespace TauCeti.SemilinearAut

/-- Over the scalar ring itself the standard semilinear action on points agrees
with scalar transport along the identity model. -/
theorem toPointsAut_standard_eq_scalarActionOnPoints
    {k K : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
    (A : Type*) [Semiring A] [Bialgebra k A] (σ : K ≃ₐ[k] K) :
    (standard A σ).toPointsAut = (BialgEquiv.refl K (K ⊗[k] A)).scalarActionOnPoints K σ := by
  ext x : 1
  apply (BialgEquiv.refl K (K ⊗[k] A)).point_ext
  intro a
  rw [BialgEquiv.refl_apply, toPointsAut_standard_one_tmul,
    BialgEquiv.scalarActionOnPoints_refl_apply_tmul, one_smul]

end TauCeti.SemilinearAut

/-- Scalar conjugation of a coordinate map agrees with scalar conjugation of the
point it defines over the extended value algebra. -/
theorem AlgHom.toConv_scalarConj {k K H G : Type*}
    [CommSemiring k] [CommSemiring K] [Algebra k K] [Semiring H] [Bialgebra k H]
    [CommSemiring G] [Algebra k G] (σ : K ≃ₐ[k] K) (f : K ⊗[k] H →ₐ[K] K ⊗[k] G) :
    toConv (f.scalarConj σ) =
      (BialgEquiv.refl K (K ⊗[k] H)).scalarActionOnPoints (K ⊗[k] G)
        (ScalarAut.toAlgAut σ) (toConv f) := by
  apply (BialgEquiv.refl K (K ⊗[k] H)).point_ext
  intro h
  simp [ScalarAut.toAlgAut_apply, ScalarAut.tensorProductMap_eq_smul]

namespace TauCeti.CommHopfAlgCat

universe u v w

section Geometric

open _root_.CommHopfAlgCat (ofHom hom_ofHom autToAlgEquiv autToAlgEquiv_apply)

variable {k : Type u} {L : Type w} [CommRing k] [CommRing L] [Algebra k L]
  {H H' H'' : _root_.CommHopfAlgCat.{v} k}

/-- Scalar conjugation of morphisms of scalar extensions preserves composition. -/
theorem ofHom_scalarConj_comp (f : baseChange (K := L) H ⟶ baseChange (K := L) H')
    (g : baseChange (K := L) H' ⟶ baseChange (K := L) H'') (σ : L ≃ₐ[k] L) :
    ofHom ((f ≫ g).hom.scalarConj σ) =
      ofHom (f.hom.scalarConj σ) ≫ ofHom (g.hom.scalarConj σ) := by
  rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, _root_.CommHopfAlgCat.ofHom_comp]

/-- Scalar conjugation preserves the relation that two morphisms compose to the identity. -/
theorem ofHom_scalarConj_comp_eq_id {f : baseChange (K := L) H ⟶ baseChange (K := L) H'}
    {g : baseChange (K := L) H' ⟶ baseChange (K := L) H} (h : f ≫ g = 𝟙 _) (σ : L ≃ₐ[k] L) :
    ofHom (f.hom.scalarConj σ) ≫ ofHom (g.hom.scalarConj σ) = 𝟙 _ := by
  rw [← ofHom_scalarConj_comp, h, hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id,
    _root_.CommHopfAlgCat.ofHom_id]

-- Not `@[simp]`: `hom_baseChangeMap` and `BialgHom.scalarConj_baseChange` rewrite the left side.
/-- Scalar conjugation fixes the scalar extension of a morphism over the ground ring. -/
theorem ofHom_scalarConj_baseChangeMap (f : H ⟶ H') (σ : L ≃ₐ[k] L) :
    ofHom ((baseChangeMap (K := L) f).hom.scalarConj σ) = baseChangeMap (K := L) f := by
  rw [hom_baseChangeMap, BialgHom.scalarConj_baseChange, ← hom_baseChangeMap,
    _root_.CommHopfAlgCat.ofHom_hom]

/-- The scalar automorphisms act by conjugation on the automorphism group of the scalar extension of
an affine group. -/
noncomputable scoped instance autMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[k] L) (Aut (baseChange (K := L) H)) where
  smul σ a := .of
    { hom := ofHom (a.asIso.hom.hom.scalarConj σ)
      inv := ofHom (a.asIso.inv.hom.scalarConj σ)
      hom_inv_id := ofHom_scalarConj_comp_eq_id a.asIso.hom_inv_id σ
      inv_hom_id := ofHom_scalarConj_comp_eq_id a.asIso.inv_hom_id σ }
  one_smul _ := Aut.ext_asIso_hom <| congrArg ofHom (BialgHom.scalarConj_one _)
  mul_smul σ τ _ := Aut.ext_asIso_hom <| congrArg ofHom (BialgHom.scalarConj_mul σ τ _)
  smul_mul σ _ _ := Aut.ext_asIso_hom <| congrArg ofHom (BialgHom.scalarConj_comp σ _ _)
  smul_one σ := Aut.ext_asIso_hom <| congrArg ofHom (AlgEquiv.scalarConj_bialgHom_id σ)

/-- The coordinate map of `σ • a` is the scalar conjugate of the coordinate map of `a`. -/
@[simp]
theorem _root_.AlgEquiv.smul_aut_asIso_hom (σ : L ≃ₐ[k] L) (a : Aut (baseChange (K := L) H)) :
    (σ • a).asIso.hom = ofHom (a.asIso.hom.hom.scalarConj σ) :=
  (rfl)

/-- The inverse coordinate map of `σ • a` is the scalar conjugate of the inverse coordinate map of
`a`. -/
@[simp]
theorem _root_.AlgEquiv.smul_aut_asIso_inv (σ : L ≃ₐ[k] L) (a : Aut (baseChange (K := L) H)) :
    (σ • a).asIso.inv = ofHom (a.asIso.inv.hom.scalarConj σ) :=
  (rfl)

open scoped AlgEquiv in
/-- The map from automorphisms of the Hopf algebra to automorphisms of the algebra is equivariant
for the scalar automorphisms. -/
theorem _root_.AlgEquiv.autToAlgEquiv_smul (σ : L ≃ₐ[k] L) (a : Aut (baseChange (K := L) H)) :
    autToAlgEquiv (baseChange (K := L) H) (σ • a) =
      (σ • autToAlgEquiv (baseChange (K := L) H) a : L ⊗[k] H ≃ₐ[L] L ⊗[k] H) :=
  AlgEquiv.ext fun x ↦ by
    rw [autToAlgEquiv_apply, AlgEquiv.smul_aut_asIso_hom, hom_ofHom, BialgHom.scalarConj_apply,
      AlgEquiv.scalarConj_smul_apply, autToAlgEquiv_apply]

/-- **Composition of geometric isomorphisms.** If `e` and `f` represent `ψ` and `η` in coordinates,
the automorphism of `η ∘ ψ` is the composite of the transport of the automorphism of `η`
through `ψ` with that of `ψ`. Coordinate maps reverse the order of composition. -/
-- The transport formula expands the expression, so it is used explicitly.
theorem _root_.CategoryTheory.Iso.inv_comp_scalarConj_trans
    (e : baseChange (K := L) H' ≅ baseChange (K := L) H)
    (f : baseChange (K := L) H'' ≅ baseChange (K := L) H') (σ : L ≃ₐ[k] L) :
    (f ≪≫ e).inv ≫ ofHom ((f ≪≫ e).hom.hom.scalarConj σ) =
      (e.inv ≫ (f.inv ≫ ofHom (f.hom.hom.scalarConj σ)) ≫ e.hom) ≫
        (e.inv ≫ ofHom (e.hom.hom.scalarConj σ)) := by
  simp only [Iso.trans_hom, Iso.trans_inv, ofHom_scalarConj_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

end Geometric

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {H G : _root_.CommHopfAlgCat.{u} k}

/-- Scalar conjugation carries the conjugate of a morphism to the conjugate of the
transported morphism by the transported point. -/
theorem scalarConj_innerConjugation (σ : K ≃ₐ[k] K)
    (g : HopfAlgebra.points (H := baseChange (K := K) H) (CommAlgCat.of K K))
    (f : baseChange (K := K) H ⟶ baseChange (K := K) G) :
    (((baseChange (K := K) H).innerConjugationIso g).hom ≫ f).hom.scalarConj σ =
      (((baseChange (K := K) H).innerConjugationIso
          ((SemilinearAut.standard H σ).toPointsAut g)).hom ≫
        _root_.CommHopfAlgCat.ofHom (f.hom.scalarConj σ)).hom := by
  apply BialgHom.coe_toAlgHom_injective
  apply WithConv.toConv_injective
  rw [BialgHom.scalarConj_toAlgHom, AlgHom.toConv_scalarConj,
    SemilinearAut.toPointsAut_standard_eq_scalarActionOnPoints]
  simp only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom]
  rw [HopfAlgebra.toConv_comp_pointConjugationBialgEquiv,
    HopfAlgebra.toConv_comp_pointConjugationBialgEquiv]
  have hσ : Function.Semiconj (Algebra.ofId K (K ⊗[k] G)) σ
      (ScalarAut.toAlgAut σ) := by
    intro r
    simp only [Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, ScalarAut.toAlgAut_tmul]
  simp only [map_mul, map_inv, BialgEquiv.scalarActionOnPoints_mapValue _ _ _ _ hσ,
    ← AlgHom.toConv_scalarConj, BialgHom.scalarConj_toAlgHom]

section GaloisDescent

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K]
  [Algebra.IsInvariant k K (K ≃ₐ[k] K)] {H G : _root_.CommHopfAlgCat.{v} k}

/-- Descent to `k` of an isomorphism between scalar extensions to `K` that is fixed by all scalar
conjugations, where `k` is the fixed field of `Gal(K/k)`, for instance `K/k` is Galois. -/
noncomputable def galoisDescendIso (e : baseChange (K := K) H ≅ baseChange (K := K) G)
    (he : ∀ σ : K ≃ₐ[k] K, e.hom.hom.scalarConj σ = e.hom.hom) : H ≅ G :=
  _root_.CommHopfAlgCat.isoMk <| (_root_.CommHopfAlgCat.ofIso e).galoisDescend
    fun σ x ↦ by
      rw [coe_ofIso, ScalarAut.tensorProductMap_eq_smul, ScalarAut.tensorProductMap_eq_smul,
        (BialgHom.scalarConj_eq_self_iff σ e.hom.hom).mp (he σ)]

/-- The scalar extension of a descended isomorphism is the original isomorphism. -/
@[simp]
theorem baseChangeMap_galoisDescendIso_hom (e : baseChange (K := K) H ≅ baseChange (K := K) G)
    (he : ∀ σ : K ≃ₐ[k] K, e.hom.hom.scalarConj σ = e.hom.hom) :
    baseChangeMap (K := K) (galoisDescendIso e he).hom = e.hom := by
  apply _root_.CommHopfAlgCat.hom_ext
  rw [hom_baseChangeMap, galoisDescendIso, _root_.CommHopfAlgCat.isoMk_hom,
    _root_.CommHopfAlgCat.hom_ofHom, BialgEquiv.map_galoisDescend, coe_ofIso]

/-- The scalar extension of the inverse of a descended isomorphism is the original inverse. -/
@[simp]
theorem baseChangeMap_galoisDescendIso_inv (e : baseChange (K := K) H ≅ baseChange (K := K) G)
    (he : ∀ σ : K ≃ₐ[k] K, e.hom.hom.scalarConj σ = e.hom.hom) :
    baseChangeMap (K := K) (galoisDescendIso e he).inv = e.inv := by
  have h : (baseChangeFunctor (K := K)).mapIso (galoisDescendIso e he) = e := by
    apply Iso.ext
    rw [CategoryTheory.Functor.mapIso_hom, baseChangeFunctor_map,
      baseChangeMap_galoisDescendIso_hom]
  rw [← baseChangeFunctor_map, ← CategoryTheory.Functor.mapIso_inv, h]

end GaloisDescent

end TauCeti.CommHopfAlgCat
