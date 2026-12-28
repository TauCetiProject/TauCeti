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

/-!
# Scalar automorphisms and conjugacy after base change

On points over a scalar-extended algebra, scalar conjugation is postcomposition by the
scalar automorphism after restricting the point to the original coordinate algebra. This
description preserves the convolution product and hence transports group conjugation. On points
with values in the scalars, scalar conjugation is the automorphism of the points induced by the
standard semilinear automorphism, `(TauCeti.SemilinearAut.standard H σ).toPointsAut`. The base
change of a point with values in the ground ring commutes with the scalar automorphisms
(`TauCeti.AlgHom.pointsBaseChange_smul`). For points with values in the scalars, see
`AlgEquiv.baseChangePointsMulEquiv_mapValue_smul`.

If the ground ring is the ring of invariants of the scalar automorphisms, for instance over a Galois
extension of fields, an isomorphism of scalar extensions of free Hopf algebras that is fixed by all
scalar conjugations is defined over the ground ring (`TauCeti.CommHopfAlgCat.galoisDescendIso`).
-/

public section

open CategoryTheory WithConv TauCeti
open scoped TensorProduct

namespace TauCeti.AlgHom

/-- For a point `g` with values in `K`, the value of the point `σ g` of the extended group at
`σ • x` is `σ` applied to the value of `g` at `x`. -/
theorem _root_.AlgEquiv.baseChangePointsMulEquiv_mapValue_smul {k K A : Type*} [CommSemiring k]
    [CommSemiring K] [Algebra k K] [Semiring A] [_root_.Bialgebra k A] (σ : K ≃ₐ[k] K)
    (g : WithConv (A →ₐ[k] K)) (x : K ⊗[k] A) :
    (baseChangePointsMulEquiv (K := K) (AlgHom.mapValue (σ : K →ₐ[k] K) g)).ofConv (σ • x) =
      σ ((baseChangePointsMulEquiv g).ofConv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp
  | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]

/-- The base change of a point with values in the ground ring commutes with the scalar
automorphisms: its value at `σ • x` is `σ` applied to its value at `x`. -/
@[simp]
theorem pointsBaseChange_smul {k K A : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
    [Semiring A] [_root_.Bialgebra k A] (σ : K ≃ₐ[k] K) (f : WithConv (A →ₐ[k] k)) (x : K ⊗[k] A) :
    pointsBaseChange K f (σ • x) = σ (pointsBaseChange K f x) := by
  have h := σ.baseChangePointsMulEquiv_mapValue_smul (AlgHom.mapValue (Algebra.ofId k K) f) x
  rw [AlgHom.mapValue_mapValue_ofId] at h
  rwa [pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

end TauCeti.AlgHom

namespace TauCeti.CommHopfAlgCat

universe u

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {H G : _root_.CommHopfAlgCat.{u} k}

/-- A scalar automorphism transports points of a scalar-extended group with values in a
scalar-extended algebra. -/
noncomputable def scalarConjPoints (σ : K ≃ₐ[k] K)
    {A : Type u} [CommRing A] [Algebra k A] :
    WithConv (K ⊗[k] H →ₐ[K] K ⊗[k] A) →*
      WithConv (K ⊗[k] H →ₐ[K] K ⊗[k] A) :=
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K ⊗[k] A)
  e.toMonoidHom.comp <|
    (AlgHom.mapValue (H := H) (ScalarAut.toAlgAut σ).toAlgHom).comp e.symm.toMonoidHom

/-- Scalar conjugation on a point applies the automorphism to its values on the original
coordinate algebra. -/
@[simp]
theorem scalarConjPoints_apply_one_tmul (σ : K ≃ₐ[k] K)
    {A : Type u} [CommRing A] [Algebra k A]
    (x : WithConv (K ⊗[k] H →ₐ[K] K ⊗[k] A)) (h : H) :
    (scalarConjPoints (H := H) σ x).ofConv (1 ⊗ₜ h) = σ • x.ofConv (1 ⊗ₜ h) := by
  suffices ScalarAut.toAlgAut σ (x.ofConv (1 ⊗ₜ h)) = σ • x.ofConv (1 ⊗ₜ h) by
    simpa [scalarConjPoints, AlgHom.mapValue_apply] using this
  exact (ScalarAut.smul_def σ (x.ofConv (1 ⊗ₜ h))).symm

/-- Scalar conjugation of a coordinate morphism agrees with scalar conjugation of its
universal point. -/
theorem toConv_scalarConj_toAlgHom (σ : K ≃ₐ[k] K)
    (f : K ⊗[k] H →ₐc[K] K ⊗[k] G) :
    toConv (f.scalarConj σ).toAlgHom = scalarConjPoints (H := H) σ (toConv f.toAlgHom) := by
  apply WithConv.ext
  apply (AlgHom.liftEquiv k K H _).symm.injective
  ext h
  simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom,
    BialgHom.scalarConj_one_tmul, scalarConjPoints_apply_one_tmul]

/-- Extending a ground-ring point to a scalar-extended value algebra commutes with scalar
conjugation. -/
theorem scalarConjPoints_mapValue_ofId (σ : K ≃ₐ[k] K)
    (g : WithConv (K ⊗[k] H →ₐ[K] K)) :
    scalarConjPoints (H := H) σ
        (AlgHom.mapValue (Algebra.ofId K (K ⊗[k] G)) g) =
      AlgHom.mapValue (Algebra.ofId K (K ⊗[k] G)) ((SemilinearAut.standard H σ).toPointsAut g) := by
  apply WithConv.ext
  apply (AlgHom.liftEquiv k K H _).symm.injective
  ext h
  simp only [AlgHom.liftEquiv_symm_apply, scalarConjPoints_apply_one_tmul,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    SemilinearAut.toPointsAut_standard_one_tmul, Algebra.ofId_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ScalarAut.smul_tmul]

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
  rw [toConv_scalarConj_toAlgHom]
  simp only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom]
  rw [HopfAlgebra.toConv_comp_pointConjugationBialgEquiv,
    HopfAlgebra.toConv_comp_pointConjugationBialgEquiv]
  simp only [map_mul, map_inv, scalarConjPoints_mapValue_ofId, ← toConv_scalarConj_toAlgHom]

section GaloisDescent

variable [FaithfulSMul k K] [Algebra.IsInvariant k K (K ≃ₐ[k] K)] [Module.Free k H]
  [Module.Free k G]

/-- Descent to `k` of an isomorphism between scalar extensions to `K` of free Hopf algebras that is
fixed by all scalar conjugations, where `k` is the ring of invariants of the automorphisms of `K`,
for instance `K/k` is a Galois extension of fields. -/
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
