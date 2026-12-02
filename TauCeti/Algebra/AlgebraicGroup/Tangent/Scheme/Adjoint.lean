/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance

/-!
# The adjoint action on the tangent scheme

The polynomial adjoint coaction represents an action on the spectrum of polynomial functions.
The reflexive comparison with the tangent scheme transports this to the tangent scheme over
the ground field as `lieAlgebraAdjointAction`. Scalar-extended equivariance of the cotangent
dual map gives `lieAlgebraAdjointAction_naturality` for `BialgHom.lieAlgebraOverMap`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti

universe u

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)
local notation "G" => Grp.X (Functor.obj (hopfSpec (CommRingCat.of k))
  (op (CommHopfAlgCat.of k H)))

attribute [local instance] adjointPolynomialComoduleAlgebra

/-- The adjoint action on the existing tangent scheme over its ground field. -/
@[implicit_reducible]
def lieAlgebraAdjointAction : ModObj G (lieAlgebraOver k H) := by
  letI : ModObj G ((algSpec (.of k)).obj (op (CommAlgCat.of k P))) :=
    ComoduleAlgebra.specModObj k H P
  letI : IsMonHom (Iso.refl G).hom := by
    simpa only [Iso.refl_hom] using (inferInstance : IsMonHom (𝟙 G))
  exact ModObj.ofIso (M := G) (Iso.refl G) (lieAlgebraOverIso k H)

/-- The transported adjoint action is computed in the polynomial presentation. -/
theorem lieAlgebraAdjointAction_smul :
    letI := lieAlgebraAdjointAction k H
    ModObj.smul (M := G) (X := lieAlgebraOver k H) =
      (𝟙 G ⊗ₘ (lieAlgebraOverIso k H).inv) ≫
        (ComoduleAlgebra.specModObj k H P).smul ≫ (lieAlgebraOverIso k H).hom := by
  -- In `ModObj.ofIso`, the group isomorphism is `Iso.refl`, and the self-action on
  -- morphisms is the monoidal tensor. Its inverse therefore contributes `𝟙 G`.
  rfl

end TauCeti

open TauCeti Derivation CartesianMonoidalCategory
open scoped TensorProduct

section Naturality

variable {k H K : Type u} [Field k] [CommRing H] [CommRing K]
  [HopfAlgebra k H] [HopfAlgebra k K]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Finite k (Bialgebra.CotangentSpace k K)]

local notation "L(" A ")" => Module.Dual k (Bialgebra.CotangentSpace k A)
local notation "P(" A ")" => SymmetricAlgebra k (Module.Dual k L(A))
local notation "F" => algSpec (CommRingCat.of k)
local notation "S(" f ")" => CategoryTheory.Functor.map F (Quiver.Hom.op (CommAlgCat.ofHom f))
local notation "D(" φ ")" => SymmetricAlgebra.map k (LinearMap.dualMap (dualCotangentMap φ))
attribute [local instance] adjointPolynomialComoduleAlgebra

private def adjointPolynomialSmul (A : Type u) [CommRing A] [HopfAlgebra k A]
    [Module.Finite k (Bialgebra.CotangentSpace k A)] :
    ((F).obj (op (CommAlgCat.of k A)) ⊗ (F).obj (op (CommAlgCat.of k P(A)))) ⟶
      (F).obj (op (CommAlgCat.of k P(A))) :=
  (ComoduleAlgebra.specModObj k A P(A)).smul

local notation "a(" A ")" => adjointPolynomialSmul (k := k) A

private def adjointPolynomialEval {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [Module.Finite k (Bialgebra.CotangentSpace k A)] [CommRing T] [Algebra k T]
    (p : A →ₐ[k] T) (q : P(A) →ₐ[k] T) : P(A) →ₐ[k] T :=
  (Algebra.TensorProduct.lift q (p.comp (HopfAlgebra.antipodeAlgHom k A))
    (fun _ _ ↦ Commute.all _ _)).comp (ComoduleAlgebra.coactAlgHom k A P(A))

@[simp]
private theorem adjointPolynomialEval_apply {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [Module.Finite k (Bialgebra.CotangentSpace k A)] [CommRing T] [Algebra k T]
    (p : A →ₐ[k] T) (q : P(A) →ₐ[k] T) (v : P(A)) :
    adjointPolynomialEval p q v =
      Algebra.TensorProduct.lift q (p.comp (HopfAlgebra.antipodeAlgHom k A))
        (fun _ _ ↦ Commute.all _ _) (ComoduleAlgebra.coactAlgHom k A P(A) v) := rfl

private theorem adjointPolynomialEval_comp (φ : H →ₐc[k] K)
    {T : Type u} [CommRing T] [Algebra k T] (g : K →ₐ[k] T) (x : P(K) →ₐ[k] T) :
    (adjointPolynomialEval g x).comp D(φ) =
      adjointPolynomialEval (g.comp φ.toAlgHom) (x.comp D(φ)) := by
  let y : Module.Dual k L(K) →ₗ[k] T := x.toLinearMap.comp (SymmetricAlgebra.ι k _)
  let d := dualCotangentMap φ
  let y₂ : Module.Dual k L(H) →ₗ[k] T := y.comp d.dualMap
  have hx : SymmetricAlgebra.lift y = x :=
    SymmetricAlgebra.algHom_ext (SymmetricAlgebra.lift_comp_ι y)
  have hx₂ : SymmetricAlgebra.lift y₂ = x.comp D(φ) := by
    rw [← hx, SymmetricAlgebra.lift_comp_map]
  -- Represent the polynomial point by a vector after extending scalars to `T`.
  let e := LinearMap.tensorComponentEquiv (R := k) (M := T) (N := L(K))
  let z := e.symm y
  have hz (ψ : Module.Dual k L(K)) :
      y ψ = Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] ψ) z := by
    simpa only [e, LinearMap.tensorComponentEquiv_apply,
      Module.Dual.tensorComponent_eq_baseChangeEvaluation] using
      congrArg (fun f : Module.Dual k L(K) →ₗ[k] T ↦ f ψ) (e.apply_symm_apply y).symm
  have hz₂ (ψ : Module.Dual k L(H)) :
      y₂ ψ = Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] ψ) (d.lTensor T z) :=
    (hz (d.dualMap ψ)).trans
      (Module.Dual.baseChangeEvaluation_one_tmul_baseChange d ψ z).symm
  apply SymmetricAlgebra.algHom_ext
  ext ψ
  -- State the generator equality using algebra-map applications rather than linear coercions.
  change adjointPolynomialEval g x (D(φ) (SymmetricAlgebra.ι k _ ψ)) =
    adjointPolynomialEval (g.comp φ.toAlgHom) (x.comp D(φ)) (SymmetricAlgebra.ι k _ ψ)
  rw [SymmetricAlgebra.map_apply_ι, ← hx₂, ← hx]
  simp only [adjointPolynomialEval_apply, ComoduleAlgebra.coactAlgHom_apply]
  rw [← WithConv.ofConv_inv_eq_comp_antipodeAlgHom (WithConv.toConv g),
    ← WithConv.ofConv_inv_eq_comp_antipodeAlgHom (WithConv.toConv (g.comp φ.toAlgHom))]
  -- Compare the two coactions on generators using scalar-extended equivariance.
  rw [polynomialCoact_eval_ι k K (WithConv.toConv g) y z hz,
    polynomialCoact_eval_ι k H (WithConv.toConv (g.comp φ.toAlgHom)) y₂ _ hz₂]
  refine (Module.Dual.baseChangeEvaluation_one_tmul_baseChange d ψ _).symm.trans ?_
  simp only [LinearMap.baseChange_eq_lTensor]
  have heq := φ.lTensor_dualCotangentMap_adjointAction (CommAlgCat.of k T) (WithConv.toConv g) z
  rw [BialgHom.mapDomain_apply, WithConv.ofConv_toConv] at heq
  exact congrArg (Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] ψ)) heq

private theorem adjointPolynomial_smul_natural_on_points (φ : H →ₐc[k] K)
    {T : Type u} [CommRing T] [Algebra k T] (g : K →ₐ[k] T) (x : P(K) →ₐ[k] T) :
    lift (S(g)) (S(x)) ≫ a(K) ≫ S(D(φ)) =
      lift (S(g.comp φ.toAlgHom)) (S(x.comp D(φ))) ≫ a(H) := by
  have hK : lift (S(g)) (S(x)) ≫ a(K) = S(adjointPolynomialEval g x) :=
    ComoduleAlgebra.specModObj_smul_map k K P(K) T g x
  have hH : lift (S(g.comp φ.toAlgHom)) (S(x.comp D(φ))) ≫ a(H) =
      S(adjointPolynomialEval (g.comp φ.toAlgHom) (x.comp D(φ))) :=
    ComoduleAlgebra.specModObj_smul_map k H P(H) T _ _
  -- Pass to the opposite algebra maps, where the composition formula applies.
  rw [← Category.assoc, hK, hH, ← CategoryTheory.Functor.map_comp, ← op_comp,
    ← CommAlgCat.ofHom_comp, adjointPolynomialEval_comp φ]

private theorem adjointPolynomial_smul_natural (φ : H →ₐc[k] K) :
    a(K) ≫ S(D(φ)) = (S(φ.toAlgHom) ⊗ₘ S(D(φ))) ≫ a(H) := by
  let X := op (CommAlgCat.of k K)
  let Y := op (CommAlgCat.of k P(K))
  let g := (fst X Y).unop.hom
  let x := (snd X Y).unop.hom
  have hg : S(g) = (F).map (fst X Y) := by
    rw [CommAlgCat.ofHom_hom, Quiver.Hom.op_unop]
  have hx : S(x) = (F).map (snd X Y) := by
    rw [CommAlgCat.ofHom_hom, Quiver.Hom.op_unop]
  have h := adjointPolynomial_smul_natural_on_points φ g x
  let : (F).Braided := AlgebraicGeometry.braidedAlgSpec
  have hμ : lift (S(g)) (S(x)) ≫ Functor.LaxMonoidal.μ F X Y = 𝟙 _ := by
    rw [hg, hx, Functor.Monoidal.lift_μ, lift_fst_snd, CategoryTheory.Functor.map_id]
  have : IsIso (lift (S(g)) (S(x))) := isIso_of_comp_hom_eq_id _ hμ
  apply (cancel_epi (lift (S(g)) (S(x)))).mp
  rw [lift_map_assoc]
  simpa only [CommAlgCat.ofHom_comp, op_comp, CategoryTheory.Functor.map_comp] using h


/-- Over the field `k`, the differential `φ.lieAlgebraOverMap` intertwines the adjoint actions
for the affine group scheme homomorphism `Spec K ⟶ Spec H` dual to `φ`. The cotangent spaces at
the identities of both groups are assumed finite-dimensional. -/
theorem TauCeti.lieAlgebraAdjointAction_naturality (φ : H →ₐc[k] K) :
    (lieAlgebraAdjointAction k K).smul ≫ φ.lieAlgebraOverMap =
      (S(φ.toAlgHom) ⊗ₘ φ.lieAlgebraOverMap) ≫ (lieAlgebraAdjointAction k H).smul := by
  have hK : (lieAlgebraAdjointAction k K).smul =
      (𝟙 ((F).obj (op (CommAlgCat.of k K))) ⊗ₘ (lieAlgebraOverIso k K).inv) ≫
        a(K) ≫ (lieAlgebraOverIso k K).hom := lieAlgebraAdjointAction_smul k K
  have hH : (lieAlgebraAdjointAction k H).smul =
      (𝟙 ((F).obj (op (CommAlgCat.of k H))) ⊗ₘ (lieAlgebraOverIso k H).inv) ≫
        a(H) ≫ (lieAlgebraOverIso k H).hom := lieAlgebraAdjointAction_smul k H
  have h := congrArg
    (fun m ↦ (𝟙 _ ⊗ₘ (lieAlgebraOverIso k K).inv) ≫ m ≫ (lieAlgebraOverIso k H).hom)
    (adjointPolynomial_smul_natural φ)
  refine (congrArg (fun m : (F).obj (op (CommAlgCat.of k K)) ⊗ lieAlgebraOver k K ⟶
      lieAlgebraOver k K ↦ m ≫ φ.lieAlgebraOverMap) hK).trans ?_
  refine Eq.trans ?_ (congrArg (fun m ↦ (S(φ.toAlgHom) ⊗ₘ φ.lieAlgebraOverMap) ≫ m) hH).symm
  rw [Category.assoc, Category.assoc, φ.lieAlgebraOverMap_polynomial,
    (Iso.eq_inv_comp (lieAlgebraOverIso k K)).2 φ.lieAlgebraOverMap_polynomial]
  simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h

end Naturality
