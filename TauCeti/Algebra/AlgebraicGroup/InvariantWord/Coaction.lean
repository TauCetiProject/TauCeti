/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
public import TauCeti.GroupTheory.CrossedCocycle.Coaction
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Gauge invariant functions as coinvariants of the gauge coaction

Let `G = Spec H` be an affine group over a commutative ring `k`, let a monoid `Q` act on `G`, and
let `η : Δ →* Q` be a homomorphism. Suppose that the functor of crossed cocycles of `Δ` with values
in `G` is represented by an affine scheme `Spec A`. The gauge transformations give the coaction
`A → A ⊗[k] H` of `TauCeti.crossedCocycleFunctor.gaugeAction`. This file proves that the
coinvariants of `A` are the natural functions on crossed cocycles that are invariant under gauge
transformations. So the affine quotient of the scheme of crossed cocycles is the spectrum of the
algebra `cocycleInvariants` which the excursion algebra uses.

## Main definitions

* `TauCeti.InvariantWordAlgebra.cocycleInvariantsEquiv`: the algebra of the gauge invariant
  functions is isomorphic to the algebra of the coinvariants.

## Main results

* `TauCeti.InvariantWordAlgebra.coe_cocycleInvariantsEquiv_apply` and
  `TauCeti.InvariantWordAlgebra.cocycleInvariantsEquiv_symm_apply`: the coinvariant of an invariant
  function is its value at the universal crossed cocycle, and the function of a coinvariant `a` at
  `c` is the value of `a` at the point of `c`.
* `TauCeti.InvariantWordAlgebra.exists_finset_forall_val_eq`: if `A` is of finite type over a
  Noetherian ring, then finitely many invariant functions decide the values of all.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Section 3.
-/

public section

open CategoryTheory WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u v w a

namespace TauCeti.InvariantWordAlgebra

open ComoduleAlgebra crossedCocycleFunctor

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  (hν : ∀ S, Function.Surjective (ν.app S).hom)
  {Δ : Type w} [Monoid Δ] (η : Δ →* Q) {A : CommAlgCat.{a} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)

/-- The value of an invariant function at the universal crossed cocycle is a coinvariant. -/
private theorem val_homEquiv_id_mem_coinvariants (F : cocycleInvariants N φ hφ η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    F.val A (e.homEquiv (𝟙 A)) ∈ coinvariants k H A := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  let T : CommAlgCat.{a} k := .of k (A ⊗[k] H)
  let p : A ⟶ T := CommAlgCat.ofHom includeLeft
  let q : A ⟶ T := CommAlgCat.ofHom (gaugeAction N φ hφ ν η e).coactAlgHom
  have hq : F.val T (e.homEquiv q) = F.val T (e.homEquiv p) := by
    refine (congrArg (F.val T) ?_).trans ((mem_cocycleInvariants.1 F.property).2 T
      ((ν.app T).hom (toConv includeRight))⁻¹ (e.homEquiv p))
    refine (congrArg (fun f : A →ₐ[k] T ↦ e.homEquiv (CommAlgCat.ofHom f))
      (NaturalAction.coactAlgHom_def _)).trans ?_
    exact homEquiv_gaugeAction_act N φ hφ ν η e p (toConv includeRight)
  rw [val_homEquiv, val_homEquiv N φ hφ η e F p] at hq
  exact mem_coinvariants.2 <| (NaturalAction.coact_toComoduleAlgebra _ _).trans <|
    hq.trans (Algebra.TensorProduct.includeLeft_apply _)

include hν in
/-- The value of a coinvariant at the point of a crossed cocycle is gauge invariant. -/
private theorem homEquiv_symm_smul_apply {a : A}
    (ha : letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra; a ∈ coinvariants k H A)
    {S : CommAlgCat.{a} k} (n : N.obj S) (c : CrossedCocycle ((φ S).comp η)) :
    ((e.homEquiv (Y := S)).symm (n • c)).hom a = ((e.homEquiv (Y := S)).symm c).hom a := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  obtain ⟨g, hg⟩ : ∃ g : WithConv (H →ₐ[k] S), (ν.app S).hom g = n⁻¹ := hν S n⁻¹
  have h := gaugeAction_act_homEquiv_symm N φ hφ ν η e c g
  rw [hg, inv_inv] at h
  exact (AlgHom.congr_fun h a).symm.trans <|
    (AlgHom.congr_fun (NaturalAction.pointAct_toComoduleAlgebra
      (gaugeAction N φ hφ ν η e) _ g) a).symm.trans
        (pointAct_apply_of_mem_coinvariants ha _ g)

/-- **Gauge invariant functions are coinvariants.** If `Spec A` represents the crossed cocycles,
and if each gauge transformation comes from a point of `Spec H`, then the algebra of the gauge
invariant natural functions on crossed cocycles is isomorphic to the algebra of the coinvariants of
`A` for the gauge coaction. A function goes to its value at the universal crossed cocycle. -/
noncomputable def cocycleInvariantsEquiv :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    cocycleInvariants N φ hφ η ≃ₐ[k] coinvariants k H A :=
  letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  { toFun F := ⟨F.val A (e.homEquiv (𝟙 A)), val_homEquiv_id_mem_coinvariants N φ hφ ν η e F⟩
    invFun a := ⟨fun _ c ↦ (e.homEquiv.symm c).hom a.val, mem_cocycleInvariants.2 ⟨
      fun {_ S} f c ↦ congrArg (fun p : A ⟶ S ↦ p.hom a.val) <|
        (e.homEquiv_symm_comp c f).trans <|
          congrArg (e.homEquiv (Y := S)).symm (crossedCocycleFunctor_map_eq_map N
            (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) f c),
      fun _ g c ↦ homEquiv_symm_smul_apply N φ hφ ν hν η e a.property g c⟩⟩
    left_inv F := Subtype.ext <| funext fun R ↦ funext fun c ↦
      (val_homEquiv N φ hφ η e F (e.homEquiv.symm c)).symm.trans
        (congrArg (F.val R) (e.homEquiv.apply_symm_apply c))
    right_inv a := Subtype.ext <|
      congrArg (fun q : A ⟶ A ↦ q.hom a.val) (e.homEquiv.symm_apply_apply (𝟙 A))
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

/-- The coinvariant of a gauge invariant function is its value at the universal crossed cocycle. -/
@[simp]
theorem coe_cocycleInvariantsEquiv_apply (F : cocycleInvariants N φ hφ η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    (cocycleInvariantsEquiv N φ hφ ν hν η e F : A) = F.val A (e.homEquiv (𝟙 A)) :=
  (rfl)

/-- The function of a coinvariant `a` at the crossed cocycle `c` is the value of `a` at the point of
`Spec A` that corresponds to `c`. -/
@[simp]
theorem cocycleInvariantsEquiv_symm_apply (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp η)) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    ∀ a : coinvariants k H A, ((cocycleInvariantsEquiv N φ hφ ν hν η e).symm a).val R c =
      (e.homEquiv.symm c).hom a :=
  fun _ ↦ (rfl)

variable {N φ hφ η} in
/-- **Finitely many gauge invariant functions decide the values of all.** Let `k` be Noetherian and
let an algebra `A` of finite type represent the crossed cocycles. The algebra of the gauge invariant
functions need not be finitely generated, but it has a finite subset `s` such that two crossed
cocycles with the same values on `s` have the same values on each gauge invariant function. -/
theorem exists_finset_forall_val_eq [IsNoetherianRing k] [Algebra.FiniteType k A]
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A) :
    ∃ s : Finset (cocycleInvariants N φ hφ η), ∀ (S : CommAlgCat.{a} k)
      (c c' : CrossedCocycle ((φ S).comp η)), (∀ F ∈ s, F.val S c = F.val S c') →
        ∀ F : cocycleInvariants N φ hφ η, F.val S c = F.val S c' := by
  classical
  let E (F : cocycleInvariants N φ hφ η) : A := F.val A (e.homEquiv (𝟙 A))
  obtain ⟨t, ht, h⟩ := AlgHom.exists_finset_subset_forall_eqOn (R := k) (Set.range E)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ ht)
  refine ⟨s, fun S c c' hs F ↦ ?_⟩
  have key (c : CrossedCocycle ((φ S).comp η)) (F : cocycleInvariants N φ hφ η) :
      F.val S c = ((e.homEquiv (Y := S)).symm c).hom (E F) :=
    (congrArg (F.val S) ((e.homEquiv (Y := S)).apply_symm_apply c).symm).trans
      (val_homEquiv N φ hφ η e F _)
  rw [key, key]
  refine h _ _ (fun x hx ↦ ?_) ⟨F, rfl⟩
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  rw [← key, ← key]
  exact hs F hF

end TauCeti.InvariantWordAlgebra
