/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.DeterminesStabilizer
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coaction
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.LinearlyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.CrossedCocycle
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import TauCeti.Algebra.Category.CommAlgCat.HasColimits
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Tuple
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
import TauCeti.GroupTheory.CrossedCocycle.Restriction.Coaction
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing

/-!
# Coordinates of crossed cocycles as evaluations of invariants

Let `G = Spec H` be a linearly reductive affine group over a field `k`, let a group `Q` act on `G`,
and let `q : Γ → Q` be a homomorphism of groups. Let `c` be a crossed cocycle of `Γ` with values in
`G(k)`. The invariant functions on tuples in `G ⋊ Q` have values at the tuples `(c (γ i), q (γ i))`.
This file recovers the coordinates of `c` from these values.

Fix a tuple `δ = (δ₁, …, δₙ)` in `Γ` with two properties. The tuple of the values of `c` at `δ` has
a closed gauge orbit, and `δ` determines the stabilizer of `c`
(`TauCeti.crossedCocycleFunctor.DeterminesStabilizer`). For each function `h` on `G` there is then
one invariant function `F` on `(n + 1)`-tuples in `G ⋊ Q` such that `h (c σ)` is the value of `F` at
the tuple of `(δ₁, …, δₙ, σ)`, for all `σ` in `Γ`.

The proof compares the schemes of crossed cocycles of the free groups on `n` and on `n + 1` letters.
The closed orbit is an orbit in the first scheme, and `(c δ, c σ)` is a point of the second one over
it that is fixed by the stabilizer. On such points each function agrees with an invariant function,
by `TauCeti.ComoduleAlgebra.exists_mem_coinvariants_forall_apply_eq`. This gives one invariant
function for each tuple of images in `Q`. An invariant function on tuples in `G ⋊ Q` is a family of
such functions, by `TauCeti.InvariantWordAlgebra.invariantsEquivPiCocycleInvariants`.

The function `F` does not depend on `σ`. So if the values of the invariants depend continuously on
`σ`, then the coordinates of `c σ` do.

## Main results

* `TauCeti.InvariantWordAlgebra.exists_cocycleInvariants_forall_val_eq`: the statement for the
  restriction of crossed cocycles along any homomorphism `Δ → Δ'` over `Q`.
* `TauCeti.InvariantWordAlgebra.exists_invariants_forall_evalCocycle_eq`: the statement above.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Proposition 11.7.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Proposition 4.7.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry WithConv
open scoped CategoryTheory.Obj

universe u v w

namespace TauCeti

namespace InvariantWordAlgebra

open ComoduleAlgebra crossedCocycleFunctor

section General

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] {Q : Type v} [Monoid Q]
  (N : CommAlgCat.{u} k ⥤ GrpCat.{u}) (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)

/-- A point `g` of `Spec H` with values in `T` fixes the point of `c` in the scheme of crossed
cocycles if and only if the gauge transformation by `(ν g)⁻¹` fixes `c`. -/
private theorem pointAct_ofId_comp_eq_iff {Δ : Type w} [Monoid Δ] (η : Δ →* Q)
    {A : CommAlgCat.{u} k} (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
    (c : CrossedCocycle ((φ (.of k k)).comp η)) (T : CommAlgCat.{u} k) (g : WithConv (H →ₐ[k] T)) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    ((Algebra.ofId k T).comp ((e.homEquiv (Y := .of k k)).symm c).hom).pointAct g =
        (Algebra.ofId k T).comp ((e.homEquiv (Y := .of k k)).symm c).hom ↔
      ((ν.app T).hom g)⁻¹ •
          extendCoeff N (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) c T =
        extendCoeff N (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) c T := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  set d := extendCoeff N (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) c T
  have h : (Algebra.ofId k T).comp ((e.homEquiv (Y := .of k k)).symm c).hom =
      ((e.homEquiv (Y := T)).symm d).hom :=
    congrArg CommAlgCat.Hom.hom ((e.homEquiv_symm_comp c (CommAlgCat.ofHom _)).trans <|
      congrArg (e.homEquiv (Y := T)).symm <| map_ofId_eq_extendCoeff N (fun R ↦ (φ R).comp η)
        (fun _ _ f δ n ↦ hφ f (η δ) n) c T)
  rw [h, NaturalAction.pointAct_toComoduleAlgebra, gaugeAction_act_homEquiv_symm]
  exact (CommAlgCat.hom_ext_iff.symm.trans (e.homEquiv (Y := T)).symm.injective.eq_iff)

/-- **Functions on crossed cocycles over a closed orbit are invariants.** Let `f : Δ →* Δ'` be a
homomorphism over `Q`, and let `Spec A` and `Spec A'` represent the crossed cocycles of `Δ` and
`Δ'`. Let `c` be a crossed cocycle of `Δ` such that `H` is faithfully flat over the image of the
orbit map `A → H` of `c`. By `TauCeti.ComoduleAlgebra.faithfullyFlat_range_orbitAlgHom`, this is the
case if the orbit of `c` is closed and `H` is geometrically reduced and of finite type. Then for
each function `a` on `Spec A'` there is a gauge invariant function `F` that agrees with `a` at each
crossed cocycle `c'` that restricts to `c`, if the image of `f` determines the stabilizer of
`c'`. -/
theorem exists_cocycleInvariants_forall_val_eq
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (hν : ∀ S, Function.Surjective (ν.app S).hom)
    {Δ Δ' : Type w} [Monoid Δ] [Monoid Δ'] {η : Δ →* Q} {η' : Δ' →* Q} (f : Δ →* Δ')
    (h : η'.comp f = η) {A A' : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
      fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')
    (c : CrossedCocycle ((φ (.of k k)).comp η))
    (hc : letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
      Module.FaithfullyFlat (orbitAlgHom H ((e.homEquiv (Y := .of k k)).symm c).hom).range H)
    (a : A') :
    ∃ F : cocycleInvariants N φ hφ η', ∀ c' : CrossedCocycle ((φ (.of k k)).comp η'),
      c'.comapOfEq f (by rw [MonoidHom.comp_assoc, h]) = c →
      DeterminesStabilizer N (fun R ↦ (φ R).comp η') (fun _ _ f δ n ↦ hφ f (η' δ) n) c'
        (Set.range f) →
        F.val (.of k k) c' = ((e'.homEquiv (Y := .of k k)).symm c').hom a := by
  let := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  let := (gaugeAction N φ hφ ν η' e').toComoduleAlgebra
  obtain ⟨t, ht, hta⟩ := exists_mem_coinvariants_forall_apply_eq hH _
    (coact_comapHom_apply N φ hφ ν e e' f h) ((e.homEquiv (Y := .of k k)).symm c).hom a
  refine ⟨(cocycleInvariantsEquiv N φ hφ ν hν η' e').symm ⟨t, ht⟩, fun c' hc' hstab ↦ ?_⟩
  rw [cocycleInvariantsEquiv_symm_apply]
  refine hta _ ?_ fun T _ _ g hg ↦ ?_
  · exact congrArg CommAlgCat.Hom.hom
      ((comapHom_comp_homEquiv_symm e e' f _ c').trans (congrArg _ hc'))
  · refine (pointAct_ofId_comp_eq_iff N φ hφ ν η' e' c' (.of k T) g).2
      (determinesStabilizer_iff.1 hstab _ _ ?_)
    have hg' := (pointAct_ofId_comp_eq_iff N φ hφ ν η e c (.of k T) g).1 hg
    rintro _ ⟨δ, rfl⟩
    subst hc'
    have hf (R : CommAlgCat.{u} k) : ((φ R).comp η').comp f = (φ R).comp η := by
      rw [MonoidHom.comp_assoc, h]
    refine (smul_extendCoeff_comapOfEq_apply f hf c' _ δ).symm.trans
      ((DFunLike.congr_fun hg' δ).trans ?_)
    exact (DFunLike.congr_fun (extendCoeff_comapOfEq f hf c' _) δ).trans
      (CrossedCocycle.comapOfEq_apply _ f _ δ)

end General

section Tuple

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

/-- The affine group scheme `Spec H` over `Spec k`. -/
local notation "𝐆[" k ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of k)) (op (CommHopfAlgCat.of k H)))

/-- The affine scheme `Spec A` over `Spec k`. -/
local notation "𝐗[" k ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of k A))

attribute [local instance] ComoduleAlgebra.specModObj

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] {Q : Type v} [Group Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}

variable [Algebra.FiniteType k H] [Algebra.IsGeometricallyReduced k H]
  (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
  {Γ : Type w} [Group Γ] {q : Γ →* Q} (c : CrossedCocycle ((φ (.of k k)).comp q)) {n : ℕ}
  {δ : Fin n → Γ} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (φ R).comp (q.comp (FreeGroup.lift δ)))
    fun _ _ f w n ↦ hφ f (q.comp (FreeGroup.lift δ) w) n).CorepresentableBy A)
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
  (hx : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map
    ((e.homEquiv (Y := .of k k)).symm (c.comap (FreeGroup.lift δ))).op)
  (hδ : letI := (gaugeAction _ φ hφ (𝟙 _) _ e).toComoduleAlgebra
    IsClosed (SchemeAction.orbit 𝐆[k, H] x))
  (hstab : DeterminesStabilizer 𝐏[k, H] (fun R ↦ (φ R).comp q) (fun _ _ f γ n ↦ hφ f (q γ) n) c
    (Set.range δ))

include hH e hx hδ hstab

/-- The invariant function for one component of the tuples: `r` is the image in `Q` of the tuples
`(δ, σ)`. -/
private theorem exists_cocycleInvariants_lift_forall_val_eq (h : H) (r : Fin (n + 1) → Q) :
    ∃ F : cocycleInvariants 𝐏[k, H] φ hφ (FreeGroup.lift r), ∀ (σ : Γ)
      (hσ : q.comp (FreeGroup.lift (Fin.snoc δ σ : Fin (n + 1) → Γ)) = FreeGroup.lift r),
      F.val (.of k k) (c.comapOfEq (FreeGroup.lift (Fin.snoc δ σ))
        (by rw [MonoidHom.comp_assoc, hσ])) = WithConv.ofConv (A := H →ₐ[k] k) (c σ) h := by
  by_cases hr : ∃ σ₀ : Γ,
    q.comp (FreeGroup.lift (Fin.snoc δ σ₀ : Fin (n + 1) → Γ)) = FreeGroup.lift r
  swap
  · exact ⟨0, fun σ hσ ↦ (hr ⟨σ, hσ⟩).elim⟩
  let := (gaugeAction _ φ hφ (𝟙 _) _ e).toComoduleAlgebra
  have : Algebra.FiniteType k A :=
    finiteType_of_corepresentableBy e (HopfAlgebra.pointsCorepresentableBy H)
  -- Compare the schemes for `n` and for `n + 1` letters.
  let f : FreeGroup (Fin n) →* FreeGroup (Fin (n + 1)) := FreeGroup.map Fin.castSucc
  have hf (σ : Γ) :
      (FreeGroup.lift (Fin.snoc δ σ : Fin (n + 1) → Γ)).comp f = FreeGroup.lift δ := by
    ext i
    simp [f]
  have hfr : (FreeGroup.lift r).comp f = q.comp (FreeGroup.lift δ) := by
    obtain ⟨σ₀, h₀⟩ := hr
    rw [← h₀, MonoidHom.comp_assoc, hf]
  let e' := corepresentableBySigma 𝐏[k, H] (fun R ↦ (φ R).comp (FreeGroup.lift r))
    (fun _ _ f w n ↦ hφ f (FreeGroup.lift r w) n) (HopfAlgebra.pointsCorepresentableBy H)
  -- The function on the second scheme is the coordinate `h` of the value at the last letter.
  obtain ⟨F, hF⟩ := exists_cocycleInvariants_forall_val_eq _ φ hφ (𝟙 _) hH
    (fun _ ↦ Function.surjective_id) f hfr e e' (c.comap (FreeGroup.lift δ))
    (faithfullyFlat_range_orbitAlgHom hx hδ) (WithConv.ofConv (A := H →ₐ[k] _)
      (DFunLike.coe (F := CrossedCocycle ((φ _).comp (FreeGroup.lift r))) (e'.homEquiv (𝟙 _))
        (.of (Fin.last n))) h)
  refine ⟨F, fun σ hσ ↦ ?_⟩
  have ht (R : CommAlgCat.{u} k) :
      ((φ R).comp q).comp (FreeGroup.lift (Fin.snoc δ σ)) = (φ R).comp (FreeGroup.lift r) := by
    rw [MonoidHom.comp_assoc, hσ]
  refine (hF _ (CrossedCocycle.ext fun w ↦ ?_) (hstab.comapOfEq _ ht ?_)).trans ?_
  · refine (CrossedCocycle.comapOfEq_apply _ f _ w).trans
      ((CrossedCocycle.comapOfEq_apply _ _ _ _).trans (.trans ?_ (c.comap_apply _ w).symm))
    exact congrArg c (DFunLike.congr_fun (hf σ) w)
  · rintro _ ⟨i, rfl⟩
    exact ⟨f (.of i), ⟨_, rfl⟩, by simp [f]⟩
  · refine (homEquiv_symm_hom_homEquiv_id_apply e' _ _ h).trans ?_
    rw [CrossedCocycle.comapOfEq_apply, FreeGroup.lift_apply_of, Fin.snoc_last]

/-- **Coordinates are evaluations of invariants.** Let `Spec H` be linearly reductive, geometrically
reduced and of finite type over `k`, and let `c` be a crossed cocycle of `Γ` with values in its
rational points. Let `δ` be a tuple in `Γ` such that the gauge orbit of the restriction of `c` along
`FreeGroup.lift δ` is closed, and such that `δ` determines the stabilizer of `c`. Then for each
function `h` on `Spec H` there is one invariant function `F` on `(n + 1)`-tuples such that the value
of `h` at `c σ` is the value of `F` at `(δ, σ)`, for all `σ` in `Γ`. -/
theorem exists_invariants_forall_evalCocycle_eq (h : H) :
    ∃ F : invariants 𝐏[k, H] φ hφ (n + 1), ∀ σ : Γ,
      evalCocycle c (ι _ φ hφ q (Fin.snoc δ σ) F) = WithConv.ofConv (A := H →ₐ[k] k) (c σ) h := by
  choose G hG using exists_cocycleInvariants_lift_forall_val_eq hH c e hx hδ hstab h
  -- The components at the different tuples in `Q` form one invariant function.
  refine ⟨(invariantsEquivPiCocycleInvariants _ φ hφ).symm G, fun σ ↦ ?_⟩
  let r : Fin (n + 1) → Q := q ∘ Fin.snoc δ σ
  have hσ : q.comp (FreeGroup.lift (Fin.snoc δ σ : Fin (n + 1) → Γ)) = FreeGroup.lift r :=
    FreeGroup.comp_lift _ _
  have key (r' : Fin (n + 1) → Q) (hr : r' = r)
      (d' : CrossedCocycle ((φ (.of k k)).comp (FreeGroup.lift r')))
      (d : CrossedCocycle ((φ (.of k k)).comp (FreeGroup.lift r)))
      (hd : ∀ i, d' (.of i) = d (.of i)) : (G r').val _ d' = (G r).val _ d := by
    subst hr
    exact congrArg _ (CrossedCocycle.ext_freeGroup hd)
  rw [evalCocycle_ι, invariantsEquivPiCocycleInvariants_symm_apply]
  refine (key _ (funext fun i ↦ c.right_toSemidirectHom _) _ _ fun i ↦ ?_).trans (hG r σ hσ)
  rw [CrossedCocycle.ofFreeGroup_of, CrossedCocycle.comapOfEq_apply, FreeGroup.lift_apply_of]
  exact c.left_toSemidirectHom _

end Tuple

end InvariantWordAlgebra

end TauCeti
