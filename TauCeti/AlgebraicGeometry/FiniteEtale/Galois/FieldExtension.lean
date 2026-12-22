/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Homomorphism
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.FiniteEtale.FieldExtension

/-!
# Étale fundamental groups under algebraic extensions of the ground field

Let `p : X ⟶ Spec k` be a quasi-compact quasi-separated scheme over a field `k`, let `K` be an
algebraic extension of `k`, for instance an algebraic or a separable closure, such that
`X_K = X ×_k K` is connected, and let `x` be a geometric point of `X_K`. This file proves that the
sequence of étale fundamental groups

`1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x)`

is exact at `π₁(X_K, x)`, and that every element of `π₁(X, x)` that is trivial in `π₁(Spec k, x)`
comes from `π₁(X_K, x)`. For `K` separably closed the composite of the two homomorphisms is
trivial, so this is the exactness of the arithmetic fundamental group sequence on the left and in
the middle.

Both proofs descend finite étale covers of `X_K` to `W ×_k X`, where `W` is the spectrum of a
finite separable extension of `k` in `K`
(`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isAlgebraic`; the extension `K` need not be
separable). Let `B` be a finite étale cover of `W ×_k X` with base change `A` to `X_K`; it is also
a finite étale cover of `X`.

* `A` is an open and closed subscheme of `B ×_X X_K`. Hence every finite étale cover of `X_K` is a
  subobject of the base change of a cover of `X`, which gives injectivity.
* Let `τ` be trivial in `π₁(Spec k, x)`. It fixes the points of the fibre of `W ×_k X`, so it
  preserves the points of the fibre of `B` over the chosen `K`-point of `W`, that is, the fibre of
  `A`. If `A` is a connected component of `Y ×_X X_K` for a finite étale cover `Y` of `X`, then
  `τ` preserves the fibre of `A` as a subset of the fibre of `Y`, and these conditions
  characterise the image of `π₁(X_K, x)` (`TauCeti.FiniteEtaleScheme.mem_range_mapAutFiber_iff`).

## Main results

* `TauCeti.FiniteEtaleScheme.mapAutFiber_fst_injective`: `π₁(X_K, x) → π₁(X, x)` is injective.
* `TauCeti.FiniteEtaleScheme.mem_range_mapAutFiber_fst_of_mapAutFiber_eq_one`: the kernel of
  `π₁(X, x) → π₁(Spec k, x)` is contained in the image of `π₁(X_K, x)`.

## References

* A. Grothendieck, *SGA 1*, Exposé IX, Theorem 6.1.
* The Stacks Project, Lemma 58.14.3 (tag 0BTX).
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Lift

variable {S : Scheme.{u}} {y : Spec (.of Ω) ⟶ S}

/-- The lift of the geometric point given by the image of a point of a geometric fibre. -/
private theorem fiberCompInclIso_hom_app_map {Y Y' : FiniteEtaleScheme S} (g : Y ⟶ Y')
    (z : (fiber y).obj Y) : (fiberCompInclIso y).hom.app Y' ((fiber y).map g z) =
      (fiberCompInclIso y).hom.app Y z ≫ g.hom := by
  simpa using NatTrans.naturality_apply (fiberCompInclIso y).hom g z

/-- The points of a geometric fibre at `y` are the lifts of `y`. -/
private theorem fiberCompInclIso_hom_app_bijective (Y : FiniteEtaleScheme S) :
    Function.Bijective ((fiberCompInclIso y).hom.app Y) :=
  ConcreteCategory.bijective_of_isIso _

/-- For a morphism `i` to a base change, the lift of `x ≫ f` to `Y` below a point `z` of a geometric
fibre at `x` is the lift of `x` given by `z`, followed by `i` and the projection to `Y`. -/
private theorem fiberCompInclIso_hom_app_pullbackCompFiberIso_map_left {S T : Scheme.{u}}
    {f : T ⟶ S} {x : Spec (.of Ω) ⟶ T} {Y : FiniteEtaleScheme S} {Z : FiniteEtaleScheme T}
    (i : Z ⟶ (pullback f).obj Y) (z : (fiber x).obj Z) :
    ((fiberCompInclIso _).hom.app Y
      ((pullbackCompFiberIso f x).hom.app Y ((fiber x).map i z))).left =
        ((fiberCompInclIso x).hom.app Z z).left ≫ i.hom.left ≫
          Limits.pullback.fst Y.obj.hom f := by
  rw [fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_left, fiberCompInclIso_hom_app_map]
  exact Category.assoc _ _ _

end Lift

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of k))
  [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]

/-- If the base change `X_K` to a field extension is connected, so is `X`. -/
private theorem connectedSpace_of_connectedSpace_pullback {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))] : ConnectedSpace X :=
  (Limits.pullback.fst p (Spec.algebraMap k K)).surjective.connectedSpace
    (Scheme.Hom.continuous _)

variable {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}

/-- **The geometric fundamental group injects.** Let `X` be a quasi-compact quasi-separated scheme
over a field `k` and `K` an algebraic extension of `k` such that `X_K = X ×_k K` is connected. The
homomorphism `π₁(X_K, x) → π₁(X, x)` induced by the projection is injective. -/
theorem mapAutFiber_fst_injective (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') :
    Function.Injective (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx) := by
  have := connectedSpace_of_connectedSpace_pullback (K := K) p
  refine (mapAutFiber_injective_iff _ hx).2 fun A _ ↦ ?_
  -- `A` descends to a finite étale cover `B` of `W ×_k X`, which is a finite étale cover of `X`.
  obtain ⟨W, ω, _, _, w, hw, B, β, _, _, a, -, sq, -, -⟩ := exists_isPullback_of_isAlgebraic
    (IsPullback.of_hasPullback p (Spec.algebraMap k K)).flip A.obj.hom (𝟙 X)
    (A.obj.hom ≫ Limits.pullback.fst _ _) (by simp)
  let Y : FiniteEtaleScheme X := ofHom (β ≫ Limits.pullback.snd ω p)
  have ha : a ≫ β ≫ Limits.pullback.snd ω p = A.obj.hom ≫ Limits.pullback.fst _ _ := by
    rw [sq.w_assoc, Limits.pullback.lift_snd]
  let i : A ⟶ (pullback (Limits.pullback.fst p (Spec.algebraMap k K))).obj Y :=
    ObjectProperty.homMk (Over.homMk (Limits.pullback.lift a A.obj.hom ha)
      (Limits.pullback.lift_snd _ _ _))
  -- `A` is the fibre product of `B` and `X_K` over `W ×_k X`, so it embeds in `B ×_X X_K`.
  refine ⟨Y, A, i, 𝟙 _, ⟨fun {Z} s t hst ↦ ?_⟩, inferInstance⟩
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.hom_ext ?_ ?_))
  · have h : s.hom.left ≫ Limits.pullback.lift a A.obj.hom ha =
        t.hom.left ≫ Limits.pullback.lift a A.obj.hom ha :=
      congrArg (fun g ↦ g.hom.left) hst
    simpa using congrArg (· ≫ Limits.pullback.fst _ _) h
  · exact (Over.w s.hom).trans (Over.w t.hom).symm

/-- An element of the kernel of `π₁(X) → π₁(S)` acts trivially on the fibres of base changes of
finite étale `S`-schemes. -/
private theorem app_pullback_eq_of_mapAutFiber_eq_one {S X : Scheme.{u}} (p : X ⟶ S)
    {x : Spec (.of Ω) ⟶ X} {τ : Aut (fiber x)} (hτ : mapAutFiber p rfl τ = 1)
    (W : FiniteEtaleScheme S) (w : (fiber x).obj ((pullback p).obj W)) :
    τ.asIso.hom.app _ w = w := by
  have h : (mapFiberIso p rfl rfl τ.asIso).hom.app W = 𝟙 _ := by
    rw [← mapAutFiber_apply_asIso, hτ]
    rfl
  have h' : τ.asIso.hom.app ((pullback p).obj W) = 𝟙 _ := by
    rw [← cancel_epi ((pullbackCompFiberIso p x).inv.app W),
      ← cancel_mono ((pullbackCompFiberIso p x).hom.app W), Category.assoc]
    rw [mapFiberIso_hom_app] at h
    exact h.trans (by simp [-pullbackCompFiberIso_hom_app, -pullbackCompFiberIso_inv_app])
  exact ConcreteCategory.congr_hom h' w

/-- **Exactness in the middle.** Let `X` be a quasi-compact quasi-separated scheme over a field `k`
and `K` an algebraic extension of `k` such that `X_K = X ×_k K` is connected. An element of
`π₁(X, x)` that is trivial in `π₁(Spec k, x)` lies in the image of `π₁(X_K, x)`. -/
theorem mem_range_mapAutFiber_fst_of_mapAutFiber_eq_one {y : Spec (.of Ω) ⟶ Spec (.of k)}
    (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') (hy : x' ≫ p = y)
    {τ : Aut (fiber x')} (hτ : mapAutFiber p hy τ = 1) :
    τ ∈ Set.range (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx) := by
  subst hx hy
  have := connectedSpace_of_connectedSpace_pullback (K := K) p
  refine (mem_range_mapAutFiber_iff _ x τ).2 fun Y Z _ i _ z ↦ ?_
  -- The component `Z` of `Y ×_X X_K` descends to a finite étale cover `B` of `W ×_k X`, and its
  -- morphism to `Y` descends to `j : B ⟶ Y`.
  let d : Z.obj.left ⟶ Y.obj.left := i.hom.left ≫ Limits.pullback.fst Y.obj.hom _
  have hd : d ≫ Y.obj.hom = Z.obj.hom ≫ Limits.pullback.fst _ _ :=
    (Category.assoc _ _ _).trans <| (congrArg (i.hom.left ≫ ·) Limits.pullback.condition).trans <|
      (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ _) (Over.w i.hom)
  obtain ⟨W, ω, _, _, w, hw, B, β, _, _, a, j, sq, haj, hj⟩ := exists_isPullback_of_isAlgebraic
    (IsPullback.of_hasPullback p (Spec.algebraMap k K)).flip Z.obj.hom Y.obj.hom d hd
  let B' : FiniteEtaleScheme X := ofHom (β ≫ Limits.pullback.snd ω p)
  let J : B' ⟶ Y := ObjectProperty.homMk (Over.homMk j hj)
  let R : B' ⟶ (pullback p).obj (ofHom ω) := ObjectProperty.homMk (Over.homMk β rfl)
  have ha : a ≫ β ≫ Limits.pullback.snd ω p = Z.obj.hom ≫ Limits.pullback.fst _ _ := by
    rw [sq.w_assoc, Limits.pullback.lift_snd]
  -- The lift `l` of `x` given by `z`, its image `b` in `B`, and the image `b'` of `b` under `τ`.
  let l : Spec (.of Ω) ⟶ Z.obj.left := ((fiberCompInclIso x).hom.app Z z).left
  have hl : l ≫ Z.obj.hom = x := Over.w ((fiberCompInclIso x).hom.app Z z)
  have hb : (l ≫ a) ≫ β ≫ Limits.pullback.snd ω p = x ≫ Limits.pullback.fst _ _ := by
    rw [Category.assoc, ha, reassoc_of% hl]
  obtain ⟨zB, hzB⟩ := (fiberCompInclIso_hom_app_bijective B').2 (Over.homMk (l ≫ a) hb)
  let b' : Spec (.of Ω) ⟶ B := ((fiberCompInclIso _).hom.app B' (τ.asIso.hom.app B' zB)).left
  have hnat {Y' : FiniteEtaleScheme X} (g : B' ⟶ Y') :
      τ.asIso.hom.app Y' ((fiber _).map g zB) = (fiber _).map g (τ.asIso.hom.app B' zB) :=
    (NatTrans.naturality_apply τ.asIso.hom g zB)
  -- As `τ` acts trivially on `W ×_k X`, the points `b'` and `b` agree there, so `b'` lifts to `Z`.
  have hb' : b' ≫ β = l ≫ a ≫ β := by
    have h := congrArg ((fiberCompInclIso _).hom.app _) (hnat R)
    rw [app_pullback_eq_of_mapAutFiber_eq_one p hτ, fiberCompInclIso_hom_app_map,
      fiberCompInclIso_hom_app_map, hzB] at h
    exact (congrArg CommaMorphism.left h).symm.trans (Category.assoc _ _ _)
  let l' : Spec (.of Ω) ⟶ Z.obj.left := sq.lift b' x (by rw [hb', sq.w, reassoc_of% hl])
  obtain ⟨z', hz'⟩ := (fiberCompInclIso_hom_app_bijective Z).2
    (Over.homMk l' (sq.lift_snd _ _ _))
  -- The points of `Y` below `z` and `z'` are the images of `b` and `b'` under `j`.
  have hz : (pullbackCompFiberIso _ x).hom.app Y ((fiber x).map i z) = (fiber _).map J zB := by
    refine (fiberCompInclIso_hom_app_bijective Y).1 (Over.OverMorphism.ext ?_)
    rw [fiberCompInclIso_hom_app_pullbackCompFiberIso_map_left, fiberCompInclIso_hom_app_map, hzB]
    exact (congrArg (l ≫ ·) haj).symm.trans (Category.assoc _ _ _).symm
  refine ⟨z', (fiberCompInclIso_hom_app_bijective Y).1 (Over.OverMorphism.ext ?_)⟩
  rw [hz, hnat, fiberCompInclIso_hom_app_map,
    fiberCompInclIso_hom_app_pullbackCompFiberIso_map_left, hz']
  exact ((congrArg (l' ≫ ·) haj).symm.trans (sq.lift_fst_assoc _ _ _ _)).symm

end TauCeti.FiniteEtaleScheme
