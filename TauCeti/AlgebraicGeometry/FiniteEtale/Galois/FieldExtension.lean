/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Homomorphism
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.FiniteEtale.FieldExtension
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Clopen
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Étale fundamental groups under algebraic extensions of the ground field

Let `p : X ⟶ Spec k` be a quasi-compact quasi-separated scheme over a field `k`, let `K` be an
algebraic extension of `k`, for instance an algebraic or a separable closure, such that
`X_K = X ×_k K` is connected, and let `x` be a geometric point of `X_K`. This file proves that the
sequence of étale fundamental groups

`1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x)`

is exact at `π₁(X_K, x)`, and that every element of `π₁(X, x)` that is trivial in `π₁(Spec k, x)`
comes from `π₁(X_K, x)`. Exactness at `π₁(X, x)` also needs the reverse inclusion, that the
composite of the two homomorphisms is trivial. This requires more of `K`, for instance that it is
separably closed, and is not proved here.

Both proofs descend finite étale covers of `X_K` to `W ×_k X`, where `W` is a finite étale
`k`-scheme with a `K`-point, constructed as the spectrum of a finite separable extension of `k` in
`K` (`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isAlgebraic`; the extension `K` need not be
separable). Let `B` be a finite étale cover of `W ×_k X` with base change `A` to `X_K`; it is also
a finite étale cover of `X`.

* `A` is an open and closed subscheme of `B ×_X X_K`. Hence every finite étale cover of `X_K` is a
  subobject of the base change of a cover of `X`, which gives injectivity.
* Let `τ` be trivial in `π₁(Spec k, x)`. It fixes the points of the fibre of `W ×_k X`, so it
  preserves the points of the fibre of `B` over the chosen `K`-point of `W`, that is, the fibre of
  `A`. If `A` is a connected component of `Y ×_X X_K` for a finite étale cover `Y` of `X`, then
  `τ` preserves the fibre of `A` as a subset of the fibre of `Y`, and these conditions
  characterise the image of `π₁(X_K, x)` (`TauCeti.FiniteEtaleScheme.mem_range_mapAutFiber_iff`).

The file also compares geometric fibres under an extension `k'/k` of the ground field. Let `X'` be a
scheme over `k'` with a morphism `g : X' ⟶ X` over `Spec k' ⟶ Spec k`, let `K'` be an extension of
`k'` and `ι : K → K'` an embedding over `k → k'`. Then `g` and `ι` induce a morphism `X'_K' ⟶ X_K`.
If `X' = X ×_k k'` and `ι` is bijective, for instance if `k'` is an extension of `k` in `K` and
`K' = K`, it is an isomorphism, so `π₁(X'_K') → π₁(X_K)` is bijective.

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricMap`: the morphism `X'_K' ⟶ X_K` induced by `g` and `ι`.

## Main results

* `TauCeti.FiniteEtaleScheme.mapAutFiber_fst_injective`: `π₁(X_K, x) → π₁(X, x)` is injective.
* `TauCeti.FiniteEtaleScheme.mem_range_mapAutFiber_fst_of_mapAutFiber_eq_one`: the kernel of
  `π₁(X, x) → π₁(Spec k, x)` is contained in the image of `π₁(X_K, x)`.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_geometricMap_bijective_of_isPullback`: if `X' = X ×_k k'`
  and `ι : K → K'` is bijective, then `π₁(X'_K') → π₁(X_K)` is bijective.

## References

* A. Grothendieck, *SGA 1*, Exposé IX, Theorem 6.1.
* The Stacks Project, Lemma 58.14.3 (tag 0BTX).
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section GeometricMap

variable {k k' K K' : Type u} [Field k] [Field k'] [Algebra k k'] [Field K] [Algebra k K] [Field K']
  [Algebra k' K'] {X X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} {p' : X' ⟶ Spec (.of k')} {g : X' ⟶ X}
  (hg : g ≫ p = p' ≫ Spec.algebraMap k k') (ι : K →+* K')
  (hι : ι.comp (algebraMap k K) = (algebraMap k' K').comp (algebraMap k k'))

/-- **The comparison of geometric fibres** `X'_K' ⟶ X_K` induced by a morphism `g : X' ⟶ X` over
`Spec k' ⟶ Spec k` and an embedding `ι : K → K'` over `k → k'`. -/
noncomputable def geometricMap : Limits.pullback p' (Spec.algebraMap k' K') ⟶
    Limits.pullback p (Spec.algebraMap k K) :=
  Limits.pullback.map _ _ _ _ g (Spec.map (CommRingCat.ofHom ι)) (Spec.algebraMap k k') hg.symm
    (Spec.map_comp_algebraMap_eq ι hι).symm

@[reassoc (attr := simp)]
theorem geometricMap_fst : geometricMap hg ι hι ≫ Limits.pullback.fst p (Spec.algebraMap k K) =
    Limits.pullback.fst p' (Spec.algebraMap k' K') ≫ g :=
  Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem geometricMap_snd : geometricMap hg ι hι ≫ Limits.pullback.snd p (Spec.algebraMap k K) =
    Limits.pullback.snd p' (Spec.algebraMap k' K') ≫ Spec.map (CommRingCat.ofHom ι) :=
  Limits.pullback.lift_snd _ _ _

/-- If `X' = X ×_k k'`, then `X'_K' = X_K ×_K K'`. -/
theorem isPullback_geometricMap (sq : IsPullback g p' p (Spec.algebraMap k k')) :
    IsPullback (geometricMap sq.w ι hι) (Limits.pullback.snd p' (Spec.algebraMap k' K'))
      (Limits.pullback.snd p (Spec.algebraMap k K)) (Spec.map (CommRingCat.ofHom ι)) := by
  refine IsPullback.of_right ?_ (geometricMap_snd sq.w ι hι)
    (IsPullback.of_hasPullback p (Spec.algebraMap k K))
  rw [geometricMap_fst, Spec.map_comp_algebraMap_eq ι hι]
  exact (IsPullback.of_hasPullback p' (Spec.algebraMap k' K')).paste_horiz sq

/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K' ⟶ X_K` is an isomorphism. -/
theorem isIso_geometricMap (sq : IsPullback g p' p (Spec.algebraMap k k'))
    (hbij : Function.Bijective ι) : IsIso (geometricMap sq.w ι hι) := by
  have : IsIso (CommRingCat.ofHom ι) :=
    inferInstanceAs (IsIso (RingEquiv.ofBijective ι hbij).toCommRingCatIso.hom)
  exact (isPullback_geometricMap ι hι sq).isIso_fst_of_isIso

/-- **Invariance of the geometric fundamental group, trivial case.** If `X' = X ×_k k'` and
`ι : K → K'` is bijective, then `π₁(X'_K') → π₁(X_K)` is bijective. In particular this holds if `k'`
is an extension of `k` in `K`, and `K' = K`. -/
theorem mapAutFiber_geometricMap_bijective_of_isPullback
    (sq : IsPullback g p' p (Spec.algebraMap k k')) (hbij : Function.Bijective ι)
    {w : Spec (.of Ω) ⟶ Limits.pullback p' (Spec.algebraMap k' K')}
    {v : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)}
    (hv : w ≫ geometricMap sq.w ι hι = v) :
    Function.Bijective (mapAutFiber (geometricMap sq.w ι hι) hv) :=
  have := isIso_geometricMap ι hι sq hbij
  mapAutFiber_bijective_of_mono _ hv

include hι in
/-- If `X' = X ×_k k'` and `ι : K → K'` is bijective, then `X'_K'` is connected if `X_K` is. -/
theorem connectedSpace_pullback_of_isPullback (sq : IsPullback g p' p (Spec.algebraMap k k'))
    (hbij : Function.Bijective ι) [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))] :
    ConnectedSpace ↥(Limits.pullback p' (Spec.algebraMap k' K')) :=
  have := isIso_geometricMap ι hι sq hbij
  (geometricMap sq.w ι hι).homeomorph.symm.surjective.connectedSpace (Homeomorph.continuous _)

end GeometricMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of k))
  [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]

variable {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}

/-- **`π₁(X_K, x)` injects into `π₁(X, x)`.** Let `X` be a quasi-compact quasi-separated scheme
over a field `k` and `K` an algebraic extension of `k` such that `X_K = X ×_k K` is connected. The
homomorphism `π₁(X_K, x) → π₁(X, x)` induced by the projection is injective. -/
theorem mapAutFiber_fst_injective (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') :
    Function.Injective (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx) := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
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

/-- **The kernel is contained in the image.** Let `X` be a quasi-compact quasi-separated scheme over
a field `k` and `K` an algebraic extension of `k` such that `X_K = X ×_k K` is connected. An element
of `π₁(X, x)` that is trivial in `π₁(Spec k, x)` lies in the image of `π₁(X_K, x)`. -/
theorem mem_range_mapAutFiber_fst_of_mapAutFiber_eq_one {y : Spec (.of Ω) ⟶ Spec (.of k)}
    (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') (hy : x' ≫ p = y)
    {τ : Aut (fiber x')} (hτ : mapAutFiber p hy τ = 1) :
    τ ∈ Set.range (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx) := by
  subst hx hy
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  refine (mem_range_mapAutFiber_iff _ x τ).2 fun Y Z _ i _ z ↦ ?_
  -- The component `Z` of `Y ×_X X_K` descends to a finite étale cover `B` of `W ×_k X`, and its
  -- morphism to `Y` descends to `j : B ⟶ Y`.
  let e : Z.obj.left ⟶ Limits.pullback Y.obj.hom
    (Limits.pullback.fst p (Spec.algebraMap k K)) := i.hom.left
  have he : e ≫ Limits.pullback.snd _ _ = Z.obj.hom := Over.w i.hom
  let d : Z.obj.left ⟶ Y.obj.left := e ≫ Limits.pullback.fst _ _
  have hd : d ≫ Y.obj.hom = Z.obj.hom ≫ Limits.pullback.fst _ _ := by
    simp only [d, Category.assoc, Limits.pullback.condition, reassoc_of% he]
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
  obtain ⟨zB, hzB⟩ := (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso _).hom.app B')).2
    (Over.homMk (l ≫ a) hb)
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
  obtain ⟨z', hz'⟩ := (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso x).hom.app Z)).2
    (Over.homMk l' (sq.lift_snd _ _ _))
  -- The points of `Y` below `z` and `z'` are the images of `b` and `b'` under `j`.
  have hz : (pullbackCompFiberIso _ x).hom.app Y ((fiber x).map i z) = (fiber _).map J zB := by
    refine (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso _).hom.app Y)).1
      (Over.OverMorphism.ext ?_)
    rw [fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_map_left,
      fiberCompInclIso_hom_app_map, hzB]
    exact (congrArg (l ≫ ·) haj).symm.trans (Category.assoc _ _ _).symm
  refine ⟨z', (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso _).hom.app Y)).1
    (Over.OverMorphism.ext ?_)⟩
  rw [hz, hnat, fiberCompInclIso_hom_app_map,
    fiberCompInclIso_hom_app_pullbackCompFiberIso_hom_app_map_left, hz']
  exact ((congrArg (l' ≫ ·) haj).symm.trans (sq.lift_fst_assoc _ _ _ _)).symm

end TauCeti.FiniteEtaleScheme
