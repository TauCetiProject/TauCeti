/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.Algebra.Category.CommAlgCat.Away.Points
public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Subfunctor.Pullback
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import TauCeti.RingTheory.Etale.StandardEtale.Root

/-!
# Root pairs of a standard étale pair

Let `P = (f, g)` be a standard étale pair over an `A`-algebra `R`, and let `G : C ⥤ CommAlgCat A`
be a functor. Along `G`, write `Y` for the points of `Spec (R[X] ⧸ f)[1 / g]` (the basic open of
`g` in the points of `AdjoinRoot f`) and `Z` for the points of `Spec R[X][1 / g]`. A *root pair*
(`TauCeti.CommAlgCat.rootPairs`) is a pair `(w, ψ)` of points of `Y` and `Z` that agree on `R` and
such that `f(x)` is associated to `x - y`, where `x = ψ X` and `y = w (root f)`.

Root pairs map to `Z` by the second projection and to `Y × ℙ¹` by `(w, ψ) ↦ (w, (1 : x - y))`
(`TauCeti.CommAlgCat.rootPairsToProdLine`, injective on every object). Both maps are
Zariski-locally onto up to the obvious loci (the projection to `Z` when the rings `G c` are
absolutely integrally closed), and the projection to `Z` is Zariski-locally injective up to the
locus where `f` is a unit:

* `TauCeti.CommAlgCat.isZariskiLocallyTop_range_rootPairsToProdLine_sup`: every point of
  `Y × ℙ¹` is, Zariski-locally, the image of a root pair or has its second coordinate in the chart
  at infinity;
* `TauCeti.CommAlgCat.isZariskiLocallyTop_range_rootPairs_snd_sup`: if the rings `G c` are
  absolutely integrally closed, every point of `Z` is, Zariski-locally, the second coordinate of a
  root pair or a point where `f` is a unit;
* `TauCeti.CommAlgCat.isZariskiLocallyTop_sameClassLocus_rootPairs_snd`: two root pairs with the
  same second coordinate agree Zariski-locally, unless `f` is a unit there.

On root pairs the two loci correspond: `f(x)` is a unit exactly when `x - y` is
(`TauCeti.CommAlgCat.preimage_sndInftyChart_rootPairsToProdLine`). These are the geometric inputs
of excision on a standard étale chart: the conditions `hsurj` and `hinj` of
`CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_relFree_iff_of_isZariskiLocallyTop`.

## Main definitions

* `TauCeti.CommAlgCat.rootPairs`: the subfunctor of root pairs of `Y × Z`.
* `TauCeti.CommAlgCat.rootPairsToProdLine`: the map `(w, ψ) ↦ (w, (1 : ψ X - w (root f)))`.

## Main results

* The three Zariski-local statements above, and `rootPairsToProdLine_app_injective`.

The ring-level inputs are `StandardEtalePair.exists_notMem_isUnit_and_associated` and
`StandardEtalePair.exists_notMem_forall_exists_associated` in
`TauCeti.RingTheory.Etale.StandardEtale.Root`.

## References

* [Stacks Project, Tag 00UB](https://stacks.math.columbia.edu/tag/00UB) (standard étale algebras).

## Provenance

Adapted and generalized from
<https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
<https://github.com/lsernau/grh-lean>), file `src/Lib/PadicComparison/Duality/GoodPairs.lean`
(`New.Variety.rootPairs`, `New.Variety.rootPairsToProdLine`,
`New.Variety.rootPairsToProdLine_app_injective`,
`New.Variety.isZariskiLocallyTop_range_rootPairsToProdLine_sup`,
`New.Variety.isZariskiLocallyTop_range_rootPairs_snd_sup`,
`New.Variety.isZariskiLocallyTop_sameClassLocus_rootPairs_snd`, and the preimage identity in
`New.Variety.ComparedTheory.isFiniteLerayHirsch_standard_etale`). There the functor is the
inclusion of tests over `A` and the extra loci contain the part off the closed fibre; here `G` is
any functor to `A`-algebras (with absolutely integrally closed values for the surjectivity onto
`Z`), and the loci are the minimal ones.
-/

public section

open CategoryTheory MonoidalCategory Polynomial

universe w v' u' u

namespace TauCeti.CommAlgCat

variable {C : Type u'} [Category.{v'} C] {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
  (G : C ⥤ CommAlgCat.{u} A) (P : StandardEtalePair R)

/-- The *root pairs* of a standard étale pair `P = (f, g)` along `G`: the pairs `(w, ψ)` of a point
`w` of `Spec (R[X] ⧸ f)[1 / g]` and a point `ψ` of `Spec R[X][1 / g]` that agree on `R` and such
that `f(x)` is associated to `x - y`, where `x = ψ X` and `y = w (root f)`. Then `y` is a root of
`f`, and `g` is a unit at `y` and at `x`. -/
def rootPairs :
    Subfunctor ((basicOpen.{w} G (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
      (basicOpen.{w} G P.g).toFunctor) where
  obj _ := {p | Associated (p.2.val.down.hom P.f)
      (p.2.val.down.hom X - p.1.val.down.hom (AdjoinRoot.root P.f)) ∧
    ∀ r : R, p.1.val.down.hom (AdjoinRoot.of P.f r) = p.2.val.down.hom (Polynomial.C r)}
  map f p hp := by
    refine ⟨?_, fun r ↦ congrArg (G.map f).hom (hp.2 r)⟩
    have h := hp.1.map (G.map f).hom
    rw [map_sub] at h
    exact h

/-- Membership in `rootPairs`: `f(x)` is associated to `x - y`, and the two points agree on `R`. -/
@[simp]
theorem mem_rootPairs_iff {c : C}
    (p : ((basicOpen.{w} G (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
      (basicOpen.{w} G P.g).toFunctor).obj c) :
    p ∈ (rootPairs.{w} G P).obj c ↔
      Associated (p.2.val.down.hom P.f)
          (p.2.val.down.hom X - p.1.val.down.hom (AdjoinRoot.root P.f)) ∧
        ∀ r : R, p.1.val.down.hom (AdjoinRoot.of P.f r) = p.2.val.down.hom (Polynomial.C r) :=
  Iff.rfl

/-- The map from root pairs to `Y × ℙ¹` sending `(w, ψ)` to `(w, (1 : x - y))`, where
`x = ψ X` and `y = w (root f)`. -/
noncomputable def rootPairsToProdLine :
    (rootPairs.{w} G P).toFunctor ⟶ (basicOpen.{w} G (AdjoinRoot.mk P.f P.g)).toFunctor ⊗
      ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) ⋙ projLine.{u} ⋙ uliftFunctor.{w}) where
  app _ := TypeCat.ofHom fun p ↦ (p.val.1, ULift.up (projLine.affinePt
    (B := CommRingCat.of _) (p.val.2.val.down.hom X - p.val.1.val.down.hom (AdjoinRoot.root P.f))))
  naturality _ _ f := by
    ext p
    refine Prod.ext rfl (congrArg ULift.up ?_)
    exact ((projLine.map_affinePt ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f) _).trans
      (congrArg projLine.affinePt (map_sub (G.map f).hom _ _))).symm

/-- `rootPairsToProdLine` sends `(w, ψ)` to `(w, (1 : ψ X - w (root f)))`. -/
-- Rewrite before `Subfunctor.toFunctor_obj` simplifies the type of `p`.
@[simp↓]
theorem rootPairsToProdLine_app_apply {c : C} (p : (rootPairs.{w} G P).toFunctor.obj c) :
    (rootPairsToProdLine.{w} G P).app c p = (p.val.1, ULift.up (projLine.affinePt
      (B := CommRingCat.of _)
      (p.val.2.val.down.hom X - p.val.1.val.down.hom (AdjoinRoot.root P.f)))) :=
  (rfl)

/-- `rootPairsToProdLine` is injective on every object. -/
theorem rootPairsToProdLine_app_injective (c : C) :
    Function.Injective ((rootPairsToProdLine.{w} G P).app c) := by
  -- The point `w` and `x - y` determine `x`, and a point of `R[X]` agreeing with `w` on `R` is
  -- determined by `x`.
  rintro ⟨⟨w₁, ψ₁⟩, hp₁⟩ ⟨⟨w₂, ψ₂⟩, hp₂⟩ h
  have hψ₁ := ((mem_rootPairs_iff G P _).mp hp₁).2
  have hψ₂ := ((mem_rootPairs_iff G P _).mp hp₂).2
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun x ↦ x.2.down) h
  simp only [rootPairsToProdLine_app_apply] at h₁ h₂
  subst h₁
  have hX := sub_left_inj.mp (projLine.affinePt_injective h₂)
  have hψ : ψ₁.val.down.hom = ψ₂.val.down.hom :=
    algHom_ext' (AlgHom.ext fun r ↦ (hψ₁ r).symm.trans (hψ₂ r)) hX
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (ULift.ext (CommAlgCat.hom_ext hψ))))

/-- On root pairs, the second coordinate `(1 : x - y)` lies in the chart at infinity exactly when
`f(x)` is a unit. -/
theorem preimage_sndInftyChart_rootPairsToProdLine :
    (projLine.sndInftyChart (G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) _).preimage
        (rootPairsToProdLine.{w} G P) =
      ((basicOpen.{w} G P.f).preimage (basicOpen.{w} G P.g).ι).preimage
        ((rootPairs.{w} G P).ι ≫ CartesianMonoidalCategory.snd _ _) := by
  ext c p
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, projLine.mem_sndInftyChart_iff,
    rootPairsToProdLine_app_apply, projLine.affinePt_mem_inftyChart_iff, NatTrans.comp_app,
    Subfunctor.ι_app, mem_basicOpen_iff]
  exact ((mem_rootPairs_iff G P _).mp p.property).1.isUnit_iff.symm

section Local

variable {G}

/-- The root pair over `d` with points `w` of `AdjoinRoot f` and `ψ` of `R[X]` that agree on `R`,
with `g` a unit at both and `f(ψ X)` associated to `ψ X - w (root f)`. -/
private noncomputable def mkRootPair {d : C} (w : AdjoinRoot P.f →ₐ[A] G.obj d)
    (ψ : R[X] →ₐ[A] G.obj d)
    (hgw : IsUnit (w (AdjoinRoot.mk P.f P.g))) (hgψ : IsUnit (ψ P.g))
    (hassoc : Associated (ψ P.f) (ψ X - w (AdjoinRoot.root P.f)))
    (hC : ∀ r : R, w (AdjoinRoot.of P.f r) = ψ (Polynomial.C r)) :
    (rootPairs.{w} G P).toFunctor.obj d :=
  ⟨(⟨⟨CommAlgCat.ofHom w⟩, (mem_basicOpen_iff ..).mpr hgw⟩,
    ⟨⟨CommAlgCat.ofHom ψ⟩, (mem_basicOpen_iff ..).mpr hgψ⟩),
    (mem_rootPairs_iff ..).mpr ⟨hassoc, hC⟩⟩

/-- Every point `(w, q)` of `Y × ℙ¹` is, Zariski-locally on `G c`, the image of a root pair or has
`q` in the chart at infinity. -/
theorem isZariskiLocallyTop_range_rootPairsToProdLine_sup :
    (Subfunctor.range (rootPairsToProdLine.{w} G P) ⊔
      projLine.sndInftyChart (G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) _).IsZariskiLocallyTop
        (G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  rintro c ⟨w, ⟨q⟩⟩ m hm
  have : m.IsPrime := hm.isPrime
  let r₁ : G.obj c := (projLine.unimodularRow q).fst
  let r₂ : G.obj c := (projLine.unimodularRow q).snd
  -- Off the zeros of `r₂`, `q` lies in the chart at infinity.
  by_cases h₂ : r₂ ∈ m
  swap
  · exact ⟨_, h₂, fun d f hf ↦ Or.inr <| (projLine.mem_sndInftyChart_iff ..).mpr <|
      (projLine.mem_inftyChart_iff _).mpr
        ((projLine.isUnit_unimodularRow_map_snd_iff
          ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f) q).mpr hf)⟩
  have h₁ : r₁ ∉ m := fun h₁ ↦ hm.ne_top <| by
    obtain ⟨u, hu⟩ := projLine.exists_sub_mul_unimodularRow_eq_one q
    exact (Ideal.eq_top_iff_one m).mpr (hu ▸ m.sub_mem h₁ (m.mul_mem_left u h₂))
  -- Near `m`, `q = (r₁ : r₂) = (1 : r₂ / r₁)`, and `(w, ψ)` with `ψ X = w (root f) + r₂ / r₁` is a
  -- root pair.
  obtain ⟨a, ha, h⟩ := P.exists_notMem_forall_exists_associated
    (w.val.down.hom : AdjoinRoot P.f →+* G.obj c)
    (m.notMem_of_isUnit ((mem_basicOpen_iff ..).mp w.property)) h₁ h₂
  refine ⟨a, ha, fun d f hf ↦ Or.inl ?_⟩
  obtain ⟨ψ, hC, hgψ, hassoc, hq⟩ := h (G.map f).hom.toRingHom hf
  let wd : AdjoinRoot P.f →ₐ[A] G.obj d := (G.map f).hom.comp w.val.down.hom
  let ψd : R[X] →ₐ[A] G.obj d :=
    { ψ with
      commutes' a := by
        rw [Polynomial.algebraMap_apply]
        refine (hC _).trans ?_
        rw [← AlgHom.commutes wd a]
        rfl }
  refine ⟨mkRootPair P wd ψd (((mem_basicOpen_iff ..).mp w.property).map (G.map f).hom) hgψ
    hassoc fun r ↦ (hC r).symm, Prod.ext rfl (congrArg ULift.up ?_)⟩
  exact (projLine.map_eq_affinePt_of_snd_eq_mul _ hq.symm).symm

/-- Every point `ψ` of `Spec R[X][1 / g]` is, Zariski-locally on `G c`, the second coordinate of a
root pair or a point at which `f` is a unit, provided the rings `G c` are absolutely integrally
closed. -/
theorem isZariskiLocallyTop_range_rootPairs_snd_sup
    (hG : ∀ c, IsAbsolutelyIntegrallyClosed (G.obj c)) :
    (Subfunctor.range ((rootPairs.{w} G P).ι ≫ CartesianMonoidalCategory.snd _ _) ⊔
      (basicOpen.{w} G P.f).preimage (basicOpen.{w} G P.g).ι).IsZariskiLocallyTop
        (G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  intro c ψ m hm
  let m' : Ideal (G.obj c) := m
  have : m'.IsPrime := hm.isPrime
  let ψ₀ : R[X] →ₐ[A] G.obj c := ψ.val.down.hom
  by_cases hf : ψ₀ P.f ∈ m'
  swap
  · refine ⟨_, hf, fun d f hfu ↦ Or.inr ?_⟩
    simp only [Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.ι_app, mem_basicOpen_iff]
    exact hfu
  -- If `f(x) ∈ m`, then `x` is a root of `f` modulo `m`, which lifts to a root `y` of `f` in `G c`,
  -- and `(y, ψ)` is a root pair near `m`.
  let b : R →ₐ[A] G.obj c := ψ₀.comp (IsScalarTower.toAlgHom A R R[X])
  have hev (p : R[X]) : p.eval₂ (b : R →+* G.obj c) (ψ₀ X) = ψ₀ p :=
    (hom_eval₂ p Polynomial.C (ψ₀ : R[X] →+* G.obj c) X).symm.trans
      (congrArg ψ₀ (eval₂_C_X (p := p)))
  have hroot : (P.f.map (b : R →+* G.obj c)).eval₂ (Ideal.Quotient.mk m')
      (Ideal.Quotient.mk m' (ψ₀ X)) = 0 := by
    rw [eval₂_map, ← hom_eval₂, hev, Ideal.Quotient.eq_zero_iff_mem]
    exact hf
  have := hG c
  obtain ⟨y, hy, hyψ⟩ := IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero
    (Ideal.Quotient.mk m') (P.monic_f.map _) hroot
  let w₀ : AdjoinRoot P.f →ₐ[A] G.obj c := AdjoinRoot.liftAlgHom P.f b y (by
    rw [← Polynomial.eval_map]
    exact hy)
  have hC (r : R) : w₀ (AdjoinRoot.of P.f r) = ψ₀ (Polynomial.C r) :=
    AdjoinRoot.liftAlgHom_of ..
  have hX : ψ₀ X - w₀ (AdjoinRoot.root P.f) ∈ m' := by
    rw [AdjoinRoot.liftAlgHom_root]
    exact Ideal.Quotient.eq.mp hyψ.symm
  obtain ⟨a, ha, h⟩ := P.exists_notMem_isUnit_and_associated (m := m')
    (w₀ : AdjoinRoot P.f →+* G.obj c) (ψ₀ : R[X] →+* G.obj c)
    (.inr (m'.notMem_of_isUnit ((mem_basicOpen_iff ..).mp ψ.property))) hC hX
  refine ⟨a, ha, fun d f hfu ↦ Or.inl ?_⟩
  obtain ⟨hgw, hgψ, hassoc⟩ := h (G.map f).hom.toRingHom hfu
  exact ⟨mkRootPair P ((G.map f).hom.comp w₀) ((G.map f).hom.comp ψ₀) hgw hgψ
    hassoc fun r ↦ congrArg (G.map f).hom (hC r), rfl⟩

end Local

variable {G} in
/-- Two root pairs with the same second coordinate `ψ` agree Zariski-locally on `G c`, unless `f`
is a unit at `ψ`. The locus `U` where the classes may differ only needs to contain the points where
`f` is a unit. -/
theorem isZariskiLocallyTop_sameClassLocus_rootPairs_snd
    {U : Subfunctor (basicOpen.{w} G P.g).toFunctor}
    (hU : (basicOpen.{w} G P.f).preimage (basicOpen.{w} G P.g).ι ≤ U) :
    (Subfunctor.sameClassLocus ((rootPairs.{w} G P).ι ≫ CartesianMonoidalCategory.snd _ _)
      U).IsZariskiLocallyTop (G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  rintro c ⟨⟨p₁, p₂⟩, hp⟩ m hm
  let m' : Ideal (G.obj c) := m
  have : m'.IsPrime := hm.isPrime
  have hψ : p₁.val.2 = p₂.val.2 := hp
  obtain ⟨hassoc₁, hC₁⟩ := (mem_rootPairs_iff G P _).mp p₁.property
  obtain ⟨hassoc₂, hC₂⟩ := (mem_rootPairs_iff G P _).mp p₂.property
  rw [← hψ] at hassoc₂ hC₂
  let ψ₀ : R[X] →ₐ[A] G.obj c := p₁.val.2.val.down.hom
  let w₁ : AdjoinRoot P.f →ₐ[A] G.obj c := p₁.val.1.val.down.hom
  let w₂ : AdjoinRoot P.f →ₐ[A] G.obj c := p₂.val.1.val.down.hom
  by_cases hf : ψ₀ P.f ∈ m'
  swap
  · refine ⟨_, hf, fun d f hfu ↦ ?_⟩
    rw [Subfunctor.mem_sameClassLocus_iff]
    refine Or.inr ⟨hU _ ?_, hU _ ?_⟩ <;>
      simp only [Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.ι_app, mem_basicOpen_iff]
    · exact hfu
    · -- `change`: unfold the map of `basicOpen G P.g` along `f` on the point `p₂.val.2`.
      change IsUnit ((G.map f).hom (p₂.val.2.val.down.hom P.f))
      rw [← hψ]
      exact hfu
  -- If `f(x) ∈ m`, the two roots `y₁`, `y₂` are both congruent to `x` modulo `m`, so `(y₂, y₁)` is
  -- a root pair near `m`, and `f(y₁) = 0` then forces `y₁ = y₂`.
  let ψ' : R[X] →+* G.obj c := (w₁ : AdjoinRoot P.f →+* G.obj c).comp (AdjoinRoot.mk P.f)
  have hψ'X : ψ' X = w₁ (AdjoinRoot.root P.f) := congrArg w₁ (AdjoinRoot.mk_X (f := P.f))
  have hψ'f : ψ' P.f = 0 := (congrArg w₁ (AdjoinRoot.mk_self (f := P.f))).trans (map_zero w₁)
  have hdiff : ψ' X - w₂ (AdjoinRoot.root P.f) ∈ m' := by
    have h₁ := m'.mem_of_dvd hassoc₁.dvd hf
    have h₂ := m'.mem_of_dvd hassoc₂.dvd hf
    rw [hψ'X, ← sub_sub_sub_cancel_left _ _ (ψ₀ X)]
    exact m'.sub_mem h₂ h₁
  obtain ⟨a, ha, h⟩ := P.exists_notMem_isUnit_and_associated (m := m')
    (w₂ : AdjoinRoot P.f →+* G.obj c) ψ'
    (.inl (m'.notMem_of_isUnit ((mem_basicOpen_iff ..).mp p₂.val.1.property)))
    (fun r ↦ ((hC₂ r).trans (hC₁ r).symm).trans (congrArg w₁ (AdjoinRoot.mk_C (f := P.f) r)).symm)
    hdiff
  refine ⟨a, ha, fun d f hfu ↦ ?_⟩
  rw [Subfunctor.mem_sameClassLocus_iff]
  refine Or.inl ?_
  obtain ⟨-, -, hassoc⟩ := h (G.map f).hom.toRingHom hfu
  rw [hψ'f, hψ'X, map_zero] at hassoc
  have hroot : (G.map f).hom (w₁ (AdjoinRoot.root P.f)) =
      (G.map f).hom (w₂ (AdjoinRoot.root P.f)) :=
    sub_eq_zero.mp (hassoc.eq_zero_iff.mp rfl)
  have hw : (G.map f).hom.comp w₁ = (G.map f).hom.comp w₂ :=
    AdjoinRoot.algHom_ext'
      (AlgHom.ext fun r ↦ congrArg (G.map f).hom ((hC₁ r).trans (hC₂ r).symm)) hroot
  exact Subtype.ext (Prod.ext (Subtype.ext (ULift.ext (CommAlgCat.hom_ext hw)))
    (congrArg ((basicOpen.{w} G P.g).toFunctor.map f) hψ))

end TauCeti.CommAlgCat
