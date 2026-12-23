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
public import TauCeti.RingTheory.TestRing

import TauCeti.RingTheory.Etale.StandardEtale.Root
import TauCeti.RingTheory.Idempotents.Comparable
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-!
# Root pairs of a standard étale pair

Let `P = (f, g)` be a standard étale pair over an `A`-algebra `R`, and let `G : C ⥤ CommAlgCat A`
be a functor. Along `G`, write `Y` for the points of `Spec (R[X] ⧸ f)[1 / g]` (the basic open of
`g` in the points of `AdjoinRoot f`) and `Z` for the points of `Spec R[X][1 / g]`. A *root pair*
(`TauCeti.CommAlgCat.rootPairs`) is a pair `(w, ψ)` of points of `Y` and `Z` that agree on `R` and
such that `f(x)` is associated to `x - y`, where `x = ψ X` and `y = w (root f)`.

Root pairs map to `Z` by the second projection and to `Y × ℙ¹` by `(w, ψ) ↦ (w, (1 : x - y))`
(`TauCeti.CommAlgCat.rootPairsToProdLine`, injective on every object). When the rings `G c` are
test rings, both maps are Zariski-locally onto up to the obvious loci and the first is
Zariski-locally injective up to the locus where `f` is a unit:

* `TauCeti.CommAlgCat.isZariskiLocallyTop_range_rootPairsToProdLine_sup`: every point of
  `Y × ℙ¹` is, Zariski-locally, the image of a root pair or has its second coordinate in the chart
  at infinity;
* `TauCeti.CommAlgCat.isZariskiLocallyTop_range_rootPairs_snd_sup`: every point of `Z` is,
  Zariski-locally, the second coordinate of a root pair or a point where `f` is a unit;
* `TauCeti.CommAlgCat.isZariskiLocallyTop_sameClassLocus_rootPairs_snd`: two root pairs with the
  same second coordinate agree Zariski-locally, unless `f` is a unit there.

On root pairs the two loci correspond: `f(x)` is a unit exactly when `x - y` is
(`TauCeti.CommAlgCat.preimage_snd_inftyChart_rootPairsToProdLine`). These are the geometric inputs
of excision for the comparison of cohomology theories on a standard étale chart
(PadicComparisonForFunctorCohomology §4.3 (d)).

## Main definitions

* `TauCeti.CommAlgCat.rootPairs`: the subfunctor of root pairs of `Y × Z`.
* `TauCeti.CommAlgCat.rootPairsToProdLine`: the map `(w, ψ) ↦ (w, (1 : ψ X - w (root f)))`.
* `TauCeti.CommAlgCat.sndInftyChart`: the points of `F × ℙ¹` whose second coordinate lies in the
  chart at infinity.

## References

* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE) (standard étale algebras).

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
any functor to `A`-algebras whose values are test rings, and the loci are the minimal ones.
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

/-- For a set-valued functor `F` along `G`, the points `(z, q)` of `F × ℙ¹` whose second
coordinate `q` lies in the chart at infinity. -/
def sndInftyChart (F : C ⥤ Type (max u w)) :
    Subfunctor (F ⊗
      ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) ⋙ projLine.{u} ⋙ uliftFunctor.{w})) where
  obj _ := {p | p.2.down ∈ projLine.inftyChart.obj _}
  map f _ hp := projLine.inftyChart.map ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f) hp

/-- Membership in `sndInftyChart`: the second coordinate lies in the chart at infinity. -/
@[simp]
theorem mem_sndInftyChart_iff (F : C ⥤ Type (max u w)) {c : C}
    (p : (F ⊗
      ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) ⋙ projLine.{u} ⋙ uliftFunctor.{w})).obj c) :
    p ∈ (sndInftyChart.{w} G F).obj c ↔ p.2.down ∈ projLine.inftyChart.obj _ :=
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
theorem rootPairsToProdLine_app_apply {c : C} (p : (rootPairs.{w} G P).toFunctor.obj c) :
    (rootPairsToProdLine.{w} G P).app c p = (p.val.1, ULift.up (projLine.affinePt
      (B := CommRingCat.of _)
      (p.val.2.val.down.hom X - p.val.1.val.down.hom (AdjoinRoot.root P.f)))) :=
  (rfl)

/-- A root pair is determined by its image in `Y × ℙ¹`: the point `w` and `x - y` determine `x`,
and a point of `R[X]` agreeing with `w` on `R` is determined by `x`. -/
theorem rootPairsToProdLine_app_injective (c : C) :
    Function.Injective ((rootPairsToProdLine.{w} G P).app c) := by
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
theorem preimage_snd_inftyChart_rootPairsToProdLine :
    (sndInftyChart.{w} G _).preimage (rootPairsToProdLine.{w} G P) =
      ((basicOpen.{w} G P.f).preimage (basicOpen.{w} G P.g).ι).preimage
        ((rootPairs.{w} G P).ι ≫ CartesianMonoidalCategory.snd _ _) := by
  ext c p
  simp only [Subfunctor.preimage_obj, Set.mem_preimage, mem_sndInftyChart_iff,
    rootPairsToProdLine_app_apply, projLine.affinePt_mem_inftyChart_iff, NatTrans.comp_app,
    Subfunctor.ι_app, mem_basicOpen_iff]
  exact ((mem_rootPairs_iff G P _).mp p.property).1.isUnit_iff.symm

section Local

variable {G}

/-- Over a prime `m` of `G c`, let `w` be a point of `AdjoinRoot f` and `ψ` a point of `R[X]` that
agree on `R`, with `g` a unit at `w` or at `ψ` and `ψ X - w (root f) ∈ m`. Then there is `a ∉ m`
such that, along every `h : c ⟶ d` inverting `a`, `g` is a unit at both points and `f(ψ X)` is
associated to `ψ X - w (root f)`: `(w, ψ)` becomes a root pair. -/
theorem exists_notMem_rootPairs {c : C} {m : Ideal (G.obj c)} [m.IsPrime]
    (w : AdjoinRoot P.f →ₐ[A] G.obj c) (ψ : R[X] →ₐ[A] G.obj c)
    (hw : IsUnit (w (AdjoinRoot.mk P.f P.g)) ∨ IsUnit (ψ P.g))
    (hC : ∀ r : R, w (AdjoinRoot.of P.f r) = ψ (Polynomial.C r))
    (hX : ψ X - w (AdjoinRoot.root P.f) ∈ m) :
    ∃ a ∉ m, ∀ (d : C) (h : c ⟶ d), IsUnit ((G.map h).hom a) →
      IsUnit ((G.map h).hom (w (AdjoinRoot.mk P.f P.g))) ∧ IsUnit ((G.map h).hom (ψ P.g)) ∧
        Associated ((G.map h).hom (ψ P.f))
          ((G.map h).hom (ψ X) - (G.map h).hom (w (AdjoinRoot.root P.f))) := by
  let : Algebra R (G.obj c) :=
    (w.comp (IsScalarTower.toAlgHom A R (AdjoinRoot P.f))).toRingHom.toAlgebra
  have hψ (p : R[X]) : aeval (ψ X) p = ψ p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n r =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, RingHom.algebraMap_toAlgebra, hC]
  have hw' (p : R[X]) : aeval (w (AdjoinRoot.root P.f)) p = w (AdjoinRoot.mk P.f p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n r =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, RingHom.algebraMap_toAlgebra, AdjoinRoot.mk_C,
        AdjoinRoot.mk_X]
  have hy : aeval (w (AdjoinRoot.root P.f)) P.f = 0 := by
    rw [hw', AdjoinRoot.mk_self, map_zero]
  have hg : aeval (w (AdjoinRoot.root P.f)) P.g ∉ m ∨ aeval (ψ X) P.g ∉ m := by
    rw [hw', hψ]
    exact hw.imp (fun h hm ↦ ‹m.IsPrime›.ne_top (m.eq_top_of_isUnit_mem hm h))
      fun h hm ↦ ‹m.IsPrime›.ne_top (m.eq_top_of_isUnit_mem hm h)
  obtain ⟨a, ha, h⟩ := P.exists_notMem_associated_aeval_f hy hX hg
  refine ⟨a, ha, fun d f hf ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h (G.map f).hom.toRingHom hf
  rw [hw'] at h₁
  rw [hψ] at h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Every point `(w, q)` of `Y × ℙ¹` is, Zariski-locally on the test ring `G c`, the image of a
root pair or has `q` in the chart at infinity. If `q` is not in the chart at infinity near a
maximal ideal `m`, then `q = (1 : t)` near `m` with `t ∈ m`, and `(w, ψ)` with `ψ X = y + t` is
a root pair near `m`. -/
theorem isZariskiLocallyTop_range_rootPairsToProdLine_sup (hG : ∀ c, IsTestRing (G.obj c)) :
    (Subfunctor.range (rootPairsToProdLine.{w} G P) ⊔
      sndInftyChart.{w} G _).IsZariskiLocallyTop
        (G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  rintro c ⟨w, ⟨q⟩⟩ m hm
  have : m.IsPrime := hm.isPrime
  by_cases h₂ : (projLine.unimodularRow q).snd ∈ m
  swap
  · exact ⟨_, h₂, fun d f hf ↦ Or.inr <| (mem_sndInftyChart_iff ..).mpr <|
      (projLine.mem_inftyChart_iff _).mpr
        ((projLine.isUnit_unimodularRow_map_snd_iff
          ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f) q).mpr hf)⟩
  have h₁ : (projLine.unimodularRow q).fst ∉ m := fun h₁ ↦ hm.ne_top <| by
    obtain ⟨u, hu⟩ := projLine.exists_sub_mul_unimodularRow_eq_one q
    exact (Ideal.eq_top_iff_one m).mpr (hu ▸ m.sub_mem h₁ (m.mul_mem_left u h₂))
  obtain ⟨e, he, hidem, z, hz⟩ :=
    exists_dvd_idempotent_of_notMem (hG c).exists_isIdempotentElem_dvd_mul hm h₁
  let w₀ : AdjoinRoot P.f →ₐ[A] G.obj c := w.val.down.hom
  let b : R →ₐ[A] G.obj c := w₀.comp (IsScalarTower.toAlgHom A R _)
  let r₁ : G.obj c := (projLine.unimodularRow q).fst
  let r₂ : G.obj c := (projLine.unimodularRow q).snd
  let t : G.obj c := z * r₂
  let ψ : R[X] →ₐ[A] G.obj c := aevalTower b (w₀ (AdjoinRoot.root P.f) + t)
  have hC (r : R) : w₀ (AdjoinRoot.of P.f r) = ψ (Polynomial.C r) := (aevalTower_C b _ r).symm
  obtain ⟨a, ha, h⟩ := exists_notMem_rootPairs P w₀ ψ (.inl ((mem_basicOpen_iff ..).mp w.property))
    hC (by
      change ψ X - w₀ (AdjoinRoot.root P.f) ∈ m
      simp only [ψ, aevalTower_X, add_sub_cancel_left]
      exact m.mul_mem_left z h₂)
  refine ⟨a * e, ‹m.IsPrime›.mul_notMem ha he, fun d f hf ↦ Or.inl ?_⟩
  have hf' : IsUnit ((G.map f).hom a * (G.map f).hom e) := by
    rw [← map_mul]
    exact hf
  obtain ⟨haf, hef⟩ := IsUnit.mul_iff.mp hf'
  obtain ⟨hgw, hgψ, hassoc⟩ := h d f haf
  have he1 : (G.map f).hom e = 1 := hef.mul_eq_left.mp (by rw [← map_mul, hidem.eq])
  let p : (rootPairs.{w} G P).toFunctor.obj d :=
    ⟨(⟨⟨w.val.down ≫ G.map f⟩, (mem_basicOpen_iff ..).mpr hgw⟩,
      ⟨⟨CommAlgCat.ofHom ψ ≫ G.map f⟩, (mem_basicOpen_iff ..).mpr hgψ⟩),
      hassoc, fun r ↦ congrArg (G.map f).hom (hC r)⟩
  refine ⟨p, Prod.ext rfl (congrArg ULift.up ?_)⟩
  change _ = projLine.map ((G ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map f) q
  refine (projLine.map_eq_affinePt_of_snd_eq_mul _ ?_ ?_).symm
  · refine .of_mul_eq_one ((G.map f).hom z) ?_
    change (G.map f).hom r₁ * (G.map f).hom z = 1
    rw [← map_mul, ← hz, he1]
  · change (G.map f).hom r₂ =
      (G.map f).hom r₁ * ((G.map f).hom (ψ X) - (G.map f).hom (w₀ (AdjoinRoot.root P.f)))
    have hψX : ψ X = w₀ (AdjoinRoot.root P.f) + t := aevalTower_X b _
    have hr : r₁ * t = e * r₂ := by rw [hz]; ring
    rw [hψX, map_add, add_sub_cancel_left, ← map_mul, hr, map_mul, he1, one_mul]

/-- Every point `ψ` of `Spec R[X][1 / g]` is, Zariski-locally on the test ring `G c`, the second
coordinate of a root pair or a point at which `f` is a unit. If `f(x)` lies in a maximal ideal
`m`, then `x` is a root of `f` modulo `m`, which lifts to a root `y` of `f` in `G c`, and
`(y, ψ)` is a root pair near `m`. -/
theorem isZariskiLocallyTop_range_rootPairs_snd_sup (hG : ∀ c, IsTestRing (G.obj c)) :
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
  let b : R →ₐ[A] G.obj c := ψ₀.comp (IsScalarTower.toAlgHom A R R[X])
  have hev (p : R[X]) : p.eval₂ (b : R →+* G.obj c) (ψ₀ X) = ψ₀ p := by
    conv_rhs => rw [← Polynomial.eval₂_C_X (p := p)]
    exact (Polynomial.hom_eval₂ p Polynomial.C (ψ₀ : R[X] →+* G.obj c) X).symm
  have hroot : (P.f.map (b : R →+* G.obj c)).eval₂ (Ideal.Quotient.mk m')
      (Ideal.Quotient.mk m' (ψ₀ X)) = 0 := by
    rw [eval₂_map, ← hom_eval₂, hev, Ideal.Quotient.eq_zero_iff_mem]
    exact hf
  have := (hG c).toIsAbsolutelyIntegrallyClosed
  obtain ⟨y, hy, hyψ⟩ := IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero
    (Ideal.Quotient.mk m') (P.monic_f.map _) hroot
  let w₀ : AdjoinRoot P.f →ₐ[A] G.obj c := AdjoinRoot.liftAlgHom P.f b y (by
    rw [← Polynomial.eval_map]
    exact hy)
  have hC (r : R) : w₀ (AdjoinRoot.of P.f r) = ψ₀ (Polynomial.C r) :=
    AdjoinRoot.liftAlgHom_of ..
  obtain ⟨a, ha, h⟩ := exists_notMem_rootPairs P (m := m') w₀ ψ₀
    (.inr ((mem_basicOpen_iff ..).mp ψ.property)) hC (by
      rw [AdjoinRoot.liftAlgHom_root]
      exact Ideal.Quotient.eq.mp hyψ.symm)
  refine ⟨a, ha, fun d f hfu ↦ Or.inl ?_⟩
  obtain ⟨hgw, hgψ, hassoc⟩ := h d f hfu
  exact ⟨⟨(⟨⟨CommAlgCat.ofHom w₀ ≫ G.map f⟩, (mem_basicOpen_iff ..).mpr hgw⟩,
    ⟨⟨ψ.val.down ≫ G.map f⟩, (mem_basicOpen_iff ..).mpr hgψ⟩),
    hassoc, fun r ↦ congrArg (G.map f).hom (hC r)⟩, rfl⟩

end Local

variable {G} in
/-- Two root pairs with the same second coordinate `ψ` agree Zariski-locally on `G c`, unless
`f` is a unit at `ψ`: if `f(x) ∈ m`, the two roots `y`, `y'` are congruent modulo `m` (both are
congruent to `x`), so `(y', y)` is a root pair near `m`, and `f(y) = 0` then forces `y = y'`. The
locus `U` where the classes may differ only needs to contain the points where `f` is a unit. -/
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
    · change IsUnit ((G.map f).hom (p₂.val.2.val.down.hom P.f))
      rw [← hψ]
      exact hfu
  let ψ' : R[X] →ₐ[A] G.obj c := w₁.comp (Ideal.Quotient.mkₐ A (Ideal.span {P.f}))
  have hdiff : ψ' X - w₂ (AdjoinRoot.root P.f) ∈ m' := by
    have h₁ := m'.mem_of_dvd hassoc₁.dvd hf
    have h₂ := m'.mem_of_dvd hassoc₂.dvd hf
    change w₁ (AdjoinRoot.root P.f) - w₂ (AdjoinRoot.root P.f) ∈ m'
    have h₃ := m'.sub_mem h₂ h₁
    rwa [sub_sub_sub_cancel_left] at h₃
  obtain ⟨a, ha, h⟩ := exists_notMem_rootPairs P (m := m') w₂ ψ'
    (.inl ((mem_basicOpen_iff ..).mp p₂.val.1.property))
    (fun r ↦ (hC₂ r).trans (hC₁ r).symm) hdiff
  refine ⟨a, ha, fun d f hfu ↦ ?_⟩
  rw [Subfunctor.mem_sameClassLocus_iff]
  refine Or.inl ?_
  obtain ⟨-, -, hassoc⟩ := h d f hfu
  have h0 : (G.map f).hom (ψ' P.f) = 0 := by
    change (G.map f).hom (w₁ (AdjoinRoot.mk P.f P.f)) = 0
    rw [AdjoinRoot.mk_self, map_zero, map_zero]
  have hroot : (G.map f).hom (w₁ (AdjoinRoot.root P.f)) =
      (G.map f).hom (w₂ (AdjoinRoot.root P.f)) :=
    sub_eq_zero.mp (hassoc.eq_zero_iff.mp h0)
  have hw : (G.map f).hom.comp w₁ = (G.map f).hom.comp w₂ :=
    AdjoinRoot.algHom_ext'
      (AlgHom.ext fun r ↦ congrArg (G.map f).hom ((hC₁ r).trans (hC₂ r).symm)) hroot
  exact Subtype.ext (Prod.ext (Subtype.ext (ULift.ext (CommAlgCat.hom_ext hw)))
    (congrArg ((basicOpen.{w} G P.g).toFunctor.map f) hψ))

end TauCeti.CommAlgCat
