/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Limits.Affine.Existence

/-!
# The perfection as the limit of the Frobenius tower

Let `X` be a scheme over `𝔽_p` with absolute Frobenius `F : X ⟶ X`. The perfection `X^perf` is the
limit of the *Frobenius tower* `⋯ ⟶ X ⟶ X ⟶ X`, all of whose transition morphisms are `F`. The
projection of `X^perf` to the `n`-th stage is the `p ^ n`-th root of the structure morphism
`X^perf ⟶ X`: on functions it is `a ↦ a^{1/p^n}`. The stages are copies of the same scheme `X`, so
to say that an object over `X^perf` comes from an object over `X` one has to record the stage.

As the transition morphisms are affine, the results on limits of schemes with affine transition
morphisms apply to the perfection of every quasi-compact quasi-separated scheme over `𝔽_p`.

The proof uses the universal property of the perfection. The limit `L` of the tower exists, and
shifting the tower by one step inverts the Frobenius of `L`, so `L` is perfect. A perfect scheme
over `X` has a unique lift to each stage, so `L` and `X^perf` have the same maps from perfect
schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.frobeniusTower X p hX : ℕᵒᵖ ⥤ Scheme`: the Frobenius tower of `X`.
* `AlgebraicGeometry.Scheme.fromPerfectionStage X p hX n : X^perf ⟶ X`: the projection of the
  perfection to the `n`-th stage.
* `AlgebraicGeometry.Scheme.perfectionCone`, `AlgebraicGeometry.Scheme.isLimitPerfectionCone`: the
  projections exhibit `X^perf` as the limit of the tower.
* `AlgebraicGeometry.Scheme.isLimitPerfectionConeWhisker`: the same limit, reindexed along
  `AlgebraicGeometry.Scheme.frobeniusTowerIndexEquiv` by a category in the universe of the schemes.
* `AlgebraicGeometry.Scheme.frobeniusTowerOver`: the Frobenius tower as a diagram over its zeroth
  stage.
* `AlgebraicGeometry.Scheme.perfectionConeOver`: the perfection, over `X` through its projection to
  the `n`-th stage, as a cone on that diagram;
  `AlgebraicGeometry.Scheme.isLimitForgetMapConePerfectionConeOver` shows that the underlying cone
  of schemes is a limit.

## Main results

* `AlgebraicGeometry.Scheme.fromPerfectionStage_comp_iterateFrobenius`: the projections are
  compatible with the transition morphisms of the tower.
* `AlgebraicGeometry.Scheme.fromPerfectionStage_appTop_apply_pow`: the projection to the `n`-th
  stage sends a function to the `p ^ n`-th root of its image in the perfection.
* `AlgebraicGeometry.Scheme.isPerfect_of_isLimit_frobeniusTower`: every limit of the Frobenius
  tower is perfect.
* `AlgebraicGeometry.Scheme.Hom.perfection_fromPerfectionStage`: the projections are natural in
  `X`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1 and Lemma 3.4.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

noncomputable section

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-! ### The Frobenius tower -/

/-- The *Frobenius tower* `⋯ ⟶ X ⟶ X ⟶ X` of a scheme `X` over `𝔽_p`: every stage is `X`, and the
transition morphism from stage `m` to stage `n ≤ m` is the `(m - n)`-fold absolute Frobenius. -/
-- Exposed, so that every stage is `X` by definition.
@[expose, simps]
def frobeniusTower : ℕᵒᵖ ⥤ Scheme.{u} where
  obj _ := X
  map {m n} _ := X.iterateFrobenius p hX (m.unop - n.unop)
  map_id n := by simp
  map_comp {l m n} f g := by
    have := leOfHom f.unop
    have := leOfHom g.unop
    rw [← iterateFrobenius_add, show l.unop - n.unop = l.unop - m.unop + (m.unop - n.unop) by omega]

/-- The transition morphisms of the Frobenius tower are affine. -/
instance isAffineHom_frobeniusTower_map {m n : ℕᵒᵖ} (f : m ⟶ n) :
    IsAffineHom ((X.frobeniusTower p hX).map f) :=
  inferInstanceAs (IsAffineHom (X.iterateFrobenius p hX _))

/-- The equivalence from the small category `(AsSmall ℕ)ᵒᵖ` to the index category `ℕᵒᵖ` of the
Frobenius tower. The results on limits of schemes with affine transition morphisms ask for an index
category in the universe of the schemes; they apply to the tower reindexed along it. -/
abbrev frobeniusTowerIndexEquiv : (AsSmall.{u} ℕ)ᵒᵖ ≌ ℕᵒᵖ := AsSmall.equiv.symm.op

/-- The transition morphisms of every reindexing of the Frobenius tower are affine. -/
instance isAffineHom_comp_frobeniusTower_map {J : Type*} [Category* J] (G : J ⥤ ℕᵒᵖ) {i j : J}
    (f : i ⟶ j) : IsAffineHom ((G ⋙ X.frobeniusTower p hX).map f) :=
  X.isAffineHom_frobeniusTower_map p hX (G.map f)

/-- The stages of every reindexing of the Frobenius tower of a quasi-compact scheme are
quasi-compact. -/
instance compactSpace_comp_frobeniusTower_obj [CompactSpace X] {J : Type*} [Category* J]
    (G : J ⥤ ℕᵒᵖ) (j : J) : CompactSpace ((G ⋙ X.frobeniusTower p hX).obj j) :=
  inferInstanceAs (CompactSpace X)

/-- The stages of every reindexing of the Frobenius tower of a quasi-separated scheme are
quasi-separated. -/
instance quasiSeparatedSpace_comp_frobeniusTower_obj [QuasiSeparatedSpace X] {J : Type*}
    [Category* J] (G : J ⥤ ℕᵒᵖ) (j : J) :
    QuasiSeparatedSpace ((G ⋙ X.frobeniusTower p hX).obj j) :=
  inferInstanceAs (QuasiSeparatedSpace X)

variable {X p hX} in
/-- **A limit of the Frobenius tower is perfect.** Its absolute Frobenius shifts the tower by one
step, and the inverse shift is given by the projections to the stages one step further. -/
theorem isPerfect_of_isLimit_frobeniusTower {c : Cone (X.frobeniusTower p hX)} (hc : IsLimit c) :
    IsPerfect c.pt p := by
  have hL : (p : Γ(c.pt, ⊤)) = 0 := natCast_eq_zero_of_hom (c.π.app (op 0)) hX
  refine (isPerfect_iff_isIso hL).2 ?_
  -- The projections to the stages, as morphisms to `X`, which every stage is by definition.
  let q (n : ℕ) : c.pt ⟶ X := c.π.app (op n)
  have w {m n : ℕ} (h : n ≤ m) : q m ≫ X.iterateFrobenius p hX (m - n) = q n :=
    c.w (homOfLE h).op
  have w' (n : ℕ) : q (n + 1) ≫ X.frobenius p hX = q n := by simpa using w n.le_succ
  -- The cone of the projections to the stages one step further.
  let s : Cone (X.frobeniusTower p hX) :=
    { pt := c.pt
      π :=
        { app n := q (n.unop + 1)
          naturality m n f := by
            have h := w (Nat.succ_le_succ (leOfHom f.unop))
            rw [Nat.succ_sub_succ] at h
            exact (Category.id_comp _).trans h.symm } }
  have hs (n : ℕ) : hc.lift s ≫ q n = q (n + 1) := hc.fac s (op n)
  refine ⟨hc.lift s, hc.hom_ext fun n ↦ ?_, hc.hom_ext fun n ↦ ?_⟩
  · calc (c.pt.frobenius p hL ≫ hc.lift s) ≫ q n.unop
        = c.pt.frobenius p hL ≫ q (n.unop + 1) := by rw [Category.assoc, hs]
      _ = 𝟙 c.pt ≫ q n.unop := by rw [frobenius_naturality hL hX, w', Category.id_comp]
  · calc (hc.lift s ≫ c.pt.frobenius p hL) ≫ q n.unop
        = q (n.unop + 1) ≫ X.frobenius p hX := by
          rw [Category.assoc, frobenius_naturality hL hX, reassoc_of% (hs n.unop)]
      _ = 𝟙 c.pt ≫ q n.unop := by rw [w', Category.id_comp]

/-! ### The projections to the stages -/

/-- The projection `X^perf ⟶ X` of the perfection to the `n`-th stage of the Frobenius tower. It is
the unique morphism whose composite with the `n`-fold absolute Frobenius of `X` is the structure
morphism `X^perf ⟶ X`; see `eq_fromPerfectionStage_iff`. -/
def fromPerfectionStage (n : ℕ) : X.perfection p hX ⟶ X :=
  inv ((X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n) ≫
    X.fromPerfection p hX

/-- The projection to the `n`-th stage composed with the iterated Frobenius of the perfection is
the structure morphism. -/
@[reassoc (attr := simp)]
theorem iterateFrobenius_comp_fromPerfectionStage (n : ℕ) :
    (X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n ≫
        X.fromPerfectionStage p hX n =
      X.fromPerfection p hX :=
  IsIso.hom_inv_id_assoc _ _

/-- The projection to the zeroth stage is the structure morphism of the perfection. -/
@[simp]
theorem fromPerfectionStage_zero :
    X.fromPerfectionStage p hX 0 = X.fromPerfection p hX := by
  simpa using X.iterateFrobenius_comp_fromPerfectionStage p hX 0

/-- The projections of the perfection are compatible with the transition morphisms of the Frobenius
tower. -/
@[reassoc (attr := simp)]
theorem fromPerfectionStage_comp_iterateFrobenius (n k : ℕ) :
    X.fromPerfectionStage p hX (n + k) ≫ X.iterateFrobenius p hX k =
      X.fromPerfectionStage p hX n := by
  have hP := X.natCast_perfection_eq_zero p hX
  rw [← cancel_epi ((X.perfection p hX).iterateFrobenius p hP (n + k)),
    iterateFrobenius_comp_fromPerfectionStage_assoc, Nat.add_comm n k, iterateFrobenius_add,
    Category.assoc, iterateFrobenius_comp_fromPerfectionStage, iterateFrobenius_naturality hP hX]

/-- The projection to the `n`-th stage is an `n`-fold Frobenius root of the structure morphism. -/
@[reassoc (attr := simp)]
theorem fromPerfectionStage_comp_iterateFrobenius_self (n : ℕ) :
    X.fromPerfectionStage p hX n ≫ X.iterateFrobenius p hX n = X.fromPerfection p hX := by
  simpa using X.fromPerfectionStage_comp_iterateFrobenius p hX 0 n

/-- The projection to stage `n + 1` followed by the absolute Frobenius is the projection to stage
`n`. -/
@[reassoc (attr := simp)]
theorem fromPerfectionStage_succ_comp_frobenius (n : ℕ) :
    X.fromPerfectionStage p hX (n + 1) ≫ X.frobenius p hX = X.fromPerfectionStage p hX n := by
  simpa using X.fromPerfectionStage_comp_iterateFrobenius p hX n 1

/-- The projection to stage `n + k` precomposed with the `n`-fold Frobenius of the perfection is the
projection to stage `k`: the Frobenius of the perfection shifts the stages. -/
@[reassoc (attr := simp)]
theorem iterateFrobenius_comp_fromPerfectionStage_add (n k : ℕ) :
    (X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n ≫
        X.fromPerfectionStage p hX (n + k) =
      X.fromPerfectionStage p hX k := by
  rw [iterateFrobenius_naturality _ hX, Nat.add_comm, fromPerfectionStage_comp_iterateFrobenius]

/-- The projection to stage `n + 1` precomposed with the absolute Frobenius of the perfection is the
projection to stage `n`. -/
@[reassoc (attr := simp)]
theorem frobenius_comp_fromPerfectionStage_succ (n : ℕ) :
    (X.perfection p hX).frobenius p (X.natCast_perfection_eq_zero p hX) ≫
        X.fromPerfectionStage p hX (n + 1) =
      X.fromPerfectionStage p hX n := by
  rw [frobenius_naturality _ hX, fromPerfectionStage_succ_comp_frobenius]

variable {X p hX} in
/-- The projection to the `n`-th stage is the only `n`-fold Frobenius root of the structure
morphism of the perfection. -/
theorem eq_fromPerfectionStage_iff {n : ℕ} {f : X.perfection p hX ⟶ X} :
    f = X.fromPerfectionStage p hX n ↔
      f ≫ X.iterateFrobenius p hX n = X.fromPerfection p hX := by
  rw [← IsPerfect.comp_iterateFrobenius_inj hX n, fromPerfectionStage_comp_iterateFrobenius_self]

/-- The projection of the perfection to the `n`-th stage sends a function `s` on `X` to the
`p ^ n`-th root of the image of `s` under the structure morphism. -/
theorem fromPerfectionStage_appTop_apply_pow (n : ℕ) (s : Γ(X, ⊤)) :
    (X.fromPerfectionStage p hX n).appTop s ^ p ^ n = (X.fromPerfection p hX).appTop s := by
  rw [← X.fromPerfectionStage_comp_iterateFrobenius_self p hX n, Scheme.Hom.comp_appTop,
    ConcreteCategory.comp_apply, iterateFrobenius_appTop_apply, map_pow]

/-- The projections of the perfection to the stages are universal homeomorphisms. -/
instance isUniversalHomeomorphism_fromPerfectionStage (n : ℕ) :
    IsUniversalHomeomorphism (X.fromPerfectionStage p hX n) :=
  inferInstanceAs (IsUniversalHomeomorphism (inv _ ≫ _))

/-- **The projections of the perfection are natural.** For a morphism `f : X ⟶ Y` of schemes over
`𝔽_p`, the perfection of `f` lies over `f` at every stage of the Frobenius towers. -/
@[reassoc (attr := simp)]
theorem Hom.perfection_fromPerfectionStage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    f.perfection p hX hY ≫ Y.fromPerfectionStage p hY n = X.fromPerfectionStage p hX n ≫ f := by
  rw [← IsPerfect.comp_iterateFrobenius_inj hY n, Category.assoc, Category.assoc,
    fromPerfectionStage_comp_iterateFrobenius_self, Hom.perfection_fromPerfection,
    ← iterateFrobenius_naturality hX hY, fromPerfectionStage_comp_iterateFrobenius_self_assoc]

/-- The perfection of the projection to the `n`-th stage is an isomorphism
`(X^perf)^perf ≅ X^perf`. -/
instance Hom.isIso_perfection_fromPerfectionStage (n : ℕ)
    (hX' : (p : Γ(X.perfection p hX, ⊤)) = 0) :
    IsIso ((X.fromPerfectionStage p hX n).perfection p hX' hX) := by
  rw [fromPerfectionStage, Hom.perfection_comp]
  infer_instance

/-! ### The perfection is the limit of the tower -/

/-- The projections of the perfection of `X` to the stages of the Frobenius tower, as a cone. It is
a limit cone (`isLimitPerfectionCone`). -/
-- Exposed, so that its point is the perfection by definition.
@[expose, simps]
def perfectionCone : Cone (X.frobeniusTower p hX) where
  pt := X.perfection p hX
  π :=
    { app n := X.fromPerfectionStage p hX n.unop
      naturality m n f := by
        have h := X.fromPerfectionStage_comp_iterateFrobenius p hX n.unop (m.unop - n.unop)
        rw [Nat.add_sub_cancel' (leOfHom f.unop)] at h
        exact (Category.id_comp _).trans h.symm }

/-- **The perfection is the limit of the Frobenius tower.** For every scheme `X` over `𝔽_p`, the
projections `X^perf ⟶ X` to the stages exhibit the perfection of `X` as the limit of
`⋯ ⟶ X ⟶ X ⟶ X`, with the absolute Frobenius as transition morphisms. -/
def isLimitPerfectionCone : IsLimit (X.perfectionCone p hX) := by
  have : HasLimit (X.frobeniusTower p hX) :=
    hasLimit_of_equivalence_comp frobeniusTowerIndexEquiv.{u}
  let c := limit.cone (X.frobeniusTower p hX)
  let hc : IsLimit c := limit.isLimit _
  have := isPerfect_of_isLimit_frobeniusTower hc
  -- The projections to the stages, as morphisms to `X`, which every stage is by definition.
  let q (n : ℕ) : c.pt ⟶ X := c.π.app (op n)
  have hq (n : ℕ) : q n ≫ X.iterateFrobenius p hX n = q 0 := c.w (homOfLE n.zero_le).op
  let l : X.perfection p hX ⟶ c.pt := hc.lift (X.perfectionCone p hX)
  have hl (n : ℕ) : l ≫ q n = X.fromPerfectionStage p hX n := hc.fac _ (op n)
  -- The zeroth projection lifts to the perfection, since the limit is perfect. The lift inverts the
  -- comparison morphism from the perfection to the limit.
  let g : c.pt ⟶ X.perfection p hX := (X.homPerfectionEquiv p hX _).symm (q 0)
  have hg : g ≫ X.fromPerfection p hX = q 0 := homPerfectionEquiv_symm_comp _
  have hgl : g ≫ l = 𝟙 c.pt := hc.hom_ext fun n ↦ by
    calc (g ≫ l) ≫ q n.unop
        = q n.unop := by
          rw [← IsPerfect.comp_iterateFrobenius_inj hX n.unop, Category.assoc, Category.assoc,
            reassoc_of% (hl n.unop), fromPerfectionStage_comp_iterateFrobenius_self, hg, hq]
      _ = 𝟙 c.pt ≫ q n.unop := (Category.id_comp _).symm
  have hlg : l ≫ g = 𝟙 (X.perfection p hX) := perfection_hom_ext <| by
    rw [Category.assoc, hg, hl, fromPerfectionStage_zero, Category.id_comp]
  have : IsIso (hc.lift (X.perfectionCone p hX)) := ⟨g, hlg, hgl⟩
  exact IsLimit.ofPointIso hc

/-- The perfection as the limit of the Frobenius tower reindexed along `frobeniusTowerIndexEquiv`,
that is, as a limit over a category in the universe of the schemes. -/
def isLimitPerfectionConeWhisker :
    IsLimit ((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.{u}.functor) :=
  (X.isLimitPerfectionCone p hX).whiskerEquivalence frobeniusTowerIndexEquiv

/-! ### The tower over its zeroth stage -/

/-- The Frobenius tower of `X` as a diagram of schemes over its zeroth stage: the `k`-th stage is
`X`, with structure morphism the `k`-fold absolute Frobenius `X ⟶ X`. -/
-- Exposed, so that the `k`-th stage is `X` over `F^k` by definition.
@[expose, simps! obj_left obj_hom map_left]
def frobeniusTowerOver : ℕᵒᵖ ⥤ Over X :=
  (X.frobeniusTower p hX).toOver X (fun k ↦ X.iterateFrobenius p hX k.unop) fun f ↦
    (iterateFrobenius_add hX _ _).symm.trans <| by rw [Nat.sub_add_cancel (leOfHom f.unop)]

/-- The perfection of `X`, regarded as a scheme over `X` through its projection to the `n`-th stage
of the Frobenius tower, with its projections to the stages `n + k`. -/
-- Exposed, so that its point is the perfection over `X` by definition.
@[expose, simps]
def perfectionConeOver (n : ℕ) : Cone (X.frobeniusTowerOver p hX) where
  pt := Over.mk (X.fromPerfectionStage p hX n)
  π :=
    { app k := Over.homMk (X.fromPerfectionStage p hX (n + k.unop))
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n k.unop)
      naturality k l f := by
        ext1
        have h := X.fromPerfectionStage_comp_iterateFrobenius p hX (n + l.unop) (k.unop - l.unop)
        rw [Nat.add_assoc, Nat.add_sub_cancel' (leOfHom f.unop)] at h
        exact (Category.id_comp _).trans h.symm }

/-- The underlying cone of schemes of `perfectionConeOver` is a limit cone. -/
def isLimitForgetMapConePerfectionConeOver (n : ℕ) :
    IsLimit ((Over.forget X).mapCone (X.perfectionConeOver p hX n)) :=
  -- The `n`-fold Frobenius of the perfection identifies it with the cone `perfectionCone`.
  let φ : X.perfection p hX ≅ X.perfection p hX :=
    asIso ((X.perfection p hX).iterateFrobenius p (X.natCast_perfection_eq_zero p hX) n)
  (X.isLimitPerfectionCone p hX).ofIsoLimit <| Cone.ext φ fun k ↦
    (X.iterateFrobenius_comp_fromPerfectionStage_add p hX n k.unop).symm

/-- The stages of the Frobenius tower are affine over the zeroth stage. -/
instance isAffineHom_frobeniusTowerOver_obj_hom (k : ℕᵒᵖ) :
    IsAffineHom ((X.frobeniusTowerOver p hX).obj k).hom :=
  inferInstanceAs (IsAffineHom (X.iterateFrobenius p hX k.unop))

end

end AlgebraicGeometry.Scheme
