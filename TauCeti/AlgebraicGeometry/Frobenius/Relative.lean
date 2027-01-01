/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import TauCeti.AlgebraicGeometry.Frobenius.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import TauCeti.CategoryTheory.Monoidal.Grp.Basic

/-!
# The relative Frobenius of a scheme over a base of characteristic `p`

Let `p` be a prime, `S` a scheme in which `p` vanishes, with absolute Frobenius `F_S : S ⟶ S`,
and `π : X ⟶ S` a scheme over `S`. The *Frobenius twist* of `X` is the base change
`X^{(p)} = X ×_{S, F_S} S`, a scheme over `S` through its second projection. Since the absolute
Frobenius commutes with `π`, the absolute Frobenius `F_X` and `π` define the *relative
Frobenius*

`F_{X/S} : X ⟶ X^{(p)}`,

a morphism over `S` whose composite with the first projection `X^{(p)} ⟶ X` is `F_X`.

Unlike `F_X`, the relative Frobenius is a morphism over `S`, natural in `X` over `S`
(`AlgebraicGeometry.Scheme.Hom.relativeFrobenius_naturality`), and both the Frobenius twist and
the relative Frobenius commute with base change along any `T ⟶ S`
(`AlgebraicGeometry.Scheme.Hom.isPullback_frobeniusTwistMap` and
`AlgebraicGeometry.Scheme.Hom.isPullback_relativeFrobenius`). It is a natural transformation from
the identity of `Over S` to the base change functor `Over.pullback F_S`. Since both of these
functors preserve finite products, it lifts to group objects, so it carries every group scheme `G`
over `S` to a homomorphism of group schemes `G ⟶ G^{(p)}`
(`AlgebraicGeometry.Scheme.relativeFrobeniusGrpHom`).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.relativeFrobenius π p hS`: the relative Frobenius
  `F_{X/S} : X ⟶ X ×_{S, F_S} S` of `π : X ⟶ S`.
* `AlgebraicGeometry.Scheme.Hom.frobeniusTwistMap π p hS f`: the projection from the Frobenius
  twist of the base change of `X` along `f : T ⟶ S` to the Frobenius twist of `X`.
* `AlgebraicGeometry.Scheme.relativeFrobeniusNatTrans S p hS`: the relative Frobenius as a
  natural transformation `𝟭 (Over S) ⟶ Over.pullback F_S`.
* `AlgebraicGeometry.Scheme.relativeFrobeniusGrpHom S p hS G` and
  `AlgebraicGeometry.Scheme.relativeFrobeniusCommGrpHom S p hS G`: the relative Frobenius of a
  (commutative) group scheme `G` over `S`, as a homomorphism of group schemes `G ⟶ G^{(p)}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.relativeFrobenius_fst` and
  `AlgebraicGeometry.Scheme.Hom.relativeFrobenius_snd`: `F_{X/S}` followed by the projections
  of `X^{(p)}` is `F_X` and `π`.
* `AlgebraicGeometry.Scheme.Hom.relativeFrobenius_naturality`: `F_{X/S}` is natural in `X` over
  `S`.
* `AlgebraicGeometry.Scheme.relativeFrobeniusGrpHom_naturality` and
  `AlgebraicGeometry.Scheme.relativeFrobeniusCommGrpHom_naturality`: every homomorphism of
  (commutative) group schemes commutes with the relative Frobenius.
* `AlgebraicGeometry.Scheme.relativeFrobeniusGrpHom_eq_zero_iff`: the relative Frobenius of a
  group scheme `G` is trivial if and only if the absolute Frobenius of `G` factors through the
  unit section. This property passes to base changes
  (`AlgebraicGeometry.Scheme.Hom.relativeFrobeniusGrpHom_pullback_eq_zero`), and holds for a
  subgroup scheme killed by the relative Frobenius of the ambient group scheme
  (`AlgebraicGeometry.Scheme.relativeFrobeniusGrpHom_eq_zero_of_mono`).
* `AlgebraicGeometry.Scheme.Hom.isPullback_frobeniusTwistMap`: the Frobenius twist of `X ×_S T`
  over `T` is the base change of the Frobenius twist of `X` along `T ⟶ S`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_relativeFrobenius`: the relative Frobenius of
  `X ×_S T` over `T` is the base change of the relative Frobenius of `X` along `T ⟶ S`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_frobeniusTwist_of_isPullback` and
  `AlgebraicGeometry.Scheme.Hom.isPullback_relativeFrobenius_of_isPullback`: the same, for a base
  change `X' ⟶ S'` of `X ⟶ S` given by an arbitrary cartesian square.

## References

* The Stacks Project, chapter Varieties, section Frobenii, for the relative Frobenius morphism
  and its compatibility with base change.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme

namespace Hom

variable {X Y S T : Scheme.{u}} (π : X ⟶ S) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The **relative Frobenius** `F_{X/S} : X ⟶ X^{(p)} = X ×_{S, F_S} S` of a scheme `π : X ⟶ S`
over a scheme `S` in which the prime `p` vanishes: the morphism to the Frobenius twist whose
components are the absolute Frobenius `F_X` and `π`. -/
noncomputable def relativeFrobenius : X ⟶ pullback π (S.frobenius p hS) :=
  pullback.lift (X.frobenius p (natCast_eq_zero_of_hom π hS)) π (frobenius_naturality _ _ π)

/-- The relative Frobenius followed by the projection `X^{(p)} ⟶ X` is the absolute Frobenius. -/
@[reassoc (attr := simp)]
theorem relativeFrobenius_fst :
    π.relativeFrobenius p hS ≫ pullback.fst _ _ = X.frobenius p (natCast_eq_zero_of_hom π hS) :=
  pullback.lift_fst _ _ _

/-- The relative Frobenius is a morphism over `S`. -/
@[reassoc (attr := simp)]
theorem relativeFrobenius_snd : π.relativeFrobenius p hS ≫ pullback.snd _ _ = π :=
  pullback.lift_snd _ _ _

/-- The projection `X^{(p)} ⟶ X` from the Frobenius twist, followed by the relative Frobenius,
is the absolute Frobenius of the twist. -/
@[reassoc (attr := simp)]
theorem fst_relativeFrobenius :
    pullback.fst π (S.frobenius p hS) ≫ π.relativeFrobenius p hS =
      (pullback π (S.frobenius p hS)).frobenius p
        (natCast_eq_zero_of_hom (pullback.snd _ _) hS) := by
  ext
  · rw [Category.assoc, relativeFrobenius_fst,
      frobenius_naturality _ (natCast_eq_zero_of_hom π hS)]
  · rw [Category.assoc, relativeFrobenius_snd, pullback.condition, frobenius_naturality _ hS]

/-- The projection from the Frobenius twist `(X ×_S T)^{(p)}` of the base change of `X` along
`f : T ⟶ S` to the Frobenius twist `X^{(p)}` of `X`, induced by the projection `X ×_S T ⟶ X`
and by `f`. -/
noncomputable def frobeniusTwistMap (f : T ⟶ S) :
    pullback (pullback.snd π f) (T.frobenius p (natCast_eq_zero_of_hom f hS)) ⟶
      pullback π (S.frobenius p hS) :=
  pullback.map _ _ _ _ (pullback.fst π f) f f pullback.condition.symm
    (frobenius_naturality _ hS f)

/-- The projection between Frobenius twists, followed by the projection `X^{(p)} ⟶ X`, is the
projection `(X ×_S T)^{(p)} ⟶ X ×_S T` followed by the projection `X ×_S T ⟶ X`. -/
@[reassoc (attr := simp)]
theorem frobeniusTwistMap_fst (f : T ⟶ S) :
    π.frobeniusTwistMap p hS f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst π f :=
  pullback.lift_fst _ _ _

/-- The projection between Frobenius twists lies over `f : T ⟶ S`. -/
@[reassoc (attr := simp)]
theorem frobeniusTwistMap_snd (f : T ⟶ S) :
    π.frobeniusTwistMap p hS f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f :=
  pullback.lift_snd _ _ _

variable {π p}

/-- **The relative Frobenius is natural** in the scheme over `S`: for a morphism `g : X ⟶ Y` over
`S`, the relative Frobenius of `Y` after `g` is the relative Frobenius of `X` followed by the
morphism `X^{(p)} ⟶ Y^{(p)}` induced by `g`. -/
@[reassoc]
theorem relativeFrobenius_naturality (πY : Y ⟶ S) (g : X ⟶ Y) (hg : g ≫ πY = π) :
    π.relativeFrobenius p hS ≫
        pullback.map π _ πY _ g (𝟙 _) (𝟙 _) (by simp [hg]) (by simp) =
      g ≫ πY.relativeFrobenius p hS := by
  ext <;> simp [frobenius_naturality _ (natCast_eq_zero_of_hom πY hS) g, hg]

/-- **The Frobenius twist commutes with base change**, for an arbitrary cartesian square. If
`X'` over `S'` is the base change of `X` over `S` along `f : S' ⟶ S`, then the Frobenius twist
of `X'` over `S'` is the base change of the Frobenius twist `X^{(p)}` of `X` along `f`. -/
theorem isPullback_frobeniusTwist_of_isPullback {X' S' : Scheme.{u}} {π' : X' ⟶ S'}
    {g : X' ⟶ X} {f : S' ⟶ S} (h : IsPullback g π' π f) :
    IsPullback (pullback.map π' (S'.frobenius p (natCast_eq_zero_of_hom f hS)) π
        (S.frobenius p hS) g f f h.w.symm (frobenius_naturality _ hS f))
      (pullback.snd _ _) (pullback.snd _ _) f := by
  refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback π _)
  -- the composite of the two squares is the composite of `h` with the pullback square defining
  -- the Frobenius twist of `X'`, since `F_{S'} ≫ f = f ≫ F_S`
  have h' := (IsPullback.of_hasPullback π'
    (S'.frobenius p (natCast_eq_zero_of_hom f hS))).paste_horiz h
  rw [frobenius_naturality _ hS f] at h'
  simpa using h'

/-- **The Frobenius twist commutes with base change.** For `f : T ⟶ S`, the Frobenius twist of
`X ×_S T` over `T` is the base change of the Frobenius twist `X^{(p)}` of `X` along `f`. -/
theorem isPullback_frobeniusTwistMap (f : T ⟶ S) :
    IsPullback (π.frobeniusTwistMap p hS f) (pullback.snd _ _) (pullback.snd _ _) f :=
  isPullback_frobeniusTwist_of_isPullback hS (IsPullback.of_hasPullback π f)

/-- The relative Frobenius of the base change `X ×_S T` over `T`, followed by the projection to
the Frobenius twist of `X`, is the projection `X ×_S T ⟶ X` followed by the relative Frobenius of
`X`. -/
@[reassoc (attr := simp)]
theorem relativeFrobenius_frobeniusTwistMap (f : T ⟶ S) :
    (pullback.snd π f).relativeFrobenius p (natCast_eq_zero_of_hom f hS) ≫
        π.frobeniusTwistMap p hS f =
      pullback.fst π f ≫ π.relativeFrobenius p hS := by
  ext <;> simp [frobenius_naturality _ (natCast_eq_zero_of_hom π hS) (pullback.fst π f),
    pullback.condition]

/-- **The relative Frobenius commutes with base change**, for an arbitrary cartesian square. If
`X'` over `S'` is the base change of `X` over `S` along `f : S' ⟶ S`, then the relative
Frobenius of `X'` over `S'` is the base change of the relative Frobenius of `X` over `S`. -/
theorem isPullback_relativeFrobenius_of_isPullback {X' S' : Scheme.{u}} {π' : X' ⟶ S'}
    {g : X' ⟶ X} {f : S' ⟶ S} (h : IsPullback g π' π f) :
    IsPullback (π'.relativeFrobenius p (natCast_eq_zero_of_hom f hS)) g
      (pullback.map π' (S'.frobenius p (natCast_eq_zero_of_hom f hS)) π
        (S.frobenius p hS) g f f h.w.symm (frobenius_naturality _ hS f))
      (π.relativeFrobenius p hS) := by
  refine IsPullback.of_right ?_ ?_ (isPullback_frobeniusTwist_of_isPullback hS h).flip
  · simpa using h.flip
  · ext <;> simp [frobenius_naturality _ (natCast_eq_zero_of_hom π hS) g, h.w]

/-- **The relative Frobenius commutes with base change.** For `f : T ⟶ S`, the relative
Frobenius of `X ×_S T` over `T` is the base change along `f` of the relative Frobenius of `X`
over `S`. -/
theorem isPullback_relativeFrobenius (f : T ⟶ S) :
    IsPullback ((pullback.snd π f).relativeFrobenius p (natCast_eq_zero_of_hom f hS))
      (pullback.fst π f) (π.frobeniusTwistMap p hS f) (π.relativeFrobenius p hS) :=
  isPullback_relativeFrobenius_of_isPullback hS (IsPullback.of_hasPullback π f)

end Hom

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The relative Frobenius as a natural transformation from the identity of `Over S` to the
Frobenius twist, that is, the base change functor `Over.pullback F_S` along the absolute
Frobenius of `S`. -/
noncomputable def relativeFrobeniusNatTrans : 𝟭 (Over S) ⟶ Over.pullback (S.frobenius p hS) where
  app X := Over.homMk (X.hom.relativeFrobenius p hS) (Hom.relativeFrobenius_snd _ _ _)
  naturality X Y g := by
    ext
    exact (Hom.relativeFrobenius_naturality hS Y.hom g.left (Over.w g)).symm

@[simp]
theorem relativeFrobeniusNatTrans_app_left (X : Over S) :
    ((relativeFrobeniusNatTrans S p hS).app X).left = X.hom.relativeFrobenius p hS :=
  (rfl)

/-- **The relative Frobenius of a group scheme is a homomorphism.** For a group scheme `G` over
`S`, the relative Frobenius `F_{G/S} : G ⟶ G^{(p)}` is a homomorphism to the Frobenius twist of
`G` with its group structure as a base change. -/
noncomputable def relativeFrobeniusGrpHom (G : Grp (Over S)) :
    G ⟶ (Over.pullback (S.frobenius p hS)).mapGrp.obj G :=
  Functor.mapGrpIdIso.inv.app G ≫ (Functor.mapGrpNatTrans (relativeFrobeniusNatTrans S p hS)).app G

-- `rfl`: the component of `Functor.mapGrpIdIso.inv` at `G` has underlying morphism `𝟙 G.X`, and
-- `(𝟙 _ ≫ g).left` reduces definitionally to `g.left` for morphisms `g` in `Over S`.
@[simp]
theorem relativeFrobeniusGrpHom_hom_hom_left (G : Grp (Over S)) :
    (relativeFrobeniusGrpHom S p hS G).hom.hom.left = G.X.hom.relativeFrobenius p hS :=
  (rfl)

/-- Every homomorphism of group schemes over `S` commutes with the relative Frobenius: the relative
Frobenius of `H` after `φ : G ⟶ H` is the Frobenius twist of `φ` after that of `G`. -/
@[reassoc]
theorem relativeFrobeniusGrpHom_naturality {G H : Grp (Over S)} (φ : G ⟶ H) :
    φ ≫ relativeFrobeniusGrpHom S p hS H =
      relativeFrobeniusGrpHom S p hS G ≫ (Over.pullback (S.frobenius p hS)).mapGrp.map φ :=
  Grp.hom_ext _ _ ((relativeFrobeniusNatTrans S p hS).naturality φ.hom.hom)

/-- **When the relative Frobenius is trivial.** The relative Frobenius of a group scheme `G` over
`S` is the trivial homomorphism if and only if the absolute Frobenius of `G` is unchanged by
composing it with the trivial endomorphism `G ⟶ S ⟶ G`, that is, if it factors through the unit
section. -/
theorem relativeFrobeniusGrpHom_eq_zero_iff (G : Grp (Over S)) :
    relativeFrobeniusGrpHom S p hS G = 0 ↔
      (1 : G.X ⟶ G.X).left ≫ G.X.left.frobenius p (natCast_eq_zero_of_hom G.X.hom hS) =
        G.X.left.frobenius p (natCast_eq_zero_of_hom G.X.hom hS) := by
  have h0 : ((0 : G ⟶ G) ≫ relativeFrobeniusGrpHom S p hS G).hom.hom.left =
      (1 : G.X ⟶ G.X).left ≫ G.X.hom.relativeFrobenius p hS := by
    rw [Grp.comp_hom_hom, Over.comp_left, relativeFrobeniusGrpHom_hom_hom_left]
    have h1 : (0 : G ⟶ G).hom.hom = 1 := by simp [CategoryTheory.Hom.one_def]
    -- the target of the relative Frobenius is `pullback G.X.hom (S.frobenius p hS)`, by unfolding
    -- `mapGrp` and `Over.pullback`
    exact congrArg (fun k : G.X ⟶ G.X ↦ k.left ≫ G.X.hom.relativeFrobenius p hS) h1
  have hz : (0 : G ⟶ G) ≫ relativeFrobeniusGrpHom S p hS G = 0 := zero_comp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hz, ← h, relativeFrobeniusGrpHom_hom_hom_left] at h0
    rw [← Hom.relativeFrobenius_fst, ← Category.assoc, ← h0]
  · rw [← hz]
    ext : 3
    rw [h0, relativeFrobeniusGrpHom_hom_hom_left]
    apply pullback.hom_ext
    · rw [Category.assoc, Hom.relativeFrobenius_fst, h]
    · rw [Category.assoc, Hom.relativeFrobenius_snd, Over.w]

variable {S p hS} in
/-- If the relative Frobenius of a group scheme `G` over `S` is trivial, then so is that of every
base change of `G`. -/
theorem Hom.relativeFrobeniusGrpHom_pullback_eq_zero {T : Scheme.{u}} (f : T ⟶ S)
    {G : Grp (Over S)} (h : relativeFrobeniusGrpHom S p hS G = 0) :
    relativeFrobeniusGrpHom T p (natCast_eq_zero_of_hom f hS) ((Over.pullback f).mapGrp.obj G) =
      0 := by
  rw [relativeFrobeniusGrpHom_eq_zero_iff] at h ⊢
  have hT := natCast_eq_zero_of_hom f hS
  -- The trivial endomorphism of the base change is the base change of that of `G`.
  have key : ((Over.pullback f).map (1 : G.X ⟶ G.X)).left ≫
      (pullback G.X.hom f).frobenius p (natCast_eq_zero_of_hom (pullback.snd _ _) hT) =
        (pullback G.X.hom f).frobenius p (natCast_eq_zero_of_hom (pullback.snd _ _) hT) := by
    refine (congrArg (· ≫ _) (Over.pullback_map_left ..)).trans ?_
    apply pullback.hom_ext
    · rw [Category.assoc, frobenius_naturality _ (natCast_eq_zero_of_hom G.X.hom hS)
        (pullback.fst G.X.hom f), pullback.lift_fst_assoc, Category.assoc, h]
    · rw [Category.assoc, frobenius_naturality _ hT (pullback.snd G.X.hom f),
        pullback.lift_snd_assoc]
  rw [Functor.map_one] at key
  -- the base change `(Over.pullback f).mapGrp.obj G` is `pullback.snd G.X.hom f` over `T`
  exact key

variable {S p hS} in
/-- If `i : H ⟶ G` is a monomorphism of group schemes over `S` and the relative Frobenius of `G`
is trivial on `H`, then the relative Frobenius of `H` is trivial. -/
theorem relativeFrobeniusGrpHom_eq_zero_of_mono {G H : Grp (Over S)} (i : H ⟶ G) [Mono i]
    (h : i ≫ relativeFrobeniusGrpHom S p hS G = 0) : relativeFrobeniusGrpHom S p hS H = 0 := by
  have : Mono i.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map i))
  have : Mono ((Over.pullback (S.frobenius p hS)).mapGrp.map i).hom.hom :=
    inferInstanceAs (Mono ((Over.pullback (S.frobenius p hS)).map i.hom.hom))
  rw [← cancel_mono ((Over.pullback (S.frobenius p hS)).mapGrp.map i),
    ← relativeFrobeniusGrpHom_naturality, h, zero_comp]

/-- The relative Frobenius of a commutative group scheme `G` over `S`, as a homomorphism of
commutative group schemes `G ⟶ G^{(p)}`. -/
noncomputable def relativeFrobeniusCommGrpHom (G : CommGrp (Over S)) :
    G ⟶ (Over.pullback (S.frobenius p hS)).mapCommGrp.obj G :=
  Functor.mapCommGrpIdIso.inv.app G ≫
    (Functor.mapCommGrpNatTrans (relativeFrobeniusNatTrans S p hS)).app G

-- `rfl`: the component of `Functor.mapCommGrpIdIso.inv` at `G` has underlying morphism `𝟙 G.X`,
-- and `(𝟙 _ ≫ g).left` reduces definitionally to `g.left` for morphisms `g` in `Over S`.
@[simp]
theorem relativeFrobeniusCommGrpHom_hom_hom_hom_left (G : CommGrp (Over S)) :
    (relativeFrobeniusCommGrpHom S p hS G).hom.hom.hom.left = G.X.hom.relativeFrobenius p hS :=
  (rfl)

/-- The relative Frobenius of a commutative group scheme is that of its underlying group scheme. -/
theorem relativeFrobeniusCommGrpHom_hom (G : CommGrp (Over S)) :
    (relativeFrobeniusCommGrpHom S p hS G).hom = relativeFrobeniusGrpHom S p hS G.toGrp :=
  (rfl)

/-- Every homomorphism of commutative group schemes over `S` commutes with the relative
Frobenius. -/
@[reassoc]
theorem relativeFrobeniusCommGrpHom_naturality {G H : CommGrp (Over S)} (φ : G ⟶ H) :
    φ ≫ relativeFrobeniusCommGrpHom S p hS H =
      relativeFrobeniusCommGrpHom S p hS G ≫
        (Over.pullback (S.frobenius p hS)).mapCommGrp.map φ :=
  CommGrp.hom_ext _ _ ((relativeFrobeniusNatTrans S p hS).naturality φ.hom.hom.hom)

end AlgebraicGeometry.Scheme
