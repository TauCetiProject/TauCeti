/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap

/-!
# Products and base-change factorizations in a slice category

The pullback of two sections over the same base has equal projections to that base.
Consequently a product chart followed by any morphism out of a product in `Over S`, such as
multiplication in a monoid object, evaluates on the pairing of its two sections. This is useful
for restricting group operations to a subscheme covered by sections.

Multiplicative morphisms between slices over different bases preserve products of points; when
the target is a group object they preserve identities, and between group objects they preserve
inversion. A morphism into a monoid object is multiplicative as soon as its composite with a
multiplicative projection is, when that projection and the structure morphism are jointly
monomorphic (`CategoryTheory.Over.mul_left_comp_of_mul_left_comp_comp`). These statements require
only a category with pullbacks.
The composition of a point with the power map is the underlying morphism of its integer power
(`CategoryTheory.Over.Hom.left_comp_zpow_left`).

Left whiskering in `Over S` is base change of the right factor along the second product
projection, as expressed by `CategoryTheory.Over.isPullback_whiskerLeft`, and each product
projection is a base change of the structure map of the other factor
(`CategoryTheory.Over.isPullback_snd_left_fst_left`). The two projections are jointly monic
(`CategoryTheory.Over.jointlyMono₂_fst_left_snd_left`).

This file also records `CategoryTheory.Over.exists_pullback_snd_comp_eq_of_pullback`: if
the base change of `f : X ⊗ Y ⟶ Z` in `Over S` along `y ≫ Y.hom` factors through the second
projection in `Over R`, then the restriction of `f.left` to the fibre of
`pullback.snd X.hom Y.hom` over `y : R ⟶ Y.left` factors through the projection to `R`.

`CategoryTheory.Over.mapPullbackAdj_homEquiv_symm_lift_comp_μ` identifies the transpose of a
pair of base-changed points, composed with the lax-monoidal comparison of base change, with the
pair of their transposes. Consequently
`CategoryTheory.Over.mapPullbackAdj_homEquiv_symm_lift_comp_baseChange` turns the base change
`μ ≫ (Over.pullback p).map e` of a pairing `e : A ⊗ B ⟶ M`, evaluated on transposed points, into
`e` evaluated on the original points, and
`CategoryTheory.Over.mapPullbackAdj_homEquiv_symm_smul` identifies the transpose of an action
on base-changed points with the action on their transposes. The equivalence on monoid and group
points is `CategoryTheory.Adjunction.homMulEquivOfMonObj` for the slice adjunction. A point of a
base change is killed by the base change of a morphism into a monoid object exactly when its
transpose is killed by the morphism (`CategoryTheory.Over.comp_pullback_map_eq_one_iff`).

A property of morphisms stable under base change and composition passes from the underlying
morphisms of `a` and `b` to that of `a ⊗ₘ b` (`CategoryTheory.MorphismProperty.tensorHom_left`).

`CategoryTheory.Over.Hom.left_comp_one_left`: the unit point of a monoid object of `Over S`
restricts to the unit point along every morphism `q : X ⟶ Y` over `S`.
Across bases, a morphism that carries the unit section to the unit section also carries unit points
to unit points (`CategoryTheory.Over.one_left_comp_of_one_left_comp`).
`CategoryTheory.Over.pullback_one_left_fst_eq_hom_comp` projects the unit point of a pullback over
any object, and `CategoryTheory.Over.pullback_one_left_fst` identifies the result over `t` with the
unit point over `t ≫ s`.

Finally, `CategoryTheory.Over.mapGrpPullbackComp` lifts Mathlib's `Over.pullbackComp` to group
objects: base change of group objects along `f ≫ g` is base change along `g` followed by base change
along `f`. `CategoryTheory.Over.mapGrpPullbackCompOfEq` restates it for any `b` with `f ≫ g = b`.
Consequently, by `CategoryTheory.Over.mapGrp_map_pullback_comp_eq`, homomorphisms of group objects
that agree after base change along `g` and then along `f` agree after base change along `f ≫ g`.
For monoid objects the comparisons `Over.pullbackCompIsoOfEq` and
`Over.pullbackPullbackIsoOfComm` are homomorphisms
(`CategoryTheory.Over.isMonHom_pullbackCompIsoOfEq_app_hom` and
`CategoryTheory.Over.isMonHom_pullbackPullbackIsoOfComm_app_hom`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C}

open scoped Obj

/-- Composing a point with the power map gives its pointwise power. -/
@[reassoc (attr := simp)]
theorem Hom.left_comp_zpow_left {G B : Over S} [GrpObj G] (x : B ⟶ G) (n : ℤ) :
    x.left ≫ (𝟙 G ^ n).left = (x ^ n).left := by
  rw [← Over.comp_left, GrpObj.comp_zpow, Category.comp_id]

/-- The transpose along `Over.map p ⊣ Over.pullback p` of a pair of points of base changes,
followed by the lax-monoidal comparison of `Over.pullback p`, is the pair of their transposes. -/
lemma mapPullbackAdj_homEquiv_symm_lift_comp_μ
    {S' : C} (p : S' ⟶ S) {X Y : Over S}
    {T : Over S'} (g : T ⟶ (Over.pullback p).obj X) (y : T ⟶ (Over.pullback p).obj Y) :
    ((Over.mapPullbackAdj p).homEquiv _ _).symm
        (lift g y ≫ Functor.LaxMonoidal.μ (Over.pullback p) X Y) =
      lift (((Over.mapPullbackAdj p).homEquiv _ _).symm g)
        (((Over.mapPullbackAdj p).homEquiv _ _).symm y) := by
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit, ← Functor.Monoidal.lift_μ, ← Category.assoc,
    comp_lift, ← Adjunction.homEquiv_unit, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Transposition along `Over.map p ⊣ Over.pullback p` turns the base change
`μ ≫ (Over.pullback p).map e` of a pairing `e : A ⊗ B ⟶ M`, evaluated on the transposes of two
points `a` and `b`, into `e` evaluated on `a` and `b`. -/
lemma mapPullbackAdj_homEquiv_symm_lift_comp_baseChange
    {S' : C} (p : S' ⟶ S) {T : Over S'} {A B M : Over S}
    (e : A ⊗ B ⟶ M) (a : (Over.map p).obj T ⟶ A) (b : (Over.map p).obj T ⟶ B) :
    ((Over.mapPullbackAdj p).homEquiv _ _).symm
      (lift ((Over.mapPullbackAdj p).homEquiv _ _ a) ((Over.mapPullbackAdj p).homEquiv _ _ b) ≫
        Functor.LaxMonoidal.μ (Over.pullback p) A B ≫ (Over.pullback p).map e) =
      lift a b ≫ e := by
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
    mapPullbackAdj_homEquiv_symm_lift_comp_μ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A morphism to a base-changed object that factors through a section remains constant
along the source after projecting to the original object. -/
theorem comp_pullback_fst_of_toUnit_comp_eq {S' : C} (e : S' ⟶ S) {Y : Over S} {Z : Over S'}
    (g : Z ⟶ (Over.pullback e).obj Y)
    (c : 𝟙_ (Over S') ⟶ (Over.pullback e).obj Y) (hc : toUnit Z ≫ c = g) :
    g.left ≫ pullback.fst Y.hom e = Z.hom ≫ c.left ≫ pullback.fst Y.hom e := by
  rw [← hc, Over.comp_left, Over.toUnit_left, Category.assoc]

/-- Whiskering in the slice is pullback along the second product projection. -/
theorem isPullback_whiskerLeft (G : Over S) {A B : Over S} (p : A ⟶ B) :
    IsPullback (pullback.snd G.hom A.hom) (G ◁ p).left p.left
      (pullback.snd G.hom B.hom) := by
  refine IsPullback.of_bot ?_ (Over.whiskerLeft_left_snd p).symm
    (IsPullback.of_hasPullback G.hom B.hom).flip
  simpa only [Over.whiskerLeft_left_fst, Over.w] using
    (IsPullback.of_hasPullback G.hom A.hom).flip

/-- Whiskering on the right in the slice is pullback along the first product projection. -/
theorem isPullback_whiskerRight {X Y : Over S} (g : X ⟶ Y) (Z : Over S) :
    IsPullback (pullback.fst X.hom Z.hom) (g ▷ Z).left g.left
      (pullback.fst Y.hom Z.hom) := by
  simpa only [Over.forget_map, Over.fst_left] using
    (TauCeti.isPullback_fst_whiskerRight g Z).map (Over.forget S)

/-- The second projection of a product in the slice is a base change of the structure map of the
first factor, and the first projection is a base change of the structure map of the second. -/
theorem isPullback_snd_left_fst_left (G H : Over S) :
    IsPullback (snd G H).left (fst G H).left H.hom G.hom := by
  simpa only [Over.fst_left, Over.snd_left] using (IsPullback.of_hasPullback G.hom H.hom).flip

/-- For a morphism `b : B ⟶ G` over `S`, the composite of `b × X` with the projection `G × X ⟶ X` is
the base change of `B ⟶ S` along `X ⟶ S`. -/
theorem isPullback_whiskerRight_snd_left {G B : Over S} (b : B ⟶ G) (X : Over S) :
    IsPullback ((b ▷ X).left ≫ (snd G X).left) (fst B X).left X.hom B.hom := by
  rw [← Over.comp_left, whiskerRight_snd]
  exact isPullback_snd_left_fst_left B X

/-- The projections of a product in the slice are jointly monic: the product is a subobject of the
product of the underlying objects, if that exists. -/
instance jointlyMono₂_fst_left_snd_left (G H : Over S) :
    JointlyMono₂ (fst G H).left (snd G H).left where
  right_cancellation _ _ _ h₁ h₂ := (isPullback_snd_left_fst_left G H).hom_ext h₂ h₁

/-- The pullback of two sections `a` and `b` over the same base has equal projections to that base,
so the map it induces to `pullback D.hom D'.hom` is the first projection followed by the pairing
of `a` and `b`. Composing with any morphism out of `D ⊗ D'` evaluates it on this pairing. -/
@[reassoc]
theorem pullback_map_eq_fst_comp_lift_left {D D' : Over S} (a : 𝟙_ (Over S) ⟶ D)
    (b : 𝟙_ (Over S) ⟶ D') :
    pullback.map (a.left ≫ D.hom) (b.left ≫ D'.hom) D.hom D'.hom a.left b.left (𝟙 S)
      (Category.comp_id _) (Category.comp_id _) =
      pullback.fst (a.left ≫ D.hom) (b.left ≫ D'.hom) ≫ (lift a b).left := by
  have hab : pullback.fst (a.left ≫ D.hom) (b.left ≫ D'.hom) =
      pullback.snd (a.left ≫ D.hom) (b.left ≫ D'.hom) := by
    have hs {E : Over S} (e : 𝟙_ (Over S) ⟶ E) : e.left ≫ E.hom = 𝟙 S := Over.w e
    have h := pullback.condition (f := a.left ≫ D.hom) (g := b.left ≫ D'.hom)
    simp only [hs] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  apply pullback.hom_ext
  · simp [pullback.map]
  · simp [pullback.map, hab]

/-- The transpose along `Over.map p ⊣ Over.pullback p` of `g • y`, for points `g` and `y` of the
base changes of `M` and `Y`, is the action of the transpose of `g` on the transpose of `y`. -/
lemma mapPullbackAdj_homEquiv_symm_smul
    {S' : C} (p : S' ⟶ S) {M Y : Over S} [MonObj M] [ModObj M Y]
    {T : Over S'} (g : T ⟶ (Over.pullback p).obj M) (y : T ⟶ (Over.pullback p).obj Y) :
    letI := (Over.pullback p).modObjObj M Y
    ((Over.mapPullbackAdj p).homEquiv _ _).symm (g • y) =
      ((Over.mapPullbackAdj p).homEquiv _ _).symm g •
        ((Over.mapPullbackAdj p).homEquiv _ _).symm y := by
  let := (Over.pullback p).modObjObj M Y
  rw [Hom.smul_def, Hom.smul_def, Functor.modObjObj_smul, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm, mapPullbackAdj_homEquiv_symm_lift_comp_μ]

open scoped MonObj in
/-- A morphism `y` into the base change of `X` is killed by the base change of `h : X ⟶ G`
exactly when its transpose along `Over.map s ⊣ Over.pullback s` is killed by `h`. -/
lemma comp_pullback_map_eq_one_iff {S' : C} (s : S' ⟶ S) {G : Over S} [MonObj G] {T : Over S'}
    {X : Over S} (h : X ⟶ G) (y : T ⟶ (Over.pullback s).obj X) :
    y ≫ (Over.pullback s).map h = 1 ↔ ((Over.mapPullbackAdj s).homEquiv T X).symm y ≫ h = 1 := by
  rw [← Adjunction.homEquiv_naturality_right_symm,
    ← ((Over.mapPullbackAdj s).homEquiv T G).symm.injective.eq_iff,
    (Over.mapPullbackAdj s).homEquiv_symm_one]

/-! ### Multiplicative morphisms between slices over different bases -/

section MulLeftComp

open MonoidalCategory

variable {S' : C} {f : S' ⟶ S} {G : Over S} {G' : Over S'} {g : G'.left ⟶ G.left}
  (w : g ≫ G.hom = G'.hom ≫ f)

/-- A map carrying the unit section to the unit section over `f` carries the unit point over
`T` to the unit point over the composite `T.hom ≫ f`. -/
theorem one_left_comp_of_one_left_comp [MonObj G] [MonObj G']
    (hη : η[G'].left ≫ g = f ≫ η[G].left) (T : Over S') :
    (1 : T ⟶ G').left ≫ g = T.hom ≫ f ≫ η[G].left := by
  simp only [Hom.one_def, Over.comp_left, Category.assoc, hη, Over.toUnit_left]

/-- **A multiplicative morphism of monoid objects preserves products of points.** If
`g : G' ⟶ G` lies over `f : S' ⟶ S` and is compatible with multiplication, then it carries the
product of two points of `G'` with values in an object `T` over `S'` to the product of their images,
as points of `G` with values in `T` over `f`. -/
theorem mul_left_comp_of_mul_left_comp [MonObj G] [MonObj G']
    (hμ : μ[G'].left ≫ g = Limits.pullback.map _ _ _ _ g g f w.symm w.symm ≫ μ[G].left)
    {T : Over S'} (a b : T ⟶ G') :
    (a * b).left ≫ g =
      Limits.pullback.lift (a.left ≫ g) (b.left ≫ g) (by simp [w]) ≫ μ[G].left := by
  rw [Hom.mul_def, Over.comp_left, Category.assoc, hμ, ← Category.assoc]
  congr 1
  apply Limits.pullback.hom_ext <;> simp

/-- **A multiplicative morphism of monoid objects is multiplicative on points.** If
`g : G' ⟶ G` lies over `f : S' ⟶ S` and is compatible with multiplication, then composing with
`g` carries points of `G'` with values in an object `T` over `S'` to points of `G`
with values in `T` over `f`, and this map preserves products. -/
theorem homMk_mul_left_comp_of_mul_left_comp [MonObj G] [MonObj G']
    (hμ : μ[G'].left ≫ g = Limits.pullback.map _ _ _ _ g g f w.symm w.symm ≫ μ[G].left)
    {T : Over S'} (a b : T ⟶ G') :
    (Over.homMk ((a * b).left ≫ g) (by simp [w]) : Over.mk (T.hom ≫ f) ⟶ G) =
      (Over.homMk (a.left ≫ g) (by simp [w]) : Over.mk (T.hom ≫ f) ⟶ G) *
        (Over.homMk (b.left ≫ g) (by simp [w]) : Over.mk (T.hom ≫ f) ⟶ G) := by
  apply Over.OverMorphism.ext
  simp only [Over.homMk_left, Hom.mul_def, Over.comp_left, Over.lift_left]
  exact mul_left_comp_of_mul_left_comp w hμ a b

/-- **A multiplicative morphism from a monoid object to a group object preserves the identity.**
If `g : G' ⟶ G` lies over `f : S' ⟶ S`, where `G'` is a monoid object and `G` a group object, and
`g` is compatible with multiplication, then it carries the identity section of `G'` to the base
change along `f` of that of `G`. -/
theorem one_left_comp_of_mul_left_comp [GrpObj G] [MonObj G']
    (hμ : μ[G'].left ≫ g = Limits.pullback.map _ _ _ _ g g f w.symm w.symm ≫ μ[G].left) :
    η[G'].left ≫ g = f ≫ η[G].left := by
  -- the image of the identity is an idempotent in the group of points of `G` over `f`
  have h := homMk_mul_left_comp_of_mul_left_comp w hμ (1 : 𝟙_ (Over S') ⟶ G') 1
  simp only [_root_.mul_one] at h
  simpa [Hom.one_def] using congr($(mul_eq_left.mp h.symm).left)

/-- **A multiplicative morphism of group objects preserves inversion.** If `g : G' ⟶ G` lies over
`f : S' ⟶ S` and is compatible with multiplication, then it intertwines the inversions of `G'` and
`G`. -/
theorem inv_left_comp_of_mul_left_comp [GrpObj G] [GrpObj G']
    (hμ : μ[G'].left ≫ g = Limits.pullback.map _ _ _ _ g g f w.symm w.symm ≫ μ[G].left) :
    ι[G'].left ≫ g = g ≫ ι[G].left := by
  -- `g` and `ι ≫ g` are mutually inverse points of `G` with values in `G'` over `G'.hom ≫ f`
  have h := homMk_mul_left_comp_of_mul_left_comp w hμ (𝟙 G') (𝟙 G')⁻¹
  simp only [_root_.mul_inv_cancel] at h
  have h1 :
      (Over.homMk ((1 : G' ⟶ G').left ≫ g) (by simp [w]) : Over.mk (G'.hom ≫ f) ⟶ G) = 1 := by
    ext
    simp [Hom.one_def, one_left_comp_of_mul_left_comp w hμ]
  simpa [Hom.inv_def] using congr($(eq_inv_of_mul_eq_one_right (h.symm.trans h1)).left)

/-- **Compatibility with multiplication can be checked after a multiplicative projection.** Let
`P` be a monoid object over `Y` with a projection `pr` to a monoid object `M` over `Z`, lying over
`s : Y ⟶ Z` and compatible with multiplication, such that `pr` and the structure morphism of `P`
are jointly monomorphic. A morphism `φ` to `P` from a monoid object `A`, lying over `t`, is then
compatible with multiplication as soon as its composite `ψ` with `pr` is. -/
theorem mul_left_comp_of_mul_left_comp_comp {Y Y' Z : C} {A : Over Y'} [MonObj A]
    {P : Over Y} [MonObj P] {M : Over Z} [MonObj M] {s : Y ⟶ Z} {pr : P.left ⟶ M.left}
    (pr_w : pr ≫ M.hom = P.hom ≫ s)
    (pr_mul : μ[P].left ≫ pr =
      Limits.pullback.map _ _ _ _ pr pr s pr_w.symm pr_w.symm ≫ μ[M].left)
    (ext : ∀ {T : C} {a b : T ⟶ P.left}, a ≫ pr = b ≫ pr → a ≫ P.hom = b ≫ P.hom → a = b)
    {t : Y' ⟶ Y} {φ : A.left ⟶ P.left} (hφ : φ ≫ P.hom = A.hom ≫ t) {ψ : A.left ⟶ M.left}
    (hψ : φ ≫ pr = ψ) {u : Y' ⟶ Z} (hu : ψ ≫ M.hom = A.hom ≫ u)
    (hμ : μ[A].left ≫ ψ = Limits.pullback.map _ _ _ _ ψ ψ u hu.symm hu.symm ≫ μ[M].left) :
    μ[A].left ≫ φ = Limits.pullback.map _ _ _ _ φ φ t hφ.symm hφ.symm ≫ μ[P].left := by
  apply ext
  · rw [Category.assoc, Category.assoc, hψ, hμ, pr_mul, Limits.pullback.map_comp_assoc]
    congr 1
    apply Limits.pullback.hom_ext <;> simp [hψ]
  · have h₁ := Over.w μ[A]
    have h₂ := Over.w μ[P]
    simp only [Over.tensorObj_hom] at h₁ h₂
    simp only [Category.assoc, hφ, reassoc_of% h₁, h₂, Limits.pullback.lift_fst_assoc]

end MulLeftComp

/-- The base change of a section projects to the original section after the base map. -/
@[reassoc]
theorem baseChange_section_left_fst {S' : C} (f : S' ⟶ S) {G : Over S} (g : 𝟙_ (Over S) ⟶ G) :
    (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map g).left ≫
      pullback.fst G.hom f = f ≫ g.left := by
  simp

/-- The unit point of the pullback of a monoid object `G` along `s`, with values in an object `T`
over `S'`, projects to the unit section of `G` after the structure morphism of `T` and `s`. -/
-- This is not a `simp` lemma, because `pullback_one_left_fst` simplifies the case `T = Over.mk t`.
@[reassoc]
theorem pullback_one_left_fst_eq_hom_comp {S' : C} (s : S' ⟶ S) {G : Over S} [MonObj G]
    (T : Over S') :
    (1 : T ⟶ (Over.pullback s).obj G).left ≫ pullback.fst G.hom s = T.hom ≫ s ≫ η[G].left :=
  -- the source `pullback G.hom s` of the projection is `((Over.pullback s).obj G).left` by
  -- definition (`Over.pullback_obj_left`)
  one_left_comp_of_one_left_comp (by rw [Functor.obj.η_def, baseChange_section_left_fst]) T

/-- The unit point of the pullback over `t` projects to the unit point over `t ≫ s`. -/
@[reassoc (attr := simp)]
theorem pullback_one_left_fst {S' : C} (s : S' ⟶ S) {G : Over S} [MonObj G]
    {Z : C} {t : Z ⟶ S'} :
    (1 : Over.mk t ⟶ (Over.pullback s).obj G).left ≫ pullback.fst G.hom s =
      (1 : Over.mk (t ≫ s) ⟶ G).left := by
  rw [pullback_one_left_fst_eq_hom_comp]
  simp only [Hom.one_def, Over.comp_left, Over.toUnit_left, Over.mk_hom, Category.assoc]

/-- If the base change of `f : X ⊗ Y ⟶ Z` in `Over S` along `y ≫ Y.hom` factors through the second
projection in `Over R`, then the restriction of `f.left` to the pullback of
`pullback.snd X.hom Y.hom` along `y : R ⟶ Y.left` factors through the projection to `R`. -/
theorem exists_pullback_snd_comp_eq_of_pullback {R : C} {X Y Z : Over S} (f : X ⊗ Y ⟶ Z)
    (y : R ⟶ Y.left)
    {gR : (Over.pullback (y ≫ Y.hom)).obj Y ⟶ (Over.pullback (y ≫ Y.hom)).obj Z}
    (hgR : Functor.LaxMonoidal.μ (Over.pullback (y ≫ Y.hom)) X Y ≫
      (Over.pullback (y ≫ Y.hom)).map f = snd _ _ ≫ gR) :
    ∃ h : R ⟶ Z.left,
      pullback.fst (pullback.snd X.hom Y.hom) y ≫ f.left =
        pullback.snd (pullback.snd X.hom Y.hom) y ≫ h := by
  let c := pullback.snd X.hom Y.hom
  let s := y ≫ Y.hom
  let F : Over S ⥤ Over R := Over.pullback s
  let wX : Limits.pullback c y ⟶ (F.obj X).left :=
    pullback.lift (pullback.fst c y ≫ pullback.fst X.hom Y.hom) (pullback.snd c y)
      (by rw [Category.assoc, pullback.condition, pullback.condition_assoc])
  let yR : R ⟶ (F.obj Y).left := pullback.lift y (𝟙 R) (by simp [s])
  let φ : Limits.pullback c y ⟶ Limits.pullback (F.obj X).hom (F.obj Y).hom :=
    pullback.lift wX (pullback.snd c y ≫ yR) (by simp [F, wX, yR])
  have hμ : φ ≫ (Functor.LaxMonoidal.μ F X Y).left ≫ pullback.fst (X ⊗ Y).hom s =
      pullback.fst c y := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, μ_pullback_left_fst_fst X Y]
      simp [φ, F, wX]
    · rw [Category.assoc, Category.assoc, μ_pullback_left_fst_snd X Y]
      simp [φ, F, yR, c, pullback.condition]
  have hmap : (F.map f).left ≫ pullback.fst Z.hom s = pullback.fst (X ⊗ Y).hom s ≫ f.left := by
    simp [F]
  refine ⟨yR ≫ gR.left ≫ pullback.fst Z.hom s, ?_⟩
  calc pullback.fst c y ≫ f.left
    _ = φ ≫ (Functor.LaxMonoidal.μ F X Y ≫ F.map f).left ≫ pullback.fst Z.hom s := by
      rw [Over.comp_left, Category.assoc, hmap, ← Category.assoc _ _ f.left, ← Category.assoc φ, hμ]
    _ = pullback.snd c y ≫ yR ≫ gR.left ≫ pullback.fst Z.hom s := by
      rw [hgR, Over.comp_left]
      simp [φ, F, s, Category.assoc]

/-- Base change of group objects along a composite `f ≫ g` is base change along `g` followed by
base change along `f`: the lift of `Over.pullbackComp` to group objects. -/
noncomputable def mapGrpPullbackComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Over.pullback (f ≫ g)).mapGrp ≅ (Over.pullback g).mapGrp ⋙ (Over.pullback f).mapGrp :=
  Functor.mapGrpNatIso (Over.pullbackComp f g) ≪≫ Functor.mapGrpCompIso

/-- The morphism in `Over X` underlying a component of `mapGrpPullbackComp` is the corresponding
component of `Over.pullbackComp`. -/
@[simp]
theorem mapGrpPullbackComp_hom_app_hom_hom {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : Grp (Over Z)) :
    ((mapGrpPullbackComp f g).hom.app G).hom.hom = (Over.pullbackComp f g).hom.app G.X := by
  -- `Functor.mapGrpCompIso` has identity components, which remain composed on the right.
  simp only [mapGrpPullbackComp, Iso.trans_hom, NatTrans.comp_app, Grp.comp', Mon.comp_hom',
    Functor.mapGrpNatIso_hom_app_hom_hom, Functor.mapGrpCompIso_hom_app_hom_hom]
  exact Category.comp_id _

/-- The morphism in `Over X` underlying a component of the inverse of `mapGrpPullbackComp` is the
corresponding component of the inverse of `Over.pullbackComp`. -/
@[simp]
theorem mapGrpPullbackComp_inv_app_hom_hom {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : Grp (Over Z)) :
    ((mapGrpPullbackComp f g).inv.app G).hom.hom = (Over.pullbackComp f g).inv.app G.X := by
  -- `Functor.mapGrpCompIso` has identity components, which remain composed on the left.
  simp only [mapGrpPullbackComp, Iso.trans_inv, NatTrans.comp_app, Grp.comp', Mon.comp_hom',
    Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpNatIso_inv_app_hom_hom]
  exact Category.id_comp _

/-- Homomorphisms of group objects that agree after base change along `g` and then along `f`
agree after base change along `f ≫ g`. -/
theorem mapGrp_map_pullback_comp_eq {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) {G H : Grp (Over Z)}
    {a b : G ⟶ H}
    (h : (Over.pullback f).mapGrp.map ((Over.pullback g).mapGrp.map a) =
      (Over.pullback f).mapGrp.map ((Over.pullback g).mapGrp.map b)) :
    (Over.pullback (f ≫ g)).mapGrp.map a = (Over.pullback (f ≫ g)).mapGrp.map b := by
  rw [← NatIso.naturality_2 (mapGrpPullbackComp f g) a,
    ← NatIso.naturality_2 (mapGrpPullbackComp f g) b, Functor.comp_map, Functor.comp_map, h]

/-- Base change of group objects along `a : Y ⟶ Z` followed by base change along `f : X ⟶ Y` is
base change along any `b : X ⟶ Z` with `f ≫ a = b`. For instance, when `Z` is terminal, this
compares base changes of group objects over `Z` along the unique maps to `Z`. -/
noncomputable def mapGrpPullbackCompOfEq {X Y Z : C} (f : X ⟶ Y) {a : Y ⟶ Z} {b : X ⟶ Z}
    (h : f ≫ a = b) :
    (Over.pullback a).mapGrp ⋙ (Over.pullback f).mapGrp ≅ (Over.pullback b).mapGrp :=
  (mapGrpPullbackComp f a).symm ≪≫ Functor.mapGrpNatIso (eqToIso (by congr 1))

/-- The morphism in `Over X` underlying a component of `mapGrpPullbackCompOfEq` is the
corresponding component of the inverse of `Over.pullbackComp`, followed by the identification of
`Over.pullback (f ≫ a)` with `Over.pullback b`. -/
@[simp]
theorem mapGrpPullbackCompOfEq_hom_app_hom_hom {X Y Z : C} (f : X ⟶ Y) {a : Y ⟶ Z} {b : X ⟶ Z}
    (h : f ≫ a = b) (G : Grp (Over Z)) :
    ((mapGrpPullbackCompOfEq f h).hom.app G).hom.hom =
      (Over.pullbackComp f a).inv.app G.X ≫
        (eqToHom (by subst h; rfl) :
          (Over.pullback (f ≫ a)).obj G.X ⟶ (Over.pullback b).obj G.X) := by
  subst h
  simp only [mapGrpPullbackCompOfEq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Grp.comp', Mon.comp_hom', mapGrpPullbackComp_inv_app_hom_hom,
    Functor.mapGrpNatIso_hom_app_hom_hom, eqToIso.hom, eqToHom_refl, NatTrans.id_app]
  -- Both sides are now `(Over.pullbackComp f a).inv.app G.X ≫ 𝟙 _`, up to the unfolding of
  -- `((Over.pullback (f ≫ a)).mapGrp.obj G).X` to `(Over.pullback (f ≫ a)).obj G.X`.
  rfl

/-- The morphism in `Over X` underlying a component of the inverse of `mapGrpPullbackCompOfEq` is
the identification of `Over.pullback b` with `Over.pullback (f ≫ a)`, followed by the
corresponding component of `Over.pullbackComp`. -/
@[simp]
theorem mapGrpPullbackCompOfEq_inv_app_hom_hom {X Y Z : C} (f : X ⟶ Y) {a : Y ⟶ Z} {b : X ⟶ Z}
    (h : f ≫ a = b) (G : Grp (Over Z)) :
    ((mapGrpPullbackCompOfEq f h).inv.app G).hom.hom =
      (eqToHom (by subst h; rfl) :
          (Over.pullback b).obj G.X ⟶ (Over.pullback (f ≫ a)).obj G.X) ≫
        (Over.pullbackComp f a).hom.app G.X := by
  subst h
  simp only [mapGrpPullbackCompOfEq, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Grp.comp', Mon.comp_hom', mapGrpPullbackComp_hom_app_hom_hom,
    Functor.mapGrpNatIso_inv_app_hom_hom, eqToIso.inv, eqToHom_refl, NatTrans.id_app]
  -- Both sides are now `𝟙 _ ≫ (Over.pullbackComp f a).hom.app G.X`, up to the unfolding of
  -- `((Over.pullback (f ≫ a)).mapGrp.obj G).X` to `(Over.pullback (f ≫ a)).obj G.X`.
  rfl

/-- The morphism in `Over X` underlying a component of `mapGrpPullbackCompOfEq` is the
corresponding component of `Over.pullbackCompIsoOfEq`. -/
theorem mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app
    {X Y Z : C} (f : X ⟶ Y) {a : Y ⟶ Z} {b : X ⟶ Z} (h : f ≫ a = b) (G : Grp (Over Z)) :
    ((mapGrpPullbackCompOfEq f h).hom.app G).hom.hom =
      (Over.pullbackCompIsoOfEq h).hom.app G.X := by
  rw [mapGrpPullbackCompOfEq_hom_app_hom_hom, Over.pullbackCompIsoOfEq_hom_app]

/-- The morphism in `Over X` underlying a component of the inverse of `mapGrpPullbackCompOfEq` is
the corresponding component of the inverse of `Over.pullbackCompIsoOfEq`. -/
theorem mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app
    {X Y Z : C} (f : X ⟶ Y) {a : Y ⟶ Z} {b : X ⟶ Z} (h : f ≫ a = b) (G : Grp (Over Z)) :
    ((mapGrpPullbackCompOfEq f h).inv.app G).hom.hom =
      (Over.pullbackCompIsoOfEq h).inv.app G.X := by
  rw [mapGrpPullbackCompOfEq_inv_app_hom_hom, Over.pullbackCompIsoOfEq_inv_app]

/-- The comparison `Over.pullbackCompIsoOfEq` of an iterated base change of a monoid object with
its direct base change is a homomorphism of monoid objects.

It is stated for the component `Iso.app`, the form in which the comparisons are used. Its priority
is low because using it requires finding a `MonObj M` instance, which when there is none can
exhaust instance search before other instances, such as `CategoryTheory.isMonHom_ofIso`, are
tried. -/
instance (priority := low) isMonHom_pullbackCompIsoOfEq_app_hom {X Y Z : C} {a : X ⟶ Y}
    {b : Y ⟶ Z} {d : X ⟶ Z} (w : a ≫ b = d) (M : Over Z) [MonObj M] :
    IsMonHom (M := (Over.pullback a).obj ((Over.pullback b).obj M))
      ((Over.pullbackCompIsoOfEq w).app M).hom :=
  NatTrans.isMonHom_app (F := Over.pullback b ⋙ Over.pullback a) (G := Over.pullback d) (X := M)
    (hF := Functor.monObjObj (F := Over.pullback a) ((Over.pullback b).obj M))
    (one := η[M]) (mul := μ[M]) _ (by simp) (by simp) (by simp) (by simp)

/-- The comparison `Over.pullbackPullbackIsoOfComm` of an iterated base change of a monoid
object along a commuting square with its base change in the other order is a homomorphism for the
stepwise monoid structures. -/
lemma isMonHom_pullbackPullbackIsoOfComm_app_hom
    {T S T' S' : C} {j : T ⟶ S} {j' : T' ⟶ S'} {g : S' ⟶ S} {g' : T' ⟶ T}
    (w : j' ≫ g = g' ≫ j) (X : Over S) [MonObj X] :
    letI : MonObj ((Over.pullback g).obj X) := Functor.monObjObj (F := Over.pullback g) X
    letI : MonObj ((Over.pullback j).obj X) := Functor.monObjObj (F := Over.pullback j) X
    @IsMonHom (Over T') _ _ ((Over.pullback j').obj ((Over.pullback g).obj X))
      ((Over.pullback g').obj ((Over.pullback j).obj X))
      (Functor.monObjObj (F := Over.pullback j') ((Over.pullback g).obj X))
      (Functor.monObjObj (F := Over.pullback g') ((Over.pullback j).obj X))
      ((Over.pullbackPullbackIsoOfComm w).hom.app X) :=
  let hsrc : MonObj ((Over.pullback j').obj ((Over.pullback g).obj X)) :=
    Functor.monObjObj (F := Over.pullback j') ((Over.pullback g).obj X)
  let hmid : MonObj ((Over.pullback g').obj ((Over.pullback j).obj X)) :=
    Functor.monObjObj (F := Over.pullback g') ((Over.pullback j).obj X)
  NatTrans.isMonHom_app
    (F := Over.pullback g ⋙ Over.pullback j')
    (G := Over.pullback j ⋙ Over.pullback g') (X := X)
    (hF := hsrc) (hG := hmid) (one := η[X]) (mul := μ[X])
    (Over.pullbackPullbackIsoOfComm w).hom (by simp) (by simp) (by simp) (by simp)

namespace Hom

/-- The restriction of the unit point of a monoid object `G` of `Over S` along a morphism
`q : X ⟶ Y` over `S` is the unit point. -/
@[reassoc (attr := simp)]
theorem left_comp_one_left {G : Over S} [MonObj G] {X Y : Over S} (q : X ⟶ Y) :
    q.left ≫ (1 : Y ⟶ G).left = (1 : X ⟶ G).left :=
  congr(($(MonObj.comp_one q)).left)

end Hom

end CategoryTheory.Over

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] [HasPullbacks C] {S : C}

/-- A property of morphisms that is stable under base change and composition holds for the
underlying morphism of a tensor product `a ⊗ₘ b` in `Over S`, the induced morphism of fibre
products over `S`, when it holds for the underlying morphisms of `a` and `b`. -/
theorem tensorHom_left (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] {X Y U V : Over S} {a : X ⟶ Y} {b : U ⟶ V} (ha : P a.left)
    (hb : P b.left) : P (a ⊗ₘ b).left := by
  rw [Over.tensorHom_left]
  exact P.pullbackMap ha hb (Over.w a).symm (Over.w b).symm

end CategoryTheory.MorphismProperty
