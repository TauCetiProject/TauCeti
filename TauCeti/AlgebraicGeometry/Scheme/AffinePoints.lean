/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Morphisms of schemes from their affine points

A scheme `X` is covered by affine schemes `Spec A`, so it is determined by its functor of affine
points `A ↦ (Spec A ⟶ X)`, a Yoneda principle for the dense subcategory of affine schemes. This
file records the forms of this principle used to construct and compare schemes defined by a
universal property on affine schemes, such as the Grassmannian.

* Two morphisms `X ⟶ Y` agreeing on every affine point `Spec A ⟶ X` are equal
  (`AlgebraicGeometry.Scheme.hom_ext_of_forall_spec`).
* A family of maps `(Spec A ⟶ X) → (Spec A ⟶ Y)`, natural in `Spec A`, is composition with a
  unique morphism `X ⟶ Y` (`AlgebraicGeometry.Scheme.homOfAffinePoints`), glued over the affine
  cover of `X`.
* For a scheme `X` over `Spec R`, a family of maps sending the morphisms `Spec A ⟶ X` over `Spec R`
  to morphisms `Spec A ⟶ Y`, natural in the `R`-algebra `A`, is composition with a morphism
  `X ⟶ Y` (`AlgebraicGeometry.Scheme.homOfAffinePointsOver`).
* A commutative square of schemes is a pullback square as soon as it is one on affine points
  (`AlgebraicGeometry.Scheme.isPullback_of_forall_spec`).
* A fan of schemes over any base is a product if it is one on affine points over that base
  (`CategoryTheory.Limits.Fan.isLimitOfAffinePoints`).

The file also gives ring coordinates for affine points whose image lies in an affine open
immersion, and uniqueness of those coordinates for any monomorphic chart.

## Main definitions

* `AlgebraicGeometry.Scheme.homOfAffinePoints F hF`: the morphism `X ⟶ Y` inducing a natural map
  `F` on affine points.
* `AlgebraicGeometry.Scheme.homOfAffinePointsOver p F hF`: the same for a scheme over `Spec R`,
  from a map `F` on its points over `R`-algebras.

## Main results

* `AlgebraicGeometry.Scheme.comp_homOfAffinePoints`: composing an affine point with
  `homOfAffinePoints F hF` applies `F`.
* `AlgebraicGeometry.Scheme.comp_homOfAffinePointsOver`: the same for `homOfAffinePointsOver`.
* `AlgebraicGeometry.Scheme.affinePointOver_induction`,
  `AlgebraicGeometry.Scheme.hom_ext_of_forall_spec_over`: every affine point of a scheme over
  `Spec R` lies over `Spec R` for some `R`-algebra structure, so morphisms out of it are
  determined by its points over `R`-algebras.
* `AlgebraicGeometry.Scheme.isIso_of_forall_spec_over_bijective`: a morphism over `Spec R` that is
  bijective on points with values in every `R`-algebra is an isomorphism.
* `AlgebraicGeometry.Scheme.isPullback_of_forall_spec`: a square is a pullback square if every
  compatible pair of affine points has a unique lift.
* `AlgebraicGeometry.Scheme.isOpenImmersion_and_range_eq_of_forall_spec_existsUnique`: a morphism
  into an open `U` along which the affine points of `U` lift uniquely is an open immersion with
  image `U`.

## References

* A. Krause and T. Nikolaus, *Algebraic Geometry* (lecture notes), Definition 1.8 and Theorem 1.9:
  the functor of points of a scheme as a functor on rings, and its full faithfulness.
* [The Stacks Project, Section 26.15 (01JF)](https://stacks.math.columbia.edu/tag/01JF), for the
  functor of points on all schemes and a representability criterion.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- A point `x : Spec B ⟶ X` whose image lies in the open immersion `inc : Spec R ⟶ X`
is the spectrum of a ring map `R →+* B` followed by `inc`. -/
theorem Hom.exists_specMap_comp_eq_of_range_subset {B R : CommRingCat.{u}}
    (inc : Spec R ⟶ X) [IsOpenImmersion inc] (x : Spec B ⟶ X)
    (hx : Set.range x ⊆ Set.range inc) :
    ∃ f : R →+* B, Spec.map (CommRingCat.ofHom f) ≫ inc = x := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (IsOpenImmersion.lift inc x hx)
  exact ⟨f.hom, by simpa only [CommRingCat.ofHom_hom, hf] using
    IsOpenImmersion.lift_fac inc x hx⟩

/-- Two ring maps `R →+* B` are equal if their spectrum maps agree
after postcomposition with a monomorphism `inc : Spec R ⟶ X`. -/
theorem Hom.eq_of_specMap_comp_eq {B R : CommRingCat.{u}}
    (inc : Spec R ⟶ X) [Mono inc] {f g : R →+* B}
    (h : Spec.map (CommRingCat.ofHom f) ≫ inc = Spec.map (CommRingCat.ofHom g) ≫ inc) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono inc).mp h))

/-- **Morphisms are determined by their affine points.** Two morphisms `X ⟶ Y` which agree after
composition with every morphism `Spec A ⟶ X` are equal. -/
theorem hom_ext_of_forall_spec {f g : X ⟶ Y}
    (h : ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X), a ≫ f = a ≫ g) : f = g :=
  X.affineOpenCover.openCover.hom_ext _ _ fun _ ↦ h _ _

/-- **The morphism inducing a natural map on affine points.** A map `F` sending each morphism
`Spec A ⟶ X` to a morphism `Spec A ⟶ Y`, compatibly with precomposition by morphisms of affine
schemes, is composition with this morphism `X ⟶ Y` (`comp_homOfAffinePoints`). It is glued from
the images under `F` of the members of the affine cover of `X`. -/
noncomputable def homOfAffinePoints
    (F : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (hF : ∀ {A B : CommRingCat.{u}} (φ : Spec B ⟶ Spec A) (a : Spec A ⟶ X),
      F (φ ≫ a) = φ ≫ F a) : X ⟶ Y :=
  have h (i j : X.affineOpenCover.I₀) :
      pullback.fst (X.affineOpenCover.f i) (X.affineOpenCover.f j) ≫ F (X.affineOpenCover.f i) =
        pullback.snd _ _ ≫ F (X.affineOpenCover.f j) :=
    hom_ext_of_forall_spec fun _ c ↦ by
      simp only [← Category.assoc, ← hF]
      simp [pullback.condition]
  X.affineOpenCover.openCover.glueMorphisms (fun i ↦ F (X.affineOpenCover.f i)) h

/-- Composing an affine point `a : Spec A ⟶ X` with `homOfAffinePoints F hF` gives `F a`. -/
@[reassoc (attr := simp)]
theorem comp_homOfAffinePoints
    (F : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ X) → (Spec A ⟶ Y))
    (hF : ∀ {A B : CommRingCat.{u}} (φ : Spec B ⟶ Spec A) (a : Spec A ⟶ X),
      F (φ ≫ a) = φ ≫ F a) {A : CommRingCat.{u}} (a : Spec A ⟶ X) :
    a ≫ homOfAffinePoints F hF = F a := by
  -- on the members of the affine cover of `X`, `homOfAffinePoints F hF` is `F`
  have hι (i : X.affineOpenCover.I₀) :
      X.affineOpenCover.f i ≫ homOfAffinePoints F hF = F (X.affineOpenCover.f i) := by
    rw [homOfAffinePoints]
    exact X.affineOpenCover.openCover.ι_glueMorphisms _ _ i
  -- so the claim holds on the affine points of the pullbacks of these members along `a`
  have key (i : X.affineOpenCover.I₀) {B : CommRingCat.{u}}
      (c : Spec B ⟶ pullback a (X.affineOpenCover.f i)) :
      c ≫ pullback.fst _ _ ≫ a ≫ homOfAffinePoints F hF = c ≫ pullback.fst _ _ ≫ F a := by
    rw [pullback.condition_assoc, hι]
    simp only [← Category.assoc, ← hF]
    simp [pullback.condition]
  -- and these pullbacks cover `Spec A`
  exact Cover.hom_ext (X.affineOpenCover.openCover.pullback₁ a) _ _ fun i ↦
    hom_ext_of_forall_spec fun _ c ↦ key i c

/-- **A pullback square on affine points is a pullback square.** A commutative square of schemes
is a pullback square when every pair of affine points `Spec A ⟶ X`, `Spec A ⟶ Y` with the same
image in `Z` lifts uniquely to `P`. -/
theorem isPullback_of_forall_spec {P Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g)
    (h : ∀ (A : CommRingCat.{u}) (a : Spec A ⟶ X) (b : Spec A ⟶ Y), a ≫ f = b ≫ g →
      ∃! c : Spec A ⟶ P, c ≫ fst = a ∧ c ≫ snd = b) :
    IsPullback fst snd f g := by
  -- the lift of an affine point of the pullback, chosen by `h`
  have h' {A : CommRingCat.{u}} (a : Spec A ⟶ pullback f g) :=
    h A (a ≫ pullback.fst f g) (a ≫ pullback.snd f g) (by simp [pullback.condition])
  let L {A : CommRingCat.{u}} (a : Spec A ⟶ pullback f g) : Spec A ⟶ P := (h' a).exists.choose
  have hL {A : CommRingCat.{u}} (a : Spec A ⟶ pullback f g) :
      L a ≫ fst = a ≫ pullback.fst f g ∧ L a ≫ snd = a ≫ pullback.snd f g :=
    (h' a).exists.choose_spec
  have hL_unique {A : CommRingCat.{u}} (a : Spec A ⟶ pullback f g) (c : Spec A ⟶ P)
      (hc₁ : c ≫ fst = a ≫ pullback.fst f g) (hc₂ : c ≫ snd = a ≫ pullback.snd f g) :
      c = L a :=
    (h' a).unique ⟨hc₁, hc₂⟩ (hL a)
  let inv : pullback f g ⟶ P := homOfAffinePoints L fun φ a ↦
    (hL_unique _ _ (by rw [Category.assoc, (hL a).1, Category.assoc])
      (by rw [Category.assoc, (hL a).2, Category.assoc])).symm
  have hinv {A : CommRingCat.{u}} (a : Spec A ⟶ pullback f g) : a ≫ inv = L a :=
    comp_homOfAffinePoints _ _ a
  let e : P ≅ pullback f g :=
    { hom := pullback.lift fst snd w
      inv := inv
      hom_inv_id := hom_ext_of_forall_spec fun A c ↦ by
        rw [← Category.assoc, hinv, Category.comp_id]
        exact (hL_unique _ c (by simp) (by simp)).symm
      inv_hom_id := hom_ext_of_forall_spec fun A c ↦ by
        rw [← Category.assoc, hinv, Category.comp_id]
        exact pullback.hom_ext (by simp [(hL c).1]) (by simp [(hL c).2]) }
  exact .of_iso_pullback ⟨w⟩ e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- A morphism of schemes inducing a bijection on points with values in every commutative
ring is an isomorphism. -/
theorem isIso_of_forall_spec_bijective (f : X ⟶ Y)
    (h : ∀ A : CommRingCat.{u}, Function.Bijective (fun a : Spec A ⟶ X ↦ a ≫ f)) :
    IsIso f := by
  have hp : IsPullback f f (𝟙 Y) (𝟙 Y) := isPullback_of_forall_spec (by simp) <| by
    intro A a b hab
    simp only [Category.comp_id] at hab
    subst b
    obtain ⟨c, hc⟩ := (h A).surjective a
    exact ⟨c, ⟨hc, hc⟩, fun d hd ↦ (h A).injective (hd.1.trans hc.symm)⟩
  exact hp.isIso_fst_of_isIso

/-- **Open immersions from affine points.** Let `U` be an open of `Y` containing the image of
`f : X ⟶ Y`. If every affine point `Spec A ⟶ Y` landing in `U` lifts uniquely along `f`, then `f`
is an open immersion with image `U`. -/
theorem isOpenImmersion_and_range_eq_of_forall_spec_existsUnique (f : X ⟶ Y) (U : Y.Opens)
    (hU : Set.range f ⊆ U)
    (h : ∀ (A : CommRingCat.{u}) (y : Spec A ⟶ Y), Set.range y ⊆ U →
      ∃! x : Spec A ⟶ X, x ≫ f = y) :
    IsOpenImmersion f ∧ Set.range f = U := by
  -- the morphism `X ⟶ U` through which `f` factors is bijective on affine points
  let g : X ⟶ U := IsOpenImmersion.lift U.ι f (hU.trans U.range_ι.ge)
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsIso g := isIso_of_forall_spec_bijective g fun A ↦ by
    rw [Function.bijective_iff_existsUnique]
    intro y
    obtain ⟨x, hx, hx'⟩ := h A (y ≫ U.ι) (by
      rintro _ ⟨z, rfl⟩
      exact (y z).property)
    refine ⟨x, (cancel_mono U.ι).1 (by rw [Category.assoc, hg, hx]), fun x' hx'' ↦ hx' _ ?_⟩
    rw [← hx'', Category.assoc, hg]
  rw [← hg]
  refine ⟨inferInstance, ?_⟩
  rw [Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_eq_univ, Set.image_univ, U.range_ι]

/-- A fan of schemes over `X` is a product if its projections give a bijection on
points over every `Spec A ⟶ X`. No product is assumed to exist, even for a family
indexed in a larger universe. -/
noncomputable def _root_.CategoryTheory.Limits.Fan.isLimitOfAffinePoints
    {ι : Type*} {D : ι → Over X} (c : Fan D)
    (h : ∀ (A : CommRingCat.{u}) (x : Spec A ⟶ X),
      Function.Bijective (fun a : Over.mk x ⟶ c.pt ↦ fun i ↦ a ≫ c.proj i)) :
    IsLimit c := by
  -- Affine injectivity suffices for uniqueness on any test scheme.
  have ext {T : Over X} (a b : T ⟶ c.pt) (hab : ∀ i, a ≫ c.proj i = b ≫ c.proj i) : a = b := by
    apply Over.OverMorphism.ext
    apply hom_ext_of_forall_spec
    intro A t
    let u : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t
    have e : u ≫ a = u ≫ b := (h A _).injective (funext fun i ↦ by simp only [Category.assoc, hab])
    simpa only [u, Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left e
  have lift (s : Fan D) : ∃ l : s.pt ⟶ c.pt, ∀ i, l ≫ c.proj i = s.proj i := by
    -- Lift each affine point of the competing vertex, with the specified projections.
    choose F hF using fun (A : CommRingCat.{u}) (a : Spec A ⟶ s.pt.left) ↦
      (h A (a ≫ s.pt.hom)).surjective
        (fun i ↦ (Over.homMk a : Over.mk (a ≫ s.pt.hom) ⟶ s.pt) ≫ s.proj i)
    have fac {A} (a : Spec A ⟶ s.pt.left) (i : ι) :
        (F A a).left ≫ (c.proj i).left = a ≫ (s.proj i).left := by
      simpa only [Over.comp_left, Over.homMk_left] using
        congrArg Over.Hom.left (congrFun (hF A a) i)
    -- Uniqueness gives naturality, so the lifts glue by `homOfAffinePoints`.
    have natural {A B : CommRingCat.{u}} (φ : Spec B ⟶ Spec A) (a : Spec A ⟶ s.pt.left) :
        (F B (φ ≫ a)).left = φ ≫ (F A a).left := by
      let u : Over.mk ((φ ≫ a) ≫ s.pt.hom) ⟶ Over.mk (a ≫ s.pt.hom) :=
        Over.homMk φ (Category.assoc _ _ _).symm
      have e : F B (φ ≫ a) = u ≫ F A a := by
        refine ext _ _ fun i ↦ Over.OverMorphism.ext ?_
        simp only [u, Over.comp_left, Over.homMk_left, Category.assoc, fac]
      simpa only [u, Over.comp_left, Over.homMk_left] using congrArg Over.Hom.left e
    refine ⟨Over.homMk (homOfAffinePoints (fun {A} a ↦ (F A a).left) natural) ?_, ?_⟩
    · apply hom_ext_of_forall_spec
      intro A a
      simpa only [comp_homOfAffinePoints_assoc, Over.mk_hom] using Over.w (F A a)
    · refine fun i ↦ Over.OverMorphism.ext (hom_ext_of_forall_spec fun A a ↦ ?_)
      simp only [Over.comp_left, Over.homMk_left, comp_homOfAffinePoints_assoc, fac]
  choose l hl using lift
  exact Fan.IsLimit.mk c l hl fun s m hm ↦ ext m _ fun i ↦ (hm i).trans (hl s i).symm

section Over

variable {R : Type u} [CommRing R] (p : X ⟶ Spec (.of R))

/-- **Induction on affine points of a scheme over `Spec R`.** Every morphism `a : Spec B ⟶ X` lies
over `Spec R` for the algebra structure of `B` over `R` read off from the composite
`Spec B ⟶ X ⟶ Spec R`. So a property of such morphisms holds as soon as it holds for every
morphism `Spec A ⟶ X` over `Spec R`, for every `R`-algebra `A`. -/
@[elab_as_elim]
theorem affinePointOver_induction {motive : ∀ {B : CommRingCat.{u}}, (Spec B ⟶ X) → Prop}
    (over : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → motive a)
    {B : CommRingCat.{u}} (a : Spec B ⟶ X) : motive a := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ p)
  let _ : Algebra R B := φ.hom.toAlgebra
  exact over B a (hφ.symm.trans (by rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]))

/-- **Morphisms are determined by their affine points over `Spec R`.** Two morphisms out of a
scheme `X` over `Spec R` which agree after composition with every morphism `Spec A ⟶ X` over
`Spec R`, for every `R`-algebra `A`, are equal. -/
theorem hom_ext_of_forall_spec_over {f g : X ⟶ Y}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → a ≫ f = a ≫ g) : f = g :=
  hom_ext_of_forall_spec fun _ a ↦ by
    induction a using affinePointOver_induction p with
    | over A a ha => exact h A a ha

/-- **Isomorphisms are detected on points over `R`-algebras.** A morphism `f : X ⟶ Y` over `Spec R`
that is bijective on points with values in every `R`-algebra is an isomorphism. -/
theorem isIso_of_forall_spec_over_bijective
    {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (fun x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X ↦
        x ≫ f)) :
    IsIso f := by
  -- every affine point of `X` or `Y` lies over `Spec R` for some `R`-algebra structure
  suffices IsIso ((Over.forget _).map f) from isIso_of_reflects_iso f (Over.forget _)
  refine isIso_of_forall_spec_bijective f.left fun B ↦ ⟨fun a a' haa' ↦ ?_, fun b ↦ ?_⟩
  · revert a'
    induction a using affinePointOver_induction X.hom with
    | over A a ha =>
      intro a' (haa' : a ≫ f.left = a' ≫ f.left)
      have ha' : a' ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
        rw [← Over.w f, ← Category.assoc, ← haa', Category.assoc, Over.w f, ha]
      exact congrArg Over.Hom.left ((h A).injective (a₁ := Over.homMk a ha)
        (a₂ := Over.homMk a' ha') (Over.OverMorphism.ext haa'))
  · induction b using affinePointOver_induction Y.hom with
    | over A b hb =>
      obtain ⟨x, hx⟩ := (h A).surjective (Over.homMk b hb)
      exact ⟨x.left, congrArg Over.Hom.left hx⟩

/-- The morphism `Spec A ⟶ Y` assigned by `F` to `a : Spec A ⟶ X` over `Spec R`. The algebra
structure on `A` is an explicit argument, so that `homOfAffinePointsOverAux_congr` can compare
different choices. -/
private noncomputable def homOfAffinePointsOverAux
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    (A : Type u) [CommRing A] (_ : Algebra R A) (a : Spec (.of A) ⟶ X)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) : Spec (.of A) ⟶ Y :=
  F A a ha

-- `homOfAffinePointsOverAux` depends on the algebra structure on `A` only through its equality
-- class.
private lemma homOfAffinePointsOverAux_congr
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    (A : Type u) [CommRing A] (i j : Algebra R A) (h : i = j) (a : Spec (.of A) ⟶ X) (ha ha') :
    homOfAffinePointsOverAux p F A i a ha = homOfAffinePointsOverAux p F A j a ha' := by
  subst h
  rfl

/-- The map of affine points underlying `homOfAffinePointsOver`: the algebra structure of `A` over
`R` is read off from the composite `Spec A ⟶ X ⟶ Spec R`. -/
private noncomputable def homOfAffinePointsOverPoint
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    {A : CommRingCat.{u}} (a : Spec A ⟶ X) : Spec A ⟶ Y :=
  letI : Algebra R A := (Spec.preimage (a ≫ p)).hom.toAlgebra
  homOfAffinePointsOverAux p F A ‹_› a <| by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]

private lemma homOfAffinePointsOverPoint_eq
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    {A : Type u} [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    homOfAffinePointsOverPoint p F a = F A a ha := by
  have hφ : (Spec.preimage (a ≫ p)).hom = algebraMap R A := by
    rw [ha, Spec.preimage_map, CommRingCat.hom_ofHom]
  have hi : (Spec.preimage (a ≫ p)).hom.toAlgebra = ‹Algebra R A› := by
    rw [hφ, toAlgebra_algebraMap]
  unfold homOfAffinePointsOverPoint
  rw [homOfAffinePointsOverAux_congr p F A _ _ hi _ _ ha, homOfAffinePointsOverAux]

/-- `homOfAffinePointsOverPoint` is natural in the affine scheme when `F` is natural in the
algebra. -/
private lemma homOfAffinePointsOverPoint_comp
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    (hF : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (f : A →ₐ[R] B) (a : Spec (.of A) ⟶ X) ha hb,
      F B (Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ a) hb =
        Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ F A a ha)
    {B C : CommRingCat.{u}} (ψ : Spec C ⟶ Spec B) (a : Spec B ⟶ X) :
    homOfAffinePointsOverPoint p F (ψ ≫ a) = ψ ≫ homOfAffinePointsOverPoint p F a := by
  -- give `B` and `C` the algebra structures over `R` read off from `a` and `ψ ≫ a`; with them,
  -- `χ` is an `R`-algebra map `χ'`
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ p)
  obtain ⟨χ, rfl⟩ := Spec.map_surjective ψ
  let _ : Algebra R B := φ.hom.toAlgebra
  let _ : Algebra R C := (χ.hom.comp φ.hom).toAlgebra
  let χ' : B →ₐ[R] C := { χ.hom with commutes' := fun _ ↦ rfl }
  -- `χ'` has underlying ring map `χ`
  have hχ : CommRingCat.ofHom (χ' : B →+* C) = χ := CommRingCat.ofHom_hom χ
  have ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  have hb : (Spec.map (CommRingCat.ofHom (χ' : B →+* C)) ≫ a) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    simp only [hχ, Category.assoc, ha, ← Spec.map_comp, RingHom.algebraMap_toAlgebra,
      CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]
  rw [← hχ, homOfAffinePointsOverPoint_eq p F _ hb, homOfAffinePointsOverPoint_eq p F _ ha]
  exact hF B C χ' a ha hb

/-- **A morphism out of a scheme over `Spec R` from its points over `R`-algebras.** A map `F`
sending each morphism `a : Spec A ⟶ X` over `Spec R`, for an `R`-algebra `A`, to a morphism
`Spec A ⟶ Y`, compatibly with base change along `R`-algebra maps, is composition with this
morphism `X ⟶ Y` (`comp_homOfAffinePointsOver`). -/
noncomputable def homOfAffinePointsOver
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    (hF : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (f : A →ₐ[R] B) (a : Spec (.of A) ⟶ X) ha hb,
      F B (Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ a) hb =
        Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ F A a ha) : X ⟶ Y :=
  homOfAffinePoints (homOfAffinePointsOverPoint p F) (homOfAffinePointsOverPoint_comp p F hF)

/-- Composing a point `a : Spec A ⟶ X` over `Spec R` with `homOfAffinePointsOver p F hF` gives
`F A a ha`. -/
@[reassoc]
theorem comp_homOfAffinePointsOver
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X),
      a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) → (Spec (.of A) ⟶ Y))
    (hF : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (f : A →ₐ[R] B) (a : Spec (.of A) ⟶ X) ha hb,
      F B (Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ a) hb =
        Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ F A a ha)
    {A : Type u} [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ X)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    a ≫ homOfAffinePointsOver p F hF = F A a ha :=
  (comp_homOfAffinePoints _ _ a).trans (homOfAffinePointsOverPoint_eq p F a ha)

end Over

end AlgebraicGeometry.Scheme
