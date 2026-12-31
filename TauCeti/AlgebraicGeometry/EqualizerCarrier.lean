/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Comma.Over.LeftPullback

/-!
# Underlying points of equalizers of schemes over a base

Let `a b : Y ⟶ W` be morphisms of schemes over a base `S`, and let `y : Z ⟶ Y` be another
morphism over `S`. The equalizer of `y ≫ a` and `y ≫ b` is the inverse image along `y` of the
equalizer of `a` and `b`. This file records the consequence for underlying points: a point of `Z`
lies in the image of the equalizer of `y ≫ a` and `y ≫ b` exactly when its image under `y` lies in
the image of the equalizer of `a` and `b`. It is the tool for describing the points with values
in a scheme `Z` that avoid a locus cut out by equalizers, such as the locus where a point of a
group scheme meets the identity section.

For two sections `Q` and `R` of a scheme `X` over `S`, the image of their equalizer is the set of
points of `S` at which `Q` and `R` take the same value: a section induces an isomorphism on
residue fields, so two sections that agree at a point agree on its residue field. Over a field
`K`, the base `Spec K` has a single point, so two `K`-points have empty equalizer exactly when
they differ.

## Main results

* `TauCeti.AlgebraicGeometry.range_equalizer_ι_left_comp`: the image of the equalizer of
  `y ≫ a` and `y ≫ b` is the preimage under `y` of the image of the equalizer of `a` and `b`.
* `TauCeti.AlgebraicGeometry.comp_left_eq_iff_range_subset_equalizer`: when the equalizer is
  open, two morphisms agree after precomposition exactly when the image of the test morphism
  lies in the equalizer.
* `TauCeti.AlgebraicGeometry.exists_opens_ι_comp_left_eq`: if the equalizer of `a` and `b` is open,
  they agree on a neighbourhood of each of its points.
* `TauCeti.AlgebraicGeometry.surjective_fiberSubsetOpen_equalizer_ι_comp_snd`: for a universally
  closed and universally injective morphism `B ⟶ S`, such as a closed immersion, and a surjective
  morphism `X ⟶ S`, the locus in `X ×_S T` where a surjection `X ×_S B ⟶ P` and a morphism
  `T ×_S B ⟶ P` agree over `B` surjects onto `T`, if the locus in `X ×_S T ×_S B` where the two
  agree is open. This holds for example if `P` is unramified and locally of finite type over `B`.
* `TauCeti.AlgebraicGeometry.isEmpty_equalizer_comp_iff`: the equalizer of `y ≫ a` and `y ≫ b`
  is empty exactly when the image of `y` misses the equalizer of `a` and `b`.
* `TauCeti.AlgebraicGeometry.isEmpty_equalizer_iff_of_isPullback`: viewing points of a base
  change as points of the original scheme preserves and reflects emptiness of their equalizer.
* `TauCeti.AlgebraicGeometry.range_equalizer_ι_left_of_left_eq_hom_comp`: the image of the
  equalizer of a point and the point given by a section is the set where they agree.
* `TauCeti.AlgebraicGeometry.range_equalizer_ι_left_of_section`: the image of the equalizer of
  two sections is the set of points of the base at which they agree.
* `TauCeti.AlgebraicGeometry.isEmpty_equalizer_iff_forall_ne`: two sections have empty equalizer
  exactly when they agree at no point of the base.
* `TauCeti.AlgebraicGeometry.isEmpty_equalizer_iff_ne`: over a field, two points of a scheme
  have empty equalizer exactly when they are distinct.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {Z Y W : Over S}

/-- The equalizer of `a` and `b` is empty exactly when that of `a'` and `b'` is, for `a = a'` and
`b = b'`. The instance argument of `equalizer` depends on the two morphisms, so `rw` cannot
replace them in place inside `IsEmpty (equalizer a b).left`; this lemma does. -/
theorem isEmpty_equalizer_congr {a a' b b' : Y ⟶ W} (ha : a = a') (hb : b = b') :
    IsEmpty (equalizer a b).left ↔ IsEmpty (equalizer a' b').left := by
  subst ha hb
  rfl

/-- **Points of the equalizer of two composites.** For morphisms `a b : Y ⟶ W` and `y : Z ⟶ Y` of
schemes over `S`, a point of `Z` lies in the image of the equalizer of `y ≫ a` and `y ≫ b` exactly
when its image under `y` lies in the image of the equalizer of `a` and `b`. -/
theorem range_equalizer_ι_left_comp (y : Z ⟶ Y) (a b : Y ⟶ W) :
    Set.range (equalizer.ι (y ≫ a) (y ≫ b)).left =
      y.left ⁻¹' Set.range (equalizer.ι a b).left := by
  ext t
  constructor
  · rintro ⟨w, rfl⟩
    -- the equalizer of `y ≫ a` and `y ≫ b` maps to the equalizer of `a` and `b` over `y`
    let k := equalizer.lift (equalizer.ι (y ≫ a) (y ≫ b) ≫ y) (by
      simpa using equalizer.condition (y ≫ a) (y ≫ b))
    refine ⟨k.left w, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι, Over.comp_left,
      Scheme.Hom.comp_apply]
  · rintro ⟨z, hz⟩
    -- the fibre product of `y` and the equalizer of `a` and `b` maps to the equalizer of `y ≫ a`
    -- and `y ≫ b`, and it has a point over `t`
    obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback t z hz.symm
    let V : Over S := Over.mk (pullback.fst y.left (equalizer.ι a b).left ≫ Z.hom)
    let v : V ⟶ Z := Over.homMk (pullback.fst y.left (equalizer.ι a b).left)
    have hv : v ≫ y ≫ a = v ≫ y ≫ b := by
      ext1
      have h := congrArg CommaMorphism.left (equalizer.condition a b)
      simp only [Over.comp_left] at h
      simp only [v, Over.comp_left, Over.homMk_left]
      rw [reassoc_of% pullback.condition, h, ← reassoc_of% pullback.condition]
    refine ⟨(equalizer.lift v hv).left p, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]
    exact hp

/-- If the equalizer of two morphisms over `S` is open, they agree after precomposition
exactly when the image of the test morphism lies in the equalizer. -/
theorem comp_left_eq_iff_range_subset_equalizer {X : Over S}
    (f g : X ⟶ Y) [IsOpenImmersion (equalizer.ι f g).left] {T : Scheme.{u}} (t : T ⟶ X.left) :
    t ≫ f.left = t ≫ g.left ↔ Set.range t ⊆ Set.range (equalizer.ι f g).left := by
  constructor
  · intro h
    let a : Over.mk (t ≫ X.hom) ⟶ X := Over.homMk t
    have ha : a ≫ f = a ≫ g := Over.OverMorphism.ext h
    have hl := congrArg Over.Hom.left (equalizer.lift_ι a ha)
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨(equalizer.lift a ha).left y, congr($hl y)⟩
  · intro h
    have he := congrArg Over.Hom.left (equalizer.condition f g)
    simp only [Over.comp_left] at he
    rw [← IsOpenImmersion.lift_fac (equalizer.ι f g).left t h, Category.assoc,
      Category.assoc, he]

/-- **Morphisms with open equalizer agree near each point of it.** Let `a b : Y ⟶ W` be morphisms of
schemes over `S` whose equalizer is an open subscheme of `Y`, for instance because `W` is unramified
and locally of finite type over `S`. Every point of the image of the equalizer has an open
neighbourhood on which `a` and `b` agree. -/
theorem exists_opens_ι_comp_left_eq (a b : Y ⟶ W) [IsOpenImmersion (equalizer.ι a b).left]
    {y : Y.left} (hy : y ∈ Set.range (equalizer.ι a b).left) :
    ∃ U : Y.left.Opens, y ∈ U ∧ U.ι ≫ a.left = U.ι ≫ b.left := by
  refine ⟨(equalizer.ι a b).left.opensRange, hy, ?_⟩
  rw [← cancel_epi (equalizer.ι a b).left.isoOpensRange.hom]
  simpa using congrArg (·.left) (equalizer.condition a b)

/-- **The locus where two points agree over `B` surjects onto `T`.** Let `i : B ⟶ S` be universally
closed and universally injective, for instance a closed immersion. Let `X ⟶ S` be surjective,
`q : X ×_S B ⟶ P` a surjective morphism over `B` and `ξ : T ×_S B ⟶ P` any morphism over `B`.
Suppose that the locus in `X ×_S T ×_S B` where `q` and `ξ` agree is open, for instance because `P`
is unramified and locally of finite type over `B`. The points of `X ×_S T` all of whose preimages in
`X ×_S T ×_S B` lie in this locus form an open subscheme, and it surjects onto `T`. -/
theorem surjective_fiberSubsetOpen_equalizer_ι_comp_snd {B : Scheme.{u}} (i : B ⟶ S)
    [UniversallyClosed i] [UniversallyInjective i] {X T : Over S} [Surjective X.hom] {P : Over B}
    (q : (Over.pullback i).obj X ⟶ P) [Surjective q.left] (ξ : (Over.pullback i).obj T ⟶ P)
    [IsOpenImmersion (equalizer.ι ((Over.pullback i).map (fst X T) ≫ q)
      ((Over.pullback i).map (snd X T) ≫ ξ)).left] :
    Surjective (((pullback.fst (X ⊗ T).hom i).fiberSubsetOpen
      (equalizer.ι ((Over.pullback i).map (fst X T) ≫ q)
        ((Over.pullback i).map (snd X T) ≫ ξ)).left.opensRange).ι ≫ (snd X T).left) := by
  let F := Over.pullback i
  suffices h : ∀ t, ∃ w ∈ (pullback.fst (X ⊗ T).hom i).fiberSubsetOpen
      (equalizer.ι (F.map (fst X T) ≫ q) (F.map (snd X T) ≫ ξ)).left.opensRange,
      (snd X T).left w = t from
    ⟨fun t ↦ let ⟨w, hw, h⟩ := h t; ⟨⟨w, hw⟩, h⟩⟩
  intro t
  have hw := (Over.isPullback_pullback_map_left i (snd X T)).w
  have hinj : UniversallyInjective (pullback.fst (X ⊗ T).hom i) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (X ⊗ T).hom i).flip ‹_›
  by_cases ht : t ∈ Set.range (pullback.fst T.hom i)
  · -- Over a point `z` of `T ×_S B`, choose a point `e` of the fibre product of `q` and `ξ`.
    obtain ⟨z, rfl⟩ := ht
    obtain ⟨e, rfl⟩ := (MorphismProperty.leftPullbackSnd_left (P := @Surjective) q ξ ‹_›).surj z
    let m : Over.leftPullback q ξ ⟶ F.obj (X ⊗ T) :=
      lift (Over.leftPullbackFst q ξ) (Over.leftPullbackSnd q ξ) ≫ Functor.LaxMonoidal.μ F X T
    have hm₁ : m ≫ F.map (fst X T) = Over.leftPullbackFst q ξ := by
      rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst]
    have hm₂ : m ≫ F.map (snd X T) = Over.leftPullbackSnd q ξ := by
      rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd]
    have hm : m ≫ F.map (fst X T) ≫ q = m ≫ F.map (snd X T) ≫ ξ := by
      rw [reassoc_of% hm₁, reassoc_of% hm₂, Over.leftPullback_condition]
    refine ⟨pullback.fst (X ⊗ T).hom i (m.left e), ?_, ?_⟩
    · rw [Scheme.Hom.mem_fiberSubsetOpen]
      intro z hz
      rw [(pullback.fst (X ⊗ T).hom i).injective hz]
      exact ⟨(equalizer.lift m hm).left e, by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]⟩
    · rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply m.left,
        ← Over.comp_left, hm₂]
  · -- Away from `B`, any point of `X ×_S T` over `t` will do.
    obtain ⟨w, rfl⟩ := (pullback.snd X.hom T.hom).surjective t
    refine ⟨w, (Scheme.Hom.mem_fiberSubsetOpen _ _ _).2 fun z hz ↦ (ht ?_).elim, by
      rw [Over.snd_left]⟩
    refine ⟨(F.map (snd X T)).left z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply, hz, Over.snd_left]

/-- **Emptiness of the equalizer of two composites.** For morphisms `a b : Y ⟶ W` and
`y : Z ⟶ Y` of schemes over `S`, the equalizer of `y ≫ a` and `y ≫ b` is empty exactly when no
point of `Z` is mapped by `y` into the equalizer of `a` and `b`. -/
theorem isEmpty_equalizer_comp_iff (y : Z ⟶ Y) (a b : Y ⟶ W) :
    IsEmpty (equalizer (y ≫ a) (y ≫ b)).left ↔
      Disjoint (Set.range y.left) (Set.range (equalizer.ι a b).left) := by
  rw [← Set.range_eq_empty_iff, range_equalizer_ι_left_comp, Set.preimage_eq_empty_iff,
    disjoint_comm]

/-- Changing the base of a pullback does not change whether the equalizer of two points
is empty. Here `a` and `b` are the images of `x` and `y` under the pullback projection; their
base map `f'` is then automatically `Z.hom ≫ f`. -/
theorem isEmpty_equalizer_iff_of_isPullback {S' : Scheme.{u}} {X : Over S} {X' Z : Over S'}
    {f : S' ⟶ S} {g : X'.left ⟶ X.left} (hg : IsPullback g X'.hom X.hom f)
    {f' : Z.left ⟶ S} (x y : Z ⟶ X') (a b : Over.mk f' ⟶ X)
    (hx : x.left ≫ g = a.left) (hy : y.left ≫ g = b.left) :
    IsEmpty (equalizer x y).left ↔ IsEmpty (equalizer a b).left := by
  have e : Z.hom ≫ f = f' := by
    have h₁ := Over.w a
    have h₂ := Over.w x
    simp only [Over.mk_hom] at h₁
    rw [← h₁, ← hx, Category.assoc, hg.w, ← Category.assoc, h₂]
  subst f'
  constructor
  · intro h
    let ι := equalizer.ι a b
    let V : Over S' := Over.mk (ι.left ≫ Z.hom)
    let v : V ⟶ Z := Over.homMk ι.left
    have hv : v ≫ x = v ≫ y := by
      ext1
      apply hg.hom_ext
      · have hc := congrArg CommaMorphism.left (equalizer.condition a b)
        simpa only [v, Over.comp_left, Over.homMk_left, Category.assoc, hx, hy] using hc
      · simp
    exact Function.isEmpty (equalizer.lift v hv).left
  · intro h
    let ι := equalizer.ι x y
    let V : Over S := Over.mk (ι.left ≫ Z.hom ≫ f)
    let v : V ⟶ Over.mk (Z.hom ≫ f) := Over.homMk ι.left (by simp [V])
    have hv : v ≫ a = v ≫ b := by
      ext1
      have hc := congrArg (fun k ↦ k.left ≫ g) (equalizer.condition x y)
      simpa only [v, Over.comp_left, Over.homMk_left, Category.assoc, hx, hy] using hc
    exact Function.isEmpty (equalizer.lift v hv).left

/-- **Where a point meets a section.** Let `x` and `y` be points of a scheme `X` over `S` with
values in `Z`, where `y` is the point `Z ⟶ S ⟶ X` given by a section `R` of `X`. The image of the
equalizer of `x` and `y` is the set of points of `Z` at which `x` takes the value of `R`: a section
induces an isomorphism on residue fields, so `x` and `R` agreeing at a point agree on its residue
field. -/
theorem range_equalizer_ι_left_of_left_eq_hom_comp {X : Over S} (x y : Z ⟶ X)
    (R : 𝟙_ (Over S) ⟶ X) (hy : y.left = Z.hom ≫ R.left) :
    Set.range (equalizer.ι x y).left = {z | x.left z = R.left (Z.hom z)} := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    have h := congrArg (fun k ↦ k.left w) (equalizer.condition x y)
    simp only [Over.comp_left, Scheme.Hom.comp_apply, hy] at h
    exact h
  · -- every field-valued point `t` of `Z` at `z` factors through the equalizer
    have hR : R.left ≫ X.hom = 𝟙 S := by simp
    have key {K : Type u} [Field K] (t : Spec (.of K) ⟶ Z.left) (p : Spec (.of K)) (hp : t p = z) :
        z ∈ Set.range (equalizer.ι x y).left := by
      have ht : t ≫ x.left = t ≫ y.left := by
        have h := (eq_comp_comp_iff_of_section hR (t ≫ x.left) p).mpr (by
          rw [Scheme.Hom.comp_apply, hp, hz, section_apply hR])
        rw [h, hy]
        simp
      let v : Over.mk (t ≫ Z.hom) ⟶ Z := Over.homMk t
      have hv : v ≫ x = v ≫ y := by
        ext1
        simpa [v] using ht
      refine ⟨(equalizer.lift v hv).left p, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, equalizer.lift_ι]
      exact hp
    obtain ⟨p⟩ : Nonempty (Spec (Z.left.residueField z)) := inferInstance
    exact key (Z.left.fromSpecResidueField z) p (Scheme.fromSpecResidueField_apply z p)

/-- **Where two sections agree.** For sections `Q` and `R` of a scheme `X` over `S`, the image of
their equalizer is the set of points of `S` at which `Q` and `R` take the same value. -/
theorem range_equalizer_ι_left_of_section {X : Over S} (Q R : 𝟙_ (Over S) ⟶ X) :
    Set.range (equalizer.ι Q R).left = {s | Q.left s = R.left s} := by
  simpa using range_equalizer_ι_left_of_left_eq_hom_comp Q R R (by simp)

/-- Two sections `Q` and `R` of a scheme `X` over `S` have empty equalizer exactly when they agree
at no point of `S`. -/
theorem isEmpty_equalizer_iff_forall_ne {X : Over S} (Q R : 𝟙_ (Over S) ⟶ X) :
    IsEmpty (equalizer Q R).left ↔ ∀ s, Q.left s ≠ R.left s := by
  rw [← Set.range_eq_empty_iff, range_equalizer_ι_left_of_section, Set.eq_empty_iff_forall_notMem]
  rfl

/-- **Equalizers of points over a field.** Over a field `K`, two `K`-points of a scheme over
`Spec K` have empty equalizer exactly when they are distinct: `Spec K` has a single point, and
two sections agreeing there are equal. -/
theorem isEmpty_equalizer_iff_ne {K : Type u} [Field K] {X : Over (Spec (.of K))}
    (P Q : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    IsEmpty (equalizer P Q).left ↔ P ≠ Q := by
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [isEmpty_equalizer_iff_forall_ne]
  exact ⟨fun h hPQ ↦ h s (by rw [hPQ]), fun hPQ t ht ↦
    hPQ ((left_apply_eq_iff_eq _ _ _).mp ht)⟩

end TauCeti.AlgebraicGeometry
