/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.CategoryTheory.EquivalenceRelation

/-!
# Open covers of schemes

A set `s` generating the unit ideal of a commutative ring `R` gives Mathlib's affine open cover
`AlgebraicGeometry.Scheme.affineOpenCoverOfSpanRangeEqTop` of `Spec R` by the basic opens
`Spec R[1/a]`, `a ∈ s`. This file records the resulting extensionality principle for morphisms out
of `Spec R`, stated with the localization maps `R → R[1/a]`. For a morphism from `Spec R`
to any scheme, the elements whose basic opens map into affine opens generate the unit ideal.

A morphism into a binary coproduct `A ⨿ B` factors through `A` or through `B` on the members of an
open cover of its source. Lifts along a jointly monic pair glue along an open cover. Morphisms of
`S`-schemes, and of their base changes, are determined by their restrictions to an open cover of
`S`.
Morphisms out of a scheme are determined by their restrictions to the spectra of the members of
a cover by affine opens. A set of points of a scheme is open if its inverse images in the members
of a cover by open maps are, and for open covers the same holds for closed sets.

## Main results

* `TauCeti.AlgebraicGeometry.Spec.hom_ext_of_span_eq_top`: two morphisms `Spec R ⟶ X` which agree
  after composing with every `Spec R[1/a] ⟶ Spec R`, `a ∈ s`, are equal.
* `TauCeti.AlgebraicGeometry.Spec.opensRange_sup_opensRange_eq_top_of_isCoprime`: `Spec R[1/a]` and
  `Spec R[1/b]` cover `Spec R` when `a` and `b` are coprime.
* `AlgebraicGeometry.Scheme.Hom.span_basicOpen_range_subset_affine_eq_top`: the basic opens
  whose images under a morphism from `Spec R` lie in affine opens cover `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.exists_openCover_coprod`: a morphism `T ⟶ A ⨿ B` factors
  through `A` or through `B` on each member of an open cover of `T`.
* `AlgebraicGeometry.Scheme.Cover.isPullback_pullbackHom`: each member of the pullback cover
  forms a cartesian square with the corresponding member of the original cover.
* `AlgebraicGeometry.Scheme.Cover.isOpen_iff_of_isOpenMap`: being open is tested on the members of
  a cover whose morphisms are open maps.
* `AlgebraicGeometry.Scheme.OpenCover.isOpen_iff` and
  `AlgebraicGeometry.Scheme.OpenCover.isClosed_iff`: being open or closed is tested on the members
  of an open cover.
* `AlgebraicGeometry.Scheme.OpenCover.exists_lift_of_jointlyMono₂`: for a jointly monic pair
  `t, s : R ⟶ U`, a pair of morphisms `T ⟶ U` lifts to `R` once it lifts on an open cover of `T`.
* `AlgebraicGeometry.Scheme.OpenCover.pullback₁_f_eq_counit_app_left`: the inclusions of the
  pulled-back open cover `𝒰.pullback₁ Y.hom` are the counit components `Y ×_S 𝒰.X i ⟶ Y`.
* `AlgebraicGeometry.Scheme.OpenCover.hom_ext_of_counit`: two `S`-morphisms out of an `S`-scheme
  `Y` agree once they agree on the restrictions `Y ×_S 𝒰.X i ⟶ Y` to an open cover `𝒰` of `S`.
* `AlgebraicGeometry.Scheme.OpenCover.pullback_hom_ext_of_counit`: the same for morphisms out of
  a base change `Y ×_S η`, tested on the base changes of the restrictions of `Y`.
* `AlgebraicGeometry.Scheme.openCoverOfIsOpenCover_fst_comp_eq_snd_comp`: morphisms out of the
  members `U i` of a cover by opens satisfy the gluing condition of `Scheme.Cover.glueMorphisms`
  once they agree on the intersections `U i ⊓ U j`.
* `AlgebraicGeometry.Scheme.hom_ext_of_isOpenCover_fromSpec`: morphisms out of a scheme `Y` agree
  once they agree on `Spec Γ(Y, U i)` for a family of affine opens `U i` covering `Y`.
* `AlgebraicGeometry.Scheme.hom_ext_of_fromSpec`: morphisms out of a scheme `Y` agree once they
  agree on `Spec Γ(Y, U)` for every affine open `U` of `Y`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe v u

namespace AlgebraicGeometry.Scheme.Hom

/-- The elements whose basic opens map into affine opens generate the unit ideal. Thus they
give a cover via `Scheme.affineOpenCoverOfSpanRangeEqTop` subordinate to affine opens of the
target. -/
theorem span_basicOpen_range_subset_affine_eq_top {A : Type u} [CommRing A]
    {X : Scheme.{u}} (g : Spec (.of A) ⟶ X) :
    Ideal.span {a : A | ∃ U : X.Opens, IsAffineOpen U ∧
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g) ⊆ U} =
      ⊤ := by
  by_contra hs
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hs
  let p : Spec (.of A) := ⟨m, hm.isPrime⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (g p)) isOpen_univ
  -- A basic open around `p` which the morphism `g` maps into `U`.
  obtain ⟨_, ⟨a, rfl⟩, hpa, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := p) (u := g ⁻¹' U) hpU (U.is_open'.preimage g.continuous)
  have has : a ∈ {a : A | ∃ U : X.Opens, IsAffineOpen U ∧
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g) ⊆ U} := by
    refine ⟨U, hU, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hsub
      ((PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).le ⟨q, rfl⟩)
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hpa (hsm (Ideal.subset_span has))

/-- Every morphism `r : T ⟶ A ⨿ B` restricts, on the members of an open cover of `T`, to a
morphism through `A` or through `B`. -/
theorem exists_openCover_coprod {T A B : Scheme.{u}} (r : T ⟶ A ⨿ B) :
    ∃ 𝒰 : T.OpenCover.{u}, ∀ i, (∃ a, 𝒰.f i ≫ r = a ≫ coprod.inl) ∨
      ∃ b, 𝒰.f i ≫ r = b ≫ coprod.inr :=
  ⟨(coprodOpenCover.{u, u} A B).pullback₁ r, fun i ↦ by
    rcases i with ⟨⟩ | ⟨⟩
    · exact .inl ⟨pullback.snd _ _, pullback.condition⟩
    · exact .inr ⟨pullback.snd _ _, pullback.condition⟩⟩

end AlgebraicGeometry.Scheme.Hom

/-- Each member of the pullback of a cover along `f` is the fibre product along `f` of
the corresponding member of the original cover. -/
theorem AlgebraicGeometry.Scheme.Cover.isPullback_pullbackHom {X Y : Scheme.{u}}
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [IsJointlySurjectivePreserving P] (𝒰 : X.Cover.{v} (precoverage P)) (f : Y ⟶ X)
    (i : 𝒰.I₀) :
    IsPullback ((𝒰.pullback₁ f).f i) (𝒰.pullbackHom f i) f (𝒰.f i) := by
  -- The first projection is a component of the underlying hypercover, while the
  -- second is the scheme cover's map back to the original member.
  dsimp only [Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
    PreZeroHypercover.pullback₁_f, Scheme.Cover.pullbackHom]
  exact IsPullback.of_hasPullback _ _

/-- A set of points of a scheme is open exactly when its inverse images in the members of a cover
are, if the morphisms of the cover are open maps. -/
theorem AlgebraicGeometry.Scheme.Cover.isOpen_iff_of_isOpenMap {X : Scheme.{u}}
    {P : MorphismProperty Scheme.{u}} (𝒰 : X.Cover.{v} (precoverage P))
    (h : ∀ i, IsOpenMap (𝒰.f i)) {s : Set X} : IsOpen s ↔ ∀ i, IsOpen (𝒰.f i ⁻¹' s) := by
  refine ⟨fun hs i ↦ hs.preimage (𝒰.f i).continuous,
    fun hs ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact ⟨_, Set.image_preimage_subset (𝒰.f i) s, h i _ (hs i), y, hx, rfl⟩

namespace AlgebraicGeometry.Scheme.OpenCover

/-- A target-local property holds if it holds on explicit pullback models over a cover. -/
theorem of_forall_isPullback {X Y : Scheme.{u}} (𝒰 : Y.OpenCover.{v}) {f : X ⟶ Y}
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, ∃ (Z : Scheme.{u}) (a : Z ⟶ X) (b : Z ⟶ 𝒰.X i),
      IsPullback a b f (𝒰.f i) ∧ P b) : P f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) 𝒰]
  intro i
  obtain ⟨Z, a, b, H, hb⟩ := h i
  simp only [Scheme.Cover.pullbackHom]
  apply (MorphismProperty.cancel_left_of_respectsIso (P := P) H.isoPullback.hom _).mp
  exact H.isoPullback_hom_snd.symm ▸ hb

/-- A set of points of a scheme is open exactly when its inverse images in the members of an open
cover are. -/
theorem isOpen_iff {X : Scheme.{u}} (𝒰 : X.OpenCover.{v}) {s : Set X} :
    IsOpen s ↔ ∀ i, IsOpen (𝒰.f i ⁻¹' s) :=
  𝒰.isOpen_iff_of_isOpenMap fun i ↦ (𝒰.f i).isOpenEmbedding.isOpenMap

/-- A set of points of a scheme is closed exactly when its inverse images in the members of an open
cover are. -/
theorem isClosed_iff {X : Scheme.{u}} (𝒰 : X.OpenCover.{v}) {s : Set X} :
    IsClosed s ↔ ∀ i, IsClosed (𝒰.f i ⁻¹' s) := by
  simp only [← isOpen_compl_iff, 𝒰.isOpen_iff, Set.preimage_compl]

/-- For a jointly monic pair `t, s : R ⟶ U`, the pair `(a, c)` of morphisms `T ⟶ U` lifts to `R`
as soon as it does on the members of an open cover of `T`. -/
theorem exists_lift_of_jointlyMono₂ {T R U : Scheme.{u}} {t s : R ⟶ U} [JointlyMono₂ t s]
    {a c : T ⟶ U} (𝒰 : T.OpenCover.{u})
    (h : ∀ i, ∃ r : 𝒰.X i ⟶ R, r ≫ t = 𝒰.f i ≫ a ∧ r ≫ s = 𝒰.f i ≫ c) :
    ∃ r : T ⟶ R, r ≫ t = a ∧ r ≫ s = c := by
  choose r ht hs using h
  have hr : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ r i = pullback.snd _ _ ≫ r j := fun i j ↦
    JointlyMono₂.right_cancellation (p₁ := t) (p₂ := s) _ _
      (by simp [ht, pullback.condition_assoc])
      (by simp [hs, pullback.condition_assoc])
  exact ⟨𝒰.glueMorphisms r hr, 𝒰.hom_ext _ _ fun i ↦ by simp [ht],
    𝒰.hom_ext _ _ fun i ↦ by simp [hs]⟩

/-- The `i`-th inclusion `Y ×_S 𝒰.X i ⟶ Y` of the open cover of an `S`-scheme `Y` pulled back from
an open cover `𝒰` of `S` is the underlying morphism of the counit of
`Over.map (𝒰.f i) ⊣ Over.pullback (𝒰.f i)` at `Y`. -/
theorem pullback₁_f_eq_counit_app_left {S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) (Y : Over S)
    (i : 𝒰.I₀) :
    (𝒰.pullback₁ Y.hom).f i = ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y).left :=
  rfl

/-- Two `S`-morphisms out of an `S`-scheme `Y` agree once they agree on the restrictions
`Y ×_S 𝒰.X i ⟶ Y` of `Y` to the members of an open cover `𝒰` of `S`. -/
theorem hom_ext_of_counit {S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) {Y T : Over S} {f₁ f₂ : Y ⟶ T}
    (h : ∀ i, (Over.mapPullbackAdj (𝒰.f i)).counit.app Y ≫ f₁ =
      (Over.mapPullbackAdj (𝒰.f i)).counit.app Y ≫ f₂) : f₁ = f₂ := by
  ext1
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ Y.hom) _ _ fun (i : 𝒰.I₀) ↦ ?_
  rw [pullback₁_f_eq_counit_app_left]
  exact congr($(h i).left)

/-- Two `η`-morphisms out of the base change `Y ×_S η` of an `S`-scheme `Y` along `j : η ⟶ S`
agree once they agree on the base changes along `j` of the restrictions of `Y` to the members of
an open cover `𝒰` of `S`. -/
theorem pullback_hom_ext_of_counit {η S : Scheme.{u}} (𝒰 : S.OpenCover.{v}) (j : η ⟶ S)
    {Y : Over S} {T : Over η} {φ₁ φ₂ : (Over.pullback j).obj Y ⟶ T}
    (h : ∀ i, (Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y) ≫ φ₁ =
      (Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y) ≫ φ₂) : φ₁ = φ₂ := by
  ext1
  refine Scheme.Cover.hom_ext ((𝒰.pullback₁ Y.hom).pullback₁ (pullback.fst Y.hom j)) _ _
    fun (i : 𝒰.I₀) ↦ ?_
  -- As in `hom_ext_of_counit`, the `i`-th member of the doubly pulled back cover is restated by
  -- its definition, since rewriting the cover would also change the type of the index `i`.
  change pullback.fst (pullback.fst Y.hom j) (pullback.fst Y.hom (𝒰.f i)) ≫ φ₁.left =
      pullback.fst (pullback.fst Y.hom j) (pullback.fst Y.hom (𝒰.f i)) ≫ φ₂.left
  -- The `i`-th member of the cover factors through the base change of the `i`-th restriction
  -- of `Y`.
  obtain ⟨m, hm⟩ : ∃ m, m ≫
      ((Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y)).left =
        pullback.fst (pullback.fst Y.hom j) (pullback.fst Y.hom (𝒰.f i)) :=
    ⟨(pullbackSymmetry _ _).hom ≫ (pullbackRightPullbackFstIso Y.hom j _).hom ≫
      (pullback.congrHom pullback.condition rfl).hom, by
        apply pullback.hom_ext <;> simp [pullback.condition]⟩
  rw [← hm, Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, h i]

end AlgebraicGeometry.Scheme.OpenCover

namespace AlgebraicGeometry.Scheme

/-- **Gluing along opens.** Morphisms `f i : U i ⟶ Z` out of the members of a cover of `X` by opens
satisfy the compatibility condition of `Scheme.Cover.glueMorphisms`, stated on the fibre products
of the cover, once they agree on the intersections `U i ⊓ U j`. -/
theorem openCoverOfIsOpenCover_fst_comp_eq_snd_comp {X Z : Scheme.{u}} {ι : Type*}
    {U : ι → X.Opens} (hU : TopologicalSpace.IsOpenCover U) (f : ∀ i, (U i).toScheme ⟶ Z)
    (h : ∀ i j, X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ f i =
      X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ f j) (i j : ι) :
    pullback.fst ((X.openCoverOfIsOpenCover U hU).f i) ((X.openCoverOfIsOpenCover U hU).f j) ≫ f i =
      pullback.snd ((X.openCoverOfIsOpenCover U hU).f i)
        ((X.openCoverOfIsOpenCover U hU).f j) ≫ f j := by
  -- `isPullback_opens_inf` is stated for the inclusions `(U i).ι`. The map of the cover at `i` is
  -- `(U i).ι` by definition, but its source object depends on the cover, which blocks `rw`.
  change pullback.fst (U i).ι (U j).ι ≫ f i = pullback.snd (U i).ι (U j).ι ≫ f j
  rw [← cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
  exact h i j

/-- Morphisms out of a scheme `Y` agree when they agree on `Spec Γ(Y, U i)` for a family of affine
opens `U i` covering `Y`. -/
theorem hom_ext_of_isOpenCover_fromSpec {Y Z : Scheme.{u}} {f g : Y ⟶ Z} {ι : Type*}
    {U : ι → Y.affineOpens} (hU : TopologicalSpace.IsOpenCover fun i ↦ (U i).val)
    (h : ∀ i, (U i).property.fromSpec ≫ f = (U i).property.fromSpec ≫ g) : f = g := by
  refine (Y.openCoverOfIsOpenCover _ hU).hom_ext _ _ fun i ↦ ?_
  have hi : (U i).val.ι ≫ f = (U i).val.ι ≫ g := by
    rw [← (U i).property.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, h i]
  -- The map of the cover at `i` is `(U i).ι`; the dependent source object blocks `rw`.
  exact Scheme.openCoverOfIsOpenCover_f Y _ hU i ▸ hi

/-- Morphisms out of a scheme `Y` agree when they agree on `Spec Γ(Y, U)` for every affine open
`U` of `Y`. -/
theorem hom_ext_of_fromSpec {Y Z : Scheme.{u}} {f g : Y ⟶ Z}
    (h : ∀ U : Y.affineOpens, U.property.fromSpec ≫ f = U.property.fromSpec ≫ g) : f = g :=
  hom_ext_of_isOpenCover_fromSpec Y.isBasis_affineOpens.isOpenCover h

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.Spec

/-- Two morphisms out of `Spec R` agree once they agree on the basic opens `Spec R[1/a]`, `a ∈ s`,
for a set `s` generating the unit ideal of `R`. -/
theorem hom_ext_of_span_eq_top {R : Type u} [CommRing R] (s : Set R) (hs : Ideal.span s = ⊤)
    {X : Scheme.{u}} {f g : Spec (.of R) ⟶ X}
    (h : ∀ a : s, Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.val))) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a.val))) ≫ g) : f = g :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of R) (fun a : s ↦ a.val)
    (by rwa [Subtype.range_coe])).openCover.hom_ext _ _ h

/-- For coprime elements `a` and `b` of `R`, the open immersions `Spec R[1/a] ⟶ Spec R` and
`Spec R[1/b] ⟶ Spec R` cover `Spec R`. -/
theorem opensRange_sup_opensRange_eq_top_of_isCoprime {R : Type u} [CommRing R] {a b : R}
    (h : IsCoprime a b) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a)))).opensRange ⊔
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b)))).opensRange = ⊤ := by
  have h' : (⨆ i ∈ ({a, b} : Set R), PrimeSpectrum.basicOpen i) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr <|
      (Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_pair.mpr h)
  rw [iSup_pair] at h'
  exact (congrArg₂ _ (Scheme.Hom.opensRange_localizationAway (R := .of R) a)
    (Scheme.Hom.opensRange_localizationAway (R := .of R) b)).trans h'

end TauCeti.AlgebraicGeometry.Spec
