/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.CategoryTheory.Extensive
import TauCeti.CategoryTheory.Limits.MorphismProperty
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite limits, finite coproducts, summands and epimorphisms of finite étale schemes

The category `FiniteEtaleScheme S` of finite étale schemes over a scheme `S` has a terminal
object, fibre products and finite coproducts, all computed in `Over S`. Every monomorphism in it
is the inclusion of a direct summand: its underlying morphism of schemes is an open and closed
immersion, and the open complement of its image is again finite étale over `S`. These are the
axioms (G1) and (G3), and the finite-coproduct half of (G2), of a Galois category in the sense of
Lenstra, as they appear in Mathlib's `CategoryTheory.PreGaloisCategory`. Quotients by finite groups,
the remaining half of (G2), are not treated here.

## Main results

* `TauCeti.FiniteEtaleScheme.trivialCover`: the trivial finite étale cover of `S` indexed by a
  finite type `M`, defined as the chosen coproduct `∐ fun _ : M ↦ ofHom (𝟙 S)`.
* `TauCeti.FiniteEtaleScheme.isColimitSpecPiCofan`,
  `TauCeti.FiniteEtaleScheme.ofHomSpecAlgebraMapPiIso`: over an affine base `Spec A`, the
  spectrum of the product `ι → A` of finitely many copies of `A` is the coproduct of `ι` copies of
  `Spec A`, i.e. the trivial cover with fibre `ι`; the inclusions come from Mathlib's
  `AlgebraicGeometry.sigmaSpec`.
* `TauCeti.FiniteEtaleScheme.isOpenImmersion_hom_left`,
  `TauCeti.FiniteEtaleScheme.isClosedImmersion_hom_left`: the underlying morphism of a
  monomorphism of finite étale schemes is an open and closed immersion.
* `TauCeti.FiniteEtaleScheme.isClopen_range_hom_left`: the image of a morphism of finite étale
  schemes is open and closed.
* `TauCeti.FiniteEtaleScheme.clopenSubscheme`: an open and closed subscheme of a finite étale
  `S`-scheme, as a finite étale `S`-scheme, with its inclusion `clopenSubschemeι`.
* `TauCeti.FiniteEtaleScheme.nonempty_isColimit_binaryCofanMk_of_isCompl_range`: monomorphisms with
  complementary images exhibit their target as a coproduct.
* `TauCeti.FiniteEtaleScheme.exists_isColimit_binaryCofanMk_of_mono`: every monomorphism of
  finite étale schemes is the first inclusion of a binary coproduct.
* `TauCeti.FiniteEtaleScheme.epi_iff_surjective`: a morphism of finite étale schemes is an
  epimorphism if and only if its underlying morphism of schemes is surjective.
* `TauCeti.FiniteEtaleScheme.surjective_hom`: a nonempty finite étale scheme over a connected base
  is surjective.
* The category `FiniteEtaleScheme S` is balanced: a morphism that is both a monomorphism and an
  epimorphism is an isomorphism.
* The category `FiniteEtaleScheme S` is finitary extensive: finite coproducts are disjoint and
  stable under pullback.
* The category `FiniteEtaleScheme S` is closed in `Over S` under binary products, so it inherits
  the cartesian monoidal structure of `Over S` (Mathlib's
  `CartesianMonoidalCategory.fullSubcategory`), with the fibre product over `S` as tensor product.

The limit and colimit instances are deduced from the closure results for
`MorphismProperty.overObj` and from Mathlib's description of coproducts of schemes by disjoint
open covers, `AlgebraicGeometry.nonempty_isColimit_binaryCofanMk_of_isCompl`. Openness of
monomorphisms uses `AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono`. Surjective morphisms are
epimorphisms because they are faithfully flat (`AlgebraicGeometry.Flat.epi_of_flat_of_surjective`);
conversely the image of an epimorphism is a direct summand whose complement must be empty.

## References

* H. W. Lenstra, *Galois theory for schemes*, Definition 3.1 and Section 5.
* The Stacks Project, Section 58.5 (tag 0BL6), *Finite étale morphisms*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti

namespace FiniteEtaleScheme

variable {S : Scheme.{u}}

-- Mathlib's `inf` instances for `IsMultiplicative` and `IsStableUnderBaseChange` are passed
-- explicitly: instance search cannot unify the classes `@IsFinite` and `@Etale` with a
-- `MorphismProperty Scheme` metavariable, as their types agree only after unfolding
-- `MorphismProperty`.
instance : (finiteEtaleSchemeProperty S).IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) := by
  rw [finiteEtaleSchemeProperty_eq_overObj]
  exact @Over.closedUnderLimitsOfShape_discrete_empty _ _ _ _
    MorphismProperty.IsMultiplicative.inf.toContainsIdentities
    (@MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ .inf)

instance : (finiteEtaleSchemeProperty S).IsClosedUnderLimitsOfShape WalkingCospan := by
  rw [finiteEtaleSchemeProperty_eq_overObj]
  exact @Over.closedUnderLimitsOfShape_pullback _ _ _ _ _
    MorphismProperty.IsMultiplicative.inf.toIsStableUnderComposition .inf _

/-- A scheme over `S` isomorphic to a finite étale one is finite étale. -/
instance : (finiteEtaleSchemeProperty S).IsClosedUnderIsomorphisms := by
  have : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{u}).RespectsIso :=
    @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ .inf
  rw [finiteEtaleSchemeProperty_eq_overObj]
  infer_instance

/-- Binary products of finite étale schemes over `S` are finite étale: in `Over S` the product is
the fibre product over the terminal object `S`. -/
instance : (finiteEtaleSchemeProperty S).IsClosedUnderLimitsOfShape (Discrete WalkingPair) := by
  rw [finiteEtaleSchemeProperty_eq_overObj]
  exact @Over.closedUnderLimitsOfShape_discrete_walkingPair _ _ _ _
    MorphismProperty.IsMultiplicative.inf.toIsStableUnderComposition .inf

/-- Finite étale schemes over `S` have all finite limits, computed in `Over S`: the terminal
object is `S` itself and fibre products are fibre products of schemes. -/
instance : HasFiniteLimits (FiniteEtaleScheme S) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- Finite étale schemes over `S` are closed in `Over S` under coproducts indexed by a finite type:
finite morphisms and étale morphisms are each closed under them. -/
instance {ι : Type*} [Finite ι] :
    (finiteEtaleSchemeProperty S).IsClosedUnderColimitsOfShape (Discrete ι) where
  colimitsOfShape_le X hX := by
    have hfin : ObjectProperty.IsClosedUnderColimitsOfShape
        (MorphismProperty.overObj @IsFinite (X := S)) (Discrete ι) :=
      IsFinite.isClosedUnderColimitsOfShape_discrete (𝟭 Scheme.{u}) S
    have het : ObjectProperty.IsClosedUnderColimitsOfShape
        (MorphismProperty.overObj @Etale (X := S)) (Discrete ι) :=
      have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
      IsZariskiLocalAtSource.isClosedUnderColimitsOfShape_discrete (𝟭 Scheme.{u}) S
    exact (finiteEtaleSchemeProperty_iff X).mpr ⟨hfin.colimitsOfShape_le X
        (ObjectProperty.colimitsOfShape_monotone _
          (fun X h ↦ ((finiteEtaleSchemeProperty_iff X).mp h).1) _ hX),
      het.colimitsOfShape_le X (ObjectProperty.colimitsOfShape_monotone _
          (fun X h ↦ ((finiteEtaleSchemeProperty_iff X).mp h).2) _ hX)⟩

/-- Finite étale schemes over `S` are closed under finite coproducts in `Over S`: the empty
scheme and disjoint unions of finite étale schemes are finite étale. -/
instance : (finiteEtaleSchemeProperty S).IsClosedUnderFiniteCoproducts :=
  ⟨fun _ ↦ inferInstance⟩

/-- The inclusion of finite étale schemes over `S` into `Over S` preserves finite limits. -/
instance : PreservesFiniteLimits (finiteEtaleSchemeProperty S).ι :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- The braiding of the cartesian monoidal structure on finite étale schemes over `S`, whose
tensor product is the fibre product over `S`. -/
noncomputable instance : BraidedCategory (FiniteEtaleScheme S) := .ofCartesianMonoidalCategory

/-- The inclusion of finite étale schemes over `S` into `Over S` preserves finite coproducts. -/
instance : PreservesFiniteCoproducts (finiteEtaleSchemeProperty S).ι :=
  ⟨fun _ ↦ inferInstance⟩

/-- The category of finite étale schemes over `S` is finitary extensive: finite coproducts are
disjoint and stable under pullback, since both are computed in the extensive category of
schemes. -/
instance : FinitaryExtensive (FiniteEtaleScheme S) :=
  finitaryExtensive_of_preserves_and_reflects ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S)

variable {X Y : FiniteEtaleScheme S}

/-- The scheme underlying a product of finite étale schemes over `S` is their fibre product over
`S`. -/
theorem isPullback_of_binaryFan_isLimit {c : BinaryFan X Y} (hc : IsLimit c) :
    IsPullback c.fst.hom.left c.snd.hom.left X.obj.hom Y.obj.hom :=
  -- The projections of the image of `c` in `Over S` are `c.fst.hom` and `c.snd.hom` by definition.
  Over.isPullback_of_binaryFan_isLimit _
    (mapIsLimitOfPreservesOfIsLimit (finiteEtaleSchemeProperty S).ι _ _
      (hc.ofIsoLimit (isoBinaryFanMk c)))

/-- The underlying morphism of schemes of a monomorphism of finite étale schemes is a
monomorphism. -/
instance mono_hom_left (i : X ⟶ Y) [Mono i] : Mono i.hom.left := by
  have : Mono ((finiteEtaleSchemeProperty S).ι.map i) := (finiteEtaleSchemeProperty S).ι.map_mono i
  exact Over.mono_left_of_mono ((finiteEtaleSchemeProperty S).ι.map i)

/-- The underlying morphism of schemes of a monomorphism of finite étale schemes is an open
immersion. -/
instance isOpenImmersion_hom_left (i : X ⟶ Y) [Mono i] : IsOpenImmersion i.hom.left :=
  IsOpenImmersion.of_flat_of_mono _

/-- The image of a morphism of finite étale schemes is open and closed. -/
theorem isClopen_range_hom_left (g : X ⟶ Y) : IsClopen (Set.range g.hom.left) :=
  ⟨g.hom.left.isClosedMap.isClosed_range, g.hom.left.isOpenMap.isOpen_range⟩

/-- The underlying morphism of schemes of a monomorphism of finite étale schemes is a closed
immersion. -/
instance isClosedImmersion_hom_left (i : X ⟶ Y) [Mono i] : IsClosedImmersion i.hom.left :=
  IsClosedImmersion.of_isPreimmersion _ (isClopen_range_hom_left i).isClosed

/-- An open subscheme `U` of a finite étale `S`-scheme `Y` that is also closed in `Y` is finite
étale over `S`: its inclusion is an open and closed immersion. -/
noncomputable def clopenSubscheme (U : Y.obj.left.Opens) (hU : IsClosed (U : Set Y.obj.left)) :
    FiniteEtaleScheme S :=
  have : IsClosedImmersion U.ι := U.isClosedImmersion_ι_iff.mpr hU
  ⟨Over.mk (U.ι ≫ Y.obj.hom), (finiteEtaleSchemeProperty_iff _).mpr
    ⟨inferInstanceAs (IsFinite (U.ι ≫ Y.obj.hom)), inferInstanceAs (Etale (U.ι ≫ Y.obj.hom))⟩⟩

/-- The underlying scheme over the base of a clopen subscheme is the open restriction. -/
@[simp]
theorem clopenSubscheme_obj (U : Y.obj.left.Opens) (hU : IsClosed (U : Set Y.obj.left)) :
    (clopenSubscheme U hU).obj = Over.mk (U.ι ≫ Y.obj.hom) :=
  (rfl)

/-- The inclusion of an open and closed subscheme of a finite étale `S`-scheme `Y` into `Y`. -/
noncomputable def clopenSubschemeι (U : Y.obj.left.Opens) (hU : IsClosed (U : Set Y.obj.left)) :
    clopenSubscheme U hU ⟶ Y :=
  ObjectProperty.homMk (Over.homMk U.ι rfl)

/-- The inclusion of an open and closed subscheme is a monomorphism. -/
instance (U : Y.obj.left.Opens) (hU : IsClosed (U : Set Y.obj.left)) :
    Mono (clopenSubschemeι U hU) := by
  have : Mono ((finiteEtaleSchemeProperty S).ι.map (clopenSubschemeι U hU)) :=
    Over.mono_of_mono_left (hk := inferInstanceAs (Mono U.ι)) _
  exact (finiteEtaleSchemeProperty S).ι.mono_of_mono_map this

/-- The image of the inclusion of an open and closed subscheme `U` is `U`. -/
@[simp]
theorem range_clopenSubschemeι_hom_left (U : Y.obj.left.Opens)
    (hU : IsClosed (U : Set Y.obj.left)) :
    Set.range (clopenSubschemeι U hU).hom.left = U :=
  Scheme.Opens.range_ι U

/-- An endomorphism `a` of the scheme underlying a finite étale scheme which maps an open and closed
subset `U` to itself maps the open and closed subscheme `U` to itself. -/
theorem range_clopenSubschemeι_hom_left_comp_subset (U : Y.obj.left.Opens)
    (hU : IsClosed (U : Set Y.obj.left)) {a : Y.obj.left ⟶ Y.obj.left} (h : U ≤ a ⁻¹ᵁ U) :
    Set.range ((clopenSubschemeι U hU).hom.left ≫ a) ⊆
      Set.range (clopenSubschemeι U hU).hom.left := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_clopenSubschemeι_hom_left,
    Set.image_subset_iff]
  exact h

/-- A morphism of finite étale `S`-schemes whose image lies in an open and closed subset `U` of the
target factors through the open and closed subscheme `U`. -/
noncomputable def clopenSubschemeLift (U : Y.obj.left.Opens) (hU : IsClosed (U : Set Y.obj.left))
    (g : X ⟶ Y) (hg : Set.range g.hom.left ⊆ U) : X ⟶ clopenSubscheme U hU :=
  have hg' : Set.range g.hom.left ⊆ Set.range (clopenSubschemeι U hU).hom.left :=
    hg.trans (range_clopenSubschemeι_hom_left U hU).ge
  ObjectProperty.homMk (Over.homMk (IsOpenImmersion.lift _ g.hom.left hg') (by
    rw [← Over.w (clopenSubschemeι U hU).hom, IsOpenImmersion.lift_fac_assoc, Over.w g.hom]))

/-- The factorization through an open and closed subscheme composes with the inclusion to the given
morphism. -/
@[reassoc (attr := simp)]
theorem clopenSubschemeLift_ι (U : Y.obj.left.Opens) (hU : IsClosed (U : Set Y.obj.left))
    (g : X ⟶ Y) (hg : Set.range g.hom.left ⊆ U) :
    clopenSubschemeLift U hU g hg ≫ clopenSubschemeι U hU = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))

/-- Two monomorphisms of finite étale schemes over `S` to `Y` whose images are complementary exhibit
`Y` as a coproduct. -/
theorem nonempty_isColimit_binaryCofanMk_of_isCompl_range {Z : FiniteEtaleScheme S} (i : X ⟶ Y)
    (u : Z ⟶ Y) [Mono i] [Mono u]
    (h : IsCompl (Set.range i.hom.left) (Set.range u.hom.left)) :
    Nonempty (IsColimit (BinaryCofan.mk i u)) := by
  have h' : IsCompl i.hom.left.opensRange u.hom.left.opensRange := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff] at h ⊢
    exact ⟨SetLike.coe_injective (by simpa using h.1), SetLike.coe_injective (by simpa using h.2)⟩
  obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl i.hom.left u.hom.left h'
  -- The functor to schemes sends `i` and `u` to `i.hom.left` and `u.hom.left` by definition.
  exact ⟨isColimitOfReflects ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S)
    ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm hc)⟩

/-- Every monomorphism `i : X ⟶ Y` of finite étale schemes over `S` is the inclusion of a direct
summand: there is a finite étale `Z` over `S` with a morphism `u : Z ⟶ Y` exhibiting `Y` as the
coproduct of `X` and `Z`. Here `Z` is the open complement of the image of `i`. -/
theorem exists_isColimit_binaryCofanMk_of_mono (i : X ⟶ Y) [Mono i] :
    ∃ (Z : FiniteEtaleScheme S) (u : Z ⟶ Y), Nonempty (IsColimit (BinaryCofan.mk i u)) := by
  have hi := (isClopen_range_hom_left i).compl
  let U : Y.obj.left.Opens := ⟨(Set.range i.hom.left)ᶜ, hi.isOpen⟩
  have hU : IsClosed (U : Set Y.obj.left) := hi.isClosed
  refine ⟨clopenSubscheme U hU, clopenSubschemeι U hU,
    nonempty_isColimit_binaryCofanMk_of_isCompl_range i _ ?_⟩
  rw [range_clopenSubschemeι_hom_left]
  exact isCompl_compl

/-- A morphism of finite étale schemes whose underlying morphism of schemes is surjective is an
epimorphism. -/
theorem epi_of_surjective (g : X ⟶ Y) [Surjective g.hom.left] : Epi g := by
  have : Epi g.hom.left := Flat.epi_of_flat_of_surjective _
  have : Epi ((finiteEtaleSchemeProperty S).ι.map g) := Over.epi_of_epi_left (hk := this) _
  exact (finiteEtaleSchemeProperty S).ι.epi_of_epi_map this

/-- The underlying morphism of schemes of an epimorphism of finite étale schemes is
surjective. -/
instance surjective_hom_left (g : X ⟶ Y) [Epi g] : Surjective g.hom.left := by
  -- The image `W` of `g` is open and closed, hence a direct summand. As `g` factors through `W`,
  -- its inclusion is an epimorphism, hence an isomorphism by disjointness of coproducts.
  have hg := isClopen_range_hom_left g
  let W : Y.obj.left.Opens := ⟨_, hg.isOpen⟩
  let W' := clopenSubscheme W hg.isClosed
  let w : W' ⟶ Y := clopenSubschemeι W hg.isClosed
  obtain ⟨Z, u, ⟨hc⟩⟩ := exists_isColimit_binaryCofanMk_of_mono w
  have : Epi (BinaryCofan.mk w u).inl :=
    epi_of_epi_fac (clopenSubschemeLift_ι W _ g subset_rfl)
  have : IsIso w := FinitaryExtensive.isIso_inl_of_epi hc
  have : IsIso W.ι :=
    inferInstanceAs (IsIso (((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S).map w))
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := W.ι.surjective y
  rw [Scheme.Opens.ι_apply]
  exact hz

/-- A morphism of finite étale schemes is an epimorphism if and only if its underlying morphism
of schemes is surjective. -/
theorem epi_iff_surjective (g : X ⟶ Y) : Epi g ↔ Surjective g.hom.left :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ epi_of_surjective g⟩

/-- The category of finite étale schemes over `S` is balanced: the underlying morphism of a
monomorphism that is also an epimorphism is a surjective open immersion, hence an
isomorphism. -/
instance : Balanced (FiniteEtaleScheme S) where
  isIso_of_mono_of_epi f _ _ := by
    have : IsIso (((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S).map f) :=
      (isIso_iff_isOpenImmersion_and_surjective f.hom.left).mpr ⟨inferInstance, inferInstance⟩
    exact isIso_of_reflects_iso f ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S)

/-- **A nonempty finite étale scheme over a connected base is surjective**: its image is open and
closed. -/
theorem surjective_hom [PreconnectedSpace S] (X : FiniteEtaleScheme S) [Nonempty X.obj.left] :
    Surjective X.obj.hom :=
  X.obj.hom.surjective_of_universallyOpen_of_universallyClosed

section TrivialCover

/-- The trivial finite étale cover of `S` indexed by a finite type `M`: the coproduct of `M`
copies of the identity `S ⟶ S`. -/
noncomputable def trivialCover (S : Scheme.{u}) (M : Type u) [Finite M] : FiniteEtaleScheme S :=
  ∐ fun _ : M ↦ ofHom (𝟙 S)

/-- The canonical `m`-th component inclusion into the trivial cover `trivialCover S M`. -/
noncomputable def trivialCover.ι (S : Scheme.{u}) (M : Type u) [Finite M] (m : M) :
    ofHom (𝟙 S) ⟶ trivialCover S M :=
  Sigma.ι (fun _ : M ↦ ofHom (𝟙 S)) m

/-- The cofan `(trivialCover S M, trivialCover.ι S M)` exhibits `trivialCover S M` as the
coproduct of `M` copies of `ofHom (𝟙 S)`. -/
noncomputable def trivialCover.isColimit (S : Scheme.{u}) (M : Type u) [Finite M] :
    IsColimit (Cofan.mk (trivialCover S M) (trivialCover.ι S M)) :=
  coproductIsCoproduct (fun _ : M ↦ ofHom (𝟙 S))

end TrivialCover

section SpecPi

variable (A : Type u) [CommRing A] (ι : Type u) [Finite ι]

/-- The inclusion of the `i`-th copy of `Spec A` into `Spec (ι → A)`, as a morphism of finite
étale `Spec A`-schemes: the spectrum of the `i`-th projection `(ι → A) → A`. -/
noncomputable def specPiι (i : ι) :
    ofHom (𝟙 (Spec (.of A))) ⟶ ofHom (Spec.algebraMap A (ι → A)) :=
  -- `ofHom f` has underlying object `Over.mk f` only up to unfolding, so the morphism is built
  -- in `Over (Spec A)` with that source and target.
  ObjectProperty.homMk (show Over.mk (𝟙 (Spec (.of A))) ⟶ Over.mk (Spec.algebraMap A (ι → A)) from
    Over.homMk (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ A) i))) (by
      -- Evaluating at `i` after the diagonal `A → (ι → A)` is the identity of `A`.
      simp only [Over.mk_hom, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_id]
      refine congrArg Spec.map ?_
      ext x
      simp))

/-- The underlying morphism of schemes of `specPiι A ι i` is the spectrum of the `i`-th
projection. -/
@[simp]
theorem specPiι_hom_left (i : ι) :
    (specPiι A ι i).hom.left = Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ ↦ A) i)) :=
  (rfl)

/-- `Spec (ι → A)` is the coproduct of `ι` copies of `Spec A` among finite étale
`Spec A`-schemes, with the inclusions `specPiι`. -/
noncomputable def isColimitSpecPiCofan :
    IsColimit (Cofan.mk (ofHom (Spec.algebraMap A (ι → A))) (specPiι A ι)) := by
  let F := (finiteEtaleSchemeProperty (Spec (.of A))).ι ⋙ Over.forget (Spec (.of A))
  -- The map out of the coproduct of schemes is Mathlib's `sigmaSpec`, an isomorphism since `ι`
  -- is finite.
  have hdesc : (Sigma.desc fun i ↦ F.map (specPiι A ι i)) =
      sigmaSpec fun _ : ι ↦ CommRingCat.of A := by
    ext1 i
    rw [Sigma.ι_comp_desc]
    simp only [F, Functor.comp_map, ObjectProperty.ι_map, Over.forget_map, specPiι_hom_left]
    exact (ι_sigmaSpec (fun _ : ι ↦ CommRingCat.of A) i).symm
  have hσ : IsIso (Sigma.desc fun i ↦ F.map (specPiι A ι i)) := by
    rw [hdesc]
    exact inferInstanceAs (IsIso (sigmaSpec fun _ : ι ↦ CommRingCat.of A))
  have hc : IsColimit (Cofan.mk (F.obj (ofHom (Spec.algebraMap A (ι → A))))
      fun i ↦ F.map (specPiι A ι i)) :=
    Cofan.isColimitOfIsIsoSigmaDesc (f := fun _ : ι ↦ Spec (.of A)) _ (hc := hσ)
  exact isColimitOfReflects F ((isColimitMapCoconeCofanMkEquiv F _ _).symm hc)

/-- Over an affine scheme `Spec A`, the spectrum of the product `ι → A` of `ι` copies of `A` is
the trivial cover of `Spec A` with fibre `ι`. -/
noncomputable def ofHomSpecAlgebraMapPiIso :
    ofHom (Spec.algebraMap A (ι → A)) ≅ trivialCover (Spec (.of A)) ι :=
  (isColimitSpecPiCofan A ι).coconePointUniqueUpToIso (trivialCover.isColimit _ ι)

/-- `ofHomSpecAlgebraMapPiIso` sends the `i`-th factor of `Spec (ι → A)` to the `i`-th sheet of
the trivial cover. -/
@[reassoc (attr := simp)]
theorem specPiι_comp_ofHomSpecAlgebraMapPiIso_hom (i : ι) :
    specPiι A ι i ≫ (ofHomSpecAlgebraMapPiIso A ι).hom = trivialCover.ι _ ι i :=
  (isColimitSpecPiCofan A ι).comp_coconePointUniqueUpToIso_hom _ ⟨i⟩

end SpecPi

end FiniteEtaleScheme

end TauCeti
