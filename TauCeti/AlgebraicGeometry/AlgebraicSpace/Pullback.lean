/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Fibre products of algebraic spaces

For morphisms `f : F ⟶ H` and `g : G ⟶ H` of algebraic spaces, the fibre product `F ×_H G`,
computed in presheaves on schemes, is again an algebraic space (Stacks, Lemma 65.7.3 (02X2)), and
so is the product `F ⨯ G` (Stacks, Lemma 65.7.1 (02X0)). Hence `IsAlgebraicSpace` is closed under
finite limits of presheaves: the category `Spaces.AlgSpace` has finite limits, computed by Mathlib's
`Limits.pullback` and `Limits.prod`, the inclusion `AlgSpace.toPresheaf` creates them, and the
embedding `AlgSpace.ofScheme` of schemes preserves them. Fibre products of algebraic spaces are
needed to base change morphisms of algebraic spaces, and so to define properties of morphisms of
algebraic spaces and of algebraic stacks.

The three conditions of `Spaces.IsAlgebraicSpace` are checked separately.

* Sheaves are closed under limits.
* If `F` and `G` have representable diagonal, so has `F ×_H G`, for any presheaf `H`. The relative
  diagonal `G ⟶ G ×_H G` is representable by schemes
  (`CategoryTheory.Functor.relativelyRepresentable.pullback_diagonal`). The projection
  `F ×_H G ⟶ F` is a base change of `g`, so its relative diagonal is representable as well, and a
  morphism `h_U ⟶ F ×_H G` is representable because its composite with the projection to `F` is.
* For étale atlases `h_U ⟶ F` and `h_V ⟶ G`, the presheaf `h_U ×_H h_V` is represented by a
  scheme `W` because `H` has representable diagonal (Stacks, Lemma 65.5.10 (025W)), and
  `h_W ⟶ F ×_H G` is an étale atlas: up to isomorphism it is the map of fibre products induced by
  the two atlases (`CategoryTheory.MorphismProperty.pullbackMap`), whose base changes are étale
  and surjective.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.pullback`: a fibre product of presheaves
  with representable diagonal has representable diagonal.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.pullback_lift`: the scheme representing the fibre
  product of two étale atlases over the base is an étale atlas of the fibre product.
* `TauCeti.AlgebraicGeometry.Spaces.isAlgebraicSpace_pullback`: fibre products of algebraic spaces
  are algebraic spaces; the base only needs to be an fppf sheaf with representable diagonal.
* `TauCeti.AlgebraicGeometry.Spaces.isAlgebraicSpace_of_isPullback`: the same for any presheaf given
  by a pullback square, with the same conditions on the base.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.prod`: binary products of algebraic spaces
  are algebraic spaces, and `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.tensorObj`: the same
  for the product `F ⊗ G` of the cartesian monoidal structure on presheaves.
* The instance `ObjectProperty.IsClosedUnderFiniteLimits IsAlgebraicSpace`, which gives
  `Spaces.AlgSpace` finite limits preserved by `AlgSpace.toPresheaf`, and the instance
  `CreatesFiniteLimits AlgSpace.toPresheaf`.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_relativelyRepresentable`: every morphism
  from the algebraic space of a scheme to an algebraic space is representable by schemes in the
  category of algebraic spaces.

## References

* [Stacks Project, Lemma 65.7.1](https://stacks.math.columbia.edu/tag/02X0)
* [Stacks Project, Lemma 65.7.3](https://stacks.math.columbia.edu/tag/02X2)

## Attribution

The proofs of `RepresentableDiagonal.pullback`, `EtaleAtlas.pullback_lift` and
`isAlgebraicSpace_pullback` are adapted from David Roe's
[Tau Ceti PR #48078](https://github.com/TauCetiProject/TauCeti/pull/48078) (branch
`roadmap/isalgebraicspace-pullback-gqm-fix1` of `roed-math/TauCeti`). The finite-limit instances
are adapted from Moritz Firsching's
[Tau Ceti PR #42682](https://github.com/TauCetiProject/TauCeti/pull/42682) (branch
`roadmap/isalgebraicspace-pullback-worker-60` of `mo271/TauCeti`).
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A fibre product `F ×_H G` of presheaves on schemes with representable diagonal has
representable diagonal, whatever the presheaf `H`. -/
theorem RepresentableDiagonal.pullback (hF : RepresentableDiagonal F)
    (hG : RepresentableDiagonal G) (f : F ⟶ H) (g : G ⟶ H) :
    RepresentableDiagonal (pullback f g) := by
  -- A morphism `x : h_U ⟶ F ×_H G` is representable once `x ≫ fst` is and the relative diagonal
  -- of `fst`, a base change of that of `g`, is.
  have : (yoneda.relativelyRepresentable (C := Scheme.{u})).HasOfPostcompProperty
      (yoneda.relativelyRepresentable (C := Scheme.{u})).diagonal :=
    hasOfPostcompProperty_iff_le_diagonal.2 le_rfl
  have hfst : (yoneda.relativelyRepresentable (C := Scheme.{u})).diagonal (pullback.fst f g) :=
    MorphismProperty.pullback_fst f g
      (hG.pullback_diagonal g)
  exact representableDiagonal_iff.2 fun _ x ↦
    HasOfPostcompProperty.of_postcomp x (pullback.fst f g) hfst
      (hF.relativelyRepresentable (x ≫ pullback.fst f g))

/-- **Étale atlases of a fibre product** (Stacks, Lemma 65.7.3 (02X2)). Let `a : h_U ⟶ F` and
`b : h_V ⟶ G` be étale atlases and `f : F ⟶ H`, `g : G ⟶ H` morphisms of presheaves on schemes.
If a scheme `W` with morphisms `p : h_W ⟶ h_U` and `q : h_W ⟶ h_V` represents the fibre product of
`a ≫ f` and `b ≫ g`, then the induced morphism `h_W ⟶ F ×_H G` is an étale atlas. -/
theorem EtaleAtlas.pullback_lift {U V W : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} (ha : EtaleAtlas a) (hb : EtaleAtlas b) {f : F ⟶ H} {g : G ⟶ H}
    {p : yoneda.obj W ⟶ yoneda.obj U} {q : yoneda.obj W ⟶ yoneda.obj V}
    (h : IsPullback p q (a ≫ f) (b ≫ g)) :
    EtaleAtlas (pullback.lift (f := f) (g := g) (p ≫ a) (q ≫ b) (by simpa using h.w)) := by
  -- Up to the isomorphism `h_W ≅ h_U ×_H h_V`, the morphism is the map of pullbacks induced
  -- by `a` and `b`; both relative properties are stable under base change and composition.
  have hc : pullback.lift (f := f) (g := g) (p ≫ a) (q ≫ b) (by simpa using h.w) =
      h.isoPullback.hom ≫ pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 H) (by simp) (by simp) := by
    ext <;> simp
  have key (P : MorphismProperty Scheme.{u}) [P.IsStableUnderComposition]
      (hPa : P.presheaf a) (hPb : P.presheaf b) :
      P.presheaf (h.isoPullback.hom ≫
        pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 H) (by simp) (by simp)) :=
    have := relative_isStableUnderBaseChange (F := yoneda) P
    (cancel_left_of_respectsIso _ _ _).2 (pullbackMap hPa hPb rfl rfl)
  -- Instance search does not recover these parents of the `IsMultiplicative` instances.
  have : IsStableUnderComposition @Etale.{u} :=
    IsMultiplicative.toIsStableUnderComposition
  have : IsStableUnderComposition @Surjective.{u} :=
    IsMultiplicative.toIsStableUnderComposition
  rw [hc]
  exact ⟨key _ ha.etale hb.etale, key _ ha.surjective hb.surjective⟩

/-- A fibre product `F ×_H G` of presheaves with étale atlases has an étale atlas if `H` has
representable diagonal. -/
theorem RepresentableDiagonal.exists_etaleAtlas_pullback (hH : RepresentableDiagonal H)
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) (f : F ⟶ H) (g : G ⟶ H) :
    ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ Limits.pullback f g), EtaleAtlas c := by
  obtain ⟨U, a, ha⟩ := hF
  obtain ⟨V, b, hb⟩ := hG
  obtain ⟨W, q, p, h⟩ := hH.relativelyRepresentable (a ≫ f) (b ≫ g)
  exact ⟨W, _, ha.pullback_lift hb h⟩

/-- **Fibre products of algebraic spaces are algebraic spaces** (Stacks, Lemma 65.7.3 (02X2)): for
morphisms `f : F ⟶ H` and `g : G ⟶ H` from algebraic spaces to an fppf sheaf `H` with
representable diagonal, for instance an algebraic space, the fibre product `F ×_H G` in
presheaves on schemes is an algebraic space. -/
@[stacks 02X2]
theorem isAlgebraicSpace_pullback (hF : IsAlgebraicSpace F) (hG : IsAlgebraicSpace G)
    (hH : Presheaf.IsSheaf Scheme.fppfTopology H) (hH' : RepresentableDiagonal H) (f : F ⟶ H)
    (g : G ⟶ H) : IsAlgebraicSpace (pullback f g) where
  isSheaf := ObjectProperty.prop_limit (Presheaf.IsSheaf Scheme.fppfTopology (A := Type u))
    (cospan f g) (by rintro (_ | _ | _); exacts [hH, hF.isSheaf, hG.isSheaf])
  representableDiagonal := hF.representableDiagonal.pullback hG.representableDiagonal f g
  exists_etaleAtlas :=
    hH'.exists_etaleAtlas_pullback hF.exists_etaleAtlas hG.exists_etaleAtlas f g

/-- A presheaf on schemes which is a fibre product of algebraic spaces, given by a pullback square
over an fppf sheaf `H` with representable diagonal, is an algebraic space. -/
theorem isAlgebraicSpace_of_isPullback {P : SchemePresheaf.{u}} {p : P ⟶ F} {q : P ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (h : IsPullback p q f g) (hF : IsAlgebraicSpace F)
    (hG : IsAlgebraicSpace G) (hH : Presheaf.IsSheaf Scheme.fppfTopology H)
    (hH' : RepresentableDiagonal H) : IsAlgebraicSpace P :=
  (isAlgebraicSpace_pullback hF hG hH hH' f g).of_iso h.isoPullback.symm

/-- Algebraic spaces are closed under fibre products of presheaves on schemes. Through Mathlib's
instances for full subcategories, `Spaces.AlgSpace` has pullbacks, created by the inclusion
`Spaces.AlgSpace.toPresheaf`. -/
instance : ObjectProperty.IsClosedUnderLimitsOfShape
    (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) WalkingCospan :=
  .mk' (by
    rintro _ ⟨K, hK⟩
    exact (isAlgebraicSpace_pullback (hK .left) (hK .right) (hK .one).isSheaf
      (hK .one).representableDiagonal _ _).of_iso (HasLimit.isoOfNatIso (diagramIsoCospan K)).symm)

/-- The inclusion of algebraic spaces into presheaves preserves the terminal object: the terminal
algebraic space is the spectrum of the integers, whose functor of points is terminal. -/
instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) AlgSpace.toPresheaf.{u} :=
  have : PreservesLimit (Functor.empty.{0} AlgSpace.{u}) AlgSpace.toPresheaf.{u} :=
    preservesLimit_of_preserves_limit_cone AlgSpace.specZIsTerminal
      ((isLimitMapConeEmptyConeEquiv AlgSpace.toPresheaf.{u} _).symm
        (specULiftZIsTerminal.isTerminalObj yoneda _))
  preservesLimitsOfShape_pempty_of_preservesTerminal AlgSpace.toPresheaf.{u}

/-- Algebraic spaces are closed under finite limits of presheaves on schemes: they contain the
terminal presheaf and are closed under fibre products. In particular `Spaces.AlgSpace` has finite
limits, preserved by `Spaces.AlgSpace.toPresheaf`. -/
instance : ObjectProperty.IsClosedUnderFiniteLimits
    (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) where
  isClosedUnderLimitsOfShape J _ _ :=
    have : HasFiniteLimits AlgSpace.{u} := hasFiniteLimits_of_hasTerminal_and_pullbacks
    have : PreservesFiniteLimits AlgSpace.toPresheaf.{u} :=
      preservesFiniteLimits_of_preservesTerminal_and_pullbacks AlgSpace.toPresheaf.{u}
    ObjectProperty.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι _ J

/-- **Products of algebraic spaces are algebraic spaces** (Stacks, Lemma 65.7.1 (02X0)). -/
@[stacks 02X0]
theorem IsAlgebraicSpace.prod (hF : IsAlgebraicSpace F) (hG : IsAlgebraicSpace G) :
    IsAlgebraicSpace (F ⨯ G) :=
  ObjectProperty.prop_prod (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u}) F G hF hG

open MonoidalCategory CartesianMonoidalCategory in
/-- The product `F ⊗ G` of two algebraic spaces, for the cartesian monoidal structure on presheaves
on schemes, is an algebraic space. -/
theorem IsAlgebraicSpace.tensorObj (hF : IsAlgebraicSpace F) (hG : IsAlgebraicSpace G) :
    IsAlgebraicSpace (F ⊗ G) :=
  ObjectProperty.prop_of_isLimit_binaryFan (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u})
    (tensorProductIsBinaryProduct F G) hF hG

namespace AlgSpace

/-- The inclusion of algebraic spaces into presheaves on schemes creates finite limits. -/
noncomputable instance : CreatesFiniteLimits toPresheaf.{u} where
  createsFiniteLimits _ _ _ := inferInstance

/-- Every morphism `f : h_U ⟶ F` from the algebraic space of a scheme to an algebraic space is
representable by schemes in the category of algebraic spaces: for every morphism `h_V ⟶ F` from
a scheme there is a scheme `W` such that `h_W` is the fibre product `h_U ×_F h_V` of algebraic
spaces, with second projection induced by a morphism of schemes `W ⟶ V`. -/
theorem ofScheme_relativelyRepresentable {U : Scheme.{u}} {F : AlgSpace.{u}}
    (f : ofScheme.obj U ⟶ F) : ofScheme.relativelyRepresentable f := by
  intro V g
  obtain ⟨W, snd, fst, h⟩ := F.property.representableDiagonal.relativelyRepresentable f.hom g.hom
  -- The square of presheaves is the image under `toPresheaf` of a square of algebraic spaces:
  -- `ofScheme_obj_obj`, `ofScheme_map_hom` and `ObjectProperty.homMk_hom` hold by `rfl`, and the
  -- types of the objects only agree up to these, so `simp` cannot rewrite them.
  let fst' : ofScheme.obj W ⟶ ofScheme.obj U := ObjectProperty.homMk fst
  have h' : IsPullback (toPresheaf.map fst') (toPresheaf.map (ofScheme.map snd))
      (toPresheaf.map f) (toPresheaf.map g) := h
  exact ⟨W, snd, fst', h'.of_map toPresheaf.{u} (by ext1; exact h.w)⟩

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
