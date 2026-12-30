/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Alteration.Pullback

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Flat base change of alterations

Let `g : S' ⟶ S` be a flat morphism of schemes. For an object `X` of the category alt/S, the
reduced fibre product `(X ×_S S')_red` is an object of alt/S': flatness of `g` makes the
projection `X ×_S S' ⟶ S'` maximally dominating and keeps its generic fibres finite. This gives a
functor `AlgebraicGeometry.Scheme.Alt.baseChange g : S.Alt ⥤ S'.Alt`. No noetherian hypothesis is
needed for the functor.

The functor has a universal property: morphisms `T ⟶ (X ×_S S')_red` in alt/S' are the
morphisms `T ⟶ X` of schemes lying over `g`, because `T` is reduced. It sends the terminal object
`S_red` to a terminal object, and over a locally noetherian base `S` it sends the fibre products
`(X ×_Z Y)^md` of alt/S to fibre products of alt/S', so it preserves finite limits. These are the
properties along which covering families of the alteration topologies are pulled back.

For a morphism `f : Y ⟶ X` of alt/S, the base change `(Y ×_S S')_red ⟶ (X ×_S S')_red` is the
base change of `f` along `(X ×_S S')_red ⟶ X` up to nilpotents: the comparison morphism from
`(Y ×_S S')_red` to the ordinary fibre product `Y ×_X (X ×_S S')_red` is a thickening. Hence base
change preserves proper and surjective morphisms. For smooth `f` the comparison is an isomorphism,
so the square is cartesian in schemes. In particular, base change preserves étale morphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Alt.baseChange g`: the functor `X ↦ (X ×_S S')_red`, with the closed
  immersion `AlgebraicGeometry.Scheme.Alt.baseChangeι` into the fibre product and the projection
  `AlgebraicGeometry.Scheme.Alt.baseChangeFst` to `X`.
* `AlgebraicGeometry.Scheme.Alt.baseChangeLift`: the morphism to a base change induced by a
  morphism of schemes over `g`; `AlgebraicGeometry.Scheme.Alt.baseChange_hom_ext` is the uniqueness.
* `AlgebraicGeometry.Scheme.Alt.isTerminalBaseChangeReduction`: the base change of `S_red` is
  terminal in alt/S'.
* `AlgebraicGeometry.Scheme.Alt.isPullback_baseChange_map`: base change carries fibre-product
  squares of alt/S to fibre-product squares of alt/S'.
* `AlgebraicGeometry.Scheme.Alt.baseChangeMapToPullback`: the comparison morphism from the base
  change of `Y` to `Y ×_X (X ×_S S')_red`, a thickening
  (`AlgebraicGeometry.Scheme.Alt.isThickening_baseChangeMapToPullback`).
* `AlgebraicGeometry.Scheme.Alt.isPullback_baseChangeFst_of_smooth`: for smooth morphisms the
  square with the projections to the original schemes is a pullback in schemes.
* `AlgebraicGeometry.Scheme.Alt.etale_baseChange_map`,
  `AlgebraicGeometry.Scheme.Alt.isProper_baseChange_map` and
  `AlgebraicGeometry.Scheme.Alt.surjective_baseChange_map`: base change preserves étale, proper and
  surjective morphisms.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
  Proposition 1.2.3 and §2.3.4, in *Travaux de Gabber*, Astérisque **363–364** (2014).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Alt

variable {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g]

/-- **Flat base change of alterations.** Along a flat morphism `g : S' ⟶ S`, an object `X` of
alt/S gives the object `(X ×_S S')_red` of alt/S', and a morphism of alt/S gives the induced map of
reduced fibre products. -/
noncomputable def baseChange : S.Alt ⥤ S'.Alt where
  obj X := mk ((pullback X.hom g).nilradical.subschemeι ≫ pullback.snd X.hom g)
    ((X.isMaximallyDominating.pullback_snd g).comp
      (pullback X.hom g).nilradical.subschemeι.isMaximallyDominating_of_isUniversalHomeomorphism)
    ((X.isFiniteOverGenericPoints.pullback_snd
      g.isMaximallyDominating_of_flat).comp_of_isImmersion)
  map {X Y} φ := homMk
    (IsClosedImmersion.lift (pullback Y.hom g).nilradical.subschemeι
      ((pullback X.hom g).nilradical.subschemeι ≫
        pullback.map _ _ _ _ φ.hom.left (𝟙 S') (𝟙 S) (by simp) (by simp))
      (TauCeti.AlgebraicGeometry.IsThickening.ker_le_ker
        (Y := (pullback X.hom g).nilradical.subscheme) _ _))
    (by simp)
  map_id X := by
    ext
    apply (cancel_mono (pullback X.hom g).nilradical.subschemeι).mp
    apply pullback.hom_ext <;> simp
  map_comp φ ψ := by
    ext
    apply (cancel_mono (pullback _ g).nilradical.subschemeι).mp
    apply pullback.hom_ext <;> simp

/-- The closed immersion of the base change `(X ×_S S')_red` into the fibre product
`X ×_S S'`. -/
noncomputable def baseChangeι (X : S.Alt) : ((baseChange g).obj X).left ⟶ pullback X.hom g :=
  (pullback X.hom g).nilradical.subschemeι

instance (X : S.Alt) : IsClosedImmersion (baseChangeι g X) :=
  inferInstanceAs (IsClosedImmersion (pullback X.hom g).nilradical.subschemeι)

/-- The base change is the reduction of the fibre product: its closed immersion into the fibre
product is a thickening, in particular a homeomorphism. -/
instance (X : S.Alt) : TauCeti.AlgebraicGeometry.IsThickening (baseChangeι g X) :=
  TauCeti.AlgebraicGeometry.IsThickening.subschemeι_nilradical _

/-- The structure morphism of the base change is the closed immersion followed by the second
projection of the fibre product. -/
@[reassoc (attr := simp)]
lemma baseChangeι_snd (X : S.Alt) :
    baseChangeι g X ≫ pullback.snd X.hom g = ((baseChange g).obj X).hom :=
  (rfl)

/-- The projection `(X ×_S S')_red ⟶ X` from the base change: the closed immersion into the fibre
product followed by its first projection. -/
noncomputable def baseChangeFst (X : S.Alt) : ((baseChange g).obj X).left ⟶ X.left :=
  baseChangeι g X ≫ pullback.fst X.hom g

/-- The projection from the base change is the closed immersion into the fibre product followed by
its first projection. -/
@[reassoc (attr := simp)]
lemma baseChangeι_fst (X : S.Alt) :
    baseChangeι g X ≫ pullback.fst X.hom g = baseChangeFst g X :=
  (rfl)

/-- The projection from the base change lies over `g`. -/
@[reassoc (attr := simp)]
lemma baseChangeFst_hom (X : S.Alt) :
    baseChangeFst g X ≫ X.hom = ((baseChange g).obj X).hom ≫ g := by
  rw [← baseChangeι_fst, Category.assoc, pullback.condition, baseChangeι_snd_assoc]

/-- The projection `(X ×_S S')_red ⟶ X` from the base change is maximally dominating: it is a
homeomorphism followed by the flat projection `X ×_S S' ⟶ X`. -/
theorem isMaximallyDominating_baseChangeFst (X : S.Alt) :
    (baseChangeFst g X).IsMaximallyDominating :=
  (pullback.fst X.hom g).isMaximallyDominating_of_flat.comp
    (baseChangeι g X).isMaximallyDominating_of_isUniversalHomeomorphism

/-- The base change of a morphism is the restriction of the induced map of fibre products. -/
@[reassoc (attr := simp)]
lemma baseChange_map_hom_left_baseChangeι {X Y : S.Alt} (φ : X ⟶ Y) :
    ((baseChange g).map φ).hom.left ≫ baseChangeι g Y =
      baseChangeι g X ≫ pullback.map _ _ _ _ φ.hom.left (𝟙 S') (𝟙 S) (by simp) (by simp) :=
  IsClosedImmersion.lift_fac (baseChangeι g Y) _ _

/-- The base change of a morphism commutes with the projections to its source and target. -/
@[reassoc (attr := simp)]
lemma baseChange_map_hom_left_baseChangeFst {X Y : S.Alt} (φ : X ⟶ Y) :
    ((baseChange g).map φ).hom.left ≫ baseChangeFst g Y = baseChangeFst g X ≫ φ.hom.left := by
  rw [← baseChangeι_fst g Y, baseChange_map_hom_left_baseChangeι_assoc]
  simp

/-- A morphism of schemes `a : T ⟶ X` from an object of alt/S' to an object of alt/S, lying over
`g`, induces a morphism from `T` to the base change of `X` in alt/S'. -/
noncomputable def baseChangeLift {X : S.Alt} {T : S'.Alt} (a : T.left ⟶ X.left)
    (ha : a ≫ X.hom = T.hom ≫ g) : T ⟶ (baseChange g).obj X :=
  homMk (IsClosedImmersion.lift (baseChangeι g X) (pullback.lift a T.hom ha)
    (TauCeti.AlgebraicGeometry.IsThickening.ker_le_ker _ _))
    (by rw [← baseChangeι_snd, IsClosedImmersion.lift_fac_assoc, pullback.lift_snd])

/-- The induced morphism to the base change factors the map to the fibre product. -/
@[reassoc (attr := simp)]
lemma baseChangeLift_baseChangeι {X : S.Alt} {T : S'.Alt} (a : T.left ⟶ X.left)
    (ha : a ≫ X.hom = T.hom ≫ g) :
    (baseChangeLift g a ha).hom.left ≫ baseChangeι g X = pullback.lift a T.hom ha :=
  IsClosedImmersion.lift_fac _ _ _

/-- The induced morphism to the base change recovers the given morphism to `X`. -/
@[reassoc (attr := simp)]
lemma baseChangeLift_baseChangeFst {X : S.Alt} {T : S'.Alt} (a : T.left ⟶ X.left)
    (ha : a ≫ X.hom = T.hom ≫ g) : (baseChangeLift g a ha).hom.left ≫ baseChangeFst g X = a := by
  rw [← baseChangeι_fst, baseChangeLift_baseChangeι_assoc, pullback.lift_fst]

/-- Morphisms to a base change agree once their composites to `X` agree. -/
lemma baseChange_hom_ext {X : S.Alt} {T : S'.Alt} {φ ψ : T ⟶ (baseChange g).obj X}
    (h : φ.hom.left ≫ baseChangeFst g X = ψ.hom.left ≫ baseChangeFst g X) : φ = ψ := by
  ext
  apply (cancel_mono (baseChangeι g X)).mp
  apply pullback.hom_ext
  · simpa using h
  · simp [(w φ).trans (w ψ).symm]

/-- The base change of the terminal object `S_red` of alt/S is terminal in alt/S'. -/
noncomputable def isTerminalBaseChangeReduction : IsTerminal ((baseChange g).obj (reduction S)) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ baseChangeLift g (IsClosedImmersion.lift S.nilradical.subschemeι (T.hom ≫ g)
      (by simpa using (T.hom ≫ g).nilradical_le_ker)) (IsClosedImmersion.lift_fac _ _ _))
    fun T φ ↦ baseChange_hom_ext g <| (cancel_mono S.nilradical.subschemeι).mp <| by
      simp only [Category.assoc, baseChangeLift_baseChangeFst_assoc, IsClosedImmersion.lift_fac]
      exact (φ.hom.left ≫= baseChangeFst_hom g _).trans (w_assoc φ g)

instance : PreservesLimit (Functor.empty.{0} S.Alt) (baseChange g) :=
  preservesLimit_of_preserves_limit_cone (isTerminalReduction S)
    ((isLimitMapConeEmptyConeEquiv _ _).symm (isTerminalBaseChangeReduction g))

section Morphisms

variable {X Y : S.Alt} (f : Y ⟶ X)

/-- The morphism from the base change `(Y ×_S S')_red` to the ordinary fibre product
`Y ×_X (X ×_S S')_red`, induced by the projection to `Y` and the base change of `f : Y ⟶ X`. It is
a thickening. -/
noncomputable def baseChangeMapToPullback :
    ((baseChange g).obj Y).left ⟶ pullback f.hom.left (baseChangeFst g X) :=
  pullback.lift (baseChangeFst g Y) ((baseChange g).map f).hom.left
    (baseChange_map_hom_left_baseChangeFst g f).symm

/-- The morphism to the ordinary fibre product recovers the projection to `Y`. -/
@[reassoc (attr := simp)]
lemma baseChangeMapToPullback_fst :
    baseChangeMapToPullback g f ≫ pullback.fst f.hom.left (baseChangeFst g X) =
      baseChangeFst g Y :=
  pullback.lift_fst _ _ _

/-- The morphism to the ordinary fibre product recovers the base change of `f`. -/
@[reassoc (attr := simp)]
lemma baseChangeMapToPullback_snd :
    baseChangeMapToPullback g f ≫ pullback.snd f.hom.left (baseChangeFst g X) =
      ((baseChange g).map f).hom.left :=
  pullback.lift_snd _ _ _

/-- **The base change of a morphism is a fibre product up to nilpotents.** The morphism from
`(Y ×_S S')_red` to the ordinary fibre product `Y ×_X (X ×_S S')_red` is a thickening. -/
instance isThickening_baseChangeMapToPullback :
    TauCeti.AlgebraicGeometry.IsThickening (baseChangeMapToPullback g f) := by
  -- `Y ×_S S'` is the base change of `X ×_S S'` along `f`.
  have hY := (IsPullback.pullback_map_fst (pX' := Y.hom) (pX := X.hom) (iX := f.hom.left)
    (by simp) (IsPullback.id_vert g)).flip
  -- Hence `Y ×_X (X ×_S S')_red` is the base change of `Y ×_S S'` along the thickening
  -- `(X ×_S S')_red ⟶ X ×_S S'`, so its map `k` to `Y ×_S S'` is a thickening.
  have hX : IsPullback (pullback.fst f.hom.left (baseChangeFst g X))
      (pullback.snd f.hom.left (baseChangeFst g X)) f.hom.left
      (baseChangeι g X ≫ pullback.fst X.hom g) := by
    simpa using IsPullback.of_hasPullback f.hom.left (baseChangeFst g X)
  have hk := IsPullback.of_right' hX hY
  set k := hY.lift _ _ _
  have : TauCeti.AlgebraicGeometry.IsThickening k :=
    MorphismProperty.of_isPullback (P := @TauCeti.AlgebraicGeometry.IsThickening) hk.flip
      inferInstance
  -- Our morphism followed by `k` is the thickening `(Y ×_S S')_red ⟶ Y ×_S S'`.
  have hc : baseChangeMapToPullback g f ≫ k = baseChangeι g Y :=
    hY.hom_ext (by simp [k]) (by simp [k])
  have : TauCeti.AlgebraicGeometry.IsThickening (baseChangeMapToPullback g f ≫ k) := by
    rw [hc]
    infer_instance
  have := IsClosedImmersion.of_comp (baseChangeMapToPullback g f) k
  have hs := (baseChangeMapToPullback g f ≫ k).surjective
  rw [Scheme.Hom.comp_base, TopCat.coe_comp] at hs
  exact { surj := hs.of_comp_left k.isClosedEmbedding.injective }

/-- For a smooth morphism, the ordinary pullback over the reduced target is already reduced,
so the comparison from the reduced base change is an isomorphism. -/
instance isIso_baseChangeMapToPullback_of_smooth [Smooth f.hom.left] :
    IsIso (baseChangeMapToPullback g f) := by
  have : IsReduced (pullback f.hom.left (baseChangeFst g X)) :=
    (pullback.snd f.hom.left (baseChangeFst g X)).isReduced_of_smooth
  exact isIso_of_isClosedImmersion_of_surjective _

/-- For a smooth morphism of alterations the square with the projections to the original
schemes is cartesian in schemes. -/
theorem isPullback_baseChangeFst_of_smooth [Smooth f.hom.left] :
    IsPullback (baseChangeFst g Y) ((baseChange g).map f).hom.left f.hom.left
      (baseChangeFst g X) :=
  .of_iso_pullback ⟨(baseChange_map_hom_left_baseChangeFst g f).symm⟩
    (asIso (baseChangeMapToPullback g f)) (baseChangeMapToPullback_fst g f)
    (baseChangeMapToPullback_snd g f)

/-- The base change of an étale morphism of alt/S is étale. -/
instance etale_baseChange_map [Etale f.hom.left] : Etale ((baseChange g).map f).hom.left :=
  MorphismProperty.of_isPullback (isPullback_baseChangeFst_of_smooth g f) inferInstance

/-- The base change of a proper morphism of alt/S is proper. -/
instance isProper_baseChange_map [IsProper f.hom.left] :
    IsProper ((baseChange g).map f).hom.left := by
  rw [← baseChangeMapToPullback_snd]
  infer_instance

/-- The base change of a surjective morphism of alt/S is surjective. -/
instance surjective_baseChange_map [Surjective f.hom.left] :
    Surjective ((baseChange g).map f).hom.left := by
  rw [← baseChangeMapToPullback_snd]
  infer_instance

end Morphisms

variable [IsLocallyNoetherian S]

/-- **Base change preserves fibre products.** Over a locally noetherian base, flat base change
carries the fibre-product square `(X ×_Z Y)^md` of alt/S to a fibre-product square of alt/S'. -/
theorem isPullback_baseChange_map {X Y Z : S.Alt} (f : X ⟶ Z) (h : Y ⟶ Z) :
    IsPullback ((baseChange g).map (pullbackFst f h)) ((baseChange g).map (pullbackSnd f h))
      ((baseChange g).map f) ((baseChange g).map h) := by
  -- A cone over the base-changed cospan gives maps to `X` and `Y` over `g`, hence a map to the
  -- maximally dominating part of `X ×_Z Y` over `g`, since its source is reduced and maximally
  -- dominating over `S`.
  refine IsPullback.of_isLimit (c := PullbackCone.mk ((baseChange g).map (pullbackFst f h))
    ((baseChange g).map (pullbackSnd f h))
    (by rw [← Functor.map_comp, ← Functor.map_comp, (isPullback f h).w])) <|
    PullbackCone.IsLimit.mk _
      (fun s ↦ baseChangeLift g (Hom.liftDominantPart _
        (pullback.lift (s.fst.hom.left ≫ baseChangeFst g X) (s.snd.hom.left ≫ baseChangeFst g Y)
          (by simpa using congr($(s.condition).hom.left ≫ baseChangeFst g Z))) ?_) ?_)
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)
  · convert g.isMaximallyDominating_of_flat.comp s.pt.isMaximallyDominating using 1
    simp
  · simp
  · exact baseChange_hom_ext g (by simp)
  · exact baseChange_hom_ext g (by simp)
  · refine baseChange_hom_ext g ((cancel_mono (Hom.dominantPartι _)).mp (pullback.hom_ext ?_ ?_))
    · simpa using congr($(h₁).hom.left ≫ baseChangeFst g X)
    · simpa using congr($(h₂).hom.left ≫ baseChangeFst g Y)

instance : PreservesLimitsOfShape WalkingCospan (baseChange g) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f h _ ↦
    ⟨_, _, _, isPullback f h, isPullback_baseChange_map g f h⟩

/-- Over a locally noetherian base, flat base change of alterations preserves finite limits. -/
instance : PreservesFiniteLimits (baseChange g) :=
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (baseChange g)
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end AlgebraicGeometry.Scheme.Alt
