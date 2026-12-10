/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Alteration.Pullback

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

## Main definitions and results

* `AlgebraicGeometry.Scheme.Alt.baseChange g`: the functor `X ↦ (X ×_S S')_red`, with the closed
  immersion `AlgebraicGeometry.Scheme.Alt.baseChangeι` into the fibre product.
* `AlgebraicGeometry.Scheme.Alt.baseChangeLift`: the morphism to a base change induced by a
  morphism of schemes over `g`; `AlgebraicGeometry.Scheme.Alt.baseChange_hom_ext` is the uniqueness.
* `AlgebraicGeometry.Scheme.Alt.isTerminalBaseChangeReduction`: the base change of `S_red` is
  terminal in alt/S'.
* `AlgebraicGeometry.Scheme.Alt.isPullback_baseChange_map`: base change carries fibre-product
  squares of alt/S to fibre-product squares of alt/S'.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
  Proposition 1.2.3, in *Travaux de Gabber*, Astérisque **363–364** (2014).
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

/-- The base change lies over `X` compatibly with `g`. -/
@[reassoc (attr := simp)]
lemma baseChangeι_fst_hom (X : S.Alt) :
    baseChangeι g X ≫ pullback.fst X.hom g ≫ X.hom = ((baseChange g).obj X).hom ≫ g := by
  rw [pullback.condition, baseChangeι_snd_assoc]

/-- The base change of a morphism is the restriction of the induced map of fibre products. -/
@[reassoc (attr := simp)]
lemma baseChange_map_hom_left_baseChangeι {X Y : S.Alt} (φ : X ⟶ Y) :
    ((baseChange g).map φ).hom.left ≫ baseChangeι g Y =
      baseChangeι g X ≫ pullback.map _ _ _ _ φ.hom.left (𝟙 S') (𝟙 S) (by simp) (by simp) :=
  IsClosedImmersion.lift_fac (baseChangeι g Y) _ _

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

/-- Morphisms to a base change agree once their composites to `X` agree. -/
lemma baseChange_hom_ext {X : S.Alt} {T : S'.Alt} {φ ψ : T ⟶ (baseChange g).obj X}
    (h : φ.hom.left ≫ baseChangeι g X ≫ pullback.fst X.hom g =
      ψ.hom.left ≫ baseChangeι g X ≫ pullback.fst X.hom g) : φ = ψ := by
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
      simp only [Category.assoc, baseChangeLift_baseChangeι_assoc, pullback.lift_fst,
        IsClosedImmersion.lift_fac]
      rw [← w φ, ← baseChangeι_snd, Category.assoc, Category.assoc]
      exact congrArg (φ.hom.left ≫ baseChangeι g _ ≫ ·) pullback.condition

instance : PreservesLimit (Functor.empty.{0} S.Alt) (baseChange g) :=
  preservesLimit_of_preserves_limit_cone (isTerminalReduction S)
    ((isLimitMapConeEmptyConeEquiv _ _).symm (isTerminalBaseChangeReduction g))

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
        (pullback.lift (s.fst.hom.left ≫ baseChangeι g X ≫ pullback.fst X.hom g)
          (s.snd.hom.left ≫ baseChangeι g Y ≫ pullback.fst Y.hom g)
          (by simpa using congrArg (fun φ ↦ φ.hom.left ≫ baseChangeι g Z ≫
            pullback.fst Z.hom g) s.condition)) ?_) ?_)
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)
  · convert g.isMaximallyDominating_of_flat.comp s.pt.isMaximallyDominating using 1
    simp
  · simp
  · exact baseChange_hom_ext g (by simp)
  · exact baseChange_hom_ext g (by simp)
  · refine baseChange_hom_ext g ((cancel_mono (Hom.dominantPartι _)).mp (pullback.hom_ext ?_ ?_))
    · simpa using congrArg (fun φ ↦ φ.hom.left ≫ baseChangeι g X ≫ pullback.fst X.hom g) h₁
    · simpa using congrArg (fun φ ↦ φ.hom.left ≫ baseChangeι g Y ≫ pullback.fst Y.hom g) h₂

instance : PreservesLimitsOfShape WalkingCospan (baseChange g) :=
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f h _ ↦
    ⟨_, _, _, isPullback f h, isPullback_baseChange_map g f h⟩

/-- Over a locally noetherian base, flat base change of alterations preserves finite limits. -/
instance : PreservesFiniteLimits (baseChange g) :=
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (baseChange g)
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end AlgebraicGeometry.Scheme.Alt
