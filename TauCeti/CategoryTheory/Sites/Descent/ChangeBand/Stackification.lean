/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Banding.Stackification
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Lift
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.Universal

/-!
# Change of band of an abelian gerbe

Let `F` be a gerbe on a site, banded by a sheaf of abelian groups `A`, and let `φ : A ⟶ B` be a
homomorphism of sheaves of abelian groups. The *change of band* `φ_* F` is the stackification of
the change-of-band prestack `changeBandPrestack`, with the stackified `B`-banding, and with the
morphism `toChangeBand : F ⟶ φ_* F` compatible with `φ`.

It is a gerbe (`isGerbe_changeBand`) when the stackification is a stack, and it is universal among
`B`-banded gerbes under `F` (`changeBandUniversal`): for every `B`-banded stack in groupoids `G`,
in particular every `B`-banded gerbe, precomposition with `toChangeBand` is an equivalence from the
groupoid of band-preserving morphisms `φ_* F ⟶ G` to the groupoid of morphisms `F ⟶ G` compatible
with `φ`.

The universal property combines the one of the stackification with the extension
`changeBandLift` of compatible transformations to the change-of-band prestack. A modification
between restrictions to `F` extends uniquely, because the arrows of the change-of-band prestack are
locally translates of arrows of `F` and band-preserving transformations commute with translation.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.AbelianBanding`:

* `changeBand`: the change of band `φ_* F`, with its banding `changeBandBanding`.
* `toChangeBand`: the morphism `F ⟶ φ_* F`, with `bandCompatible_toChangeBand`.
* `isGerbe_changeBand`: the change of band is a gerbe.
* `changeBandPrecomp`, `changeBandUniversal`: the universal property.
* `changeBandDesc`: the extension of a compatible transformation, with the restriction isomorphism
  `toChangeBandCompChangeBandDescIso`.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Theorem 31.7.
* J. Giraud, *Cohomologie non abélienne*, Chapitre IV, §2.3.
-/

public noncomputable section

universe w t v u v' u'

open CategoryTheory Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace AbelianBanding

open TauCeti.Stack

variable [HasPullbacks C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{t, max (t + 1) u v}}
  {A B : Sheaf J AddCommGrpCat.{t}} (b : F.AbelianBanding J A) [F.IsGerbe J] (φ : A ⟶ B)
  [∀ U : C, HasWeakSheafify (J.over U) (Type t)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type t)]

/-- **The change of band** `φ_* F` of an `A`-banded gerbe `F` along `φ : A ⟶ B`: the
stackification of the change-of-band prestack with its `B`-banding (`changeBandBanding`).
It is a gerbe when every covering sieve contains a `Type t`-indexed covering family
(`isGerbe_changeBand`). -/
-- An abbreviation, so that instances about the stackification, and about its unit, apply.
abbrev changeBand : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{t, max (t + 1) u v} :=
  TauCeti.Stack.stackification.{t, t, max (t + 1) u v} J (b.changeBandPrestack φ)

instance isPrestack_changeBand : (b.changeBand φ).IsPrestack J :=
  isPrestack_stackification.{t} J _

instance isGroupoid_changeBand_obj (U : LocallyDiscrete Cᵒᵖ) :
    IsGroupoid ((b.changeBand φ).obj U) :=
  isGroupoid_stackification_obj.{t} J _ U

/-- The `B`-banding of the change of band: the stackification of `changeBandPrestackBanding`. -/
def changeBandBanding : (b.changeBand φ).AbelianBanding J B :=
  (b.changeBandPrestackBanding φ).stackification.{t, v, u, t, t, t}

/-- The morphism `F ⟶ φ_* F` from a gerbe to its change of band: the comparison with the
change-of-band prestack followed by the unit of the stackification. -/
def toChangeBand : F ⟶ b.changeBand φ :=
  b.toChangeBandPrestack φ ≫ toStackification.{t, t, t} J (b.changeBandPrestack φ)

lemma toChangeBand_def :
    b.toChangeBand φ =
      b.toChangeBandPrestack φ ≫ toStackification.{t, t, t} J (b.changeBandPrestack φ) :=
  (rfl)

/-- The unit of the stackification of the change-of-band prestack preserves the bands. -/
instance bandPreserving_toStackification_changeBandPrestack :
    BandPreserving (b.changeBandPrestackBanding φ) (b.changeBandBanding φ)
      (toStackification.{t, t, t} J (b.changeBandPrestack φ)) :=
  bandPreserving_toStackification.{t, v, u, t, t, t} _

/-- The morphism to the change of band is compatible with `φ`. -/
instance bandCompatible_toChangeBand :
    BandCompatible φ b (b.changeBandBanding φ) (b.toChangeBand φ) := by
  have := BandCompatible.comp (bF := b) (b.changeBandPrestackBanding φ) φ (𝟙 B)
    (b.toChangeBandPrestack φ) (toStackification.{t, t, t} J (b.changeBandPrestack φ))
    (bH := b.changeBandBanding φ)
  rw [Category.comp_id] at this
  exact this

/-- The morphism to the change of band is locally essentially surjective. -/
instance isLocallyEssSurj_toChangeBand : (b.toChangeBand φ).IsLocallyEssSurj J :=
  have := isLocallyEssSurj_toStackification.{t, t, t} J (b.changeBandPrestack φ)
  have : (b.toChangeBandPrestack φ).IsLocallyEssSurj J :=
    StrongTrans.isLocallyEssSurj_of_essSurj _ fun U ↦ by
      rw [toChangeBandPrestack_app_toFunctor]
      exact b.essSurj_toChangeBandFiber φ
  StrongTrans.isLocallyEssSurj_comp _ _

/-- **The change of band of a gerbe is a gerbe**, when every covering sieve contains a covering
sieve generated by a family indexed by a type in `Type t`, so that the stackification is a
stack. -/
theorem isGerbe_changeBand
    (hJ : ∀ ⦃U : C⦄, ∀ R ∈ J U, ∃ (ι : Type t) (X : ι → C) (f : ∀ i, X i ⟶ U),
      Sieve.ofArrows X f ∈ J U ∧ Sieve.ofArrows X f ≤ R) :
    (b.changeBand φ).IsGerbe J :=
  have : (b.changeBand φ).IsStack J :=
    isStack_stackification (J := J) (F := b.changeBandPrestack φ) hJ
  have := isLocallyEssSurj_toStackification.{t, t, t} J (b.changeBandPrestack φ)
  StrongTrans.isGerbe_of_isLocallyEssSurj (toStackification.{t, t, t} J (b.changeBandPrestack φ))
    (b.exists_covering_nonempty_changeBandPrestack φ)
    (b.exists_covering_iso_changeBandPrestack φ)

section Universal

variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{t, max (t + 1) u v}}
  (bG : G.AbelianBanding J B)

/-- Precomposition with `toChangeBand`, from band-preserving morphisms out of the change of band
to morphisms out of `F` compatible with `φ`. -/
-- The body is exposed so that the functor is precomposition with `toChangeBand` by definition.
@[expose] def changeBandPrecomp :
    BandedMorphism.HomCategory (b.changeBandBanding φ) bG ⥤
      BandedMorphism.CompatibleHomCategory φ b bG :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ precomp G (b.toChangeBand φ)) fun θ ↦ by
    simpa using BandCompatible.comp (b.changeBandBanding φ) φ (𝟙 B) (b.toChangeBand φ) θ.obj

@[simp]
lemma changeBandPrecomp_obj_obj (θ : BandedMorphism.HomCategory (b.changeBandBanding φ) bG) :
    ((b.changeBandPrecomp φ bG).obj θ).obj = b.toChangeBand φ ≫ θ.obj := (rfl)

@[simp]
lemma changeBandPrecomp_map_hom {θ θ' : BandedMorphism.HomCategory (b.changeBandBanding φ) bG}
    (m : θ ⟶ θ') :
    ((b.changeBandPrecomp φ bG).map m).hom = b.toChangeBand φ ◁ m.hom := (rfl)

variable [G.IsStack J]

/-- The extension of a `φ`-compatible transformation `ψ : F ⟶ G` to the change of band,
obtained by extending to the change-of-band prestack and then to its stackification. -/
def changeBandDesc (ψ : F ⟶ G) [BandCompatible φ b bG ψ] : b.changeBand φ ⟶ G :=
  stackificationLift.{t, t, t} J (b.changeBandLift φ bG ψ)

/-- The extension of a compatible transformation to the change of band preserves the bands. -/
instance bandPreserving_changeBandDesc (ψ : F ⟶ G) [BandCompatible φ b bG ψ] :
    BandPreserving (b.changeBandBanding φ) bG (b.changeBandDesc φ bG ψ) :=
  (bandPreserving_stackificationLift_iff _ bG _).2 inferInstance

/-- The extension to the change of band restricts to the original compatible transformation. -/
def toChangeBandCompChangeBandDescIso (ψ : F ⟶ G) [BandCompatible φ b bG ψ] :
    b.toChangeBand φ ≫ b.changeBandDesc φ bG ψ ≅ ψ :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (toStackificationCompStackificationLiftIso.{t}
    J (b.changeBandLift φ bG ψ)) ≪≫ b.toChangeBandPrestackCompChangeBandLiftIso φ bG ψ

variable [∀ U : C, IsGroupoid (G.obj (.mk (op U)))]

instance faithful_changeBandPrecomp : (b.changeBandPrecomp φ bG).Faithful :=
  have := StrongTrans.faithful_precomp G (b.toChangeBand φ) J
  inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ precomp G (b.toChangeBand φ))
    _).Faithful

instance full_changeBandPrecomp : (b.changeBandPrecomp φ bG).Full where
  map_surjective {θ θ'} m := by
    -- Split `toChangeBand` into the comparison with the prestack and the unit of the
    -- stackification: extend `m` first to the prestack, then to the stackification.
    let Γ : b.toChangeBandPrestack φ ≫ toStackification.{t, t, t} J (b.changeBandPrestack φ) ≫
        θ.obj ⟶ b.toChangeBandPrestack φ ≫
          toStackification.{t, t, t} J (b.changeBandPrestack φ) ≫ θ'.obj :=
      (α_ _ _ _).inv ≫ m.hom ≫ (α_ _ _ _).hom
    have : BandPreserving (b.changeBandPrestackBanding φ) bG
        (toStackification.{t, t, t} J (b.changeBandPrestack φ) ≫ θ.obj) :=
      BandPreserving.comp (b.changeBandBanding φ) _ _
    have : BandPreserving (b.changeBandPrestackBanding φ) bG
        (toStackification.{t, t, t} J (b.changeBandPrestack φ) ≫ θ'.obj) :=
      BandPreserving.comp (b.changeBandBanding φ) _ _
    let n₁ : toStackification.{t, t, t} J (b.changeBandPrestack φ) ≫ θ.obj ⟶
        toStackification.{t, t, t} J (b.changeBandPrestack φ) ≫ θ'.obj :=
      b.changeBandPrestackHomMk φ bG Γ
    have h₁ : b.toChangeBandPrestack φ ◁ n₁ = Γ := by
      ext a : 2
      -- The two component formulas reduce to the same arrow because the comparison functor
      -- inserts the changed-band object constructor and the extension projects its input back.
      refine NatTrans.ext (funext fun x ↦ ?_)
      simp only [StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app]
      exact Eq.refl ((Γ.as.app a).toNatTrans.app x)
    obtain ⟨n, hn⟩ :=
      (precomp G (toStackification.{t, t, t} J (b.changeBandPrestack φ))).map_surjective n₁
    rw [Bicategory.precomp_map] at hn
    refine ⟨ObjectProperty.homMk n, ObjectProperty.hom_ext _ ?_⟩
    have h₂ := (congrArg (b.toChangeBandPrestack φ ◁ ·) hn).trans h₁
    rw [changeBandPrecomp_map_hom, ObjectProperty.homMk_hom]
    -- Unfold the unit in the endpoints as well as in the whiskering, so the dependent hom
    -- types agree when the whiskering is split.
    change (b.toChangeBandPrestack φ ≫ toStackification.{t, t, t} J (b.changeBandPrestack φ)) ◁
      n = m.hom
    rw [comp_whiskerLeft, h₂]
    simp only [Γ, Category.assoc, Iso.hom_inv_id_assoc]
    -- The final associators are indexed by the inclusion's value at `θ'` and by `θ'.obj`.
    -- These agree by unfolding the full subcategory inclusion.
    exact (Category.assoc _ _ _).trans
      ((congrArg (m.hom ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

instance essSurj_changeBandPrecomp : (b.changeBandPrecomp φ bG).EssSurj where
  mem_essImage ψ :=
    ⟨BandedMorphism.HomCategory.mk (b.changeBandDesc φ bG ψ.obj),
      ⟨ObjectProperty.isoMk _ (b.toChangeBandCompChangeBandDescIso φ bG ψ.obj)⟩⟩

instance isEquivalence_changeBandPrecomp : (b.changeBandPrecomp φ bG).IsEquivalence where

/-- **The universal property of the change of band** (Olsson, Theorem 31.7): for every `B`-banded
stack in groupoids `G`, in particular every `B`-banded gerbe, precomposition with
`toChangeBand : F ⟶ φ_* F` is an equivalence from the groupoid of band-preserving morphisms
`φ_* F ⟶ G` to the groupoid of morphisms `F ⟶ G` compatible with `φ`. -/
def changeBandUniversal :
    BandedMorphism.HomCategory (b.changeBandBanding φ) bG ≌
      BandedMorphism.CompatibleHomCategory φ b bG :=
  (b.changeBandPrecomp φ bG).asEquivalence

@[simp]
lemma changeBandUniversal_functor :
    (b.changeBandUniversal φ bG).functor = b.changeBandPrecomp φ bG := (rfl)

end Universal

end AbelianBanding

end CategoryTheory.Pseudofunctor
