/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Comma.Over.IsPullback
import TauCeti.CategoryTheory.Comma.Over.OverClass

/-!
# Closed subschemes of a scheme over a base

If `X` is a scheme over `S` and `I` is an ideal sheaf on `X`, the closed subscheme `V(I)` is a
scheme over `S` through its inclusion `V(I) ⟶ X ⟶ S`, and the inclusion is then an
`S`-morphism. The same closed subscheme and inclusion are also given as an object and a morphism of
the category `Over S`, for a structure morphism `f : X ⟶ S` which is an explicit argument.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.instOverSubscheme`: the structure of scheme over `S`
  on `V(I)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.subschemeOver I f`: the closed subscheme `V(I)` as an
  object of `Over S`, for a morphism `f : X ⟶ S`.
* `AlgebraicGeometry.Scheme.IdealSheafData.subschemeOverι I f`: the inclusion of `V(I)` in `X`, as a
  morphism of `Over S`.
* `AlgebraicGeometry.Scheme.IdealSheafData.subschemeOverPointsEquiv I hg hp`: the sections of the
  base change `X'` of `X` to `S'` with a property which cuts out `V(I)` are the morphisms
  `S' ⟶ V(I)` over `S`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.over_eq_subschemeι_comp`: the structure morphism of
  `V(I)` is the inclusion followed by the structure morphism of `X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isProper_subscheme`: a closed subscheme of a scheme
  proper over `S` is proper over `S`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isOver_subschemeMap`: the morphism of closed subschemes
  induced by a morphism over `S` is a morphism over `S`. In particular this holds for the morphism
  between the reduced closures of `x` and `f x`
  (`AlgebraicGeometry.Scheme.Hom.isOver_closureMap`).
* `AlgebraicGeometry.Scheme.Hom.isOver_toImage`: the factorization of a morphism over `S` through
  its scheme-theoretic image is a morphism over `S`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isFinite_subschemeι_comp_of_finite_support`: a closed
  subscheme with finitely many points of a scheme locally of finite type over a field is finite
  over the field.
* `AlgebraicGeometry.Scheme.IdealSheafData.discreteTopology_subscheme`: a closed subscheme locally
  quasi-finite over a locally Artinian base has a discrete underlying space.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S : Scheme.{u}} [X.Over S] (I : X.IdealSheafData)

/-- A closed subscheme of a scheme over `S` is a scheme over `S` through its inclusion. -/
instance instOverSubscheme : I.subscheme.Over S :=
  ⟨I.subschemeι ≫ X ↘ S⟩

/-- The structure morphism of a closed subscheme over `S` is its inclusion followed by the
structure morphism of the ambient scheme. -/
-- Not `@[simp]`: `CategoryTheory.comp_over` with `isOver_subschemeι` rewrites the right side
-- back to the left side.
theorem over_eq_subschemeι_comp : I.subscheme ↘ S = I.subschemeι ≫ X ↘ S :=
  (rfl)

/-- The inclusion of a closed subscheme is a morphism over `S`. -/
instance isOver_subschemeι : I.subschemeι.IsOver S :=
  ⟨rfl⟩

/-- The morphism of closed subschemes induced by a morphism over `S` is a morphism over `S`. -/
instance isOver_subschemeMap {Y : Scheme.{u}} [Y.Over S] (J : Y.IdealSheafData) (f : X ⟶ Y)
    [f.IsOver S] (h : J ≤ I.map f) : (subschemeMap I J f h).IsOver S :=
  homIsOver_of_comp_eq J.subschemeι (subschemeMap_subschemeι I J f h)

/-- A closed subscheme of a scheme proper over `S` is proper over `S`. -/
instance isProper_subscheme [IsProper (X ↘ S)] : IsProper (I.subscheme ↘ S) := by
  rw [over_eq_subschemeι_comp]
  infer_instance

/-- A closed subscheme with finitely many points of a scheme locally of finite type over a field is
finite over the field. -/
theorem isFinite_subschemeι_comp_of_finite_support (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (I : X.IdealSheafData)
    (hI : (I.support : Set X).Finite) : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) := by
  -- The closed immersion `V(I) ⟶ X` maps the points of `V(I)` injectively into `I.support`.
  have : Finite I.subscheme := by
    have := hI.to_subtype
    refine Finite.of_injective (β := I.support)
      (fun z ↦ ⟨I.subschemeι z, by
        rw [← SetLike.mem_coe, ← I.range_subschemeι]; exact Set.mem_range_self z⟩) fun _ _ h ↦ ?_
    exact I.subschemeι.isClosedEmbedding.injective (congrArg Subtype.val h)
  have := LocallyQuasiFinite.of_finite_preimage_singleton (I.subschemeι ≫ X ↘ Spec (.of k))
    fun _ ↦ Set.toFinite _
  -- `V(I)` is finite, hence compact, so its morphism to the affine `Spec k` is quasi-compact.
  exact IsFinite.of_locallyQuasiFinite _

variable (S) in
/-- A closed subscheme locally quasi-finite over a locally Artinian base, for example finite over a
field, is locally Artinian, so its underlying space is discrete. -/
theorem discreteTopology_subscheme [IsLocallyArtinian S]
    [LocallyQuasiFinite (I.subschemeι ≫ X ↘ S)] : DiscreteTopology I.subscheme :=
  have : IsLocallyArtinian I.subscheme := .of_locallyQuasiFinite (I.subschemeι ≫ X ↘ S)
  inferInstance

/-! ### Closed subschemes as objects of `Over S` -/

section OverCategory

variable {X S : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ S)

/-- The closed subscheme `V(I)` of a scheme `X` over `S`, as an object of `Over S`. -/
abbrev subschemeOver : Over S :=
  Over.mk (I.subschemeι ≫ f)

/-- The inclusion of the closed subscheme `V(I)` in `X`, as a morphism of `Over S`. -/
def subschemeOverι : I.subschemeOver f ⟶ Over.mk f :=
  Over.homMk I.subschemeι

/-- The morphism of schemes underlying `subschemeOverι` is the inclusion of `V(I)`. -/
@[simp]
theorem subschemeOverι_left : (I.subschemeOverι f).left = I.subschemeι :=
  (rfl)

/-- The inclusion of `V(I)` in `X` is a closed immersion. -/
instance isClosedImmersion_subschemeOverι_left : IsClosedImmersion (I.subschemeOverι f).left := by
  rw [subschemeOverι_left]
  infer_instance

/-- The inclusion of `V(I)` in `X` is a monomorphism of `Over S`. -/
instance mono_subschemeOverι : Mono (I.subschemeOverι f) :=
  Over.mono_of_mono_left _

section Points

variable {I f} {X' S' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {s : S' ⟶ S}

variable (I) in
/-- **Sections of a base change in a closed subscheme.** Let `X'` be the base change of `X` along
`s : S' ⟶ S`, with projection `g : X' ⟶ X`, and let `p` be a property of the sections of `X'` over
`S'` which holds for a section `P` exactly when `P ≫ g` factors through the closed subscheme `V(I)`
of `X`. Then the sections with the property `p` are the morphisms `S' ⟶ V(I)` over `S`: a section
`P` corresponds to the morphism whose image in `X` is `P ≫ g`
(`subschemeOverPointsEquiv_apply_left_comp`). -/
def subschemeOverPointsEquiv (hg : IsPullback g f' f s)
    {p : (𝟙_ (Over S') ⟶ Over.mk f') → Prop} (hp : ∀ P, p P ↔ I ≤ (P.left ≫ g).ker) :
    {P // p P} ≃ (Over.mk s ⟶ I.subschemeOver f) where
  toFun P := TauCeti.closedImmersionOverLift (I.subschemeOverι f)
    ((Over.mapMkIso (Z := Over.mk s) (𝟙 S') (Category.id_comp s)).inv ≫
      Over.homEquivOfIsPullback (G := Over.mk f) (G' := Over.mk f') hg (𝟙_ (Over S')) P.val)
    (by simpa using (hp P.val).mp P.property)
  invFun y := ⟨(Over.homEquivOfIsPullback (G := Over.mk f) (G' := Over.mk f') hg
      (𝟙_ (Over S'))).symm ((Over.mapMkIso (Z := Over.mk s) (𝟙 S') (Category.id_comp s)).hom ≫ y ≫
        I.subschemeOverι f), by
    rw [hp, Over.homEquivOfIsPullback_symm_apply_left_comp]
    -- the image of `y` in `X` factors through the closed subscheme
    simpa using y.left.le_ker_comp I.subschemeι⟩
  left_inv P := by simp
  right_inv y := (cancel_mono (I.subschemeOverι f)).mp (by simp)

/-- The morphism to the closed subscheme attached to a section `P`, followed by the inclusion in
`X`, is `P ≫ g`. -/
@[reassoc (attr := simp)]
theorem subschemeOverPointsEquiv_apply_left_comp (hg : IsPullback g f' f s)
    {p : (𝟙_ (Over S') ⟶ Over.mk f') → Prop} (hp : ∀ P, p P ↔ I ≤ (P.left ≫ g).ker)
    (P : {P // p P}) :
    (I.subschemeOverPointsEquiv hg hp P).left ≫ I.subschemeι = P.val.left ≫ g := by
  simp [subschemeOverPointsEquiv]

/-- The section attached to a morphism `y` to the closed subscheme lies over the image of `y` in
`X`. -/
@[reassoc (attr := simp)]
theorem subschemeOverPointsEquiv_symm_apply_left_comp (hg : IsPullback g f' f s)
    {p : (𝟙_ (Over S') ⟶ Over.mk f') → Prop} (hp : ∀ P, p P ↔ I ≤ (P.left ≫ g).ker)
    (y : Over.mk s ⟶ I.subschemeOver f) :
    ((I.subschemeOverPointsEquiv hg hp).symm y).val.left ≫ g = y.left ≫ I.subschemeι := by
  simp [subschemeOverPointsEquiv]

end Points

end OverCategory

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

/-- The factorization of a morphism over `S` through its scheme-theoretic image is a morphism
over `S`. -/
instance isOver_toImage {X Y S : Scheme.{u}} [X.Over S] [Y.Over S] (f : X ⟶ Y) [f.IsOver S] :
    f.toImage.IsOver S :=
  ⟨by rw [IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, f.toImage_imageι,
    comp_over]⟩

/-- The morphism from the reduced closure of `x` to that of `f x` induced by a morphism `f` over `S`
is a morphism over `S`. -/
instance isOver_closureMap {X Y S : Scheme.{u}} [X.Over S] [Y.Over S] (f : X ⟶ Y) [f.IsOver S]
    (x : X) : (f.closureMap x).IsOver S :=
  homIsOver_of_comp_eq _ (f.closureMap_subschemeι x)

end AlgebraicGeometry.Scheme.Hom

end
