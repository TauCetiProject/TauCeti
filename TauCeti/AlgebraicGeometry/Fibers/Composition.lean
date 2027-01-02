/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Fibres of a composite morphism

For morphisms of schemes `j : Y ⟶ X` and `f : X ⟶ S` and a point `s` of `S`, the
scheme-theoretic fibre `(j ≫ f)⁻¹(s) = Y ×_S Spec κ(s)` maps to the fibre `f⁻¹(s)` over
`Spec κ(s)`, and this map is the base change of `j` along the embedding `f⁻¹(s) ⟶ X` of the
fibre. If `j` is surjective or integral, so is the induced map of fibres.
A closed immersion `j` likewise induces closed immersions of fibres. This is how properties
tested on the fibres of `f` restrict to closed subschemes of `X`.

Integrality, separatedness, properness and smoothness of a given relative dimension pass to the
fibres. The embedding of a fibre is an isomorphism when `Spec κ(s) ⟶ S` is one
and a closed immersion when `s` is a closed point. Finally, it compares fibre ideals: over a closed
point the pulled-back ideal of the point cuts out the set-theoretic fibre, and a reduced fibre of
`f ≫ g` over the closed point `g y` has the same ideal as the fibre of `f` over the closed point
`y` when the two fibres have the same underlying set.

For a morphism `f : X ⟶ Y` over `S`, the fibre of `f` over a point `y` of `Y` is a base change of
the map `Xₛ ⟶ Yₛ` of fibres over the image `s` of `y` in `S`. Hence base-change-stable properties
pass from the fibres over `S` to the fibres over `Y`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.fiberCompMap j f s : (j ≫ f).fiber s ⟶ f.fiber s`: the map of
  fibres over `s`, compatible with the embeddings into `Y` and `X`
  (`Scheme.Hom.fiberCompMap_fiberι`) and with the maps to `Spec κ(s)`
  (`Scheme.Hom.fiberCompMap_fiberToSpecResidueField`);
* `AlgebraicGeometry.Scheme.Hom.fiberι_fiberCompMap_asFiber`: the map of fibres sends the point
  `y` of its fibre to `j y`;
* `AlgebraicGeometry.Scheme.Hom.isPullback_fiberCompMap`: the square formed by
  `fiberCompMap j f s`, `j` and the two fibre embeddings is cartesian;
* `AlgebraicGeometry.Scheme.Hom.isOpenImmersion_fiberCompMap`: an open immersion induces
  open immersions on fibres.
* `AlgebraicGeometry.Scheme.Hom.isIso_fiberCompMap_iff`: for an open immersion `j`, the fibre map
  is an isomorphism exactly when the image of `j` contains the fibre.
* `AlgebraicGeometry.Scheme.Hom.surjective_fiberCompMap` and
  `AlgebraicGeometry.Scheme.Hom.isIntegralHom_fiberCompMap`: the map of fibres inherits
  surjectivity and integrality, respectively, from `j`.
* `AlgebraicGeometry.Scheme.Hom.isProper_fiberToSpecResidueField` and
  `AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_fiberToSpecResidueField`: properness
  and smoothness of a given relative dimension pass to the residue-field fibres; likewise for
  morphisms locally of finite type
  (`AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField`).
* `AlgebraicGeometry.Scheme.Hom.isIntegralHom_fiberToSpecResidueField` gives integrality of
  the fibre structure maps over the residue fields when `f` is integral.
* `AlgebraicGeometry.Scheme.Hom.isIso_fiberι`: the embedding `f⁻¹(s) ⟶ X` of a fibre is an
  isomorphism when `Spec κ(s) ⟶ S` is one, for instance over the spectrum of a field.
* `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_fiberι`: the embedding of the fibre over a
  closed point is a closed immersion.
* `AlgebraicGeometry.Scheme.Hom.coe_support_comap_ker_fromSpecResidueField`: over a closed point
  `y`, the pullback along `f` of the ideal of `y` has support `f⁻¹ {y}`.
* `AlgebraicGeometry.Scheme.Hom.comap_ker_fromSpecResidueField_eq_of_comp`: a reduced fibre of
  `f ≫ g` over the closed point `g y` has the same ideal as the fibre of `f` over the closed point
  `y` when the two fibres have the same underlying set.
* `CategoryTheory.Over.Hom.fiberToSpecResidueField_mem`: the fibre of a morphism over `S` at a
  point `y` inherits base-change-stable properties from its map of fibres over the image of `y`.

## References

* The equality of fibre ideals for a reduced composite fibre adapts
  `QPainleve/AlgebraicGeometry/IdealSheaf/ResidueField.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S : Scheme.{u}}

/-- A base-change-stable property of the restriction to the fibre of `g` through `y`
passes to the fibre of `f` at `y`. -/
theorem fiberToSpecResidueField_mem_of_pullback_fiberι (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (f : X ⟶ Y) (g : Y ⟶ S) (y : Y)
    (h : P (pullback.snd f (g.fiberι (g y)))) : P (f.fiberToSpecResidueField y) := by
  unfold Scheme.Hom.fiberToSpecResidueField
  exact MorphismProperty.pullback_snd_of_comp_eq f (g.fiberι (g y)) (g.asFiberHom y)
    (g.asFiberHom_fiberι y) h

/-- The fibres of a separated morphism are separated over the residue fields. -/
instance isSeparated_fiberToSpecResidueField (f : X ⟶ S) [IsSeparated f] (s : S) :
    IsSeparated (f.fiberToSpecResidueField s) :=
  inferInstanceAs (IsSeparated (pullback.snd f (S.fromSpecResidueField s)))

/-- The fibres of a proper morphism are proper over the residue fields. -/
instance isProper_fiberToSpecResidueField (f : X ⟶ S) [IsProper f] (s : S) :
    IsProper (f.fiberToSpecResidueField s) :=
  -- The residue-field structure map is definitionally the second pullback projection.
  inferInstanceAs (IsProper (pullback.snd f (S.fromSpecResidueField s)))

/-- A morphism smooth of relative dimension `n` has fibres smooth of relative dimension `n`
over their residue fields. -/
instance smoothOfRelativeDimension_fiberToSpecResidueField (n : ℕ) (f : X ⟶ S)
    [SmoothOfRelativeDimension n f] (s : S) :
    SmoothOfRelativeDimension n (f.fiberToSpecResidueField s) :=
  -- Use the second projection instance for the defining pullback of the fibre.
  inferInstanceAs (SmoothOfRelativeDimension n (pullback.snd f (S.fromSpecResidueField s)))

/-- The fibres of a morphism locally of finite type are locally of finite type over the residue
fields: `f.fiberToSpecResidueField s` is by definition the base change `pullback.snd` of `f`. -/
instance locallyOfFiniteType_fiberToSpecResidueField (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))

/-- The fibres of a universally closed morphism are universally closed over the residue fields:
`f.fiberToSpecResidueField s` is by definition the base change `pullback.snd` of `f`. -/
instance universallyClosed_fiberToSpecResidueField (f : X ⟶ S) [UniversallyClosed f] (s : S) :
    UniversallyClosed (f.fiberToSpecResidueField s) :=
  inferInstanceAs (UniversallyClosed (pullback.snd _ _))

/-- The fibres of a quasi-separated morphism are quasi-separated over the residue fields:
`f.fiberToSpecResidueField s` is by definition the base change `pullback.snd` of `f`. -/
instance quasiSeparated_fiberToSpecResidueField (f : X ⟶ S) [QuasiSeparated f] (s : S) :
    QuasiSeparated (f.fiberToSpecResidueField s) :=
  inferInstanceAs (QuasiSeparated (pullback.snd _ _))

/-- The structure morphism of a fibre of an integral morphism is integral. -/
instance isIntegralHom_fiberToSpecResidueField (f : X ⟶ Y) [IsIntegralHom f] (y : Y) :
    IsIntegralHom (f.fiberToSpecResidueField y) :=
  -- The structure map is the second projection in the defining pullback of the fibre.
  inferInstanceAs (IsIntegralHom (pullback.snd f (Y.fromSpecResidueField y)))

/-- The embedding `f⁻¹(s) ⟶ X` of the fibre of `f : X ⟶ S` over `s` is an isomorphism when
`Spec κ(s) ⟶ S` is one: it is the base change of `Spec κ(s) ⟶ S` along `f`. -/
instance isIso_fiberι (f : X ⟶ S) (s : S) [IsIso (S.fromSpecResidueField s)] :
    IsIso (f.fiberι s) := by
  unfold Scheme.Hom.fiberι
  exact pullback_fst_iso_of_right_iso _ _

/-- The embedding `f⁻¹(s) ⟶ X` of the fibre of `f : X ⟶ S` over a closed point `s` is a closed
immersion: it is the base change along `f` of the closed immersion `Spec κ(s) ⟶ S`. -/
theorem isClosedImmersion_fiberι (f : X ⟶ S) {s : S} (hs : IsClosed ({s} : Set S)) :
    IsClosedImmersion (f.fiberι s) :=
  have := isClosed_singleton_iff_isClosedImmersion.mp hs
  -- By definition, `f.fiberι s` is the first projection of the pullback along `Spec κ(s) ⟶ S`.
  inferInstanceAs (IsClosedImmersion (pullback.fst f (S.fromSpecResidueField s)))

/-- The fibre over `s` of a composite `j ≫ f` maps to the fibre of `f` over `s`. It is the base
change of `j` along the embedding of the fibre of `f` (`Scheme.Hom.isPullback_fiberCompMap`). -/
def fiberCompMap (j : Y ⟶ X) (f : X ⟶ S) (s : S) : (j ≫ f).fiber s ⟶ f.fiber s :=
  pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The map of fibres `fiberCompMap j f s` lies over `j`. -/
@[reassoc (attr := simp)]
lemma fiberCompMap_fiberι (j : Y ⟶ X) (f : X ⟶ S) (s : S) :
    j.fiberCompMap f s ≫ f.fiberι s = (j ≫ f).fiberι s ≫ j :=
  pullback.lift_fst _ _ _

/-- The map from the fibre of `j ≫ f` through `y` to the fibre of `f` sends the point `y` to
`j y`. -/
theorem fiberι_fiberCompMap_asFiber (j : Y ⟶ X) (f : X ⟶ S) (y : Y) :
    f.fiberι ((j ≫ f) y) (j.fiberCompMap f ((j ≫ f) y) ((j ≫ f).asFiber y)) = j y := by
  rw [← comp_apply, fiberCompMap_fiberι, comp_apply, fiberι_asFiber]

/-- The map of fibres `fiberCompMap j f s` lies over `Spec κ(s)`. -/
@[reassoc (attr := simp)]
lemma fiberCompMap_fiberToSpecResidueField (j : Y ⟶ X) (f : X ⟶ S) (s : S) :
    j.fiberCompMap f s ≫ f.fiberToSpecResidueField s = (j ≫ f).fiberToSpecResidueField s :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The fibre over `s` of a composite `j ≫ f` is the base change of `j` along the embedding of
the fibre of `f` over `s`. -/
theorem isPullback_fiberCompMap (j : Y ⟶ X) (f : X ⟶ S) (s : S) :
    IsPullback (j.fiberCompMap f s) ((j ≫ f).fiberι s) (f.fiberι s) j := by
  refine .of_right (h₁₂ := f.fiberToSpecResidueField s) (h₂₂ := f) ?_
    (fiberCompMap_fiberι j f s) (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip
  rw [fiberCompMap_fiberToSpecResidueField]
  exact (IsPullback.of_hasPullback (j ≫ f) (S.fromSpecResidueField s)).flip

/-- A closed immersion `j` induces closed immersions of the fibres of `j ≫ f` into those of
`f`. -/
instance isClosedImmersion_fiberCompMap (j : Y ⟶ X) [IsClosedImmersion j] (f : X ⟶ S) (s : S) :
    IsClosedImmersion (j.fiberCompMap f s) :=
  MorphismProperty.of_isPullback (isPullback_fiberCompMap j f s).flip ‹_›

/-- An open immersion induces open immersions on the fibres. -/
instance isOpenImmersion_fiberCompMap (j : Y ⟶ X) [IsOpenImmersion j] (f : X ⟶ S) (s : S) :
    IsOpenImmersion (j.fiberCompMap f s) :=
  MorphismProperty.of_isPullback (isPullback_fiberCompMap j f s).flip ‹_›

/-- An open immersion induces an isomorphism on a fibre exactly when its image contains
that fibre. -/
-- The containment condition is a geometric criterion, not a simp normal form for IsIso.
theorem isIso_fiberCompMap_iff {X Y S : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ S) (s : S) :
    IsIso (j.fiberCompMap f s) ↔ f ⁻¹' {s} ⊆ Set.range j := by
  rw [isIso_iff_isOpenImmersion_and_surjective,
    and_iff_right (isOpenImmersion_fiberCompMap j f s), surjective_iff]
  rw [← Set.range_eq_univ, Scheme.Pullback.range_fst_of_isPullback (j.isPullback_fiberCompMap f s)]
  rw [Set.preimage_eq_univ_iff, f.range_fiberι s]

/-- A surjection `j` induces surjections from the fibres of `j ≫ f` onto those of `f`. -/
instance surjective_fiberCompMap (j : Y ⟶ X) [Surjective j] (f : X ⟶ S) (s : S) :
    Surjective (j.fiberCompMap f s) :=
  MorphismProperty.of_isPullback (isPullback_fiberCompMap j f s).flip ‹_›

/-- An integral morphism `j` induces integral maps from the fibres of `j ≫ f` to those of `f`. -/
instance isIntegralHom_fiberCompMap (j : Y ⟶ X) [IsIntegralHom j] (f : X ⟶ S) (s : S) :
    IsIntegralHom (j.fiberCompMap f s) :=
  MorphismProperty.of_isPullback (isPullback_fiberCompMap j f s).flip ‹_›

open Scheme.IdealSheafData in
/-- Over a closed point `y`, the pullback along `f` of the ideal of `y` cuts out the
set-theoretic fibre `f⁻¹ {y}`. -/
theorem coe_support_comap_ker_fromSpecResidueField (f : X ⟶ Y) {y : Y}
    (hy : IsClosed ({y} : Set Y)) :
    (((Y.fromSpecResidueField y).ker.comap f).support : Set X) = f ⁻¹' {y} := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  rw [support_comap, TopologicalSpace.Closeds.coe_preimage, support_ker,
    Scheme.range_fromSpecResidueField, hy.closure_eq]

open Scheme.IdealSheafData in
/-- If the fibre of `f ≫ g` over the closed point `g y` is reduced and has the same underlying set
as the fibre of `f` over the closed point `y`, the two fibre ideals in the source agree. -/
theorem comap_ker_fromSpecResidueField_eq_of_comp (f : X ⟶ Y) (g : Y ⟶ S) {y : Y}
    (hy : IsClosed ({y} : Set Y)) (hgy : IsClosed ({g y} : Set S))
    (hpre : f ⁻¹' {y} = (f ≫ g) ⁻¹' {g y})
    (hred : IsReduced (((S.fromSpecResidueField (g y)).ker.comap (f ≫ g)).subscheme)) :
    (Y.fromSpecResidueField y).ker.comap f =
      (S.fromSpecResidueField (g y)).ker.comap (f ≫ g) := by
  let I := (Y.fromSpecResidueField y).ker.comap f
  let J := (S.fromSpecResidueField (g y)).ker.comap (f ≫ g)
  have := isClosed_singleton_iff_isClosedImmersion.mp hgy
  have hsupport : I.support = J.support := SetLike.coe_injective (by
    rw [f.coe_support_comap_ker_fromSpecResidueField hy,
      (f ≫ g).coe_support_comap_ker_fromSpecResidueField hgy, hpre])
  have hle : (S.fromSpecResidueField (g y)).ker.comap g ≤ (Y.fromSpecResidueField y).ker := by
    rw [← le_map_iff_comap_le, map_ker, ← g.SpecMap_residueFieldMap_fromSpecResidueField]
    exact le_ker_comp _ _
  refine le_antisymm ((le_radical I).trans_eq ?_) ?_
  · rw [← vanishingIdeal_support, hsupport, vanishingIdeal_support]
    exact J.isReduced_subscheme_iff_radical_eq.mp hred
  · rw [comap_comp]
    exact comap_mono f hle

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Over.Hom

open AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}

/-- The fibre of `f.left` over `y` inherits base-change-stable properties from the map on
fibres over the image of `y` in the base scheme. -/
theorem fiberToSpecResidueField_mem {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] (f : X ⟶ Y) (y : Y.left)
    (h : P ((Over.pullback (S.fromSpecResidueField (Y.hom y))).map f).left) :
    P (f.left.fiberToSpecResidueField y) := by
  have hbase : IsPullback (X.hom.fiberι (Y.hom y))
      ((Over.pullback (S.fromSpecResidueField (Y.hom y))).map f).left f.left
      (Y.hom.fiberι (Y.hom y)) := by
    unfold Scheme.Hom.fiberι
    exact (Over.isPullback_pullback_map_left (S.fromSpecResidueField (Y.hom y)) f).flip
  apply f.left.fiberToSpecResidueField_mem_of_pullback_fiberι P Y.hom y
  have hp := (P.cancel_left_of_respectsIso hbase.isoPullback.inv _).mpr h
  rw [hbase.isoPullback_inv_snd] at hp
  exact hp

end CategoryTheory.Over.Hom
