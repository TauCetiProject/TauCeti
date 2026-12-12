/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Alteration
public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating

import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.Topology.Sober

/-!
# Alterations of possibly reducible schemes

A morphism `f : X ⟶ Y` is *finite over the generic points* of `Y` if its base change
`X ×_Y η_Y ⟶ η_Y` to the scheme of generic points `η_Y` of `Y` is finite. It is a *noetherian
alteration* if it is moreover proper, surjective and maximally dominating. This is the notion of
alteration used by Temkin and by Illusie–Laszlo–Orgogozo for noetherian schemes that need not be
irreducible; the definitions make sense for all schemes.

Finiteness over the generic points can be tested on the fibres over the component-generic points.
For a proper morphism it spreads out: the morphism is then finite over an open subscheme
containing every component-generic point of the target. Consequently, from an irreducible source
the noetherian alterations are exactly the alterations of
`TauCeti.AlgebraicGeometry.IsAlteration`, which are proper, dominant and finite over a nonempty
open; for instance, a modification of an irreducible scheme is a noetherian alteration. Noetherian
alterations compose.

The morphism `𝔸¹ ⊔ Spec k ⟶ 𝔸¹` that sends the extra point to the origin is proper, surjective
and finite, but not maximally dominating, so it is not a noetherian alteration; this is why the
comparison with `IsAlteration` requires an irreducible source.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsFiniteOverGenericPoints f`: the base change of `f` to the
  scheme of generic points of its target is finite.
* `AlgebraicGeometry.Scheme.Hom.IsNoetherianAlteration f`: `f` is proper, surjective, maximally
  dominating and finite over the generic points of its target.

## Main results

* `Scheme.Hom.isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField`:
  finiteness over the generic points is finiteness of the fibres over the component-generic
  points.
* `AlgebraicGeometry.Scheme.Hom.isFiniteOverGenericPoints_iff_forall_finite_preimage_singleton`:
  for morphisms locally of finite type, it says that the fibres over the component-generic
  points are finite sets.
* `Scheme.Hom.IsFiniteOverGenericPoints.pullback_fst_comp_comp`: if `f ≫ c` and `g ≫ c` are
  finite over the generic points of `W`, so is `X ×_Z Y ⟶ W`; nothing is assumed of `c : Z ⟶ W`.
* `Scheme.Hom.IsFiniteOverGenericPoints.pullback_snd`: finiteness over the generic points is
  stable under base change along maximally dominating morphisms, for instance flat ones.
* `Scheme.Hom.isFiniteOverGenericPoints_of_isFinite_morphismRestrict`: a morphism finite over an
  open subscheme containing the component-generic points is finite over the generic points.
* `Scheme.Hom.isFiniteOverGenericPoints_iff_exists_isFinite_morphismRestrict`:
  a proper morphism is finite over the generic points exactly when it is finite over an open
  subscheme containing them.
* `AlgebraicGeometry.Scheme.Hom.IsNoetherianAlteration.residueDegree_pos`: the generic degrees
  `[κ(x) : κ(f x)]` of a noetherian alteration, at the component-generic points `x` of its source,
  are positive.
* `AlgebraicGeometry.Scheme.Hom.IsNoetherianAlteration.comp`: noetherian alterations compose.
* `AlgebraicGeometry.Scheme.Hom.isNoetherianAlteration_iff_isAlteration`: from an irreducible
  source, noetherian alterations are the alterations of `TauCeti.AlgebraicGeometry.IsAlteration`.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §4.1.2.
* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014), Exposé II,
  Définition 1.1.2, and Exposé X, §3.3.1.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` is *finite over the generic points* of `Y` if its base change
`X ×_Y η_Y ⟶ η_Y` to the scheme of generic points of `Y` is finite. -/
def IsFiniteOverGenericPoints (f : X ⟶ Y) : Prop :=
  IsFinite (pullback.snd f Y.fromGenericPointScheme)

/-- Finiteness over the generic points is finiteness of the base change to the scheme of generic
points. -/
theorem isFiniteOverGenericPoints_iff (f : X ⟶ Y) :
    f.IsFiniteOverGenericPoints ↔ IsFinite (pullback.snd f Y.fromGenericPointScheme) :=
  Iff.rfl

/-- A morphism is finite over the generic points of its target exactly when its fibre over each
component-generic point `y` is finite over `Spec κ(y)`. -/
theorem isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField (f : X ⟶ Y) :
    f.IsFiniteOverGenericPoints ↔
      ∀ y ∈ genericPoints Y, IsFinite (f.fiberToSpecResidueField y) := by
  have key (y : genericPoints Y) :
      let ι := Sigma.ι (fun y : genericPoints Y ↦ Spec (Y.residueField y)) y
      IsFinite (pullback.snd (pullback.snd f Y.fromGenericPointScheme) ι) ↔
        IsFinite (f.fiberToSpecResidueField y) := by
    intro ι
    have h : IsPullback (pullback.fst _ ι ≫ pullback.fst _ _)
        (pullback.snd (pullback.snd f Y.fromGenericPointScheme) ι) f
        (Y.fromSpecResidueField y) := by
      rw [← Y.ι_fromGenericPointScheme y]
      exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)
    -- `f.fiberToSpecResidueField y` is by definition the second projection of this pullback.
    rw [← h.isoPullback_hom_snd, MorphismProperty.cancel_left_of_respectsIso @IsFinite]
    simp only [fiberToSpecResidueField, fiber]
  rw [isFiniteOverGenericPoints_iff, IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite)
    (sigmaOpenCover fun y : genericPoints Y ↦ Spec (Y.residueField y))]
  exact ⟨fun h y hy ↦ (key ⟨y, hy⟩).mp (h ⟨y, hy⟩),
    fun h ⟨y, hy⟩ ↦ (key ⟨y, hy⟩).mpr (h y hy)⟩

/-- A morphism locally of finite type is finite over the generic points of its target exactly
when its fibres over the component-generic points are finite sets. -/
theorem isFiniteOverGenericPoints_iff_forall_finite_preimage_singleton (f : X ⟶ Y)
    [LocallyOfFiniteType f] :
    f.IsFiniteOverGenericPoints ↔ ∀ y ∈ genericPoints Y, (f ⁻¹' {y}).Finite := by
  simp only [isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField,
    isFinite_fiberToSpecResidueField_iff_finite_preimage_singleton]

/-- A finite morphism is finite over the generic points of its target. -/
theorem isFiniteOverGenericPoints_of_isFinite (f : X ⟶ Y) [IsFinite f] :
    f.IsFiniteOverGenericPoints := by
  rw [isFiniteOverGenericPoints_iff]
  infer_instance

/-- If `f` is finite over the generic points of its target, every point of `X` lying over a
component-generic point of `Y` is a component-generic point of `X`. -/
theorem IsFiniteOverGenericPoints.mem_genericPoints {f : X ⟶ Y}
    (hf : f.IsFiniteOverGenericPoints) {x : X} (hx : f x ∈ genericPoints Y) :
    x ∈ genericPoints X := by
  have := (f.isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField.mp hf) _ hx
  have : DiscreteTopology (f ⁻¹' {f x}) :=
    isDiscrete_iff_discreteTopology.mp
      (f.isDiscrete_preimage_singleton_of_isFinite_fiberToSpecResidueField (f x))
  refine TauCeti.mem_genericPoints_iff.mpr fun x' hx' ↦ ?_
  have hfx' : f x' = f x := TauCeti.mem_genericPoints_iff.mp hx _ (hx'.map f.continuous)
  exact congrArg Subtype.val
    (((subtype_specializes_iff (p := (· ∈ f ⁻¹' {f x})) ⟨x', hfx'⟩ ⟨x, rfl⟩).mpr hx').eq)

/-- **Generic degrees are positive.** If a morphism locally of finite type is finite over the
generic points of its target, its residue degree `[κ(x) : κ(f x)]` is positive at every point `x`
lying over a component-generic point of the target: the residue field extension is finite. -/
theorem IsFiniteOverGenericPoints.residueDegree_pos {f : X ⟶ Y} [LocallyOfFiniteType f]
    (hf : f.IsFiniteOverGenericPoints) {x : X} (hx : f x ∈ genericPoints Y) :
    0 < f.residueDegree x := by
  have := (f.isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField.mp hf) _ hx
  exact (f.residueDegree_pos_iff x).mpr
    (f.quasiFiniteAt_of_isFinite_fiberToSpecResidueField (x := x)).finite_residueField

/-- A composite of morphisms locally of finite type that are finite over the generic points of
their targets is finite over the generic points of its target. -/
theorem IsFiniteOverGenericPoints.comp {f : X ⟶ Y} {g : Y ⟶ Z} [LocallyOfFiniteType f]
    [LocallyOfFiniteType g]
    (hg : g.IsFiniteOverGenericPoints) (hf : f.IsFiniteOverGenericPoints) :
    (f ≫ g).IsFiniteOverGenericPoints := by
  have hg' := g.isFiniteOverGenericPoints_iff_forall_finite_preimage_singleton.mp hg
  rw [isFiniteOverGenericPoints_iff_forall_finite_preimage_singleton] at hf ⊢
  intro z hz
  rw [comp_base, TopCat.coe_comp, preimage_comp]
  exact (hg' z hz).preimage' fun y hy ↦ hf y (hg.mem_genericPoints (by rwa [hy]))

/-- If a composite is maximally dominating and its second map is finite over generic points,
then its first map is maximally dominating. -/
theorem IsMaximallyDominating.of_comp_of_isFiniteOverGenericPoints {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : (f ≫ g).IsMaximallyDominating) (hg : g.IsFiniteOverGenericPoints) :
    f.IsMaximallyDominating := by
  rw [isMaximallyDominating_iff] at hfg ⊢
  exact fun x hx ↦ hg.mem_genericPoints (hfg x hx)

/-- If `f ≫ g` is finite over the generic points and `g` is maximally dominating, then `f`
is finite over the generic points. -/
theorem IsFiniteOverGenericPoints.of_comp_of_isMaximallyDominating
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : (f ≫ g).IsFiniteOverGenericPoints) (hg : g.IsMaximallyDominating) :
    f.IsFiniteOverGenericPoints := by
  rw [isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField]
  intro y hy
  have := ((f ≫ g).isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField.mp
    hfg) (g y) (g.isMaximallyDominating_iff.mp hg y hy)
  exact f.isFinite_fiberToSpecResidueField_of_comp g y

/-- An immersion is finite over the generic points of its target: being injective, it has at
most one point over each point of its target. -/
theorem isFiniteOverGenericPoints_of_isImmersion (f : X ⟶ Y) [IsImmersion f] :
    f.IsFiniteOverGenericPoints := by
  rw [isFiniteOverGenericPoints_iff_forall_finite_preimage_singleton]
  exact fun y _ ↦ (Set.subsingleton_singleton.preimage f.isEmbedding.injective).finite

/-- An immersion followed by a morphism finite over the generic points is finite over the
generic points: over each component-generic point the fibre of the target is finite over a field,
hence discrete, so the immersion becomes a closed immersion there. -/
theorem IsFiniteOverGenericPoints.comp_of_isImmersion {i : X ⟶ Y} {g : Y ⟶ Z} [IsImmersion i]
    (hg : g.IsFiniteOverGenericPoints) : (i ≫ g).IsFiniteOverGenericPoints := by
  rw [isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField] at hg ⊢
  intro z hz
  let p := Z.fromSpecResidueField z
  -- `fiberToSpecResidueField` is by definition the second projection of the fibre product.
  have : IsFinite (pullback.snd g p) := hg z hz
  have : IsLocallyArtinian (pullback g p) := .of_locallyQuasiFinite (pullback.snd g p)
  have : IsClosedImmersion (pullback.snd i (pullback.fst g p)) :=
    .of_isPreimmersion _ (isClosed_discrete _)
  simp only [fiberToSpecResidueField, fiber]
  rw [← pullbackRightPullbackFstIso_inv_snd_snd,
    MorphismProperty.cancel_left_of_respectsIso @IsFinite]
  infer_instance

/-- **Fibre products.** If `f : X ⟶ Z` and `g : Y ⟶ Z` are finite over the generic points of
`Z`, so is the fibre product `X ×_Z Y ⟶ Z`. -/
theorem IsFiniteOverGenericPoints.pullback_fst_comp {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f.IsFiniteOverGenericPoints) (hg : g.IsFiniteOverGenericPoints) :
    (pullback.fst f g ≫ f).IsFiniteOverGenericPoints := by
  rw [isFiniteOverGenericPoints_iff] at hf hg ⊢
  have hX := IsPullback.of_hasPullback f Z.fromGenericPointScheme
  -- Over the generic points, `X ×_Z Y` maps to the base change of `X` by the base change of `g`.
  have hM := (IsPullback.of_bot'
    (IsPullback.of_hasPullback (pullback.fst f g ≫ f) Z.fromGenericPointScheme) hX).paste_horiz
    (IsPullback.of_hasPullback f g).flip
  rw [hX.w] at hM
  have hu := MorphismProperty.of_isPullback
    (IsPullback.of_right' hM (IsPullback.of_hasPullback g Z.fromGenericPointScheme)) hg
  have h := MorphismProperty.comp_mem _ _ _ hu hf
  rwa [IsPullback.lift_snd] at h

/-- **Relative fibre products.** Let `f : X ⟶ Z` and `g : Y ⟶ Z` be morphisms over `c : Z ⟶ W`
such that `f ≫ c` and `g ≫ c` are finite over the generic points of `W`. Then the fibre product
`X ×_Z Y ⟶ W` is finite over the generic points of `W`. No condition on `c` is needed, since
`X ×_Z Y ⟶ X ×_W Y` is an immersion. -/
theorem IsFiniteOverGenericPoints.pullback_fst_comp_comp {W : Scheme.{u}} {f : X ⟶ Z}
    {g : Y ⟶ Z} {c : Z ⟶ W}
    (hf : (f ≫ c).IsFiniteOverGenericPoints) (hg : (g ≫ c).IsFiniteOverGenericPoints) :
    (pullback.fst f g ≫ f ≫ c).IsFiniteOverGenericPoints := by
  have h := (hf.pullback_fst_comp hg).comp_of_isImmersion (i := pullback.mapDesc f g c)
  rwa [pullback.mapDesc, pullback.lift_fst_assoc] at h

/-- **Base change.** If `f : X ⟶ Z` is finite over the generic points of `Z` and `g : Y ⟶ Z`
is maximally dominating (for instance flat), the base change `X ×_Z Y ⟶ Y` is finite over the
generic points of `Y`: over the scheme of generic points of `Y`, it is a base change of the
restriction of `f` to the generic points of `Z`. -/
theorem IsFiniteOverGenericPoints.pullback_snd {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f.IsFiniteOverGenericPoints) (hg : g.IsMaximallyDominating) :
    (pullback.snd f g).IsFiniteOverGenericPoints := by
  rw [isFiniteOverGenericPoints_iff] at hf ⊢
  have h := (IsPullback.of_hasPullback (pullback.snd f g) Y.fromGenericPointScheme).paste_horiz
    (IsPullback.of_hasPullback f g)
  rw [← hg.genericPointSchemeMap_fromGenericPointScheme] at h
  exact MorphismProperty.of_isPullback
    (h.of_right' (IsPullback.of_hasPullback f Z.fromGenericPointScheme)) hf

/-- A morphism that is finite over an open subscheme of its target containing every
component-generic point is finite over the generic points of its target. -/
theorem isFiniteOverGenericPoints_of_isFinite_morphismRestrict (f : X ⟶ Y) {U : Y.Opens}
    (hU : genericPoints Y ⊆ U) [IsFinite (f ∣_ U)] : f.IsFiniteOverGenericPoints := by
  have hG : range Y.fromGenericPointScheme ⊆ range U.ι := by simpa using hU
  have h := (IsPullback.of_hasPullback (f ∣_ U) (IsOpenImmersion.lift U.ι _ hG)).paste_horiz
    (isPullback_morphismRestrict f U).flip
  rw [IsOpenImmersion.lift_fac] at h
  rw [isFiniteOverGenericPoints_iff,
    ← MorphismProperty.cancel_left_of_respectsIso @IsFinite h.isoPullback.hom,
    h.isoPullback_hom_snd]
  exact MorphismProperty.of_isPullback (.of_hasPullback _ _) ‹_›

/-- **Spreading out finiteness from the generic points.** A proper morphism is finite over the
generic points of its target exactly when it is finite over an open subscheme of the target
containing every component-generic point. -/
theorem isFiniteOverGenericPoints_iff_exists_isFinite_morphismRestrict (f : X ⟶ Y)
    [IsProper f] :
    f.IsFiniteOverGenericPoints ↔ ∃ U : Y.Opens, genericPoints Y ⊆ U ∧ IsFinite (f ∣_ U) := by
  refine ⟨fun hf ↦ ?_, fun ⟨U, hU, _⟩ ↦ f.isFiniteOverGenericPoints_of_isFinite_morphismRestrict hU⟩
  rw [isFiniteOverGenericPoints_iff_forall_isFinite_fiberToSpecResidueField] at hf
  -- Spread out at each component-generic point (Stacks 02UP), then glue the opens.
  choose V hyV hV using fun y : genericPoints Y ↦
    have := hf y y.property
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y
      (f.finite_preimage_singleton_of_isFinite_fiberToSpecResidueField y)
  exact ⟨⨆ y, V y, fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV _⟩,
    IsZariskiLocalAtTarget.restrict_iSup @IsFinite hV⟩

/-- A morphism `f : X ⟶ Y` is a *noetherian alteration* if it is proper, surjective, maximally
dominating and finite over the generic points of its target, that is, its base change to the
scheme of generic points of `Y` is finite. This is the notion of alteration for noetherian schemes
that need not be irreducible (Temkin, §4.1.2; Illusie–Laszlo–Orgogozo, Exposé X, §3.3.1). -/
structure IsNoetherianAlteration (f : X ⟶ Y) : Prop where
  isProper : IsProper f
  surjective : Surjective f
  isMaximallyDominating : f.IsMaximallyDominating
  isFiniteOverGenericPoints : f.IsFiniteOverGenericPoints

/-- A noetherian alteration is a proper, surjective, maximally dominating morphism that is finite
over the generic points of its target. -/
theorem isNoetherianAlteration_iff (f : X ⟶ Y) :
    f.IsNoetherianAlteration ↔ IsProper f ∧ Surjective f ∧ f.IsMaximallyDominating ∧
      f.IsFiniteOverGenericPoints :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A composite of noetherian alterations is a noetherian alteration. -/
theorem IsNoetherianAlteration.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : g.IsNoetherianAlteration)
    (hf : f.IsNoetherianAlteration) : (f ≫ g).IsNoetherianAlteration := by
  have := hf.isProper
  have := hf.surjective
  have := hg.isProper
  have := hg.surjective
  exact ⟨inferInstance, inferInstance, hg.isMaximallyDominating.comp hf.isMaximallyDominating,
    hg.isFiniteOverGenericPoints.comp hf.isFiniteOverGenericPoints⟩

/-- **Generic degrees of a noetherian alteration are positive.** At every component-generic point
`x` of the source of a noetherian alteration `f`, the residue field extension `κ(f x) ⟶ κ(x)` is
finite, so the generic degree `[κ(x) : κ(f x)]` is positive. -/
theorem IsNoetherianAlteration.residueDegree_pos {f : X ⟶ Y} (hf : f.IsNoetherianAlteration)
    {x : X} (hx : x ∈ genericPoints X) : 0 < f.residueDegree x :=
  have := hf.isProper
  hf.isFiniteOverGenericPoints.residueDegree_pos
    (f.isMaximallyDominating_iff.mp hf.isMaximallyDominating x hx)

/-- A finite surjective maximally dominating morphism is a noetherian alteration. -/
theorem isNoetherianAlteration_of_isFinite (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (hf : f.IsMaximallyDominating) : f.IsNoetherianAlteration :=
  ⟨inferInstance, inferInstance, hf, f.isFiniteOverGenericPoints_of_isFinite⟩

/-- The identity of a scheme is a noetherian alteration. -/
theorem _root_.AlgebraicGeometry.Scheme.isNoetherianAlteration_id (X : Scheme.{u}) :
    IsNoetherianAlteration (𝟙 X) :=
  isNoetherianAlteration_of_isFinite _ X.isMaximallyDominating_id

/-- **Comparison with alterations of integral schemes.** A morphism from an irreducible scheme is
a noetherian alteration exactly when it is an alteration in the sense of
`TauCeti.AlgebraicGeometry.IsAlteration`: proper, dominant and finite over a nonempty open. -/
theorem isNoetherianAlteration_iff_isAlteration [IrreducibleSpace X] (f : X ⟶ Y) :
    f.IsNoetherianAlteration ↔ TauCeti.AlgebraicGeometry.IsAlteration f := by
  rw [TauCeti.AlgebraicGeometry.isAlteration_iff]
  constructor
  · rintro ⟨_, _, hmd, hfin⟩
    obtain ⟨U, hU, _⟩ :=
      (isFiniteOverGenericPoints_iff_exists_isFinite_morphismRestrict f).mp hfin
    exact ⟨inferInstance, inferInstance, U,
      ⟨_, hU (f.isMaximallyDominating_iff_genericPoint_mem.mp hmd)⟩, inferInstance⟩
  · rintro ⟨_, _, U, hU, _⟩
    have := f.irreducibleSpace_of_isDominant
    refine ⟨inferInstance, inferInstance, isMaximallyDominating_of_isDominant f,
      f.isFiniteOverGenericPoints_of_isFinite_morphismRestrict (U := U) ?_⟩
    rw [genericPoints_eq_singleton, singleton_subset_iff]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by rwa [univ_inter])

/-- A modification of an irreducible scheme is a noetherian alteration. -/
theorem isNoetherianAlteration_of_isModification [IrreducibleSpace X] (f : X ⟶ Y)
    [TauCeti.AlgebraicGeometry.IsModification f] : f.IsNoetherianAlteration := by
  have : Nonempty Y := ⟨f (Nonempty.some inferInstance)⟩
  exact (isNoetherianAlteration_iff_isAlteration f).mpr inferInstance

end AlgebraicGeometry.Scheme.Hom
