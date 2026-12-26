/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.Descent.Proper
public import TauCeti.AlgebraicGeometry.Descent.Representable
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
public import TauCeti.CategoryTheory.Monoidal.Mod.Faithful
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact
import TauCeti.AlgebraicGeometry.GroupScheme.Surjective.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Torsors under a group scheme

Let `G` be a group scheme over a scheme `S`, that is, a group object of `Over S`. Its functor of
points is a sheaf of groups `h_G` on the big fppf site `(Sch/S)_fppf`, whose underlying category is
`Over S` with the topology `Scheme.fppfTopology.over S`. A scheme `X` over `S` with an action of
`G` is a `G`-torsor, `(Scheme.fppfTopology.over S).IsTorsor G X`, when `(g, x) ↦ (g • x, x)` is an
isomorphism `G ×_S X ≅ X ×_S X` and `X` has sections fppf-locally on `S`. Its functor of points is
then a torsor under `h_G` (`CategoryTheory.GrothendieckTopology.IsTorsor.toTorsor`), whose class
lies in `CategoryTheory.Sheaf.NonabelianH1` of the sheaf of points; with the sheaf of points
valued in groups of the universe `u + 1` these classes are functorial in `G`. The comparison
between geometric torsors and torsors of sheaves, which is fully faithful, is developed for an
arbitrary subcanonical site in `TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj`.

This file supplies the scheme-theoretic input. A pseudo-torsor `X` whose structure morphism is
flat, surjective and locally of finite presentation is an fppf torsor: it trivialises over the fppf
covering `X ⟶ S` itself, along the tautological section. Conversely, the structure morphism of an
fppf torsor inherits from that of `G` every property that is stable under base change and descends
along fppf coverings: over an fppf covering `Z ⟶ S` on which `X` has a section, `X ×_S Z` is
isomorphic to `G ×_S Z`. So for `G` flat and locally of finite presentation, the fppf torsors are
exactly the pseudo-torsors which are flat, surjective and locally of finite presentation over `S`.

For any topology `J` on schemes, torsors for `J` are stable under base change. If the topology
`J.over S` is subcanonical, as it is for the fppf and fpqc topologies, then a torsor over `S` has
the trivial class exactly when its structure morphism has a section.

Let `J` be any topology on schemes coarser than the fpqc topology, and let `X` be a torsor for `J`,
that is, `(J.over S).IsTorsor G X`. Then the structure morphism of `X` inherits from that of `G`
every property that is stable under base change and descends along fpqc covers
(`TauCeti.AlgebraicGeometry.IsFpqcCover`). It is also surjective, so the empty scheme over a
nonempty base is never a torsor for `J`.

A pseudo-torsor whose structure morphism is an fpqc cover is an fpqc torsor. For `G` flat over `S`
the converse holds, so the fpqc torsors are exactly the pseudo-torsors which are fpqc covers of `S`.

For the fppf topology and `G` affine over `S`, every torsor under the sheaf of points `h_G` is the
functor of points of an fppf `G`-torsor affine over `S`, by fppf descent of schemes affine over the
base and Zariski gluing
(`CategoryTheory.Sheaf.Torsor.exists_isAffineHom_nonempty_representableBy`). So the functor of
points `CategoryTheory.GrothendieckTopology.toTorsorFunctor` is an equivalence between the category
of fppf `G`-torsors and the category of torsors under `h_G`. No Noetherian hypothesis on `S` and no
flatness of `G` is needed.

## Main declarations

* `TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul`: a pseudo-torsor which is flat, surjective and
  locally of finite presentation over `S` is an fppf torsor.
* `TauCeti.GroupScheme.isTorsor_fpqcTopology_of_isIso_leftSMul`: a pseudo-torsor whose structure
  morphism is an fpqc cover is an fpqc torsor.
* `CategoryTheory.MorphismProperty.of_isTorsor`: a property of the structure morphism of `G`
  which is stable under base change and descends along fppf coverings passes to every fppf
  `G`-torsor.
* `CategoryTheory.MorphismProperty.of_isTorsor_of_le_fpqcTopology`: the same for torsors for any
  topology coarser than the fpqc topology, if the property is stable under base change and descends
  along fpqc covers; in particular `surjective_of_isTorsor`, `flat_of_isTorsor`,
  `isAffineHom_of_isTorsor`, `locallyOfFinitePresentation_of_isTorsor`, `quasiCompact_of_isTorsor`,
  `isProper_of_isTorsor`, `smooth_of_isTorsor` and `smoothOfRelativeDimension_of_isTorsor`.
* `TauCeti.GroupScheme.quasiSeparated_of_isIso_leftSMul`: a pseudo-torsor under a group scheme
  quasi-separated over `S` is quasi-separated over `S`.
* `TauCeti.GroupScheme.isTorsor_iff`: for `G` flat and locally of finite presentation, the
  fppf torsors are the flat, surjective pseudo-torsors locally of finite presentation over `S`.
* `TauCeti.GroupScheme.isTorsor_fpqcTopology_iff`: for `G` flat, the fpqc torsors are the
  pseudo-torsors whose structure morphism is an fpqc cover.
* `TauCeti.GroupScheme.isTorsor_pullback_obj`: for any topology `J`, the base change of a torsor
  for `J` is a torsor for `J` under the base change of `G`.
* `TauCeti.GroupScheme.mk_toTorsor_eq_one_iff`: for a topology `J` with `J.over S` subcanonical, a
  torsor has the trivial class if and only if its structure morphism has a section.
* `TauCeti.GroupScheme.exists_comp_hom_eq_of_isTorsor`: an fppf torsor has a section over a single
  fppf covering `Z ⟶ S`.
* `TauCeti.GroupScheme.subsingleton_nonabelianH1_iff`: for `G` affine over `S`, there is a single
  class of fppf torsors under the sheaf of points of `G` if and only if every fppf `G`-torsor has a
  section.
* `TauCeti.GroupScheme.not_isTorsor_of_isEmpty`: the empty scheme over a nonempty base is not a
  torsor for any topology coarser than the fpqc topology.
* `TauCeti.GroupScheme.exists_isTorsor_nonempty_toTorsor_iso`: for `G` affine over `S`, every
  fppf torsor under the sheaf of points of `G` is the torsor of points of an fppf `G`-torsor affine
  over `S`.
* `TauCeti.GroupScheme.isEquivalence_toTorsorFunctor`: for `G` affine over `S`, the functor of
  points is an equivalence from fppf `G`-torsors to fppf torsors under the sheaf of points of `G`.

## References

* [The Stacks project, Definition 78.9.3 (04TY)](https://stacks.math.columbia.edu/tag/04TY).
* B. Poonen, *Rational points on varieties*, Section 5.12 and Section 6.5; Theorem 6.5.10 (i)
  for the representability of torsors under an affine group scheme.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj

universe w u

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}}

variable {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- A scheme `X` over `S` with an action of `G` for which `(g, x) ↦ (g • x, x)` is an isomorphism
`G ×_S X ≅ X ×_S X`, and whose structure morphism is flat, surjective and locally of finite
presentation, is a `G`-torsor for the fppf topology: it has a section over the fppf covering
`X ⟶ S`. -/
theorem isTorsor_of_isIso_leftSMul (h : IsIso (ModObj.leftSMul G.X X)) [Flat X.hom]
    [Surjective X.hom] [LocallyOfFinitePresentation X.hom] :
    (Scheme.fppfTopology.over S).IsTorsor G X where
  isIso_leftSMul := h
  coversTop := (Scheme.fppfTopology.coversTop_over_iff X).2
    (Precoverage.generate_mem_toGrothendieck X.hom.singleton_mem_fppfPrecoverage)

/-- A scheme `X` over `S` with an action of `G` for which `(g, x) ↦ (g • x, x)` is an isomorphism
`G ×_S X ≅ X ×_S X`, and whose structure morphism is an fpqc cover, is a `G`-torsor for the fpqc
topology. The group scheme `G` need not be flat. -/
theorem isTorsor_fpqcTopology_of_isIso_leftSMul (h : IsIso (ModObj.leftSMul G.X X))
    [IsFpqcCover X.hom] : (Scheme.fpqcTopology.over S).IsTorsor G X where
  isIso_leftSMul := h
  coversTop := (Scheme.fpqcTopology.coversTop_over_iff X).2
    ((isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology X.hom).1 ‹_›).2

/-- Let `J` be a topology on schemes for which `J.over S` is subcanonical. A `G`-torsor `X` over `S`
for `J` has the trivial class if and only if its structure morphism has a section (Stacks,
Lemma 21.4.2 (03AI)). -/
theorem mk_toTorsor_eq_one_iff {J : GrothendieckTopology Scheme.{u}} [(J.over S).Subcanonical]
    (h : (J.over S).IsTorsor G X) :
    Sheaf.NonabelianH1.mk (GrothendieckTopology.IsTorsor.toTorsor.{w} h) = 1 ↔
      ∃ s : S ⟶ X.left, s ≫ X.hom = 𝟙 S := by
  rw [GrothendieckTopology.IsTorsor.mk_toTorsor_eq_one_iff]
  exact ⟨fun ⟨s⟩ ↦ ⟨s.left, Over.w s⟩, fun ⟨s, hs⟩ ↦ ⟨Over.homMk s hs⟩⟩

/-- An fppf torsor `X` has a section `x` over a single fppf covering `q : Z ⟶ S`, a flat, surjective
morphism locally of finite presentation. -/
theorem exists_comp_hom_eq_of_isTorsor
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ S) (x : Z ⟶ X.left), Flat q ∧ Surjective q ∧
      LocallyOfFinitePresentation q ∧ x ≫ X.hom = q := by
  obtain ⟨R, hR, hRX⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1
    ((Scheme.fppfTopology.coversTop_over_iff X).1 h.coversTop)
  choose Y f hf hs using (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hR.1
  -- Each member of the covering family `R` factors through `X ⟶ S`.
  have hX (s : S) : ∃ x : Y s ⟶ X.left, x ≫ X.hom = f s :=
    (Sieve.generateSingleton_eq X.hom).le _ (hRX _ _ (hf s))
  choose x hx using hX
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  refine ⟨∐ Y, Limits.Sigma.desc f, Limits.Sigma.desc x,
    IsZariskiLocalAtSource.sigmaDesc fun s ↦ (hR.2 (hf s)).1,
    Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun s ↦
      Set.mem_iUnion.2 ⟨s, hs s⟩),
    IsZariskiLocalAtSource.sigmaDesc fun s ↦ (hR.2 (hf s)).2, ?_⟩
  ext1 s
  simp [hx]

end TauCeti.GroupScheme

namespace CategoryTheory.MorphismProperty

open TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- Let `P` be a property of morphisms of schemes which is stable under base change and descends
along flat, surjective morphisms locally of finite presentation. If the structure morphism of the
group scheme `G` has `P`, so does that of every fppf `G`-torsor `X`. -/
theorem of_isTorsor (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hG : P G.X.hom)
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) : P X.hom := by
  obtain ⟨Z, q, x, _, _, _, hx⟩ := TauCeti.GroupScheme.exists_comp_hom_eq_of_isTorsor h
  have := h.isIso_leftSMul
  exact of_isIso_leftSMul (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (CategoryTheory.Over.homMk x hx : CategoryTheory.Over.mk q ⟶ X) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ hG

/-- Let `J` be a topology coarser than the fpqc topology, and let `P` be a property of morphisms of
schemes that is stable under base change and descends along fpqc covers. If the structure morphism
of the group scheme `G` has `P`, so does that of every `G`-torsor `X` for `J`. For `J` the fppf
topology, `CategoryTheory.MorphismProperty.of_isTorsor` needs descent only along flat, surjective
morphisms locally of finite presentation. -/
theorem of_isTorsor_of_le_fpqcTopology (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.DescendsAlong @IsFpqcCover] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (hG : P G.X.hom) (h : (J.over S).IsTorsor G X) : P X.hom := by
  -- The morphism `X ⟶ S` generates a covering, so some fpqc cover `Z ⟶ S` factors through it.
  obtain ⟨Z, x, hx⟩ := X.hom.generate_singleton_mem_fpqcTopology_iff.1
    (hJ S ((J.coversTop_over_iff X).1 h.coversTop))
  have := h.isIso_leftSMul
  exact of_isIso_leftSMul (Q := @IsFpqcCover)
    (CategoryTheory.Over.homMk x : CategoryTheory.Over.mk (x ≫ X.hom) ⟶ X) hx hG

end CategoryTheory.MorphismProperty

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- A torsor for a topology coarser than the fpqc topology is surjective over the base. -/
theorem surjective_of_isTorsor {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) : Surjective X.hom := by
  have := IsFpqcCover.descendsAlong @Surjective
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @Surjective hJ inferInstance h

/-- The empty scheme over a nonempty base is not a `G`-torsor for any action and any topology
coarser than the fpqc topology. -/
theorem not_isTorsor_of_isEmpty [Nonempty S] [IsEmpty X.left] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) : ¬ (J.over S).IsTorsor G X := fun h ↦
  have : Nonempty X.left := (surjective_of_isTorsor hJ h).surj.nonempty
  not_isEmpty_of_nonempty X.left ‹_›

/-- A torsor under a flat group scheme, for a topology coarser than the fpqc topology, is flat over
the base. -/
theorem flat_of_isTorsor [Flat G.X.hom] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (h : (J.over S).IsTorsor G X) : Flat X.hom := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have := IsFpqcCover.descendsAlong @Flat
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @Flat hJ ‹_› h

/-- A torsor under a group scheme affine over the base, for a topology coarser than the fpqc
topology, is affine over the base. -/
theorem isAffineHom_of_isTorsor [IsAffineHom G.X.hom] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (h : (J.over S).IsTorsor G X) : IsAffineHom X.hom := by
  have := IsFpqcCover.descendsAlong @IsAffineHom
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @IsAffineHom hJ ‹_› h

/-- A torsor under a group scheme locally of finite presentation, for a topology coarser than the
fpqc topology, is locally of finite presentation over the base. -/
theorem locallyOfFinitePresentation_of_isTorsor [LocallyOfFinitePresentation G.X.hom]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) : LocallyOfFinitePresentation X.hom := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
      (Q := @RingHom.FinitePresentation)
  have := IsFpqcCover.descendsAlong @LocallyOfFinitePresentation
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @LocallyOfFinitePresentation hJ ‹_› h

/-- A torsor under a group scheme quasi-compact over the base, for a topology coarser than the fpqc
topology, is quasi-compact over the base. -/
theorem quasiCompact_of_isTorsor [QuasiCompact G.X.hom] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (h : (J.over S).IsTorsor G X) : QuasiCompact X.hom := by
  have := IsFpqcCover.descendsAlong @QuasiCompact
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @QuasiCompact hJ ‹_› h

/-- Let a group scheme `G` over `S` act on a scheme `X` over `S` such that `(g, x) ↦ (g • x, x)` is
an isomorphism `G ×_S X ≅ X ×_S X`. If `G` is quasi-separated over `S`, then so is `X`. In
particular this holds for a `G`-torsor for any topology. -/
theorem quasiSeparated_of_isIso_leftSMul (h : IsIso (ModObj.leftSMul G.X X))
    [QuasiSeparated G.X.hom] : QuasiSeparated X.hom := by
  -- The projection `X ×_S X ⟶ X` is isomorphic to `G ×_S X ⟶ X`, and the diagonal is a section.
  have : QuasiSeparated (Limits.pullback.snd X.hom X.hom) := by
    rw [← Over.snd_left, ← ModObj.inv_leftSMul_snd G.X, Over.comp_left, Over.snd_left]
    infer_instance
  have : QuasiCompact
      (Limits.pullback.diagonal X.hom ≫ Limits.pullback.snd X.hom X.hom) := by
    rw [Limits.pullback.diagonal_snd]
    infer_instance
  exact ⟨.of_comp _ (Limits.pullback.snd X.hom X.hom)⟩

/-- A torsor under a proper group scheme, for a topology coarser than the fpqc topology, is proper
over the base. -/
theorem isProper_of_isTorsor [IsProper G.X.hom] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (h : (J.over S).IsTorsor G X) : IsProper X.hom := by
  have := IsFpqcCover.descendsAlong @IsProper
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @IsProper hJ ‹_› h

/-- A torsor under a smooth group scheme, for a topology coarser than the fpqc topology, is smooth
over the base. -/
theorem smooth_of_isTorsor [Smooth G.X.hom] {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology) (h : (J.over S).IsTorsor G X) : Smooth X.hom := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{u} (Q := @RingHom.Smooth)
  have := IsFpqcCover.descendsAlong @Smooth
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology @Smooth hJ ‹_› h

/-- A torsor under a group scheme smooth of relative dimension `n`, for a topology coarser than the
fpqc topology, is smooth of relative dimension `n` over the base. -/
theorem smoothOfRelativeDimension_of_isTorsor {n : ℕ} [SmoothOfRelativeDimension n G.X.hom]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) : SmoothOfRelativeDimension n X.hom := by
  have := IsFpqcCover.descendsAlong (@SmoothOfRelativeDimension n)
  exact MorphismProperty.of_isTorsor_of_le_fpqcTopology (@SmoothOfRelativeDimension n) hJ ‹_› h

/-- For a group scheme `G` flat and locally of finite presentation over `S`, a scheme `X` over `S`
with an action of `G` is a `G`-torsor for the fppf topology if and only if
`(g, x) ↦ (g • x, x)` is an isomorphism `G ×_S X ≅ X ×_S X` and `X` is flat, surjective and
locally of finite presentation over `S`. -/
theorem isTorsor_iff [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    (Scheme.fppfTopology.over S).IsTorsor G X ↔ IsIso (ModObj.leftSMul G.X X) ∧ Flat X.hom ∧
      Surjective X.hom ∧ LocallyOfFinitePresentation X.hom := by
  refine ⟨fun h ↦ ⟨h.isIso_leftSMul,
    flat_of_isTorsor Scheme.fppfTopology_le_fpqcTopology h,
    surjective_of_isTorsor Scheme.fppfTopology_le_fpqcTopology h,
    locallyOfFinitePresentation_of_isTorsor Scheme.fppfTopology_le_fpqcTopology h⟩,
    fun ⟨h, _, _, _⟩ ↦ ?_⟩
  exact isTorsor_of_isIso_leftSMul h

/-- For a flat group scheme `G` over `S`, a scheme `X` over `S` with an action of `G` is a
`G`-torsor for the fpqc topology if and only if `(g, x) ↦ (g • x, x)` is an isomorphism
`G ×_S X ≅ X ×_S X` and `X ⟶ S` is an fpqc cover. -/
theorem isTorsor_fpqcTopology_iff [Flat G.X.hom] :
    (Scheme.fpqcTopology.over S).IsTorsor G X ↔
      IsIso (ModObj.leftSMul G.X X) ∧ IsFpqcCover X.hom := by
  refine ⟨fun h ↦ ⟨h.isIso_leftSMul, ?_⟩, fun ⟨h, _⟩ ↦ isTorsor_fpqcTopology_of_isIso_leftSMul h⟩
  exact (isFpqcCover_iff_flat_and_generate_singleton_mem_fpqcTopology X.hom).2
    ⟨flat_of_isTorsor le_rfl h, (Scheme.fpqcTopology.coversTop_over_iff X).1 h.coversTop⟩

open scoped Obj in
/-- Let `J` be any topology on schemes and `X` a `G`-torsor over `S` for `J`. The base change
`X ×_S S'` along a morphism `p : S' ⟶ S` is a torsor for `J` under the base change `G ×_S S'`,
acting by the base change of the action. -/
theorem isTorsor_pullback_obj {J : GrothendieckTopology Scheme.{u}} {S' : Scheme.{u}} (p : S' ⟶ S)
    (h : (J.over S).IsTorsor G X) :
    letI : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X) :=
      (Over.pullback p).modObjObj G.X X
    (J.over S').IsTorsor ((Over.pullback p).mapGrp.obj G) ((Over.pullback p).obj X) := by
  let : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X) :=
    (Over.pullback p).modObjObj G.X X
  refine ⟨?_, ?_⟩
  · -- The image of `(g, x) ↦ (g • x, x)` is the base-changed morphism up to the tensorators.
    have := h.isIso_leftSMul
    have hmap : IsIso ((Over.pullback p).map (ModObj.leftSMul G.X X)) := inferInstance
    rw [ModObj.leftSMul, Functor.map_lift_smul_snd, isIso_comp_left_iff,
      isIso_comp_right_iff] at hmap
    exact hmap
  · -- A morphism `Z ⟶ S'` whose composite with `p` factors through `X` factors through
    -- `X ×_S S'`, so the covering sieve generated by `X ⟶ S` pulls back into the sieve generated
    -- by `X ×_S S' ⟶ S'`.
    rw [GrothendieckTopology.coversTop_over_iff]
    refine J.superset_covering ?_
      (J.pullback_stable p ((J.coversTop_over_iff X).1 h.coversTop))
    rw [Sieve.generateSingleton_eq, Sieve.generateSingleton_eq]
    exact fun Z g ⟨x, hx⟩ ↦ ⟨Limits.pullback.lift x g hx, by simp⟩

section Representability

variable [IsAffineHom G.X.hom]

/-- **Torsors under an affine group scheme are representable.** For a group scheme `G` affine over
`S`, every torsor `P` under the sheaf of points of `G` on the big fppf site of `S` is the torsor of
points of an fppf `G`-torsor `X` affine over `S` (Poonen, Theorem 6.5.10 (i), here without
Noetherian hypotheses). -/
theorem exists_isTorsor_nonempty_toTorsor_iso
    (P : Sheaf.Torsor ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G)) :
    ∃ (X : Over S) (_ : ModObj G.X X) (h : (Scheme.fppfTopology.over S).IsTorsor G X),
      IsAffineHom X.hom ∧ Nonempty (GrothendieckTopology.IsTorsor.toTorsor.{w} h ≅ P) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := P.exists_isAffineHom_nonempty_representableBy
    (GrothendieckTopology.uliftYonedaGrpObjRepresentableBy G)
  exact ⟨X, P.modObjOfRepresentableBy e, P.isTorsor_of_representableBy e, hX,
    ⟨P.toTorsorIsoOfRepresentableBy e⟩⟩

/-- For a group scheme `G` affine over `S`, there is a single class of torsors under the sheaf of
points of `G` on the big fppf site of `S` if and only if every fppf `G`-torsor has a section over
`S`. -/
theorem subsingleton_nonabelianH1_iff :
    Subsingleton (Sheaf.NonabelianH1 ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G)) ↔
      ∀ (X : Over S) [ModObj G.X X], (Scheme.fppfTopology.over S).IsTorsor G X →
        ∃ s : S ⟶ X.left, s ≫ X.hom = 𝟙 S := by
  refine ⟨fun _ X _ h ↦ (mk_toTorsor_eq_one_iff.{w} h).1 (Subsingleton.elim _ _), fun H ↦
    subsingleton_of_forall_eq 1 fun c ↦ ?_⟩
  obtain ⟨P, rfl⟩ := Sheaf.NonabelianH1.mk_surjective c
  obtain ⟨X, _, h, -, ⟨e⟩⟩ := exists_isTorsor_nonempty_toTorsor_iso P
  rw [← Sheaf.NonabelianH1.mk_eq_mk_iff.2 ⟨e⟩]
  exact (mk_toTorsor_eq_one_iff h).2 (H X h)

/-- An object of the category of fppf `G`-torsors, for `G` affine over `S`, is affine over `S`. -/
instance isAffineHom_torsorProperty
    (X : ((Scheme.fppfTopology.over S).torsorProperty G).FullSubcategory) :
    IsAffineHom X.obj.X.hom :=
  isAffineHom_of_isTorsor Scheme.fppfTopology_le_fpqcTopology X.property

/-- For a group scheme `G` affine over `S`, the functor of points from fppf `G`-torsors to torsors
under the sheaf of points of `G` on the big fppf site of `S` is essentially surjective. -/
instance essSurj_toTorsorFunctor :
    ((Scheme.fppfTopology.over S).toTorsorFunctor.{w} G).EssSurj where
  mem_essImage P := (P.toTorsorFunctor_essImage_iff).2 <| by
    obtain ⟨X, -, ⟨e⟩⟩ := P.exists_isAffineHom_nonempty_representableBy
      (GrothendieckTopology.uliftYonedaGrpObjRepresentableBy G)
    exact e.isRepresentable

/-- For a group scheme `G` affine over `S`, the functor of points is an equivalence between the
category of fppf `G`-torsors, with `G`-equivariant morphisms, and the category of torsors under the
sheaf of points of `G` on the big fppf site of `S`. -/
instance isEquivalence_toTorsorFunctor :
    ((Scheme.fppfTopology.over S).toTorsorFunctor.{w} G).IsEquivalence where

end Representability

end TauCeti.GroupScheme
