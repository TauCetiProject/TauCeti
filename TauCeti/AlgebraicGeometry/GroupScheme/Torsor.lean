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
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.CategoryTheory.Comma.Over.Pullback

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
flat, surjective and locally of finite presentation is a torsor: it trivialises over the fppf
covering `X ⟶ S` itself, along the tautological section. Conversely, the structure morphism of a
torsor inherits from that of `G` every property that is stable under base change and descends
along fppf coverings: over an fppf covering `Z ⟶ S` on which `X` has a section, `X ×_S Z` is
isomorphic to `G ×_S Z`. So for `G` flat and locally of finite presentation, the torsors are
exactly the pseudo-torsors which are flat, surjective and locally of finite presentation over `S`.
Torsors are stable under base change, a torsor is trivial exactly when its structure morphism has
a section, and the empty scheme over a nonempty base is never a torsor.

For `G` affine over `S`, every torsor under the sheaf of points `h_G` is the functor of points of
a `G`-torsor affine over `S`, by fppf descent of schemes affine over the base and Zariski gluing
(`CategoryTheory.Sheaf.Torsor.exists_isAffineHom_nonempty_representableBy`). So the functor of
points `CategoryTheory.GrothendieckTopology.toTorsorFunctor` is an equivalence between the
category of `G`-torsors and the category of torsors under `h_G`. No Noetherian hypothesis on `S`
and no flatness of `G` is needed.

## Main declarations

* `TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul`: a pseudo-torsor which is flat, surjective and
  locally of finite presentation over `S` is a torsor.
* `CategoryTheory.MorphismProperty.of_isTorsor`: a property of the structure morphism of `G`
  which is stable under base change and descends along fppf coverings passes to every `G`-torsor;
  in particular `flat_of_isTorsor`, `surjective_of_isTorsor`,
  `locallyOfFinitePresentation_of_isTorsor`, `isProper_of_isTorsor`, `smooth_of_isTorsor` and
  `smoothOfRelativeDimension_of_isTorsor`.
* `TauCeti.GroupScheme.isTorsor_iff`: for `G` flat and locally of finite presentation, the
  torsors are the flat, surjective pseudo-torsors locally of finite presentation over `S`.
* `TauCeti.GroupScheme.isTorsor_pullback_obj`: the base change of a torsor is a torsor under the
  base change of `G`.
* `TauCeti.GroupScheme.mk_toTorsor_eq_one_iff`: a torsor has the trivial class if and only if its
  structure morphism has a section, and
  `TauCeti.GroupScheme.mk_toTorsor_isTorsor_pullback_obj_eq_one_iff`: its base change along `p` has
  the trivial class if and only if `p` lifts to the torsor.
* `TauCeti.GroupScheme.exists_comp_hom_eq_of_isTorsor`: a torsor has a section over a single fppf
  covering `Z ⟶ S`.
* `TauCeti.GroupScheme.subsingleton_nonabelianH1_iff`: for `G` affine over `S`, there is a single
  class of torsors under the sheaf of points of `G` if and only if every `G`-torsor has a section.
* `TauCeti.GroupScheme.not_isTorsor_of_isEmpty`: the empty scheme over a nonempty base is not a
  torsor.
* `TauCeti.GroupScheme.exists_isTorsor_nonempty_toTorsor_iso`: for `G` affine over `S`, every
  torsor under the sheaf of points of `G` is the torsor of points of a `G`-torsor affine over `S`.
* `TauCeti.GroupScheme.isAffineHom_of_isTorsor`: for `G` affine over `S`, every `G`-torsor is
  affine over `S`.
* `TauCeti.GroupScheme.isEquivalence_toTorsorFunctor`: for `G` affine over `S`, the functor of
  points is an equivalence from `G`-torsors to torsors under the sheaf of points of `G`.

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

/-- A `G`-torsor `X` over `S` has the trivial class if and only if its structure morphism has a
section (Stacks, Lemma 21.4.2 (03AI)). -/
theorem mk_toTorsor_eq_one_iff (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    Sheaf.NonabelianH1.mk (GrothendieckTopology.IsTorsor.toTorsor.{w} h) = 1 ↔
      ∃ s : S ⟶ X.left, s ≫ X.hom = 𝟙 S := by
  rw [GrothendieckTopology.IsTorsor.mk_toTorsor_eq_one_iff]
  exact ⟨fun ⟨s⟩ ↦ ⟨s.left, Over.w s⟩, fun ⟨s, hs⟩ ↦ ⟨Over.homMk s hs⟩⟩

/-- The local sections of a torsor `X`, as a covering family of the fppf precoverage of `S`
each of whose members `Z ⟶ S` lifts to `X`. -/
private lemma exists_mem_fppfPrecoverage
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    ∃ R ∈ Scheme.fppfPrecoverage S, ∀ ⦃Z : Scheme.{u}⦄ (f : Z ⟶ S), R f →
      ∃ x : Z ⟶ X.left, x ≫ X.hom = f := by
  obtain ⟨R, hR, hRS⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1
    ((Scheme.fppfTopology.coversTop_over_iff X).1 h.coversTop)
  refine ⟨R, hR, fun Z f hf ↦ ?_⟩
  obtain ⟨_, x, _, ⟨⟩, hx⟩ := hRS _ f hf
  exact ⟨x, hx⟩

/-- The empty scheme over a nonempty base is not a `G`-torsor for any action: it has no section
fppf-locally on `S`. -/
theorem not_isTorsor_of_isEmpty [Nonempty S] [IsEmpty X.left] :
    ¬ (Scheme.fppfTopology.over S).IsTorsor G X := by
  intro h
  obtain ⟨R, hR, hRX⟩ := exists_mem_fppfPrecoverage h
  obtain ⟨Z, f, hf, z, -⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hR.1 (Classical.arbitrary S)
  obtain ⟨x, -⟩ := hRX f hf
  exact isEmptyElim (x z)

/-- A torsor `X` has a section `x` over a single fppf covering `q : Z ⟶ S`, a flat, surjective
morphism locally of finite presentation. -/
theorem exists_comp_hom_eq_of_isTorsor
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ S) (x : Z ⟶ X.left), Flat q ∧ Surjective q ∧
      LocallyOfFinitePresentation q ∧ x ≫ X.hom = q := by
  obtain ⟨R, hR, hRX⟩ := exists_mem_fppfPrecoverage h
  choose Y f hf hs using (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).1 hR.1
  choose x hx using fun s ↦ hRX (f s) (hf s)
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

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- Let `P` be a property of morphisms of schemes which is stable under base change and descends
along flat, surjective morphisms locally of finite presentation. If the structure morphism of the
group scheme `G` has `P`, so does that of every `G`-torsor `X`: over an fppf covering
`q : Z ⟶ S` on which `X` has a section, `X ×_S Z` is isomorphic to `G ×_S Z`. -/
theorem of_isTorsor (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hG : P G.X.hom)
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) : P X.hom := by
  obtain ⟨Z, q, x, _, _, _, hx⟩ := TauCeti.GroupScheme.exists_comp_hom_eq_of_isTorsor h
  have : P.RespectsIso := IsStableUnderBaseChange.respectsIso
  have := h.isIso_leftSMul
  -- The trivialisation `(g, z) ↦ (g • x z, z)` of `X ×_S Z` over `Z`.
  have := TauCeti.isIso_lift_smul_snd_of_isIso_leftSMul (G := G.X)
    (CategoryTheory.Over.homMk x hx : CategoryTheory.Over.mk q ⟶ X)
  refine of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ?_
  rw [← P.cancel_left_of_respectsIso
    (lift (fst G.X (CategoryTheory.Over.mk q) •
      (snd G.X (CategoryTheory.Over.mk q) ≫ CategoryTheory.Over.homMk x hx))
        (snd G.X (CategoryTheory.Over.mk q))).left]
  simpa using P.pullback_snd _ q hG

end CategoryTheory.MorphismProperty

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- The structure morphism of a torsor is surjective. -/
theorem surjective_of_isTorsor (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    Surjective X.hom := by
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @Surjective.{u}
  -- The unit section shows that the structure morphism of `G` is surjective.
  have : Surjective (η[G.X].left ≫ G.X.hom) := by
    rw [Over.w]
    exact inferInstanceAs (Surjective (𝟙 S))
  exact MorphismProperty.of_isTorsor @Surjective (Surjective.of_comp η[G.X].left G.X.hom) h

/-- A torsor under a flat group scheme is flat over the base. -/
theorem flat_of_isTorsor [Flat G.X.hom]
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) : Flat X.hom := by
  have : IsZariskiLocalAtTarget @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u} (Q := @RingHom.Flat)
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @Flat.{u}
  exact MorphismProperty.of_isTorsor @Flat ‹_› h

/-- A torsor under a group scheme locally of finite presentation is locally of finite
presentation over the base. -/
theorem locallyOfFinitePresentation_of_isTorsor
    [LocallyOfFinitePresentation G.X.hom] (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    LocallyOfFinitePresentation X.hom := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
      (Q := @RingHom.FinitePresentation)
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @LocallyOfFinitePresentation.{u}
  exact MorphismProperty.of_isTorsor @LocallyOfFinitePresentation ‹_› h

/-- A torsor under a proper group scheme is proper over the base. -/
theorem isProper_of_isTorsor [IsProper G.X.hom] (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    IsProper X.hom := by
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @IsProper.{u}
  exact MorphismProperty.of_isTorsor @IsProper ‹_› h

/-- A torsor under a smooth group scheme is smooth over the base. -/
theorem smooth_of_isTorsor [Smooth G.X.hom] (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    Smooth X.hom := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{u} (Q := @RingHom.Smooth)
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @Smooth.{u}
  exact MorphismProperty.of_isTorsor @Smooth ‹_› h

/-- A torsor under a group scheme smooth of relative dimension `n` is smooth of relative dimension
`n` over the base. -/
theorem smoothOfRelativeDimension_of_isTorsor {n : ℕ} [SmoothOfRelativeDimension n G.X.hom]
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) : SmoothOfRelativeDimension n X.hom := by
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    (@SmoothOfRelativeDimension.{u} n)
  exact MorphismProperty.of_isTorsor (@SmoothOfRelativeDimension n) ‹_› h

/-- For a group scheme `G` flat and locally of finite presentation over `S`, a scheme `X` over `S`
with an action of `G` is a `G`-torsor for the fppf topology if and only if
`(g, x) ↦ (g • x, x)` is an isomorphism `G ×_S X ≅ X ×_S X` and `X` is flat, surjective and
locally of finite presentation over `S`. -/
theorem isTorsor_iff [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    (Scheme.fppfTopology.over S).IsTorsor G X ↔ IsIso (ModObj.leftSMul G.X X) ∧ Flat X.hom ∧
      Surjective X.hom ∧ LocallyOfFinitePresentation X.hom := by
  refine ⟨fun h ↦ ⟨h.isIso_leftSMul, flat_of_isTorsor h, surjective_of_isTorsor h,
    locallyOfFinitePresentation_of_isTorsor h⟩, fun ⟨h, _, _, _⟩ ↦ ?_⟩
  exact isTorsor_of_isIso_leftSMul h

open scoped Obj in
/-- The base change `X ×_S S'` of a `G`-torsor `X` along a morphism `p : S' ⟶ S` is a torsor under
the base change `G ×_S S'`, acting by the base change of the action. -/
theorem isTorsor_pullback_obj {S' : Scheme.{u}} (p : S' ⟶ S)
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    letI : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X) :=
      (Over.pullback p).modObjObj G.X X
    (Scheme.fppfTopology.over S').IsTorsor ((Over.pullback p).mapGrp.obj G)
      ((Over.pullback p).obj X) := by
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
    refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.pullback_stable p
      ((Scheme.fppfTopology.coversTop_over_iff X).1 h.coversTop))
    rintro Z g ⟨_, x, _, ⟨⟩, hx⟩
    exact ⟨_, Limits.pullback.lift x g hx, _, Presieve.singleton.mk, by simp⟩

open scoped Obj in
/-- The base change along `p : S' ⟶ S` of a `G`-torsor `X` over `S` has the trivial class if and
only if `p` lifts to a morphism `S' ⟶ X`. -/
theorem mk_toTorsor_isTorsor_pullback_obj_eq_one_iff {S' : Scheme.{u}} (p : S' ⟶ S)
    (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    letI : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X) :=
      (Over.pullback p).modObjObj G.X X
    Sheaf.NonabelianH1.mk (GrothendieckTopology.IsTorsor.toTorsor.{w}
      (isTorsor_pullback_obj p h)) = 1 ↔ ∃ s : S' ⟶ X.left, s ≫ X.hom = p := by
  let : ModObj ((Over.pullback p).mapGrp.obj G).X ((Over.pullback p).obj X) :=
    (Over.pullback p).modObjObj G.X X
  refine (mk_toTorsor_eq_one_iff (isTorsor_pullback_obj p h)).trans
    ((Over.exists_comp_pullback_obj_hom_eq_iff p X (𝟙 S')).trans ?_)
  rw [Category.id_comp]

section Representability

variable [IsAffineHom G.X.hom]

/-- **Torsors under an affine group scheme are representable.** For a group scheme `G` affine over
`S`, every torsor `P` under the sheaf of points of `G` on the big fppf site of `S` is the torsor of
points of a `G`-torsor `X` affine over `S` (Poonen, Theorem 6.5.10 (i), here without Noetherian
hypotheses). -/
theorem exists_isTorsor_nonempty_toTorsor_iso
    (P : Sheaf.Torsor ((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G)) :
    ∃ (X : Over S) (_ : ModObj G.X X) (h : (Scheme.fppfTopology.over S).IsTorsor G X),
      IsAffineHom X.hom ∧ Nonempty (GrothendieckTopology.IsTorsor.toTorsor.{w} h ≅ P) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := P.exists_isAffineHom_nonempty_representableBy
    (GrothendieckTopology.uliftYonedaGrpObjRepresentableBy G)
  exact ⟨X, P.modObjOfRepresentableBy e, P.isTorsor_of_representableBy e, hX,
    ⟨P.toTorsorIsoOfRepresentableBy e⟩⟩

/-- A torsor under a group scheme affine over `S` is affine over `S`: its torsor of points is
represented by a scheme affine over `S`, which is then isomorphic to it. -/
theorem isAffineHom_of_isTorsor (h : (Scheme.fppfTopology.over S).IsTorsor G X) :
    IsAffineHom X.hom := by
  obtain ⟨X₀, _, ⟨e⟩⟩ := (h.toTorsor.{u}).exists_isAffineHom_nonempty_representableBy
    (GrothendieckTopology.uliftYonedaGrpObjRepresentableBy G)
  let e' : (h.toTorsor.{u}).sheaf.obj.RepresentableBy X :=
    (Functor.RepresentableBy.equivUliftYonedaIso _ X).symm
      ((sheafToPresheaf _ _).mapIso (eqToIso h.toTorsor_sheaf.symm))
  rw [← Over.w (e'.uniqueUpToIso e).hom]
  infer_instance

/-- For a group scheme `G` affine over `S`, there is a single class of torsors under the sheaf of
points of `G` if and only if every `G`-torsor has a section over `S`. -/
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

/-- An object of the category of `G`-torsors, for `G` affine over `S`, is affine over `S`. -/
instance isAffineHom_torsorProperty
    (X : ((Scheme.fppfTopology.over S).torsorProperty G).FullSubcategory) :
    IsAffineHom X.obj.X.hom :=
  isAffineHom_of_isTorsor X.property

/-- For a group scheme `G` affine over `S`, the functor of points from `G`-torsors to torsors under
the sheaf of points of `G` on the big fppf site of `S` is essentially surjective. -/
instance essSurj_toTorsorFunctor :
    ((Scheme.fppfTopology.over S).toTorsorFunctor.{w} G).EssSurj where
  mem_essImage P := (P.toTorsorFunctor_essImage_iff).2 <| by
    obtain ⟨X, -, ⟨e⟩⟩ := P.exists_isAffineHom_nonempty_representableBy
      (GrothendieckTopology.uliftYonedaGrpObjRepresentableBy G)
    exact e.isRepresentable

/-- For a group scheme `G` affine over `S`, the functor of points is an equivalence between the
category of `G`-torsors, with `G`-equivariant morphisms, and the category of torsors under the
sheaf of points of `G` on the big fppf site of `S`. -/
instance isEquivalence_toTorsorFunctor :
    ((Scheme.fppfTopology.over S).toTorsorFunctor.{w} G).IsEquivalence where

end Representability

end TauCeti.GroupScheme
