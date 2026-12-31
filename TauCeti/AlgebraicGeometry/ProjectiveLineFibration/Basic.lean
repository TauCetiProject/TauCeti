/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Modules.Pullback.Factorization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Precoverage

/-!
# Fibrations by projective lines

A morphism `p : X ⟶ Y` is a *fibration by projective lines* if it becomes the projection of a
projective line on a flat cover of `Y`. The cover is one for the fpqc topology, and its members may
be taken to be affine: a *chart* of `p` is a flat morphism `Spec R ⟶ Y` together with a cartesian
square that identifies the base change of `p` with `ℙ¹_R ⟶ Spec R`
(`TauCeti.AlgebraicGeometry.ProjectiveLineChart`), and `p` is a fibration by projective lines if its
charts cover `Y` (`TauCeti.AlgebraicGeometry.IsProjectiveLineFibration`). The chart formulation
amounts to refining a cover by rank-two projective bundles by affine opens on which the bundles
are free. It allows forms of the projective line without a section.

A module `L` on `X` has *fibre degree* `d` if `p` has charts that cover `Y` and on which `L` becomes
`𝒪(d)` (`TauCeti.AlgebraicGeometry.HasFiberDegree`). In particular `p` is then a fibration by
projective lines. On an empty base every degree is allowed.

The construction of charts, their restriction to basic opens and the resulting refinement of
covers are adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
Here an arbitrary flat map from an affine scheme replaces an affine open immersion, and the
condition on the twisting sheaf is separate from the chart.

## Main results

* `TauCeti.AlgebraicGeometry.ProjectiveLineChart.ofArrows_localizationAway_mem_fpqcTopology`:
  restricting the charts of an fpqc cover to basic open neighbourhoods of all their points
  gives another fpqc cover.
* `TauCeti.AlgebraicGeometry.IsProjectiveLineFibration.isProper` and
  `TauCeti.AlgebraicGeometry.IsProjectiveLineFibration.smoothOfRelativeDimension`: a fibration by
  projective lines is proper and smooth of relative dimension one.
* `TauCeti.AlgebraicGeometry.isStableUnderBaseChange_isProjectiveLineFibration` and
  `TauCeti.AlgebraicGeometry.HasFiberDegree.of_isPullback`: fibrations by projective lines and fibre
  degrees are stable under base change.
* `TauCeti.AlgebraicGeometry.IsProjectiveLineFibration.of_mem_fpqcTopology` and
  `TauCeti.AlgebraicGeometry.HasFiberDegree.of_mem_fpqcTopology`: both can be checked on any
  family generating an fpqc covering sieve.
* `TauCeti.AlgebraicGeometry.hasFiberDegree_projectiveLine_twistingSheaf`: on the projective line
  over a ring, `𝒪(d)` has fibre degree `d`.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_projectiveLine`: every
  point of the base lies under a point with values in a field over which the fibre is a projective
  line.

## References

* M. Demazure, *Une démonstration algébrique d'un théorème de Bott*, Invent. Math. 5 (1968),
  349–356, no. 1 for Zariski locally trivial forms and degree, and no. 2, Remark 1 for the
  extension to Severi–Brauer schemes using the flat topology.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe v u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A flat chart of `p : X ⟶ Y`: a flat morphism `Spec R ⟶ Y` and an isomorphism of the base change
of `p` with the projective line over `R`, given as a cartesian square. -/
structure ProjectiveLineChart (p : X ⟶ Y) where
  /-- The ring of the chart. -/
  R : Type u
  [commRing : CommRing R]
  /-- The map from the chart to the base. -/
  base : Spec (.of R) ⟶ Y
  [flat : Flat base]
  /-- The map from the projective line over the chart to the total space. -/
  total : projectiveLine R ⟶ X
  /-- The square of the chart is cartesian. -/
  isPullback : IsPullback total (projectiveLine R ↘ Spec (.of R)) p base

namespace ProjectiveLineChart

attribute [instance] commRing flat

variable {p : X ⟶ Y}

/-- The map from the projective line over a chart to the total space is flat. -/
instance (c : ProjectiveLineChart p) : Flat c.total :=
  MorphismProperty.of_isPullback c.isPullback.flip inferInstance

/-- **Base change of a chart.** Let `p'` be the base change of `p` along `g`, and let `Spec S ⟶ Y'`
lie over the base of a chart `c` of `p`. Then `ℙ¹_S` is the base change of `p'` to `Spec S`,
compatibly with the chart `c`. -/
private lemma exists_isPullback_of_comp_eq (c : ProjectiveLineChart p)
    {X' Y' : Scheme.{u}} {p' : X' ⟶ Y'} {a : X' ⟶ X} {g : Y' ⟶ Y}
    (H : IsPullback a p' p g) {S : Type u} [CommRing S] [Algebra c.R S]
    (h : Spec (.of S) ⟶ Y')
    (w : h ≫ g = Spec.map (CommRingCat.ofHom (algebraMap c.R S)) ≫ c.base) :
    ∃ t : projectiveLine S ⟶ X', t ≫ a = projectiveLine.baseChangeProjection c.R S ≫ c.total ∧
      IsPullback t (projectiveLine S ↘ Spec (.of S)) p' h := by
  have K := (projectiveLine.isPullback_baseChangeProjection c.R S).paste_horiz c.isPullback
  rw [← w] at K
  exact ⟨_, H.lift_fst _ _ _, K.of_right' H⟩

/-- A chart of the base change of `p` along a flat morphism `g` is a chart of `p`. -/
private def ofIsPullback {X' Y' : Scheme.{u}} {p' : X' ⟶ Y'} {a : X' ⟶ X} {g : Y' ⟶ Y}
    (c : ProjectiveLineChart p') (H : IsPullback a p' p g) [Flat g] : ProjectiveLineChart p where
  R := c.R
  base := c.base ≫ g
  total := c.total ≫ a
  isPullback := c.isPullback.paste_horiz H

private lemma ofIsPullback_base {X' Y' : Scheme.{u}} {p' : X' ⟶ Y'} {a : X' ⟶ X} {g : Y' ⟶ Y}
    (c : ProjectiveLineChart p') (H : IsPullback a p' p g) [Flat g] :
    (c.ofIsPullback H).base = c.base ≫ g :=
  rfl

private lemma ofIsPullback_total {X' Y' : Scheme.{u}} {p' : X' ⟶ Y'} {a : X' ⟶ X} {g : Y' ⟶ Y}
    (c : ProjectiveLineChart p') (H : IsPullback a p' p g) [Flat g] :
    (c.ofIsPullback H).total = c.total ≫ a :=
  rfl

-- Both projection statements require the ring to reduce to `Localization.Away a`.
/-- The restriction of a chart `Spec R ⟶ Y` to the open subset `D(a)` of `Spec R`. -/
@[expose]
def localizationAway (c : ProjectiveLineChart p) (a : c.R) : ProjectiveLineChart p where
  R := Localization.Away a
  base := Spec.map (CommRingCat.ofHom (algebraMap c.R (Localization.Away a))) ≫ c.base
  flat :=
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap c.R (Localization.Away a)))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of c.R) a
    inferInstance
  total := projectiveLine.baseChangeProjection c.R (Localization.Away a) ≫ c.total
  isPullback := (projectiveLine.isPullback_baseChangeProjection _ _).paste_horiz c.isPullback

/-- The ring of a chart restricted to `D(a)` is the localization away from `a`. -/
@[simp]
lemma localizationAway_R (c : ProjectiveLineChart p) (a : c.R) :
    (c.localizationAway a).R = Localization.Away a :=
  rfl

/-- The base map of the restricted chart factors through the basic open immersion. -/
@[simp]
lemma localizationAway_base (c : ProjectiveLineChart p) (a : c.R) :
    (c.localizationAway a).base =
      Spec.map (CommRingCat.ofHom (algebraMap c.R (Localization.Away a))) ≫ c.base :=
  rfl

/-- The total map of the restricted chart factors through base change of the projective line. -/
@[simp]
lemma localizationAway_total (c : ProjectiveLineChart p) (a : c.R) :
    (c.localizationAway a).total =
      projectiveLine.baseChangeProjection c.R (Localization.Away a) ≫ c.total :=
  rfl

/-- Restricting each chart of an fpqc covering family to a family of principal opens whose
defining elements generate the unit ideal gives another fpqc covering family. -/
lemma ofArrows_localizationAway_mem_fpqcTopology {ι : Type v} {c : ι → ProjectiveLineChart p}
    (hc : Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y)
    {κ : ι → Type*} {a : ∀ i, κ i → (c i).R} (ha : ∀ i, Ideal.span (Set.range (a i)) = ⊤) :
    Sieve.ofArrows
        (fun k : Σ i, κ i ↦ Spec (.of ((c k.1).localizationAway (a k.1 k.2)).R))
        (fun k ↦ ((c k.1).localizationAway (a k.1 k.2)).base) ∈ Scheme.fpqcTopology Y := by
  simp only [localizationAway_base]
  unfold Sieve.ofArrows at hc ⊢
  rw [← GrothendieckTopology.mem_toPrecoverage_iff] at hc ⊢
  refine Scheme.fpqcTopology.toPrecoverage.comp_mem_coverings _ hc
    (fun i j ↦ Spec.map (CommRingCat.ofHom (algebraMap (c i).R (Localization.Away (a i j))))) ?_
  intro i
  rw [GrothendieckTopology.mem_toPrecoverage_iff]
  exact Scheme.zariskiTopology_le_fpqcTopology _ (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := .of (c i).R) (a i) (ha i)).openCover.mem_grothendieckTopology

end ProjectiveLineChart

/-- A morphism `p : X ⟶ Y` is a *fibration by projective lines* if its flat charts cover `Y` in the
fpqc topology. -/
@[mk_iff]
class IsProjectiveLineFibration (p : X ⟶ Y) : Prop where
  /-- There are charts of `p` that cover the base. -/
  exists_charts : ∃ (ι : Type u) (c : ι → ProjectiveLineChart p),
    Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y

/-- `L` has *fibre degree* `d` along `p : X ⟶ Y` if there are charts of `p` that cover `Y` in the
fpqc topology and on which `L` becomes `𝒪(d)`. -/
def HasFiberDegree (p : X ⟶ Y) (L : X.Modules) (d : ℤ) : Prop :=
  ∃ (ι : Type u) (c : ι → ProjectiveLineChart p),
    Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y ∧
      ∀ i, Nonempty ((Scheme.Modules.pullback (c i).total).obj L ≅
        Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule (c i).R (Fin 2 → (c i).R)) d)

/-- `L` has fibre degree `d` if and only if charts of `p` on which `L` becomes `𝒪(d)` cover `Y`. -/
lemma hasFiberDegree_iff {p : X ⟶ Y} {L : X.Modules} {d : ℤ} :
    HasFiberDegree p L d ↔ ∃ (ι : Type u) (c : ι → ProjectiveLineChart p),
      Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y ∧
        ∀ i, Nonempty ((Scheme.Modules.pullback (c i).total).obj L ≅
          Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule (c i).R (Fin 2 → (c i).R)) d) :=
  Iff.rfl

variable {p : X ⟶ Y}

/-- A morphism that has charts which cover the base is a fibration by projective lines. The charts
may be indexed by a type in any universe. -/
lemma IsProjectiveLineFibration.of_charts {ι : Type v} (c : ι → ProjectiveLineChart p)
    (hc : Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈
      Scheme.fpqcTopology Y) : IsProjectiveLineFibration p := by
  obtain ⟨κ, a, ha⟩ := Precoverage.exists_ofArrows_comp_mem_toGrothendieck.{u} _ hc
  exact ⟨κ, fun k ↦ c (a k), ha⟩

/-- A module that becomes `𝒪(d)` on charts which cover the base has fibre degree `d`. The charts may
be indexed by a type in any universe. -/
lemma HasFiberDegree.of_charts {L : X.Modules} {d : ℤ} {ι : Type v} (c : ι → ProjectiveLineChart p)
    (hc : Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈ Scheme.fpqcTopology Y)
    (hL : ∀ i, Nonempty ((Scheme.Modules.pullback (c i).total).obj L ≅
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule (c i).R (Fin 2 → (c i).R)) d)) :
    HasFiberDegree p L d := by
  obtain ⟨κ, a, ha⟩ := Precoverage.exists_ofArrows_comp_mem_toGrothendieck.{u} _ hc
  exact ⟨κ, fun k ↦ c (a k), ha, fun k ↦ hL (a k)⟩

/-- A morphism that carries a module with a fibre degree is a fibration by projective lines. -/
lemma HasFiberDegree.isProjectiveLineFibration {L : X.Modules} {d : ℤ} (h : HasFiberDegree p L d) :
    IsProjectiveLineFibration p :=
  have ⟨ι, c, hc, _⟩ := hasFiberDegree_iff.mp h
  ⟨ι, c, hc⟩

/-- If `L` has fibre degree `d` along `p`, then so does every module isomorphic to `L`. -/
lemma HasFiberDegree.of_iso {L L' : X.Modules} {d : ℤ} (h : HasFiberDegree p L d) (e : L ≅ L') :
    HasFiberDegree p L' d :=
  have ⟨ι, c, hc, hL⟩ := hasFiberDegree_iff.mp h
  ⟨ι, c, hc, fun i ↦ (hL i).map ((Scheme.Modules.pullback (c i).total).mapIso e.symm ≪≫ ·)⟩

/-- Suppose `P` is Zariski local on the target and satisfies fpqc descent.
If `P` holds for the projection `ℙ¹_R ⟶ Spec R` for every commutative ring `R`, then it holds
for every fibration by projective lines `p : X ⟶ Y`. -/
lemma _root_.CategoryTheory.MorphismProperty.of_isProjectiveLineFibration
    (P : MorphismProperty Scheme.{u}) (p : X ⟶ Y) [IsProjectiveLineFibration p]
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong @IsFpqcCover]
    (h : ∀ (R : Type u) [CommRing R], P (projectiveLine R ↘ Spec (.of R))) : P p :=
  have ⟨_, c, hc⟩ := IsProjectiveLineFibration.exists_charts (p := p)
  MorphismProperty.of_isPullback_of_sigmaDesc (Q := @IsFpqcCover)
    (IsFpqcCover.sigmaDesc_of_mem_fpqcTopology hc) (fun i ↦ (c i).isPullback) fun i ↦ h (c i).R

namespace IsProjectiveLineFibration

/-- A fibration by projective lines is proper. -/
instance (priority := 100) isProper (p : X ⟶ Y) [IsProjectiveLineFibration p] : IsProper p :=
  have := IsFpqcCover.descendsAlong @IsProper
  MorphismProperty.of_isProjectiveLineFibration @IsProper p fun _ _ ↦
    inferInstance

/-- A fibration by projective lines is smooth of relative dimension one. -/
instance (priority := 100) smoothOfRelativeDimension (p : X ⟶ Y) [IsProjectiveLineFibration p] :
    SmoothOfRelativeDimension 1 p :=
  have := IsFpqcCover.descendsAlong (@SmoothOfRelativeDimension 1)
  MorphismProperty.of_isProjectiveLineFibration (@SmoothOfRelativeDimension 1) p fun _ _ ↦
    inferInstance

/-- A fibration by projective lines is surjective. -/
instance (priority := 100) surjective (p : X ⟶ Y) [IsProjectiveLineFibration p] : Surjective p :=
  have := IsFpqcCover.descendsAlong @Surjective
  MorphismProperty.of_isProjectiveLineFibration @Surjective p fun _ _ ↦
    inferInstance

end IsProjectiveLineFibration

/-- Every point of the base of a fibration by projective lines is the image of a point with values
in a field over which the fibre is a projective line. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_isPullback_projectiveLine (p : X ⟶ Y)
    [IsProjectiveLineFibration p] (y : Y) :
    ∃ (K : Type u) (_ : Field K) (b : Spec (.of K) ⟶ Y) (t : projectiveLine K ⟶ X),
      y ∈ Set.range b ∧ IsPullback t (projectiveLine K ↘ Spec (.of K)) p b := by
  obtain ⟨ι, c, hc⟩ := IsProjectiveLineFibration.exists_charts (p := p)
  obtain ⟨i, P, hP⟩ := Scheme.jointlySurjective_of_mem_fpqcTopology hc y
  let P' : PrimeSpectrum (c i).R := P
  refine ⟨P'.asIdeal.ResidueField, inferInstance, _, _,
    ⟨IsLocalRing.closedPoint P'.asIdeal.ResidueField, ?_⟩,
    (projectiveLine.isPullback_baseChangeProjection _ _).paste_horiz (c i).isPullback⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans
    ((congrArg (c i).base (Spec.map_algebraMap_residueField_closedPoint P')).trans hP)

/-- On the projective line over a ring, `𝒪(d)` has fibre degree `d`. -/
@[simp] theorem hasFiberDegree_projectiveLine_twistingSheaf (R : Type u) [CommRing R] (d : ℤ) :
    HasFiberDegree (projectiveLine R ↘ Spec (.of R))
      (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) d) d :=
  .of_charts (ι := Unit) (fun _ ↦ ⟨R, 𝟙 _, 𝟙 _, .of_horiz_isIso ⟨by simp⟩⟩)
    (Scheme.Hom.ofArrows_mem_fpqcTopology (𝟙 _)) fun _ ↦ ⟨(Scheme.Modules.pullbackId _).app _⟩

/-- The projective line over a ring is a fibration by projective lines. -/
instance (R : Type u) [CommRing R] : IsProjectiveLineFibration (projectiveLine R ↘ Spec (.of R)) :=
  (hasFiberDegree_projectiveLine_twistingSheaf R 0).isProjectiveLineFibration

/-! ### Base change and descent -/

section BaseChange

variable {X' Y' : Scheme.{u}} {p' : X' ⟶ Y'} {a : X' ⟶ X} {g : Y' ⟶ Y}

/-- **Refinement of charts under base change.** Let `p'` be the base change of `p` along any
morphism `g : Y' ⟶ Y`, and let charts `c` of `p` cover `Y`. Then `Y'` has a cover by charts of `p'`
that lie over the given ones: each of them is a base change of some `c i` along a ring homomorphism.
-/
lemma ProjectiveLineChart.exists_cover_of_isPullback {ι : Type v}
    (c : ι → ProjectiveLineChart p) (H : IsPullback a p' p g)
    (hc : Sieve.ofArrows (fun i ↦ Spec (.of (c i).R)) (fun i ↦ (c i).base) ∈
      Scheme.fpqcTopology Y) :
    ∃ (κ : Type u) (c' : κ → ProjectiveLineChart p'),
      Sieve.ofArrows (fun k ↦ Spec (.of (c' k).R)) (fun k ↦ (c' k).base) ∈
        Scheme.fpqcTopology Y' ∧
      ∀ k, ∃ (i : ι) (_ : Algebra (c i).R (c' k).R),
        (c' k).base ≫ g = Spec.map (CommRingCat.ofHom
          (algebraMap (c i).R (c' k).R)) ≫ (c i).base ∧ (c' k).total ≫ a =
        projectiveLine.baseChangeProjection (c i).R (c' k).R ≫ (c i).total := by
  obtain ⟨κ, S, h', hflat, hl, hh'⟩ :=
    Scheme.exists_spec_ofArrows_mem_fpqcTopology (Scheme.fpqcTopology.pullback_stable g hc)
  simp only [Sieve.pullback_apply, Sieve.mem_ofArrows_iff] at hl
  choose i l hi using hl
  let alg (k : κ) : Algebra (c (i k)).R (S k) := (Spec.preimage (l k)).hom.toAlgebra
  have hw (k : κ) : h' k ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap (c (i k)).R (S k))) ≫ (c (i k)).base := by
    rw [hi, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  choose t ht Ht using fun k ↦ (c (i k)).exists_isPullback_of_comp_eq H (h' k) (hw k)
  exact ⟨κ, fun k ↦ ⟨S k, h' k, t k, Ht k⟩, hh', fun k ↦ ⟨i k, alg k, hw k, ht k⟩⟩

/-- **Fibre degrees are stable under base change.** -/
theorem HasFiberDegree.of_isPullback {L : X.Modules} {d : ℤ} (h : HasFiberDegree p L d)
    (H : IsPullback a p' p g) :
    HasFiberDegree p' ((Scheme.Modules.pullback a).obj L) d := by
  obtain ⟨ι, c, hc, hL⟩ := hasFiberDegree_iff.mp h
  obtain ⟨κ, c', hc', hcc'⟩ := ProjectiveLineChart.exists_cover_of_isPullback c H hc
  refine ⟨κ, c', hc', fun k ↦ ?_⟩
  obtain ⟨i, _, _, hi⟩ := hcc' k
  exact ⟨(Scheme.Modules.pullbackComp _ _).app L ≪≫
    Scheme.Modules.pullbackObjIsoOfEqComp hi (hL i).some
      (projectiveLine.pullbackBaseChangeProjectionTwistingSheafIso _ _ d)⟩

end BaseChange

/-- Fibrations by projective lines are stable under base change. -/
instance isStableUnderBaseChange_isProjectiveLineFibration :
    MorphismProperty.IsStableUnderBaseChange @IsProjectiveLineFibration.{u} where
  of_isPullback H h := by
    obtain ⟨_, c, hc⟩ := h.exists_charts
    obtain ⟨κ, c', hc', _⟩ := ProjectiveLineChart.exists_cover_of_isPullback c H hc
    exact ⟨κ, c', hc'⟩

/-- If `g` is a fibration by projective lines, so is the first projection `pullback.fst f g`. -/
instance {Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsProjectiveLineFibration g] :
    IsProjectiveLineFibration (pullback.fst f g) :=
  haveI := MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange
    @IsProjectiveLineFibration f
  MorphismProperty.pullback_fst f g inferInstance

/-- If `f` is a fibration by projective lines, so is the second projection `pullback.snd f g`. -/
instance {Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsProjectiveLineFibration f] :
    IsProjectiveLineFibration (pullback.snd f g) :=
  haveI := MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange
    @IsProjectiveLineFibration g
  MorphismProperty.pullback_snd f g inferInstance

section Descent

variable {ι : Type v} {X' Y' : ι → Scheme.{u}} {p' : ∀ i, X' i ⟶ Y' i} {a : ∀ i, X' i ⟶ X}
  {g : ∀ i, Y' i ⟶ Y} (hg : Sieve.ofArrows Y' g ∈ Scheme.fpqcTopology Y)
  (H : ∀ i, IsPullback (a i) (p' i) p (g i))

include hg H

/-- Charts over the members of a flat cover give charts over the base. -/
private lemma ProjectiveLineChart.ofArrows_ofIsPullback_mem [∀ i, Flat (g i)] {κ : ι → Type*}
    (c : ∀ i, κ i → ProjectiveLineChart (p' i))
    (hc : ∀ i, Sieve.ofArrows (fun k ↦ Spec (.of (c i k).R)) (fun k ↦ (c i k).base) ∈
      Scheme.fpqcTopology (Y' i)) :
    Sieve.ofArrows (fun k : Σ i, κ i ↦ Spec (.of ((c k.1 k.2).ofIsPullback (H k.1)).R))
      (fun k ↦ ((c k.1 k.2).ofIsPullback (H k.1)).base) ∈ Scheme.fpqcTopology Y := by
  have h := Scheme.fpqcTopology.bindOfArrows hg hc
  simp only [ProjectiveLineChart.ofIsPullback_base]
  -- The rings `(ofIsPullback _ _).R` and `(c _ _).R` agree by the definition of the chart.
  -- Rewriting them fails, because the other fields of the chart depend on its ring.
  rwa [Presieve.bindOfArrows_ofArrows] at h

/-- Fibrations by projective lines can be recognized on any family generating an fpqc covering
sieve. -/
theorem IsProjectiveLineFibration.of_mem_fpqcTopology
    (h : ∀ i, IsProjectiveLineFibration (p' i)) : IsProjectiveLineFibration p := by
  obtain ⟨κ, Z, q, i, l, hq, hcover, _, H'⟩ :=
    Scheme.exists_flat_isPullback_of_mem_fpqcTopology hg H
  have hmem := Precoverage.generate_mem_toGrothendieck hcover
  choose ν c hc using fun k ↦
    haveI := h (i k)
    IsProjectiveLineFibration.exists_charts (p := pullback.snd (p' (i k)) (l k))
  exact .of_charts _ (ProjectiveLineChart.ofArrows_ofIsPullback_mem hmem H' c hc)

/-- Fibre degree can be checked on any family generating an fpqc covering sieve. -/
theorem HasFiberDegree.of_mem_fpqcTopology {L : X.Modules} {d : ℤ}
    (h : ∀ i, HasFiberDegree (p' i) ((Scheme.Modules.pullback (a i)).obj L) d) :
    HasFiberDegree p L d := by
  obtain ⟨κ, Z, q, i, l, hq, hcover, _, H'⟩ :=
    Scheme.exists_flat_isPullback_of_mem_fpqcTopology hg H
  have hmem := Precoverage.generate_mem_toGrothendieck hcover
  choose ν c hc hL using fun k ↦ hasFiberDegree_iff.mp
    (((h (i k)).of_isPullback (IsPullback.of_hasPullback _ (l k))).of_iso
      ((Scheme.Modules.pullbackComp _ _).app L))
  -- The ring of the composite chart is definitionally the same as that of the original chart.
  exact .of_charts _ (ProjectiveLineChart.ofArrows_ofIsPullback_mem hmem H' c hc) fun k ↦
    ⟨Scheme.Modules.pullbackObjIsoOfEqComp
      ((c k.1 k.2).ofIsPullback_total (H' k.1)) (Iso.refl _) (hL k.1 k.2).some⟩

end Descent

end TauCeti.AlgebraicGeometry
