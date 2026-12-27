/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.StructureSheaf
public import TauCeti.AlgebraicGeometry.Curves.Genus.One.SectionPowers
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Fiber.Cohomology
import TauCeti.AlgebraicGeometry.Curves.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Sections with bounded poles on a genus-one family

Consider a smooth proper relative curve over a Noetherian affine base with geometrically
connected genus-one fibres and a section `s`. For `n > 0` the global sections of `𝒪(n s)`
form a finite projective module of rank `n` and lift from every quotient of the base ring.
For `n ≥ 2` they generate the line bundle. The fibre-vanishing argument follows
`TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Family`, using the section on each
fibre in place of a model over a fixed field.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
  {s : Spec (.of R) ⟶ X} (hs : s ≫ (X ↘ Spec (.of R)) = 𝟙 _)
  (hg : ∀ p, fiberCohomologyFinrank (InvertibleSheaf.trivial X).obj (X ↘ Spec (.of R)) 1 p = 1)

include hg

/-- For a genus-one family over a Noetherian affine base,
the global sections of `𝒪(n s)` for `n > 0` are finite projective of rank `n`, first cohomology
vanishes, and global sections commute with every base change. -/
theorem finite_and_projective_and_subsingleton_cohomology_sectionDivisorLineBundle
    (n : ℕ) (hn : 0 < n) :
    let L := sectionDivisorLineBundle hs n
    Module.Finite R (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 0) ∧
      Module.rankAtStalk (R := R) (Cohomology L.obj 0) = (fun _ ↦ n) ∧
      Subsingleton (Cohomology L.obj 1) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
        Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0) := by
  let L := sectionDivisorLineBundle hs n
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have hflat (x : X) := L.obj.flat_stalk_over_base R x
  have hfin (i : ℕ) := finite_cohomology_of_isProper R L.obj i
  have hfiber (I : Ideal R) [I.IsPrime] :
      let K := I.ResidueField
      let g := pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R K)
      Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 1) ∧
        Module.finrank K (Cohomology ((Scheme.Modules.pullback g).obj L.obj) 0) = n := by
    let K := I.ResidueField
    let Y := pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
    let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
    have H : IsPullback (pullback.fst _ _) (Y ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.algebraMap R K) := .of_hasPullback _ _
    have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
    have : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace _ _ _ H
    apply subsingleton_and_finrank_cohomology_pullback_sectionDivisorLineBundle_of_genus_eq_one
      hs n hn K _ H
    exact (H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1 default).trans (hg _)
  have hv (I : Ideal R) [I.IsMaximal] := (hfiber I).1
  have hp := projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    L.obj hflat hfin hv
  have hbc {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
      {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :=
    bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber
      (n := 0) L.obj hflat hfin hv H
  refine ⟨hfin 0, hp, ?_,
    subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber L.obj hflat hfin hv,
    fun _ _ _ _ _ _ H ↦ hbc H⟩
  funext p
  have := hfin 0
  rw [Module.rankAtStalk_eq]
  let K := p.asIdeal.ResidueField
  let e := LinearEquiv.ofBijective _ (hbc (Y := pullback (X ↘ Spec (.of R))
    (Spec.algebraMap R K)) (IsPullback.of_hasPullback _ _))
  exact e.finrank_eq.trans (hfiber p.asIdeal).2

/-- Global sections of `𝒪(n s)` for `n > 0` lift from any quotient of the base ring. -/
theorem surjective_pullbackSections_sectionDivisorLineBundle (n : ℕ) (hn : 0 < n)
    {A : Type u} [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A))
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    Function.Surjective (g.pullbackSections (sectionDivisorLineBundle hs n).obj ⊤) := by
  apply surjective_pullbackSections_of_surjective_cohomologyBaseChange_zero H.toCommSq _ hA
  obtain ⟨_, _, _, _, hbc⟩ :=
    finite_and_projective_and_subsingleton_cohomology_sectionDivisorLineBundle hs hg n hn
  exact (hbc A Y g H).2

/-- The line bundle `𝒪(n s)` for `n ≥ 2` is generated by its global sections. -/
theorem isGloballyGenerated_sectionDivisorLineBundle (n : ℕ) (hn : 2 ≤ n) :
    InvertibleSheaf.IsGloballyGenerated (sectionDivisorLineBundle hs n) := by
  obtain ⟨_, _, _, _, hbc⟩ :=
    finite_and_projective_and_subsingleton_cohomology_sectionDivisorLineBundle
      hs hg n (by omega)
  refine InvertibleSheaf.isGloballyGenerated_of_residueFibers _ (X ↘ Spec (.of R)).isClosedMap
    (fun p _ ↦ ?_) fun p _ ↦ (hbc _ _ _ (.of_hasPullback _ _)).2
  let K := p.asIdeal.ResidueField
  let Y := pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let g : Y ⟶ X := pullback.fst _ _
  have H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.algebraMap R K) :=
    .of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) H inferInstance
  have := GeometricallyConnected.connectedSpace_of_subsingleton (Y ↘ Spec (.of K))
  rw [InvertibleSheaf.residueFiber_def]
  apply InvertibleSheaf.isGloballyGenerated_of_smooth_of_two_mul_genus_le_eulerDegree
    (k := K) (X := Y)
  rw [eulerDegree_pullback_sectionDivisorLineBundle_of_isPullback hs n K H,
    H.finrank_cohomology_trivial_eq_fiberCohomologyFinrank 1 default, hg]
  omega

end TauCeti.AlgebraicGeometry
