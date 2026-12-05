/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Smooth
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable

/-!
# Pointed prestable families with total space the projective line

Formation of `ℙ¹` commutes with base change
(`TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection`), so a pointed
prestable family over `Spec R` whose total space is `ℙ¹_R` has base change to `Spec S` with total
space `ℙ¹_S`. Over a separably closed field, `ℙ¹` is smooth and irreducible of genus zero, so its
dual graph with `n` markings has a single vertex of log-canonical degree `n - 2`, and is stable
exactly when `3 ≤ n`.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackIsoProjectiveLine`: the total space of
  the base change along `Spec S ⟶ Spec R` of a pointed prestable family with total space `ℙ¹_R`
  is `ℙ¹_S`.

## Main results

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine`:
  over a separably closed field, the dual graph of `ℙ¹` with `n` markings is stable exactly when
  `3 ≤ n`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {n : ℕ}

namespace PointedPrestableFamily

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  (P : PointedPrestableFamily (Spec (.of R)) n)

/-- **The base change of a pointed prestable family with total space `ℙ¹_R` along
`Spec S ⟶ Spec R` has total space `ℙ¹_S`.** -/
def pullbackIsoProjectiveLine (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).total ≅ projectiveLine S :=
  -- Transport the pullback square of the family along `e`, then compare it with the base-change
  -- square of `ℙ¹`.
  ((IsPullback.of_hasPullback P.toBase _).of_iso (fst' := Limits.pullback.fst _ _ ≫ e.hom)
    (snd' := Limits.pullback.snd _ _) (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp [he]) (by simp)).isoIsPullback _ _
    (projectiveLine.isPullback_baseChangeProjection R S)

/-- The identification of the base change with `ℙ¹_S` lies over `ℙ¹_R`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoProjectiveLine_hom_baseChangeProjection (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullbackIsoProjectiveLine (S := S) e he).hom ≫ projectiveLine.baseChangeProjection R S =
      Limits.pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≫ e.hom :=
  IsPullback.isoIsPullback_hom_fst ..

/-- The identification of the base change with `ℙ¹_S` lies over `Spec S`. -/
@[reassoc (attr := simp)]
theorem pullbackIsoProjectiveLine_hom_comp (e : P.total ≅ projectiveLine R)
    (he : e.hom ≫ (projectiveLine R ↘ Spec (.of R)) = P.toBase) :
    (P.pullbackIsoProjectiveLine e he).hom ≫ (projectiveLine S ↘ Spec (.of S)) =
      (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).toBase :=
  IsPullback.isoIsPullback_hom_snd ..

end BaseChange

/-- **Over a separably closed field, the dual graph of the projective line with `n` markings is
stable exactly when `3 ≤ n`.** -/
theorem isStable_dualGraph_iff_of_iso_projectiveLine {K : Type u} [Field K] [IsSepClosed K]
    (P : PointedPrestableFamily (Spec (.of K)) n) (e : P.total ≅ projectiveLine K)
    (he : e.hom ≫ (projectiveLine K ↘ Spec (.of K)) = P.toBase) :
    P.dualGraph.IsStable ↔ 3 ≤ n := by
  -- The projective line is smooth and irreducible of genus zero, so its dual graph has a single
  -- vertex of log-canonical degree `n - 2`.
  have hs := Scheme.Hom.smoothLocus_eq_top (projectiveLine K ↘ Spec (.of K))
  rw [(Scheme.dualGraphIsoOfIso e he P.markingPoint
      (fun i ↦ ⟨e.hom (P.markingPoint i), by simp [hs]⟩) fun _ ↦ rfl).isStable_iff,
    Scheme.isStable_dualGraph_iff_of_smoothLocus_eq_top _ _ hs, projectiveLine.genus_eq_zero,
    Fintype.card_fin]
  omega

end PointedPrestableFamily

end TauCeti.AlgebraicGeometry
