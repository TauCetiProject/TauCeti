/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.AlgebraicGeometry.Sites.Small
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Covering sieves of the étale sites

The big étale precoverage `precoverage @Etale` of `Scheme.{u}` is `u`-small
(`AlgebraicGeometry.Scheme.small_precoverage_etale`) and stable under base change
(`AlgebraicGeometry.Scheme.isStableUnderBaseChange_precoverage_etale`), and contains the Zariski
precoverage (`AlgebraicGeometry.Scheme.zariskiPrecoverage_le_etalePrecoverage`). A single étale
surjective morphism in `Over S` is a cover in the big étale site of `S`
(`AlgebraicGeometry.Scheme.generate_singleton_mem_etaleTopology_over`).

On the small étale site of the empty scheme every sieve covers
(`AlgebraicGeometry.Scheme.smallEtaleTopology_eq_top_of_isEmpty`), so sheaves on it are zero
(`AlgebraicGeometry.Scheme.isZero_sheaf_smallEtaleTopology_of_isEmpty`).

A sieve on an object `X` of the small étale site covers if and only if every point of `X.left`
lifts along one of its members (`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff`), and the
members can be taken with affine sources
(`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff_isAffine`).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- The étale precoverage of `Scheme.{u}` is `u`-small: its covering families can be indexed by the
points of the target. Mathlib's instance for `precoverage P` is not found for `P = @Etale`
directly, whose binders differ from those of `MorphismProperty`, so it is instantiated by hand. -/
instance small_precoverage_etale : Precoverage.Small.{u} (precoverage.{u} @Etale) :=
  (fun (P : MorphismProperty Scheme.{u}) ↦
    (inferInstance : Precoverage.Small.{u} (precoverage P))) @Etale

/-- The étale precoverage is stable under base change. Mathlib's instance for `precoverage P` is
not found for `P = @Etale` directly, whose binders differ from those of `MorphismProperty`, so it is
instantiated by hand. -/
instance isStableUnderBaseChange_precoverage_etale :
    (precoverage.{u} @Etale).IsStableUnderBaseChange :=
  (fun (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] ↦
    (inferInstance : (precoverage P).IsStableUnderBaseChange)) @Etale

/-- Every Zariski covering family is an étale covering family. -/
theorem zariskiPrecoverage_le_etalePrecoverage :
    zariskiPrecoverage.{u} ≤ etalePrecoverage.{u} :=
  etalePrecoverage.eq_def ▸ precoverage_mono fun _ _ _ _ ↦ inferInstance

/-- A single étale surjective morphism is a cover in the big étale site of `S`. -/
theorem generate_singleton_mem_etaleTopology_over {S : Scheme.{u}} {U V : Over S} (d : U ⟶ V)
    [Etale d.left] [Surjective d.left] :
    Sieve.generate (Presieve.singleton d) ∈ (etaleTopology.over S) V :=
  (etaleTopology.generate_singleton_mem_over_iff d).2 (Precoverage.generate_mem_toGrothendieck
    ((singleton_mem_precoverage_iff @Etale _).2 ⟨d.left.surjective, ‹Etale d.left›⟩))

variable (S : Scheme.{u})

/-- On the small étale site of the empty scheme `S`, every sieve covers. -/
theorem smallEtaleTopology_eq_top_of_isEmpty [IsEmpty S] : smallEtaleTopology S = ⊤ :=
  smallGrothendieckTopology_eq_top_of_isEmpty S

variable {S}

/-- A sheaf on the small étale site of the empty scheme is zero. -/
theorem isZero_sheaf_smallEtaleTopology_of_isEmpty [IsEmpty S] {A : Type*} [Category* A]
    [HasZeroMorphisms A] (F : Sheaf (smallEtaleTopology S) A) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2
    ((Sheaf.isTerminalOfEqTop (smallEtaleTopology_eq_top_of_isEmpty S) F).hom_ext _ _)

/-- A sieve on an object `X` of the small étale site of `S` is a covering sieve if and only if
every point of `X.left` is the image of a point under one of the morphisms of the sieve. -/
theorem mem_smallEtaleTopology_iff {X : S.Etale} (R : Sieve X) :
    R ∈ smallEtaleTopology S X ↔
      ∀ x : X.left, ∃ (Y : S.Etale) (f : Y ⟶ X) (y : Y.left), R f ∧ f.left y = x := by
  obtain ⟨I, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, Set.mem_range, Sieve.mem_ofArrows_iff]
  refine forall_congr' fun x ↦ ⟨fun ⟨i, y, hy⟩ ↦ ⟨_, f i, y, ⟨i, 𝟙 _, by simp⟩, hy⟩, ?_⟩
  rintro ⟨Z, _, z, ⟨i, a, rfl⟩, rfl⟩
  -- Composition in `S.Etale` is composition of the underlying morphisms of schemes.
  exact ⟨i, a.left z, (Scheme.Hom.comp_apply a.left (f i).left z).symm⟩

/-- A sieve on an object `X` of the small étale site of `S` is a covering sieve if and only if
every point of `X.left` is the image of a point under a morphism of the sieve with affine
source. -/
theorem mem_smallEtaleTopology_iff_isAffine {X : S.Etale} (R : Sieve X) :
    R ∈ smallEtaleTopology S X ↔
      ∀ x : X.left, ∃ (Y : S.Etale) (f : Y ⟶ X) (y : Y.left),
        IsAffine Y.left ∧ R f ∧ f.left y = x := by
  refine ⟨fun hR x ↦ ?_, fun h ↦ (mem_smallEtaleTopology_iff R).mpr fun x ↦ ?_⟩
  · obtain ⟨V, f, v, hf, rfl⟩ := (mem_smallEtaleTopology_iff R).mp hR x
    obtain ⟨i, w, hw⟩ := V.left.affineCover.exists_eq v
    let q : V.left.affineCover.X i ⟶ V.left := V.left.affineCover.f i
    have : IsOpenImmersion q := V.left.affineCover.map_prop i
    let k : Etale.mk (q ≫ V.hom) ⟶ V := MorphismProperty.Over.homMk q rfl
    refine ⟨_, k ≫ f, w, ?_, R.downward_closed hf k, ?_⟩
    · exact inferInstanceAs (IsAffine (V.left.affineCover.X i))
    · have hcomp : (k ≫ f).left = q ≫ f.left :=
        MorphismProperty.Comma.comp_left k f
      rw [hcomp, ← hw]
      exact Scheme.Hom.comp_apply q f.left w
  · obtain ⟨Y, f, y, -, hf, hy⟩ := h x
    exact ⟨Y, f, y, hf, hy⟩

/-- A covering sieve of a quasi-compact étale scheme contains a finite covering
family whose sources are affine. -/
theorem exists_finite_preZeroHypercover_le_of_mem_smallEtaleTopology
    {U : S.Etale} [CompactSpace U.left] {R : Sieve U}
    (hR : R ∈ smallEtaleTopology S U) :
    ∃ E : PreZeroHypercover.{u} U, Finite E.I₀ ∧ (∀ i, IsAffine (E.X i).left) ∧
      E.sieve₀ ∈ smallEtaleTopology S U ∧ E.sieve₀ ≤ R := by
  classical
  choose V f y hV hf hy using (mem_smallEtaleTopology_iff_isAffine R).mp hR
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := fun x ↦ Set.range (f x).left)
    (fun x ↦ (f x).left.isOpenMap.isOpen_range.mem_nhds ⟨y x, hy x⟩)
  let E : PreZeroHypercover.{u} U := { I₀ := t, X := fun i ↦ V i, f := fun i ↦ f i }
  have hsurj : ⋃ (i : t), Set.range (f i).left = Set.univ := by
    simpa only [Set.iUnion_subtype] using ht
  exact ⟨E, inferInstanceAs (Finite t), fun i ↦ hV i,
    (ofArrows_mem_smallEtaleTopology_iff E.f).mpr hsurj,
    Sieve.ofArrows_le_iff.mpr fun i ↦ hf i⟩

end AlgebraicGeometry.Scheme
