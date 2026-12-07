/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.Sites.Small

/-!
# Covering sieves of the étale sites

On the small étale site of the empty scheme every sieve covers
(`AlgebraicGeometry.Scheme.smallEtaleTopology_eq_top_of_isEmpty`).

A sieve on an object `X` of the small étale site covers if and only if every point of `X.left`
lifts along one of its members (`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff`), and the
members can be taken with affine sources
(`AlgebraicGeometry.Scheme.mem_smallEtaleTopology_iff_isAffine`).
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- On the small étale site of the empty scheme `S`, every sieve covers. -/
theorem smallEtaleTopology_eq_top_of_isEmpty [IsEmpty S] : smallEtaleTopology S = ⊤ :=
  smallGrothendieckTopology_eq_top_of_isEmpty S

variable {S}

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

end AlgebraicGeometry.Scheme
