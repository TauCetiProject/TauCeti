/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Fibrewise equality of morphisms over a scheme

For two morphisms over a scheme `S`, `CategoryTheory.Over.fiberEqLocus` is the set of points
of `S` where they agree as morphisms over the residue field. This set pulls back along any
base change, since extending the residue field is faithfully flat. In particular, one can
check openness of the locus on an fppf cover.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CategoryTheory.Over

variable {S T : Scheme.{u}} {X Y Z : Over S} (φ ψ : X ⟶ Y)

/-- The locus in the base where two morphisms agree on the entire scheme-theoretic fibre. -/
def fiberEqLocus : Set S :=
  {s | (Over.pullback (S.fromSpecResidueField s)).map φ =
    (Over.pullback (S.fromSpecResidueField s)).map ψ}

@[simp]
theorem mem_fiberEqLocus (s : S) :
    s ∈ fiberEqLocus φ ψ ↔ (Over.pullback (S.fromSpecResidueField s)).map φ =
      (Over.pullback (S.fromSpecResidueField s)).map ψ :=
  Iff.rfl

/-- A morphism agrees with itself on every fibre. -/
@[simp]
theorem fiberEqLocus_self : fiberEqLocus φ φ = Set.univ := by
  simp [Set.eq_univ_iff_forall]

/-- The fibrewise equality locus is symmetric. -/
theorem fiberEqLocus_comm : fiberEqLocus φ ψ = fiberEqLocus ψ φ := by
  ext
  simp only [mem_fiberEqLocus, eq_comm]

/-- Postcomposition preserves agreement on each fibre. -/
theorem fiberEqLocus_subset_comp_right (χ : Y ⟶ Z) :
    fiberEqLocus φ ψ ⊆ fiberEqLocus (φ ≫ χ) (ψ ≫ χ) := by
  intro s hs
  simp only [mem_fiberEqLocus, Functor.map_comp, (mem_fiberEqLocus φ ψ s).mp hs]

/-- Precomposition preserves agreement on each fibre. -/
theorem fiberEqLocus_subset_comp_left (χ : Z ⟶ X) :
    fiberEqLocus φ ψ ⊆ fiberEqLocus (χ ≫ φ) (χ ≫ ψ) := by
  intro s hs
  simp only [mem_fiberEqLocus, Functor.map_comp, (mem_fiberEqLocus φ ψ s).mp hs]

/-- Postcomposition by an isomorphism preserves and reflects fibrewise equality. -/
@[simp]
theorem fiberEqLocus_comp_right_of_isIso (χ : Y ⟶ Z) [IsIso χ] :
    fiberEqLocus (φ ≫ χ) (ψ ≫ χ) = fiberEqLocus φ ψ := by
  ext
  simp only [mem_fiberEqLocus, Functor.map_comp, cancel_mono]

/-- Precomposition by an isomorphism preserves and reflects fibrewise equality. -/
@[simp]
theorem fiberEqLocus_comp_left_of_isIso (χ : Z ⟶ X) [IsIso χ] :
    fiberEqLocus (χ ≫ φ) (χ ≫ ψ) = fiberEqLocus φ ψ := by
  ext
  simp only [mem_fiberEqLocus, Functor.map_comp, cancel_epi]

/-- The fibrewise equality locus commutes with arbitrary base change. -/
theorem preimage_fiberEqLocus (f : T ⟶ S) :
    f ⁻¹' fiberEqLocus φ ψ =
      fiberEqLocus ((Over.pullback f).map φ) ((Over.pullback f).map ψ) := by
  ext t
  have : Surjective (Spec.map (f.residueFieldMap t)) :=
    ⟨Function.surjective_to_subsingleton _⟩
  let e := Over.pullbackCompIsoOfEq (f.SpecMap_residueFieldMap_fromSpecResidueField t) ≪≫
    Over.pullbackComp (T.fromSpecResidueField t) f
  rw [Set.mem_preimage, mem_fiberEqLocus, mem_fiberEqLocus,
    ← (Over.pullback (Spec.map (f.residueFieldMap t))).map_injective_iff]
  exact Functor.map_eq_map_iff_of_iso e

end CategoryTheory.Over
