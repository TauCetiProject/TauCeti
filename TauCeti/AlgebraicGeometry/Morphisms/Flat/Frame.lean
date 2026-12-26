/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward

/-!
# Simultaneous trivializations of finite locally free algebras

For finitely many finite locally free morphisms with a common target, one can choose
affine neighbourhoods where all the inverse image rings are free modules of the
prescribed ranks. This lets one compute a map between two such algebras in bases over
the same ring. We use simultaneous frames of the direct images of the structure sheaves
(`FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections_pi`).
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Given finitely many finite locally free morphisms to `Y`, every point `y` of `Y`
has arbitrarily small affine neighbourhoods on which all the coordinate algebras
are free of their respective ranks at `y`. -/
theorem exists_isAffineOpen_free_finrank_preimage {Y : Scheme.{u}} {ι : Type*} [Finite ι]
    (F : ι → Over Y) (hF : ∀ i, IsFinite (F i).hom ∧ Flat (F i).hom ∧
      LocallyOfFinitePresentation (F i).hom) {y : Y} {W : Y.Opens} (hy : y ∈ W) :
    ∃ U : Y.affineOpens, y ∈ U.val ∧ U.val ≤ W ∧ ∀ i,
      letI := ((F i).hom.app U).hom.toAlgebra
      Module.Free Γ(Y, U) Γ((F i).left, (F i).hom ⁻¹ᵁ U) ∧
        Module.finrank Γ(Y, U) Γ((F i).left, (F i).hom ⁻¹ᵁ U) = (F i).hom.finrank y := by
  have hfin (i : ι) := (hF i).1
  have hflat (i : ι) := (hF i).2.1
  have hfp (i : ι) := (hF i).2.2
  let E (i : ι) := (FiniteLocallyFreeSheaf.pushforward (F i).hom).obj
    (𝟙_ (FiniteLocallyFreeSheaf (F i).left))
  obtain ⟨U, hU, hyU, hUW, hb⟩ := FiniteLocallyFreeSheaf.exists_isAffineOpen_basis_sections_pi E hy
  refine ⟨⟨U, hU⟩, hyU, hUW, fun i ↦ ?_⟩
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hE : (E i).obj = (Modules.pushforward (F i).hom).obj (𝟙_ (F i).left.Modules) :=
    FiniteLocallyFreeSheaf.pushforward_obj_obj _ _
  have hbi := hb i
  rw [hE] at hbi
  let := ((F i).hom.app U).hom.toAlgebra
  let b := hbi.some.map (Modules.pushforwardUnitSectionsLinearEquiv (F i).hom U)
  refine ⟨Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact FiniteLocallyFreeSheaf.rank_pushforward_unit_apply _ _

end AlgebraicGeometry.Scheme.Hom
