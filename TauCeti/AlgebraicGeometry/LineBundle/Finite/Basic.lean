/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal

/-!
# Local triviality of line bundles over finite morphisms

A line bundle on a scheme finite over a base is trivial on the preimage of an open
neighborhood of each point of the base. This is the rank-one case of
`FiniteLocallyFreeSheaf.FixedRank.exists_mem_nonempty_pullback_iso_free`, for classes of line
bundles.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

universe u

/-- For a finite morphism `f : X ⟶ Y`, each point of `Y` has a neighborhood whose
inverse image trivializes a given line bundle on `X`. -/
theorem exists_preimage_trivialization_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (L : InvertibleSheaf X) (y : Y) :
    ∃ W : Y.Opens, y ∈ W ∧
      LineBundleClass.pullback (f ⁻¹ᵁ W).ι (LineBundleClass.mk L) = 1 := by
  obtain ⟨W, hW, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.FixedRank.exists_mem_nonempty_pullback_iso_free f
    ((toFixedRankOne X).obj L) y
  refine ⟨W, hW, ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
  let e₁ := (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
    ((FiniteLocallyFreeSheaf.isConstantRank _ 1).ι.mapIso e)
  let e₂ : SheafOfModules.free (R := (f ⁻¹ᵁ W).toScheme.ringCatSheaf) (ULift.{u} (Fin 1)) ≅ _ :=
    SheafOfModules.freeFunctor.mapIso (Equiv.ofUnique _ PUnit).toIso ≪≫
      SheafOfModules.freePUnitIsoUnit _
  exact ⟨eqToIso (by simp) ≪≫ e₁ ≪≫ e₂⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
