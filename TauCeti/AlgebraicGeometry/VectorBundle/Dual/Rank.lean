/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# The rank of the dual of a vector bundle

The dual `E^∨ = 𝓗om(E, 𝒪_X)` of a finite locally free sheaf `E` has the same rank as `E` at every
point (`FiniteLocallyFreeSheaf.rank_dual`). Near a point, `E` pulls back to a free sheaf `𝒪^I` on
an open subscheme; pulling back commutes with taking duals (`pullbackDualIso`), and the dual of
`𝒪^I` is `𝒪^I` again (`freeIsoDual`). Consequently the dual of a finite locally free sheaf of
constant rank `r` has constant rank `r` (`FiniteLocallyFreeSheaf.FixedRank.dual`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual`: `rank E^∨ = rank E`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual`: the dual of a finite locally
  free sheaf of constant rank `r`, of constant rank `r`.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- The dual of a finite locally free sheaf has the same rank as the sheaf at every point. -/
theorem rank_dual_apply (E : FiniteLocallyFreeSheaf X) (x : X) :
    (dual E).rank x = E.rank x := by
  obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  obtain ⟨y, hy⟩ := 𝒰.covers x
  obtain ⟨I, _, ⟨e⟩⟩ := h (𝒰.idx x)
  set f := 𝒰.f (𝒰.idx x)
  -- The pullback of `E` along the chart is free, as a finite locally free sheaf.
  let e' : (pullback f).obj E ≅ free _ I :=
    ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj f E) ≪≫ e ≪≫ eqToIso (free_obj _ I).symm)
  have h₁ : (dual ((pullback f).obj E)).rank = (dual (free _ I)).rank :=
    rank_eq_of_iso ((ObjectProperty.ι _).mapIso (dualFunctor.mapIso e'.op)).symm
  have h₂ : (dual (free _ I)).rank = ((pullback f).obj E).rank :=
    (rank_eq_of_iso ((ObjectProperty.ι _).mapIso (freeIsoDual _ I))).symm.trans
      (rank_eq_of_iso ((ObjectProperty.ι _).mapIso e')).symm
  rw [← hy, ← rank_pullback_apply, ← rank_pullback_apply,
    rank_eq_of_iso ((ObjectProperty.ι _).mapIso (pullbackDualIso f E)), h₁, h₂]

/-- The dual of a finite locally free sheaf has the same rank as the sheaf. -/
@[simp]
theorem rank_dual (E : FiniteLocallyFreeSheaf X) : (dual E).rank = E.rank :=
  LocallyConstant.ext (rank_dual_apply E)

namespace FixedRank

variable {r : ℕ}

/-- The dual `E^∨ = 𝓗om(E, 𝒪_X)` of a finite locally free sheaf of constant rank `r`, of constant
rank `r` (`rank_dual_apply`). -/
-- Exposed so that the underlying finite locally free sheaf of `dual E` is visibly the dual of
-- that of `E` in modules that build on it.
@[expose] def dual (E : FixedRank X r) : FixedRank X r :=
  ⟨FiniteLocallyFreeSheaf.dual E.obj,
    (isConstantRank_iff _ _).mpr fun x ↦ by rw [rank_dual_apply, rank_apply]⟩

/-- Forgetting the fixed rank of the dual gives the dual of the underlying finite locally free
sheaf. -/
@[simp]
theorem dual_obj (E : FixedRank X r) : (dual E).obj = FiniteLocallyFreeSheaf.dual E.obj :=
  (rfl)

end FixedRank

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
