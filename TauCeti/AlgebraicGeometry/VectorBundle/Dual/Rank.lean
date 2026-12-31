/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# The rank of the dual of a vector bundle

The dual `E^∨ = 𝓗om(E, 𝒪_X)` of a finite locally free sheaf `E` has the same rank as `E` at every
point (`FiniteLocallyFreeSheaf.rank_dual`). Near a point, `E` pulls back to a free sheaf `𝒪^I` on
an open subscheme; pulling back commutes with taking duals (`pullbackDualIso`), and the dual of
`𝒪^I` is `𝒪^I` again (`freeIsoDual`). Consequently the dual of a finite locally free sheaf of
constant rank `r` has constant rank `r` (`FiniteLocallyFreeSheaf.FixedRank.dual`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual`: `rank E^∨ = rank E`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual_apply_of_shortExact`: the rank of the
  dual of the kernel of a surjection of finite locally free sheaves, and
  `rank_dual_apply_of_shortExact_pullback` for a surjection from `g^* E`.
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

/-- If `E` has rank `k + l` at a point, its dual has rank `l + k` there. -/
theorem rank_dual_apply_eq_add {E : FiniteLocallyFreeSheaf X} {x : X} {k l : ℕ}
    (h : E.rank x = k + l) : (dual E).rank x = l + k := by
  rw [rank_dual_apply, h, add_comm]

/-- Let `0 → K → F → Q → 0` be a short exact sequence of finite locally free sheaves. If `F` has
rank `k + l` and `Q` has rank `k` at a point, the dual of `K` has rank `l` there. -/
theorem rank_dual_apply_of_shortExact {K F Q : FiniteLocallyFreeSheaf X} {i : K.obj ⟶ F.obj}
    {q : F.obj ⟶ Q.obj} {w : i ≫ q = 0} {k l : ℕ} (hS : (ShortComplex.mk i q w).ShortExact) {x : X}
    (hF : F.rank x = k + l) (hQ : Q.rank x = k) : (dual K).rank x = l := by
  have hx := rank_apply_of_shortExact hS x
  rw [rank_dual_apply]
  omega

/-- Let `0 → K → g^* E → Q → 0` be a short exact sequence of finite locally free sheaves on `T`, for
a morphism `g : T ⟶ X`. If `E` has rank `k + l` at `g x` and `Q` has rank `k` at `x`, the dual of
`K` has rank `l` at `x`. -/
theorem rank_dual_apply_of_shortExact_pullback {T : Scheme.{u}} {g : T ⟶ X}
    {E : FiniteLocallyFreeSheaf X} {K Q : FiniteLocallyFreeSheaf T}
    {i : K.obj ⟶ (Scheme.Modules.pullback g).obj E.obj}
    {q : (Scheme.Modules.pullback g).obj E.obj ⟶ Q.obj} {w : i ≫ q = 0} {k l : ℕ}
    (hS : (ShortComplex.mk i q w).ShortExact) {x : T} (hE : E.rank (g x) = k + l)
    (hQ : Q.rank x = k) : (dual K).rank x = l :=
  rank_dual_apply_of_shortExact
    (F := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback g E.property⟩) hS
    ((rank_mk_pullback_obj_apply g E _ x).trans hE) hQ

namespace FixedRank

variable {r : ℕ}

/-- The dual `E^∨ = 𝓗om(E, 𝒪_X)` of a finite locally free sheaf of constant rank `r`, of constant
rank `r` (`rank_dual_apply`). -/
def dual (E : FixedRank X r) : FixedRank X r :=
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
