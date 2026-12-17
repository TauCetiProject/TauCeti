/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.IdealSheaf.Piecewise
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.FittingIdeal.Projective.Basic

/-!
# Fitting ideals and the rank of finite locally free sheaves

The Fitting ideal sheaves of a finite locally free sheaf `E` detect its rank: `Fitt_k(E)` is zero
exactly when `E` has rank greater than `k` at every point, and it is the unit ideal exactly when `E`
has rank at most `k` at every point.

Let `M` be a quasi-coherent module of finite type on a scheme `X` whose pullback along a morphism
`j : V ⟶ X` is finite locally free. Its rank on `V` decides in the same way whether `Fitt_k(M)`
pulls back to the zero ideal or to the unit ideal on `V`. If `j` is scheme-theoretically dominant,
for instance the inclusion of a scheme-theoretically dense open, `Fitt_k(M)` is zero as soon as it
pulls back to zero on `V`, so the rank on `V` also decides whether `Fitt_k(M)` is zero.

The rank may vary. For a locally constant function `ρ` on `X`, the ideal sheaf that is `Fitt_r(M)`
on `ρ⁻¹(r)` (`AlgebraicGeometry.Scheme.IdealSheafData.piecewise`) pulls back to the unit ideal on
`V` exactly when the rank of `M` on `V` is at most `ρ`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fittingIdeal_eq_bot_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fittingIdeal_eq_top_iff`: the Fitting ideals of
  a finite locally free sheaf in terms of its rank.
* `AlgebraicGeometry.Scheme.Modules.comap_fittingIdeal_eq_bot_iff`,
  `AlgebraicGeometry.Scheme.Modules.comap_fittingIdeal_eq_top_iff`: the pullback of `Fitt_k(M)` to
  `V` in terms of the rank of `M` on `V`.
* `AlgebraicGeometry.Scheme.Modules.fittingIdeal_eq_bot_iff_of_isSchemeTheoreticallyDominant`: the
  vanishing of `Fitt_k(M)` on `X` in terms of the rank of `M` on `V`.
* `AlgebraicGeometry.Scheme.Modules.comap_piecewise_fittingIdeal_eq_top_iff`,
  `AlgebraicGeometry.Scheme.Modules.comap_fiberClopens_ι_fittingIdeal_eq_bot_iff`: the same criteria
  for a locally constant function `ρ` in place of one rank.

## References

* [The Stacks Project, Tag 0C3G](https://stacks.math.columbia.edu/tag/0C3G): finite locally free
  modules of rank `r` and their Fitting ideals.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E.obj, U)) {k : ℕ}

/-- The `k`-th Fitting ideal of a finite locally free sheaf is zero if and only if the rank of the
sheaf is greater than `k` at every point. -/
theorem fittingIdeal_eq_bot_iff : E.obj.fittingIdeal hE k = ⊥ ↔ ∀ x, k < E.rank x := by
  rw [← E.forall_rankAtStalk_sections_iff (P := (k < ·)), Scheme.IdealSheafData.ext_iff,
    funext_iff]
  refine forall_congr' fun U ↦ ?_
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U U.property
  rw [Scheme.Modules.fittingIdeal_ideal, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact fittingIdeal_eq_bot_iff_forall_lt_rankAtStalk

/-- The `k`-th Fitting ideal of a finite locally free sheaf is the unit ideal if and only if the
rank of the sheaf is at most `k` at every point. -/
theorem fittingIdeal_eq_top_iff : E.obj.fittingIdeal hE k = ⊤ ↔ ∀ x, E.rank x ≤ k := by
  rw [← E.forall_rankAtStalk_sections_iff (P := (· ≤ k)), Scheme.IdealSheafData.ext_iff,
    funext_iff]
  refine forall_congr' fun U ↦ ?_
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U U.property
  rw [Scheme.Modules.fittingIdeal_ideal, Scheme.IdealSheafData.ideal_top, Pi.top_apply]
  exact fittingIdeal_eq_top_iff_forall_rankAtStalk_le

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X V : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (j : V ⟶ X)
  (h : isFiniteLocallyFree V ((pullback j).obj M)) {k : ℕ}

/-- Let `M` be quasi-coherent of finite type on `X` and `j : V ⟶ X` a morphism along which `M` pulls
back to a finite locally free sheaf. Then `Fitt_k(M)` pulls back to the zero ideal on `V` if and
only if that sheaf has rank greater than `k` at every point. -/
theorem comap_fittingIdeal_eq_bot_iff :
    (M.fittingIdeal hM k).comap j = ⊥ ↔ ∀ v, k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [← fittingIdeal_pullback]
  exact FiniteLocallyFreeSheaf.fittingIdeal_eq_bot_iff ⟨_, h⟩ _

/-- Let `M` be quasi-coherent of finite type on `X` and `j : V ⟶ X` a morphism along which `M` pulls
back to a finite locally free sheaf. Then `Fitt_k(M)` pulls back to the unit ideal on `V`, that is,
the image of `V` misses the closed subscheme cut out by `Fitt_k(M)`, if and only if that sheaf has
rank at most `k` at every point. -/
theorem comap_fittingIdeal_eq_top_iff :
    (M.fittingIdeal hM k).comap j = ⊤ ↔ ∀ v, FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ k := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [← fittingIdeal_pullback]
  exact FiniteLocallyFreeSheaf.fittingIdeal_eq_top_iff ⟨_, h⟩ _

/-- Let `M` be quasi-coherent of finite type on `X` and `j : V ⟶ X` a scheme-theoretically dominant
morphism along which `M` pulls back to a finite locally free sheaf. Then `Fitt_k(M)` is zero on `X`
if and only if that sheaf has rank greater than `k` at every point of `V`. -/
theorem fittingIdeal_eq_bot_iff_of_isSchemeTheoreticallyDominant
    [IsSchemeTheoreticallyDominant j] :
    M.fittingIdeal hM k = ⊥ ↔ ∀ v, k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v := by
  rw [← M.comap_fittingIdeal_eq_bot_iff hM j h,
    IdealSheafData.comap_eq_bot_iff_of_isSchemeTheoreticallyDominant]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E.obj, U)) {k : ℕ} (g : T ⟶ X)

/-- The `k`-th Fitting ideal of a finite locally free sheaf `E` pulls back to zero along `g` if and
only if `E` has rank greater than `k` at every point of the image of `g`. -/
theorem comap_fittingIdeal_eq_bot_iff :
    (E.obj.fittingIdeal hE k).comap g = ⊥ ↔ ∀ t, k < E.rank (g t) := by
  have h : Scheme.Modules.isFiniteLocallyFree T ((Scheme.Modules.pullback g).obj E.obj) :=
    pullback_obj_obj g E ▸ ((pullback g).obj E).property
  rw [E.obj.comap_fittingIdeal_eq_bot_iff hE g h, rank_eq_of_iso (E := ⟨_, h⟩)
    (F := (pullback g).obj E) (eqToIso (pullback_obj_obj g E).symm)]
  simp only [rank_pullback_apply]

/-- The `k`-th Fitting ideal of a finite locally free sheaf `E` pulls back to the unit ideal along
`g` if and only if `E` has rank at most `k` at every point of the image of `g`. -/
theorem comap_fittingIdeal_eq_top_iff :
    (E.obj.fittingIdeal hE k).comap g = ⊤ ↔ ∀ t, E.rank (g t) ≤ k := by
  have h : Scheme.Modules.isFiniteLocallyFree T ((Scheme.Modules.pullback g).obj E.obj) :=
    pullback_obj_obj g E ▸ ((pullback g).obj E).property
  rw [E.obj.comap_fittingIdeal_eq_top_iff hE g h, rank_eq_of_iso (E := ⟨_, h⟩)
    (F := (pullback g).obj E) (eqToIso (pullback_obj_obj g E).symm)]
  simp only [rank_pullback_apply]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X V : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (ρ : LocallyConstant X ℕ)
  (j : V ⟶ X) (h : isFiniteLocallyFree V ((pullback j).obj M))

/-- The ideal sheaf given by `Fitt_r(M)` on `ρ⁻¹(r)` pulls back to the unit ideal on `V` if and only
if the rank of `M` on `V` is at most `ρ`. -/
theorem comap_piecewise_fittingIdeal_eq_top_iff :
    (IdealSheafData.piecewise ρ (M.fittingIdeal hM)).comap j = ⊤ ↔
      ∀ v, FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ ρ (j v) := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  have key (r : ℕ) : ((M.fittingIdeal hM r).comap j).comap
      (Scheme.Opens.ι ((ρ.comap j.base.hom).fiberClopens r).toOpens) = ⊤ ↔
        ∀ v, ρ (j v) = r → FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ r := by
    rw [← fittingIdeal_pullback, FiniteLocallyFreeSheaf.comap_fittingIdeal_eq_top_iff ⟨_, h⟩]
    exact ⟨fun H v hv ↦ H ⟨v, LocallyConstant.mem_fiberClopens.2 hv⟩, fun H v ↦
      H _ (LocallyConstant.mem_fiberClopens (f := ρ.comap j.base.hom).1 v.property)⟩
  simp only [IdealSheafData.comap_piecewise, IdealSheafData.piecewise_eq_iff,
    IdealSheafData.comap_top, key]
  exact ⟨fun H v ↦ H _ v rfl, fun H r v hv ↦ (H v).trans_eq hv⟩

/-- Let `j : V ⟶ X` be scheme-theoretically dominant. Then `Fitt_k(M)` vanishes on `ρ⁻¹(r)` if and
only if the rank of `M` is greater than `k` at every point of `V` over `ρ⁻¹(r)`. -/
theorem comap_fiberClopens_ι_fittingIdeal_eq_bot_iff [IsSchemeTheoreticallyDominant j] {r k : ℕ} :
    (M.fittingIdeal hM k).comap (Scheme.Opens.ι (ρ.fiberClopens r).toOpens) = ⊥ ↔
      ∀ v, ρ (j v) = r → k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [IdealSheafData.comap_fiberClopens_ι_eq_bot_iff_of_isSchemeTheoreticallyDominant ρ j,
    ← fittingIdeal_pullback, FiniteLocallyFreeSheaf.comap_fittingIdeal_eq_bot_iff ⟨_, h⟩]
  exact ⟨fun H v hv ↦ H ⟨v, LocallyConstant.mem_fiberClopens.2 hv⟩, fun H v ↦
    H _ (LocallyConstant.mem_fiberClopens (f := ρ.comap j.base.hom).1 v.property)⟩

end AlgebraicGeometry.Scheme.Modules
