/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.DirectSum.Module

/-!
# Coproducts of modules are direct sums, in all universes

Mathlib's `ModuleCat.coprodIsoDirectSum` identifies the coproduct of a family of modules with its
direct sum, for an index type in the universe of the modules, since only then is the direct sum an
object of the same category. A coproduct may also exist for an index type in a larger universe, for
instance when only few summands are nonzero. For every colimit cofan `c` of a family `X` of modules,
the inclusions of `c` give a linear equivalence of `⨁ i, X i` with `c.pt`
(`TauCeti.ModuleCat.directSumEquivOfIsColimit`), without a condition on the universe of the index
type. In particular a coproduct of free modules is free
(`TauCeti.ModuleCat.free_of_isColimit_cofan`).
-/

public section

noncomputable section

namespace TauCeti.ModuleCat

open CategoryTheory Limits DirectSum _root_.ModuleCat

universe v

variable {R : Type*} [Ring R] {ι : Type*} {X : ι → ModuleCat.{v} R} {c : Cofan X}

/-- The linear map from the direct sum to the point of a colimit cofan is bijective. -/
private theorem bijective_toModule_of_isColimit [DecidableEq ι] (hc : IsColimit c) :
    Function.Bijective (DirectSum.toModule R ι c.pt fun i ↦ (c.inj i).hom) := by
  constructor
  · -- The projections of the coproduct onto its summands give the components.
    let p (i : ι) : c.pt ⟶ X i :=
      Cofan.IsColimit.desc hc fun k ↦ if h : k = i then eqToHom (congrArg X h) else 0
    have hp (i : ι) : (p i).hom ∘ₗ DirectSum.toModule R ι c.pt (fun k ↦ (c.inj k).hom) =
        DirectSum.component R ι (fun k ↦ X k) i := by
      refine DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun x ↦ ?_
      have h : c.inj k ≫ p i = if h : k = i then eqToHom (congrArg X h) else 0 :=
        Cofan.IsColimit.fac hc _ k
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
      obtain rfl | hk := eq_or_ne k i
      · simp [DirectSum.component.lof_self]
      · simp [hk, DirectSum.component.of]
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ DirectSum.ext_component R fun i ↦ ?_
    rw [← hp, LinearMap.comp_apply, hx, map_zero, map_zero]
  · rw [← LinearMap.range_eq_top, DirectSum.range_toModule, ← top_le_iff,
      ← iSup_range_eq_top_of_isColimit hc]
    exact iSup_le fun j ↦ le_iSup (fun i ↦ LinearMap.range (c.inj i).hom) j.as

/-- The point of a colimit cofan of modules is the direct sum of the family, through the inclusions
of the cofan. The index type may be in any universe. -/
def directSumEquivOfIsColimit [DecidableEq ι] (hc : IsColimit c) : (⨁ i, X i) ≃ₗ[R] c.pt :=
  .ofBijective _ (bijective_toModule_of_isColimit hc)

/-- On each summand, `TauCeti.ModuleCat.directSumEquivOfIsColimit` is the inclusion of the
cofan. -/
@[simp]
theorem directSumEquivOfIsColimit_lof [DecidableEq ι] (hc : IsColimit c) (i : ι) (x : X i) :
    directSumEquivOfIsColimit hc (DirectSum.lof R ι (fun i ↦ X i) i x) = (c.inj i).hom x := by
  rw [directSumEquivOfIsColimit, LinearEquiv.ofBijective_apply, DirectSum.toModule_lof]

/-- A coproduct of free modules is free. -/
theorem free_of_isColimit_cofan (hc : IsColimit c) [∀ i, Module.Free R (X i)] :
    Module.Free R c.pt := by
  classical
  exact .of_equiv (directSumEquivOfIsColimit hc)

end TauCeti.ModuleCat
