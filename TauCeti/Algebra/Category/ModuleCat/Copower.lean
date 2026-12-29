/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Finitely generated summands of module copowers

The inclusion of a finitely generated module into a direct sum of copies of a module
has image supported on finitely many copies. If the inclusion splits, the finitely generated
module is therefore a summand of a finite direct sum of those copies.
-/

public section

open CategoryTheory CategoryTheory.Limits ModuleCat TauCeti

universe u v w

/-- A finitely generated left module that is a retract of a coproduct of copies of `M`
lies in the additive closure of `M`. -/
theorem CategoryTheory.Retract.additiveClosure_of_finite {R : Type u} [Ring R]
    {M X : ModuleCat.{max v w} R} [Module.Finite R X] {ι : Type v}
    (h : Retract X (∐ fun _ : ι ↦ M)) : additiveClosure M X := by
  classical
  let e : (∐ fun _ : ι ↦ M) ≅ ModuleCat.of R (ι →₀ M) :=
    ModuleCat.coprodIsoDirectSum (fun _ : ι ↦ M) ≪≫
      (finsuppLEquivDirectSum R M ι).symm.toModuleIso
  let h' := h.trans e.retract
  obtain ⟨s, hs⟩ := h'.i.hom.exists_finset_support_subset
  let p := Finsupp.supported M R (s : Set ι)
  let i : X ⟶ ModuleCat.of R p :=
    ofHom (LinearMap.codRestrict p h'.i.hom fun x ↦ (Finsupp.mem_supported R _).2 (hs x))
  have hi : i ≫ ofHom p.subtype = h'.i :=
    ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict _ _ _)
  let hFinite : Retract X (ModuleCat.of R p) :=
    ⟨i, ofHom p.subtype ≫ h'.r, by rw [← Category.assoc, hi, h'.retract]⟩
  let e' : ModuleCat.of R p ≅ ModuleCat.of R (s → M) :=
    ((Finsupp.supportedEquivFinsupp (R := R) (s : Set ι)).trans
      (Finsupp.linearEquivFunOnFinite R M s)).toModuleIso
  exact (additiveClosure M).prop_of_retract (hFinite.trans e'.retract)
    ((additiveClosure M).prop_of_isLimit_fan
      (ModuleCat.productConeIsLimit (fun _ : s ↦ M)) (fun _ ↦ additiveClosure_self M))
