/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic

/-!
# Adding natural shifts of graded modules

In a composition with internal degrees `p` and `q`, the target is shifted first
by `q` and then by `p`. This comparison uses the natural sum `p + q` in that order.
-/

public section

namespace TauCeti.GradedModuleCat

open CategoryTheory

universe v

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

/-- Identify shifts first by `q` and then by `p` with the single shift by `p + q`. -/
noncomputable def totalShift (M : GradedModuleCat.{v} 𝒜) (p q : ℕ) :
    (M.shiftObj q).shiftObj p ≅ M.shiftObj (p + q : ℕ) :=
  ((shiftFunctorAddIso 𝒜 q p).app M) ≪≫
    eqToIso (congrArg M.shiftObj (by omega : (q : ℤ) + p = ↑(p + q)))

/-- Combining the two shifts preserves the underlying vectors. -/
@[simp↓] theorem totalShift_apply (M : GradedModuleCat.{v} 𝒜) (p q : ℕ) (x : M) :
    (totalShift M p q).hom.hom x = x := by
  simp only [totalShift, Iso.trans_hom, Iso.app_hom, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, eqToIso.hom, hom_shiftFunctorAddIso_hom_app, LinearMap.id_apply]
  exact LinearMap.congr_fun
    (hom_eqToHom_shiftObj 𝒜 M (by omega : (q : ℤ) + p = ↑(p + q))) x

end TauCeti.GradedModuleCat
