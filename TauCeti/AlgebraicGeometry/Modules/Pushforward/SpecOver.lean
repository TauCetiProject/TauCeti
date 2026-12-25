/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Pushforward of modules to an affine base

Let `q : X ⟶ Spec R` be a morphism of schemes and `N` an `𝒪_X`-module. Over an open `U` of
`Spec R`, the sections of `q_* N` are the sections of `N` over `q ⁻¹ᵁ U`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.smul_pushforward`: the action of `R` on these sections is the
  action of `Γ(X, q ⁻¹ᵁ U)` restricted along the algebra map given by
  `AlgebraicGeometry.Scheme.Hom.sectionsAlgebra`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

/-- On sections of `q_* N` over `U`, the ring `R` acts through `q.sectionsAlgebra (q ⁻¹ᵁ U)`. -/
lemma smul_pushforward {R : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec R)
    (N : X.Modules) {U : (Spec R).Opens} (r : R) (x : Γ((Modules.pushforward q).obj N, U)) :
    letI := q.sectionsAlgebra (q ⁻¹ᵁ U)
    r • x = (algebraMap R Γ(X, q ⁻¹ᵁ U) r • show Γ(N, q ⁻¹ᵁ U) from x : Γ(N, q ⁻¹ᵁ U)) := by
  rw [Scheme.Modules.smul_Spec_def, TauCeti.AlgebraicGeometry.pushforward_obj_smul]
  rw [algebraMap_sections, ← q.map_appLE (U := U) le_rfl U.leTop.op, q.appLE_eq_app]
  rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply]

end AlgebraicGeometry.Scheme.Hom
