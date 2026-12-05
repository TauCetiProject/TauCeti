/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Filtrations of ideal sheaves by products

Let `I, J₁, …, Jᵣ` be ideal sheaves on a scheme `X`. The descending chain

`I ⊇ I J₁ ⊇ I J₁ J₂ ⊇ ⋯ ⊇ I J₁ ⋯ Jᵣ`

reduces questions about `I` to questions about its successive quotients, which live on the
closed subschemes `V(Jᵢ)`. Each quotient `I ⧸ I J` is the direct image of a module on `V(J)`:
the unit `I ⧸ I J ⟶ ι_* ι^* (I ⧸ I J)` of the pullback-pushforward adjunction along
`ι : V(J) ⟶ X` is an isomorphism
(`AlgebraicGeometry.Scheme.IdealSheafData.isIso_unit_app_cokernel_sheafHomOfLE_mul`), because
the functions of `J` annihilate `I ⧸ I J`.

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), file
`QPainleve/AlgebraicGeometry/IdealSheaf/Quotient.lean`.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}

namespace IdealSheafData

open Scheme.Modules

/-- **The quotient `I ⧸ I J` lives on `V(J)`.** For ideal sheaves `I` and `J`, the cokernel of the
inclusion `I J ⟶ I` is the direct image of its pullback to the closed subscheme `V(J)`: the unit
of the pullback-pushforward adjunction along `V(J) ⟶ X` is an isomorphism at it. -/
theorem isIso_unit_app_cokernel_sheafHomOfLE_mul (I J : X.IdealSheafData) :
    IsIso ((pullbackPushforwardAdjunction J.subschemeι).unit.app
      (cokernel ((I * J).sheafHomOfLE (mul_le_of_le_one_right' (le_top : J ≤ ⊤))))) := by
  let j := (I * J).sheafHomOfLE (mul_le_of_le_one_right' (le_top : J ≤ ⊤))
  let q := cokernel.π j
  -- It suffices that the functions of `J` annihilate the sections of the cokernel.
  refine isIso_unit_app_of_ker_ideal_le_annihilator J.subschemeι _ fun U ↦ ?_
  rw [J.ker_subschemeι]
  intro a ha
  refine Module.mem_annihilator.mpr fun t ↦ ?_
  obtain ⟨s, rfl⟩ := Hom.app_surjective_of_epi_of_isAffineOpen q U.val U.property t
  -- `a • s` is a section of `I J`, hence is killed by the cokernel map.
  obtain ⟨w, hw⟩ := ((I * J).mem_range_sheafHomOfLE_app_iff _ U.val (a • s)).mpr (by
    let b : Γ(X, U.val) := I.sheafι.app U.val s
    have hb : b ∈ I.ideal U := (I.sections_eq_ideal U) ▸ I.sheafι_app_mem U.val s
    have h : (I.sheafι.app U.val (a • s) : Γ(X, U.val)) = a * b :=
      Scheme.Modules.Hom.app_smul I.sheafι (U := U.val) a s
    have hm : a * b ∈ I.ideal U * J.ideal U := mul_comm b a ▸ Ideal.mul_mem_mul hb ha
    rw [h, sections_eq_ideal, ideal_mul, Pi.mul_apply]
    exact hm)
  rw [← q.app_smul, ← hw, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    cokernel.condition, Scheme.Modules.Hom.zero_app]
  exact LinearMap.zero_apply (σ₁₂ := RingHom.id Γ(X, U.val)) w

end IdealSheafData

end AlgebraicGeometry.Scheme
