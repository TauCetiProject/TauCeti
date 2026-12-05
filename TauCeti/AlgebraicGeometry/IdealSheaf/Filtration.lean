/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Filtrations of ideal sheaves by products

Let `I, J₁, …, Jᵣ` be ideal sheaves on a scheme `X`. The descending chain

`I ⊇ I J₁ ⊇ I J₁ J₂ ⊇ ⋯ ⊇ I J₁ ⋯ Jᵣ`

reduces questions about `I` to questions about its successive quotients, which live on the
closed subschemes `V(Jᵢ)`. This file supplies the two facts that make this work.

* Each quotient `I ⧸ I J` is the direct image of a module on `V(J)`: the unit
  `I ⧸ I J ⟶ ι_* ι^* (I ⧸ I J)` of the pullback-pushforward adjunction along
  `ι : V(J) ⟶ X` is an isomorphism
  (`AlgebraicGeometry.Scheme.IdealSheafData.isIso_unit_app_cokernel_sheafHomOfLE_mul`), because
  the functions of `J` annihilate `I ⧸ I J`.
* The chain reaches zero when the `V(Jᵢ)` cover a Noetherian scheme. The nilradical of a
  Noetherian scheme is nilpotent (`AlgebraicGeometry.Scheme.isNilpotent_nilradical`), so an
  ideal sheaf vanishing at every point is nilpotent
  (`AlgebraicGeometry.Scheme.IdealSheafData.isNilpotent_of_support_eq_top`); this applies to the
  product `J₁ ⋯ Jᵣ` when `X = V(J₁) ∪ ⋯ ∪ V(Jᵣ)`.

On a locally Noetherian scheme every ideal sheaf is moreover of finite type
(`AlgebraicGeometry.Scheme.IdealSheafData.isFiniteType_sheaf`), so the quotients are coherent.

This development is adapted from the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), files
`QPainleve/AlgebraicGeometry/IdealSheaf/Nilpotence.lean` and
`QPainleve/AlgebraicGeometry/IdealSheaf/Quotient.lean`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Proposition 7.15: the
  nilradical of a Noetherian ring is nilpotent.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}

section Nilpotent

variable [IsNoetherian X]

/-- **The nilradical of a Noetherian scheme is nilpotent.** -/
theorem isNilpotent_nilradical : IsNilpotent X.nilradical := by
  classical
  -- A finite affine cover of the quasi-compact `X`.
  obtain ⟨s, hs⟩ := ((Opens.isCompactElement_iff _).mpr (by simpa using isCompact_univ) :
      IsCompactElement (⊤ : X.Opens)).exists_finset_of_le_iSup (fun U : X.affineOpens ↦ U.val)
    (by rw [iSup_affineOpens_eq_top X])
  have hs' : (⨆ U : s, (U.val : X.affineOpens).val) = ⊤ := by
    rw [iSup_subtype]
    exact top_unique hs
  -- On each affine open of the cover the nilradical of the Noetherian ring of sections is
  -- nilpotent.
  have hnil (U : s) : ∃ n : ℕ, (X.nilradical.ideal U.val) ^ n = ⊥ := by
    have := IsLocallyNoetherian.component_noetherian (X := X) U.val
    obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical Γ(X, U.val)
    -- The ideal of the nilradical over `U` is the radical of the zero ideal of `Γ(X, U)`.
    exact ⟨n, (congrArg (· ^ n) (IdealSheafData.radical_ideal ⊥ U.val)).trans hn⟩
  choose n hn using hnil
  refine ⟨Finset.univ.sup n, IdealSheafData.ext_of_iSup_eq_top (fun U : s ↦ U.val) hs' fun U ↦ ?_⟩
  rw [← bot_eq_zero, IdealSheafData.ideal_bot, IdealSheafData.ideal_pow, Pi.pow_apply]
  have hone : X.nilradical.ideal U.val ≤ 1 := by rw [Ideal.one_eq_top]; exact le_top
  exact le_bot_iff.mp ((pow_le_pow_right_of_le_one' hone
    (Finset.le_sup (f := n) (Finset.mem_univ U))).trans_eq (hn U))

/-- **Ideal sheaves vanishing everywhere are nilpotent.** On a Noetherian scheme, an ideal sheaf
whose vanishing locus is the whole scheme is nilpotent. -/
theorem IdealSheafData.isNilpotent_of_support_eq_top (I : X.IdealSheafData) (hI : I.support = ⊤) :
    IsNilpotent I := by
  have hle : I ≤ X.nilradical := by
    rw [← vanishingIdeal_top, ← hI]
    exact I.le_radical.trans_eq vanishingIdeal_support.symm
  obtain ⟨n, hn⟩ := isNilpotent_nilradical (X := X)
  exact ⟨n, le_bot_iff.mp ((pow_le_pow_left' hle n).trans_eq hn)⟩

end Nilpotent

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
  rfl

end IdealSheafData

end AlgebraicGeometry.Scheme
