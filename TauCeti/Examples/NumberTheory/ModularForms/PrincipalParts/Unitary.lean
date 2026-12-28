/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.PrincipalParts.Unitary

/-!
# Principal parts for the trivial representation in weight zero

For the trivial representation of `SL₂(ℤ)` on `ℂ^ι` in weight zero, constants are weak forms.

* The principal part in the gauge `0`, which contains the constant term, is injective.
* The weak forms without negative coefficients in the gauge `0` form a space of dimension `card ι`,
  so the bound `finrank_gaugeHolomorphicForms_le` is attained.
* The principal part in the gauge `-1` is not injective if `ι` is nonempty: it does not contain the
  constant term. So the hypothesis `-1 < η_j` of `gaugePrincipalMap_injective` cannot be weakened
  to `-1 ≤ η_j`.
-/

open UpperHalfPlane Matrix Module
open scoped ComplexOrder Matrix MatrixGroups

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

example : Function.Injective
    (gaugePrincipalMap 0 (1 : SL(2, ℤ) →* GL ι ℂ) 0 isExponent_one_zero) :=
  gaugePrincipalMap_injective le_rfl _ Matrix.PosDef.one (by simp) (by simp)

example : finrank ℂ (gaugeHolomorphicForms 0 (1 : SL(2, ℤ) →* GL ι ℂ) 0 isExponent_one_zero) =
    Fintype.card ι := by
  have hinv (γ : SL(2, ℤ)) : ((1 : SL(2, ℤ) →* GL ι ℂ) γ : Matrix ι ι ℂ)ᴴ * 1 *
      ((1 : SL(2, ℤ) →* GL ι ℂ) γ : Matrix ι ι ℂ) = 1 := by simp
  have := finiteDimensional_gaugeHolomorphicForms (k := 0) le_rfl
    (isExponent_one_zero (ι := ι)) Matrix.PosDef.one hinv
  have hle := finrank_gaugeHolomorphicForms_le (k := 0) le_rfl
    (isExponent_one_zero (ι := ι)) Matrix.PosDef.one hinv
  refine le_antisymm (by simpa using hle) ?_
  -- The constants form a subspace of dimension `card ι`.
  let c : (ι → ℂ) →ₗ[ℂ]
      gaugeHolomorphicForms 0 (1 : SL(2, ℤ) →* GL ι ℂ) 0 isExponent_one_zero :=
    { toFun := fun v ↦ ⟨fun _ ↦ v, (mem_gaugeHolomorphicForms_iff _).2
        ⟨isVectorWeakForm_const (by simp), fun j n hn ↦ by
          simp [TauCeti.UpperHalfPlane.gaugeCoeff_zero_const, hn.ne]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hc : Function.Injective c := fun v w h ↦ congrFun (congrArg Subtype.val h) .I
  simpa using LinearMap.finrank_le_finrank_of_injective hc

example [Nonempty ι] : ∃ h : IsExponent (1 : SL(2, ℤ) →* GL ι ℂ) (-1),
    ¬ Function.Injective (gaugePrincipalMap 0 (1 : SL(2, ℤ) →* GL ι ℂ) (-1) h) := by
  have h : IsExponent (1 : SL(2, ℤ) →* GL ι ℂ) (-1) := by
    convert isExponent_one_zero.add_intCast (-1 : ι → ℤ)
    ext
    simp
  refine ⟨h, fun hinj ↦ ?_⟩
  have hv : (fun _ : ℍ ↦ (1 : ι → ℂ)) ∈ vectorWeakForms 0 (1 : SL(2, ℤ) →* GL ι ℂ) :=
    mem_vectorWeakForms_iff.2 (isVectorWeakForm_const (by simp))
  have h0 : (⟨_, hv⟩ : vectorWeakForms 0 (1 : SL(2, ℤ) →* GL ι ℂ)) = 0 :=
    hinj (by rw [map_zero, coe_gaugePrincipalMap]; exact gaugePrincipalPart_neg_one_const 1)
  exact one_ne_zero (congrFun (congrArg Subtype.val h0) .I)

end TauCeti.PrincipalPartsOfVectorValuedModularForms
