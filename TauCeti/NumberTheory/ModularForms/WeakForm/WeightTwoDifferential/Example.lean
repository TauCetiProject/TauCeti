/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.WeightTwoDifferential.Basic
import TauCeti.NumberTheory.ModularForms.VectorValued.WeakFrame

/-!
# An ordinary level-one pair with nonzero descended differential

The weak form F = E₄E₆/Δ of weight −2 pairs with the modular form G = E₄ of weight 4.
Their product descends to a nonzero meromorphic differential, holomorphic in the interior,
whose residue at the unique modular cusp vanishes.
-/

public noncomputable section

open Complex Filter Matrix Matrix.ProjectiveSpecialLinearGroup ModularForm
  MulAction TauCeti.RiemannSurface Topology UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti.ModularGroup

open _root_.Subgroup.CompactifiedQuotient

private theorem levelOnePair_data :
    let F : ℍ → ℂ := fun τ ↦ E₄ τ * E₆ τ / discriminant τ
    let G := E₄
    let p : ℍ → ℂ := F * ⇑G
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (-2) F ∧ IsWeakForm ⊤ 2 p := by
  let F : ℍ → ℂ := fun τ ↦ E₄ τ * E₆ τ / discriminant τ
  let G := E₄
  let p : ℍ → ℂ := F * ⇑G
  have hF : IsWeakForm ⊤ (-2) F := by
    convert TauCeti.isWeakForm_weakFrameScalar 1 1 1 using 1
    · norm_num
    · funext τ
      simp only [F, TauCeti.weakFrameScalar_apply, pow_one, div_eq_mul_inv]
  have hp : IsWeakForm ⊤ 2 p := by
    convert TauCeti.isWeakForm_weakFrameScalar 2 1 1 using 1
    · norm_num
    · funext τ
      simp only [p, F, G, Pi.mul_apply, TauCeti.weakFrameScalar_apply, pow_two, pow_one,
        div_eq_mul_inv]
      ring
  exact ⟨hF, hp⟩

/-- A weak form of weight −2 and a modular form of weight 4 have a product that descends to a
nonzero meromorphic differential, holomorphic in the interior, with zero residue at infinity. -/
theorem exists_weakFormPair_nonzeroDifferential :
    ∃ (F : ℍ → ℂ) (G : ModularForm 𝒮ℒ 4)
      (ω : OneForm psl2zToPSL2R.range.CompactifiedQuotient),
      IsWeakForm (⊤ : Subgroup SL(2, ℤ)) (-2) F ∧
      (∀ x, ω.MeromorphicAt x) ∧
      (∀ q : orbitRel.Quotient psl2zToPSL2R.range ℍ, ω.HolomorphicAt (ofQuotient q)) ∧
      pullbackCoeff ω = (fun τ ↦ F τ * G τ) ∧
      ω.residue (ofCusp cuspOrbitInfty) = 0 ∧
      ∃ τ, pullbackCoeff ω τ ≠ 0 := by
  classical
  let F : ℍ → ℂ := fun τ ↦ E₄ τ * E₆ τ / discriminant τ
  let G := E₄
  obtain ⟨hF, hp⟩ := levelOnePair_data
  obtain ⟨ω, hω, hhol, hpull, _⟩ := hp.exists_weightTwoDifferential
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp (TauCeti.weakFrameScalar_ne_zero 2 1 1)
  refine ⟨F, G, ω, hF, hω, hhol, hpull, residue_infty_eq_zero ω hhol, τ, ?_⟩
  rw [hpull]
  simpa only [F, G, TauCeti.weakFrameScalar_apply, pow_two, pow_one, div_eq_mul_inv,
    Pi.mul_apply, Pi.zero_apply, mul_assoc, mul_left_comm, mul_comm] using hτ

end TauCeti.ModularGroup
