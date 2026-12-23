/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Action
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-!
# Checks for exact pairings under monoidal functors

The identity functor sends an exact pairing to itself. For vector spaces the coefficient of the
coevaluation and the braided evaluation is the dimension, which is `2` for `ℚ²`. If `Γ` acts on `X`
by a character `χ`, then the coefficient at `(γ₁, γ₂)` is `χ (γ₁ * γ₂⁻¹) • (a ≫ b)`, the value on
the diagonal scaled by `χ (γ₁ * γ₂⁻¹)`. So in general it is not constant: it is invariant under the
diagonal of `Γ × Γ` only.
-/

open CategoryTheory MonoidalCategory

section Identity

variable {C : Type*} [Category* C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]

-- The identity functor sends a pairing to itself, with no exchange of `X` and `Y`.
example : @ExactPairing.coevaluation C _ _ _ _ ((𝟭 C).mapExactPairing X Y) = η_ X Y := by
  rw [Functor.mapExactPairing_coevaluation]
  simp

example : @ExactPairing.evaluation C _ _ _ _ ((𝟭 C).mapExactPairing X Y) = ε_ X Y := by
  rw [Functor.mapExactPairing_evaluation]
  simp

end Identity

section Dimension

open Module TauCeti

-- For a finite-dimensional vector space, the coevaluation followed by the braided evaluation is
-- multiplication by the dimension.
example {K : Type*} [Field K] (V : FGModuleCat K) :
    η_ V Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ = (finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat K)) := by
  rw [← FGModuleCat.quantumDim_eq_smul, ← trace_id, trace_eq_braiding, id_whiskerRight,
    Category.id_comp]

-- For `ℚ²` it is multiplication by `2`.
example : η_ (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.of ℚ (Fin 2 → ℚ))ᘁ ≫ (β_ _ _).hom ≫
    ε_ (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.of ℚ (Fin 2 → ℚ))ᘁ =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat ℚ)) := by
  rw [← Category.id_comp (β_ _ _).hom, ← id_whiskerRight, Category.assoc, ← trace_eq_braiding,
    trace_id, FGModuleCat.quantumDim_eq_smul]
  simp

end Dimension

section Character

variable {V : Type*} [Category* V] [MonoidalCategory V] [Preadditive V] {K : Type*} [Field K]
  [Linear K V] [MonoidalPreadditive V] [MonoidalLinear K V] {Γ : Type*} [Group Γ] (χ : Γ →* Kˣ)
  {X Y : Action V Γ} (a : 𝟙_ (Action V Γ) ⟶ X ⊗ Y) (b : X ⊗ Y ⟶ 𝟙_ (Action V Γ))

-- If `Γ` acts on `X` by a character `χ`, then the coefficient at `(γ₁, γ₂)` is
-- `χ (γ₁ * γ₂⁻¹) • (a ≫ b)`, the value on the diagonal scaled by `χ (γ₁ * γ₂⁻¹)`. No condition on
-- the action on `Y` is needed.
example (hX : ∀ γ, (X.ρ γ).asHom = (χ γ : K) • 𝟙 X.V) (γ₁ γ₂ : Γ) :
    (𝟭 (Action V Γ)).twoLegCoefficient a b γ₁ γ₂ = (χ (γ₁ * γ₂⁻¹) : K) • (a ≫ b).hom := by
  rw [Functor.twoLegCoefficient_eq_mul_inv, Functor.twoLegCoefficient_def]
  simp [hX, smul_smul]

end Character
