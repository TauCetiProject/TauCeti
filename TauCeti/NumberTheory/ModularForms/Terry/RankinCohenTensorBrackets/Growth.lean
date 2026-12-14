/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.RankinCohenTensorBrackets.Algebra

/-!
# Growth of Rankin–Cohen tensor brackets

This file establishes the all-cusp growth, boundedness, and cuspidality endpoints for the bracket.
-/

@[expose] public noncomputable section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm TensorProduct Topology

namespace TauCeti.RankinCohen

variable {V W V' W' T : Type*}

/-- The native tensor bracket has exponential growth at every cusp in every tensor-basis
coordinate.  In finite dimension this is independent of the chosen bases, while avoiding the
introduction of a noncanonical norm on Mathlib's algebraic tensor product. -/
theorem bracket_coord_exists_isBigO_exp_at_all_cusps
    {Γ : Subgroup SL(2, ℤ)} {ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hF : IsVectorValuedWeakForm Γ (k : ℤ) F ρ)
    (hG : IsVectorValuedWeakForm Γ (l : ℤ) G σ)
    (g : SL(2, ℤ)) (i : ι) (j : κ) :
    ∃ C : ℝ, (fun τ ↦ (b.tensorProduct c).coord (i, j)
      (slash ((k + l + 2 * n : ℕ) : ℤ) g (bracket k l n F G) τ))
      =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have hk : 0 < k := by exact_mod_cast hF.weight_pos
  have hl : 0 < l := by exact_mod_cast hG.weight_pos
  rw [slash_bracket_eq_bracket_slashes k l n hk hl g hF.differentiable hG.differentiable]
  obtain ⟨CF, hCF⟩ := hF.exists_isBigO_exp g
  obtain ⟨CG, hCG⟩ := hG.exists_isBigO_exp g
  exact tensorProductBasis_coord_bracket_exists_isBigO_exp b c i j k l n
    (slash_differentiableOn k g hF.differentiable)
    (slash_differentiableOn l g hG.differentiable) hCF hCG

/-- If both inputs are bounded at every cusp, every tensor-basis coordinate of their bracket is
bounded at every cusp.  This stronger statement does not require an invariant Hermitian form. -/
theorem bracket_coord_isBoundedAtImInfty_at_all_cusps
    {Γ : Subgroup SL(2, ℤ)} {ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hF : IsVectorValuedWeakForm Γ (k : ℤ) F ρ)
    (hG : IsVectorValuedWeakForm Γ (l : ℤ) G σ)
    (hBF : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (slash k g F))
    (hBG : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (slash l g G))
    (g : SL(2, ℤ)) (i : ι) (j : κ) :
    IsBoundedAtImInfty (fun τ ↦ (b.tensorProduct c).coord (i, j)
      (slash ((k + l + 2 * n : ℕ) : ℤ) g (bracket k l n F G) τ)) := by
  have hk : 0 < k := by exact_mod_cast hF.weight_pos
  have hl : 0 < l := by exact_mod_cast hG.weight_pos
  rw [slash_bracket_eq_bracket_slashes k l n hk hl g hF.differentiable hG.differentiable]
  exact tensorProductBasis_coord_bracket_isBoundedAtImInfty b c i j k l n
    (slash_differentiableOn k g hF.differentiable)
    (slash_differentiableOn l g hG.differentiable) (hBF g) (hBG g)

/-- If both inputs are bounded at every cusp and either input is cuspidal at every cusp, every
tensor-basis coordinate of the bracket vanishes at every cusp. -/
theorem bracket_coord_isZeroAtImInfty_at_all_cusps
    {Γ : Subgroup SL(2, ℤ)} {ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hF : IsVectorValuedWeakForm Γ (k : ℤ) F ρ)
    (hG : IsVectorValuedWeakForm Γ (l : ℤ) G σ)
    (hBF : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (slash k g F))
    (hBG : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (slash l g G))
    (hzero : (∀ g : SL(2, ℤ), IsZeroAtImInfty (slash k g F)) ∨
      (∀ g : SL(2, ℤ), IsZeroAtImInfty (slash l g G)))
    (g : SL(2, ℤ)) (i : ι) (j : κ) :
    IsZeroAtImInfty (fun τ ↦ (b.tensorProduct c).coord (i, j)
      (slash ((k + l + 2 * n : ℕ) : ℤ) g (bracket k l n F G) τ)) := by
  have hk : 0 < k := by exact_mod_cast hF.weight_pos
  have hl : 0 < l := by exact_mod_cast hG.weight_pos
  rw [slash_bracket_eq_bracket_slashes k l n hk hl g hF.differentiable hG.differentiable]
  exact tensorProductBasis_coord_bracket_isZeroAtImInfty b c i j k l n
    (slash_differentiableOn k g hF.differentiable)
    (slash_differentiableOn l g hG.differentiable) (hBF g) (hBG g)
    (hzero.imp (· g) (· g))

end TauCeti.RankinCohen
