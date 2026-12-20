/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.RankinCohenTensorBrackets.Strip

/-!
# Growth of Rankin–Cohen tensor brackets

This file establishes the all-cusp growth, boundedness, and cuspidality endpoints for the bracket.
-/

@[expose] public noncomputable section

open Asymptotics Complex Filter Function Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm TensorProduct Topology

namespace TauCeti.RankinCohen

variable {V W V' W' T : Type*}

/-- The native tensor bracket has exponential growth on bounded real strips at every cusp in each
tensor-basis coordinate. In finite dimension this is independent of the bases, while avoiding the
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
    (g : SL(2, ℤ)) (i : ι) (j : κ) (a d : ℝ) :
    ∃ C : ℝ, (fun τ ↦ (b.tensorProduct c).coord (i, j)
      (slash ((k + l + 2 * n : ℕ) : ℤ) g (bracket k l n F G) τ))
      =O[atImInftyOnStrip a d] fun τ ↦ Real.exp (C * τ.im) := by
  rw [slash_bracket_eq_bracket_slashes k l n g hF.differentiable hG.differentiable]
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  have hLF := L.comp_differentiableOn (slash_differentiableOn k g hF.differentiable)
  have hMG := M.comp_differentiableOn (slash_differentiableOn l g hG.differentiable)
  obtain ⟨C, hC⟩ := scalarBracket_exp_on_strips k l n hLF hMG
    (fun a d ↦ by
      obtain ⟨C, hC⟩ := hF.exists_isBigO_exp g a d
      exact ⟨C, (L.isBigO_comp (slash k g F) _).trans hC.of_norm_left⟩)
    (fun a d ↦ by
      obtain ⟨C, hC⟩ := hG.exists_isBigO_exp g a d
      exact ⟨C, (M.isBigO_comp (slash l g G) _).trans hC.of_norm_left⟩) a d
  refine ⟨C, hC.congr_left fun τ ↦ ?_⟩
  exact (tensorProductBasis_coord_bracket b c i j k l n
    (slash_differentiableOn k g hF.differentiable)
    (slash_differentiableOn l g hG.differentiable) τ).symm

/-- If both inputs are bounded on cusp strips, every tensor-basis coordinate of their bracket is
bounded on cusp strips. No invariant Hermitian form is required. -/
theorem bracket_coord_isBoundedAtImInfty_at_all_cusps
    {Γ : Subgroup SL(2, ℤ)} {ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hF : IsVectorValuedWeakForm Γ (k : ℤ) F ρ)
    (hG : IsVectorValuedWeakForm Γ (l : ℤ) G σ)
    (hBF : ∀ (g : SL(2, ℤ)) (a d : ℝ),
      (slash k g F) =O[atImInftyOnStrip a d] (1 : ℍ → ℝ))
    (hBG : ∀ (g : SL(2, ℤ)) (a d : ℝ),
      (slash l g G) =O[atImInftyOnStrip a d] (1 : ℍ → ℝ))
    (g : SL(2, ℤ)) (i : ι) (j : κ) (a d : ℝ) :
    (fun τ ↦ (b.tensorProduct c).coord (i, j)
      (slash ((k + l + 2 * n : ℕ) : ℤ) g (bracket k l n F G) τ))
      =O[atImInftyOnStrip a d] (1 : ℍ → ℝ) := by
  rw [slash_bracket_eq_bracket_slashes k l n g hF.differentiable hG.differentiable]
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  have hC := scalarBracket_bounded_on_strips k l n
    (L.comp_differentiableOn (slash_differentiableOn k g hF.differentiable))
    (M.comp_differentiableOn (slash_differentiableOn l g hG.differentiable))
    (fun a d ↦ (L.isBigO_comp (slash k g F) _).trans (hBF g a d))
    (fun a d ↦ (M.isBigO_comp (slash l g G) _).trans (hBG g a d)) a d
  refine hC.congr_left fun τ ↦ ?_
  exact (tensorProductBasis_coord_bracket b c i j k l n
    (slash_differentiableOn k g hF.differentiable)
    (slash_differentiableOn l g hG.differentiable) τ).symm

/-- If both inputs are bounded on cusp strips and either input vanishes there, every tensor-basis
coordinate of their bracket vanishes on cusp strips. -/
theorem bracket_coord_isZeroAtImInfty_at_all_cusps
    {Γ : Subgroup SL(2, ℤ)} {ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (k l n : ℕ) {F : ℍ → V} {G : ℍ → W}
    {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hF : IsVectorValuedWeakForm Γ (k : ℤ) F ρ)
    (hG : IsVectorValuedWeakForm Γ (l : ℤ) G σ)
    (hzero : ((∀ (g : SL(2, ℤ)) (a d : ℝ),
      (slash k g F) =o[atImInftyOnStrip a d] (1 : ℍ → ℝ)) ∧
      (∀ (g : SL(2, ℤ)) (a d : ℝ),
      (slash l g G) =O[atImInftyOnStrip a d] (1 : ℍ → ℝ))) ∨
      ((∀ (g : SL(2, ℤ)) (a d : ℝ),
      (slash k g F) =O[atImInftyOnStrip a d] (1 : ℍ → ℝ)) ∧
      (∀ (g : SL(2, ℤ)) (a d : ℝ),
      (slash l g G) =o[atImInftyOnStrip a d] (1 : ℍ → ℝ))))
    (g : SL(2, ℤ)) (i : ι) (j : κ) (a d : ℝ) :
    (fun τ ↦ (b.tensorProduct c).coord (i, j)
      (slash ((k + l + 2 * n : ℕ) : ℤ) g (bracket k l n F G) τ))
      =o[atImInftyOnStrip a d] (1 : ℍ → ℝ) := by
  rw [slash_bracket_eq_bracket_slashes k l n g hF.differentiable hG.differentiable]
  let L : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (b.coord i)
  let M : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (c.coord j)
  have hBF : ∀ a d : ℝ, (slash k g F) =O[atImInftyOnStrip a d] (1 : ℍ → ℝ) :=
    hzero.elim (fun h a d ↦ (h.1 g a d).isBigO) (fun h a d ↦ h.1 g a d)
  have hBG : ∀ a d : ℝ, (slash l g G) =O[atImInftyOnStrip a d] (1 : ℍ → ℝ) :=
    hzero.elim (fun h a d ↦ h.2 g a d) (fun h a d ↦ (h.2 g a d).isBigO)
  have hZ : (∀ a d : ℝ, (fun τ ↦ L (slash k g F τ))
      =o[atImInftyOnStrip a d] (1 : ℍ → ℝ)) ∨
      (∀ a d : ℝ, (fun τ ↦ M (slash l g G τ))
      =o[atImInftyOnStrip a d] (1 : ℍ → ℝ)) :=
    hzero.imp (fun h a d ↦ (L.isBigO_comp _ _).trans_isLittleO (h.1 g a d))
      (fun h a d ↦ (M.isBigO_comp _ _).trans_isLittleO (h.2 g a d))
  have hC := scalarBracket_zero_on_strips k l n
    (L.comp_differentiableOn (slash_differentiableOn k g hF.differentiable))
    (M.comp_differentiableOn (slash_differentiableOn l g hG.differentiable))
    (fun a d ↦ (L.isBigO_comp (slash k g F) _).trans (hBF a d))
    (fun a d ↦ (M.isBigO_comp (slash l g G) _).trans (hBG a d)) hZ a d
  refine hC.congr_left fun τ ↦ ?_
  exact (tensorProductBasis_coord_bracket b c i j k l n
    (slash_differentiableOn k g hF.differentiable)
    (slash_differentiableOn l g hG.differentiable) τ).symm

end TauCeti.RankinCohen
