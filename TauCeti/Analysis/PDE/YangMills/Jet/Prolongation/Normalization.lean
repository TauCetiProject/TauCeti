/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Coordinates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inversion formulas on the regular locus

Use ordinary matrix inverse to write the substitution without choosing a
family of equivalences. This gives a formula defined on ambient parameter
space whose inverse property is only asserted where both blocks are regular.
-/

@[expose] public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Matrix IsStrictlyTriangular

variable {σ α β 𝕜 : Type*} {m : ℕ} {p : σ} {K : Symbol σ α β 𝕜}

/-- The temporal block of a symbol. -/
def timeMatrix (p : σ) (K : Symbol σ α β 𝕜) : Matrix α α 𝕜 :=
  Matrix.of fun a c ↦ K (.inl a) (.inl c) (some p) (some p)

/-- The block of double time derivatives in the evolution equations. -/
def evolutionMatrix (K : Symbol σ α β 𝕜) : Matrix β β 𝕜 :=
  Matrix.of fun b c ↦ K (.inr b) (.inr c) none none

variable [CommRing 𝕜] [Fintype α] [Fintype β]

theorem Blocks.timeMatrix_mulVec (D : Blocks p K) (x : α → 𝕜) :
    timeMatrix p K *ᵥ x = D.time x :=
  funext fun a ↦ (D.time_apply x a).symm

theorem Blocks.evolutionMatrix_mulVec (D : Blocks p K) (x : β → 𝕜) :
    evolutionMatrix K *ᵥ x = D.evolution x :=
  funext fun b ↦ (D.evolution_apply x b).symm

theorem Blocks.timeMatrix_isUnit [DecidableEq α] (D : Blocks p K) : IsUnit (timeMatrix p K) := by
  rw [← mulVec_surjective_iff_isUnit, funext D.timeMatrix_mulVec]
  exact D.time.surjective

theorem Blocks.evolutionMatrix_isUnit [DecidableEq β] (D : Blocks p K) :
    IsUnit (evolutionMatrix K) := by
  rw [← mulVec_surjective_iff_isUnit, funext D.evolutionMatrix_mulVec]
  exact D.evolution.surjective

variable [DecidableEq α] [DecidableEq β]

/-- Apply the inverse matrices to each derivative block. -/
def normalizeRows (p : σ) (K : Symbol σ α β 𝕜) (v : Row σ α β m → 𝕜) :
    Row σ α β m → 𝕜
  | .inl (a, I) => ((timeMatrix p K)⁻¹ *ᵥ fun c ↦ v (.inl (c, I))) a
  | .inr (b, I) => ((evolutionMatrix K)⁻¹ *ᵥ fun c ↦ v (.inr (c, I))) b

private theorem inv_mulVec_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) (T : (ι → 𝕜) ≃ₗ[𝕜] (ι → 𝕜)) (h : IsUnit A)
    (ht : ∀ x, A *ᵥ x = T x) (v : ι → 𝕜) : A⁻¹ *ᵥ v = T.symm v := by
  have he : v = A *ᵥ T.symm v := by rw [ht, LinearEquiv.apply_symm_apply]
  calc
    _ = A⁻¹ *ᵥ A *ᵥ T.symm v := congrArg (A⁻¹ *ᵥ ·) he
    _ = _ := by rw [mulVec_mulVec, nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp h), one_mulVec]

theorem Blocks.normalizeRows_eq (D : Blocks p K) (v : Row σ α β m → 𝕜) :
    normalizeRows p K v = (diagonal D.time D.evolution).symm v := by
  funext i
  rcases i with ⟨a, I⟩ | ⟨b, I⟩
  · exact congrFun (inv_mulVec_symm _ _ D.timeMatrix_isUnit D.timeMatrix_mulVec
      (fun c ↦ v (.inl (c, I)))) a
  exact congrFun (inv_mulVec_symm _ _ D.evolutionMatrix_isUnit D.evolutionMatrix_mulVec
    (fun c ↦ v (.inr (c, I)))) b

variable [Fintype σ] [DecidableEq σ]

/-- Recover the jet by finite substitution. The two matrices may depend on parameters. -/
def solve (p : σ) (K : Symbol σ α β 𝕜) (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) : Slot σ α β (m + 2) → 𝕜 :=
  fill p y (forwardSubstitute (fun z ↦ normalizeRows p K (equations K R (fill p y z)) - z)
    (order (rank p)) (normalizeRows p K v))

theorem Blocks.solve_eq (D : Blocks p K)
    {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
    (hr : IsLowerOrder R) (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    solve p K R y v = (D.coordinates hr).symm (y, v) := by
  simp only [solve, D.normalizeRows_eq, Blocks.coordinates_symm_apply,
    Blocks.leaderChange_symm_apply]
  rfl

end TauCeti.YangMillsJet.Prolongation
