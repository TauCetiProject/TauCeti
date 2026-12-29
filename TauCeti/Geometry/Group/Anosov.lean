/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Geometry.Group.WordMetric.Basic

/-!
# Anosov representations in singular-value-gap form

Linear growth of the logarithmic gap is independent of the finite generating family.
Transporting generators along a group isomorphism preserves the constants exactly.
-/

@[expose] public section

noncomputable section

namespace TauCeti

variable {𝕜 Γ Δ ι κ : Type*} [RCLike 𝕜] [Group Γ] [Group Δ] {d : ℕ}

/-- Logarithmic gap between consecutive singular values, numbered from one.
The zero padding and the conventions for division and logarithm give zero outside
the range from one to the dimension minus one. -/
def singularValueGap (k : ℕ) (g : GL (Fin d) 𝕜) : ℝ :=
  let σ := (Matrix.toEuclideanLin (g : Matrix (Fin d) (Fin d) 𝕜)).singularValues
  Real.log (σ (k - 1) / σ k)

/-- The singular-value-gap condition for a representation to be k-Anosov.
Usually the generating family is finite and the gap index lies strictly between
zero and the dimension. The inequality also makes sense without these restrictions. -/
def IsKAnosov (S : Group.Generators Γ ι) (k : ℕ) (ρ : Γ →* GL (Fin d) 𝕜) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ γ : Γ, c * S.wordLength γ - C ≤ singularValueGap k (ρ γ)

variable {S : Group.Generators Γ ι} {k : ℕ} {ρ : Γ →* GL (Fin d) 𝕜}

/-- A finite generating family gives a lower bound for every other family,
including infinite ones, with the same additive error and a rescaled slope. -/
theorem IsKAnosov.of_generators [Finite ι] (h : IsKAnosov S k ρ)
    (T : Group.Generators Γ κ) : IsKAnosov T k ρ := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  let m := ⨆ i, T.wordLength (S.val i)
  have hm : 0 < (m + 1 : ℝ) := by positivity
  refine ⟨c / (m + 1), div_pos hc hm, C, hC, fun γ ↦ le_trans (sub_le_sub ?_ le_rfl) (h γ)⟩
  have hb : (T.wordLength γ : ℝ) ≤ (m + 1 : ℝ) * S.wordLength γ := by
    exact_mod_cast (S.wordLength_le_iSup_mul_wordLength T γ).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ m))
  calc
    _ ≤ c / (m + 1) * ((m + 1 : ℝ) * S.wordLength γ) :=
      mul_le_mul_of_nonneg_left hb (div_pos hc hm).le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']

/-- The Anosov condition is independent of the finite generating family. -/
theorem isKAnosov_iff_of_generators [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (T : Group.Generators Γ κ) (k : ℕ)
    (ρ : Γ →* GL (Fin d) 𝕜) : IsKAnosov S k ρ ↔ IsKAnosov T k ρ :=
  ⟨fun h ↦ h.of_generators T, fun h ↦ h.of_generators S⟩

/-- Changing the source group by an isomorphism and transporting generators
preserves the gap bound, even for infinite families. -/
theorem isKAnosov_comp_mulEquiv_iff (S : Group.Generators Γ ι) (e : Γ ≃* Δ)
    (k : ℕ) (ρ : Δ →* GL (Fin d) 𝕜) :
    IsKAnosov S k (ρ.comp e.toMonoidHom) ↔
      IsKAnosov (S.map (e : Γ →* Δ) e.surjective) k ρ := by
  constructor
  · rintro ⟨c, hc, C, hC, h⟩
    refine ⟨c, hc, C, hC, fun δ ↦ ?_⟩
    obtain ⟨γ, rfl⟩ := e.surjective δ
    rw [S.wordLength_map_mulEquiv e γ]
    exact h γ
  · rintro ⟨c, hc, C, hC, h⟩
    refine ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    have hb := h (e γ)
    rw [S.wordLength_map_mulEquiv e γ] at hb
    exact hb

/-- Precomposition by an automorphism preserves the Anosov condition for a fixed
finite generating family. -/
theorem isKAnosov_comp_mulAut_iff [Finite ι] (S : Group.Generators Γ ι) (e : Γ ≃* Γ)
    (k : ℕ) (ρ : Γ →* GL (Fin d) 𝕜) :
    IsKAnosov S k (ρ.comp e.toMonoidHom) ↔ IsKAnosov S k ρ :=
  (isKAnosov_comp_mulEquiv_iff S e k ρ).trans (isKAnosov_iff_of_generators _ S k ρ)

end TauCeti
