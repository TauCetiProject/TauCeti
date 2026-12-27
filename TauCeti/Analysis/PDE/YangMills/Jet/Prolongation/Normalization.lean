/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Coordinates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Inversion formulas on the regular locus

Use ordinary matrix inverse to write the substitution without choosing a
family of equivalences. This gives a formula defined on ambient parameter
space whose inverse property is only asserted where both blocks are regular.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Matrix DependsOnLowerRanks

variable {σ α β 𝕜 : Type*} {m : ℕ} {p : σ} {K : Symbol σ α β 𝕜}

/-- The temporal block of a symbol. -/
def timeMatrix (p : σ) (K : Symbol σ α β 𝕜) : Matrix α α 𝕜 :=
  Matrix.of fun a c ↦ K (.inl a) (.inl c) (some p) (some p)

/-- The block of double time derivatives in the evolution equations. -/
def evolutionMatrix (K : Symbol σ α β 𝕜) : Matrix β β 𝕜 :=
  Matrix.of fun b c ↦ K (.inr b) (.inr c) none none

@[simp] theorem timeMatrix_apply (p : σ) (K : Symbol σ α β 𝕜) (a c : α) :
    timeMatrix p K a c = K (.inl a) (.inl c) (some p) (some p) := (rfl)

@[simp] theorem evolutionMatrix_apply (K : Symbol σ α β 𝕜) (b c : β) :
    evolutionMatrix K b c = K (.inr b) (.inr c) none none := (rfl)

/-- Construct block data directly from nonsingularity and cancellation. -/
def Blocks.ofMatrices [CommRing 𝕜] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {p : σ} {K : Symbol σ α β 𝕜} (ha : IsUnit (timeMatrix p K))
    (hb : IsUnit (evolutionMatrix K)) (hc : ∀ a b, K (.inl a) (.inr b) none none = 0) :
    Blocks p K where
  time := (timeMatrix p K).toLinearEquiv' ha.nonempty_invertible.some
  evolution := (evolutionMatrix K).toLinearEquiv' hb.nonempty_invertible.some
  cancel := hc
  time_apply x a := by
    have h := Matrix.toLinearEquiv'_apply (timeMatrix p K) ha.nonempty_invertible.some
    simpa only [mulVecLin_apply, mulVec, dotProduct, timeMatrix_apply] using!
      congrFun (LinearMap.congr_fun h x) a
  evolution_apply x b := by
    have h := Matrix.toLinearEquiv'_apply (evolutionMatrix K) hb.nonempty_invertible.some
    simpa only [mulVecLin_apply, mulVec, dotProduct, evolutionMatrix_apply] using!
      congrFun (LinearMap.congr_fun h x) b

variable [Fintype α] [Fintype β]

section Semiring

variable [Semiring 𝕜]

/-- The time matrix realizes the prescribed temporal action over any semiring. -/
theorem Blocks.timeMatrix_mulVec (D : Blocks p K) (x : α → 𝕜) :
    timeMatrix p K *ᵥ x = D.time x :=
  funext fun a ↦ (D.time_apply x a).symm

/-- The evolution matrix realizes the prescribed evolution action over any semiring. -/
theorem Blocks.evolutionMatrix_mulVec (D : Blocks p K) (x : β → 𝕜) :
    evolutionMatrix K *ᵥ x = D.evolution x :=
  funext fun b ↦ (D.evolution_apply x b).symm

end Semiring

variable [CommRing 𝕜]

/-- A temporal block equivalence forces the corresponding matrix to be invertible. -/
theorem Blocks.timeMatrix_isUnit [DecidableEq α] (D : Blocks p K) : IsUnit (timeMatrix p K) := by
  rw [← mulVec_surjective_iff_isUnit, funext D.timeMatrix_mulVec]
  exact D.time.surjective

/-- An evolution block equivalence forces its matrix to be invertible. -/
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

theorem normalizeRows_inl (v : Row σ α β m → 𝕜) (a : α) (I : Multi σ m) :
    normalizeRows p K v (.inl (a, I)) =
      ((timeMatrix p K)⁻¹ *ᵥ fun c ↦ v (.inl (c, I))) a := (rfl)

theorem normalizeRows_inr (v : Row σ α β m → 𝕜) (b : β) (I : Multi (Option σ) m) :
    normalizeRows p K v (.inr (b, I)) =
      ((evolutionMatrix K)⁻¹ *ᵥ fun c ↦ v (.inr (c, I))) b := (rfl)

/-- On the regular locus the inverse matrices implement the inverse diagonal map. -/
theorem Blocks.normalizeRows_eq (D : Blocks p K) (v : Row σ α β m → 𝕜) :
    normalizeRows p K v = (diagonal D.time D.evolution).symm v := by
  rw [diagonal_symm_apply]
  funext i
  rcases i with ⟨a, I⟩ | ⟨b, I⟩
  · let := D.timeMatrix_isUnit.nonempty_invertible.some
    rw [normalizeRows_inl, mix_inl]
    refine congrFun ?_ a
    exact Matrix.inv_mulVec_eq_vec (by rw [D.timeMatrix_mulVec, LinearEquiv.apply_symm_apply])
  let := D.evolutionMatrix_isUnit.nonempty_invertible.some
  rw [normalizeRows_inr, mix_inr]
  refine congrFun ?_ b
  exact Matrix.inv_mulVec_eq_vec (by rw [D.evolutionMatrix_mulVec, LinearEquiv.apply_symm_apply])

variable [Fintype σ] [DecidableEq σ]

/-- Recover the jet by finite substitution. The two matrices may depend on parameters. -/
def solve (p : σ) (K : Symbol σ α β 𝕜) (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) : Slot σ α β (m + 2) → 𝕜 :=
  fill p y (forwardSubstitute (fun z ↦ normalizeRows p K (equations K R (fill p y z)) - z)
    (order (rank p)) (normalizeRows p K v))

theorem solve_eq_fill (p : σ) (K : Symbol σ α β 𝕜)
    (R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜)
    (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    solve p K R y v =
      fill p y (forwardSubstitute (fun z ↦ normalizeRows p K (equations K R (fill p y z)) - z)
        (order (rank p)) (normalizeRows p K v)) := (rfl)

/-- The finite substitution formula computes the inverse chart on the regular locus. -/
theorem Blocks.solve_eq (D : Blocks p K)
    {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜}
    (hr : IsLowerOrder R) (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    solve p K R y v = (D.coordinates hr).symm (y, v) := by
  have h : D.correction y R = fun z ↦
      normalizeRows p K (equations K R (fill p y z)) - z := by
    funext z
    rw [Blocks.correction_apply, D.normalizeRows_eq]
  rw [solve_eq_fill, Blocks.coordinates_symm_apply, Blocks.leaderChange_symm_apply, h,
    D.normalizeRows_eq v]

end TauCeti.YangMillsJet.Prolongation
