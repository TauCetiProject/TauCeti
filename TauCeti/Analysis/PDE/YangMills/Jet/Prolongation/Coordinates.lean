/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Principal

/-!
# Independent equations as coordinates

Keep the complementary slots and replace the leaders by the actual equations.
The inverse first solves each diagonal block, then performs exactly one scalar
substitution per independent equation in nondecreasing rank. The data all live
at the given finite stage.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open DependsOnLowerRanks

namespace Blocks

variable {σ α β 𝕜 : Type*} {m : ℕ} [Ring 𝕜] [Fintype σ] [Fintype α] [Fintype β]
  [DecidableEq σ] [DecidableEq α] [DecidableEq β]
  {p : σ} {K : Symbol σ α β 𝕜} (D : Blocks p K)
  {R : (Slot σ α β (m + 2) → 𝕜) → Row σ α β m → 𝕜} (hr : IsLowerOrder R)

/-- Replace the leaders at fixed free coordinates by the unnormalized equations. -/
def leaderChange (y : Free p α β m → 𝕜) : (Row σ α β m → 𝕜) ≃ (Row σ α β m → 𝕜) :=
  (D.triangular y hr).equivAddCorrection.trans (diagonal D.time D.evolution).toEquiv

/-- At fixed free coordinates the forward map returns the original equation values. -/
theorem leaderChange_apply (y : Free p α β m → 𝕜) (z : Row σ α β m → 𝕜) :
    D.leaderChange hr y z = equations K R (fill p y z) := by
  simp only [leaderChange, Equiv.trans_apply, equivAddCorrection_apply, correction_apply,
    LinearEquiv.coe_toEquiv, add_sub_cancel, LinearEquiv.apply_symm_apply]

/-- A prescription of the equations determines each leader by a finite substitution. -/
theorem leaderChange_symm_apply (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    (D.leaderChange hr y).symm v =
      forwardSubstitute (D.correction y R) (order (rank p))
        ((diagonal D.time D.evolution).symm v) := by
  exact (D.triangular y hr).equivAddCorrection_symm_apply ((diagonal D.time D.evolution).symm v)

/-- Inverting the equations of a given jet recovers its actual leading entries. -/
theorem recover_leaders (x : Slot σ α β (m + 2) → 𝕜) :
    (D.leaderChange hr fun s ↦ x s.val).symm (equations K R x) =
      fun i ↦ x (leader p i) := by
  rw [Equiv.symm_apply_eq, leaderChange_apply, fill_restrict]

/-- The actual coordinate change, leaving the free slots fixed. -/
def coordinates : (Slot σ α β (m + 2) → 𝕜) ≃ (Free p α β m → 𝕜) × (Row σ α β m → 𝕜) where
  toFun x := (fun s ↦ x s.val, equations K R x)
  invFun a := fill p a.1 ((D.leaderChange hr a.1).symm a.2)
  left_inv x := by
    dsimp only
    rw [D.recover_leaders hr, fill_restrict]
  right_inv a := by
    obtain ⟨y, v⟩ := a
    apply Prod.ext
    · exact funext (fill_free p y _)
    dsimp only
    rw [← D.leaderChange_apply hr, Equiv.apply_symm_apply]

/-- Read the free coordinates and the full equations of a jet. -/
theorem coordinates_apply (x : Slot σ α β (m + 2) → 𝕜) :
    D.coordinates hr x = (fun s ↦ x s.val, equations K R x) := (rfl)

/-- To invert the chart, solve for the leaders and retain the supplied free entries. -/
theorem coordinates_symm_apply (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    (D.coordinates hr).symm (y, v) = fill p y ((D.leaderChange hr y).symm v) := (rfl)

@[simp] theorem coordinates_symm_free (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜)
    (s : Free p α β m) : (D.coordinates hr).symm (y, v) s.val = y s :=
  fill_free p y _ s

@[simp] theorem equations_coordinates_symm (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    equations K R ((D.coordinates hr).symm (y, v)) = v :=
  congrArg Prod.snd ((D.coordinates hr).apply_symm_apply (y, v))

include D hr in
omit [DecidableEq σ] [DecidableEq α] [DecidableEq β] in
/-- At every finite stage the independent equations can attain any values
for arbitrary prescribed free slots. -/
theorem existsUnique_of_free (y : Free p α β m → 𝕜) (v : Row σ α β m → 𝕜) :
    ∃! x : Slot σ α β (m + 2) → 𝕜, (∀ s : Free p α β m, x s.val = y s) ∧
      equations K R x = v := by
  classical
  simpa only [coordinates_apply, Prod.mk.injEq, funext_iff] using
    (D.coordinates hr).bijective.existsUnique (y, v)

end Blocks

end TauCeti.YangMillsJet.Prolongation
