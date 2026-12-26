/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Normalization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Determinant.Sylvester
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Gauge and scalar principal symbols

The gauge part is the contraction of the exterior derivative followed by
divergence with indices raised, after dividing out the density and the
pairing on the Lie algebra. Each colour sees the same spacetime symbol.
The scalar part uses a kinetic matrix `H`. Minimal couplings and derivatives
of background coefficients belong to lower field order. The block test
does not refer to any field value.
-/

@[expose] public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Matrix
open scoped Kronecker

variable {σ α β τ 𝕜 : Type*}

/-- Construct block data directly from nonsingularity and cancellation. -/
def Blocks.ofMatrices [CommRing 𝕜] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {p : σ} {K : Symbol σ α β 𝕜} (ha : IsUnit (timeMatrix p K))
    (hb : IsUnit (evolutionMatrix K)) (hc : ∀ a j, K (.inl a) j none none = 0) :
    Blocks p K where
  time := (timeMatrix p K).toLinearEquiv' ha.nonempty_invertible.some
  evolution := (evolutionMatrix K).toLinearEquiv' hb.nonempty_invertible.some
  cancel := hc
  time_apply _ _ := rfl
  evolution_apply _ _ := rfl

section Symbol

variable [CommRing 𝕜] [DecidableEq α] (p : σ)
  (g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜) (H : Matrix τ τ 𝕜)

local notation "t₀" => Sum.inl (α := Unit) (β := σ) ()

/-- Identify the time entry of a derivative index with the first metric block. -/
def axis : Option σ → Unit ⊕ σ
  | none => .inl ()
  | some i => .inr i

/-- The uncontracted coefficient for a gauge equation `i`, component `j`
and ordered derivative axes `k,l`. -/
def gaugeCoeff (i j : Unit ⊕ σ) (k l : Option σ) : 𝕜 :=
  g (axis k) (axis l) * g i j - g (axis k) j * g i (axis l)

/-- The normalized principal array. Use an empty scalar index for pure
Yang–Mills or two real scalars and one colour for scalar electrodynamics. -/
def gaugeSymbol (α : Type*) [DecidableEq α] : Symbol σ α ((α × σ) ⊕ τ) 𝕜
  | .inl a, .inl c, k, l => if a = c then gaugeCoeff g t₀ t₀ k l else 0
  | .inl a, .inr (.inl (c, j)), k, l =>
      if a = c then gaugeCoeff g t₀ (.inr j) k l else 0
  | .inr (.inl (a, i)), .inl c, k, l =>
      if a = c then gaugeCoeff g (.inr i) t₀ k l else 0
  | .inr (.inl (a, i)), .inr (.inl (c, j)), k, l =>
      if a = c then gaugeCoeff g (.inr i) (.inr j) k l else 0
  | .inr (.inr a), .inr (.inr c), k, l => g (axis k) (axis l) * H a c
  | _, _, _, _ => 0

/-- Antisymmetry removes every double time derivative in the temporal equation. -/
theorem gaugeSymbol_cancel (a : α) (j : α ⊕ (α × σ) ⊕ τ) :
    gaugeSymbol g H α (.inl a) j none none = 0 := by
  rcases j with _ | (⟨_, _⟩ | _) <;> simp [gaugeSymbol, gaugeCoeff, axis, mul_comm]

/-- The coupling to a temporal leader is retained, even for a mixed metric. -/
theorem gaugeSymbol_coupling (a : α) (i : σ) :
    gaugeSymbol g H α (.inr (.inl (a, i))) (.inl a) (some p) (some p) =
      g (.inr p) (.inr p) * g (.inr i) t₀ - g (.inr p) t₀ * g (.inr i) (.inr p) := by
  simp [gaugeSymbol, gaugeCoeff, axis]

private theorem minor_entry (i j : σ) :
    g.borderedMinors i j =
      g t₀ t₀ * g (.inr i) (.inr j) - g t₀ (.inr j) * g (.inr i) t₀ := by
  let e : Fin 2 ≃ Unit ⊕ Unit := finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit
  rw [borderedMinors_apply, ← det_submatrix_equiv_self e, det_fin_two]
  rfl

theorem timeMatrix_gaugeSymbol :
    timeMatrix p (gaugeSymbol g H α) = g.borderedMinors p p • (1 : Matrix α α 𝕜) := by
  ext a c
  rw [minor_entry]
  by_cases h : a = c <;> simp [timeMatrix, gaugeSymbol, gaugeCoeff, axis, h, mul_comm]

theorem evolutionMatrix_gaugeSymbol :
    evolutionMatrix (gaugeSymbol g H α) =
      fromBlocks ((1 : Matrix α α 𝕜) ⊗ₖ g.borderedMinors) 0 0 (g t₀ t₀ • H) := by
  ext (⟨a, i⟩ | a) (⟨c, j⟩ | c)
  · rw [fromBlocks_apply₁₁, kronecker_apply, minor_entry, Matrix.one_apply]
    by_cases h : a = c <;> simp [evolutionMatrix, gaugeSymbol, gaugeCoeff, axis, h]
  · rfl
  · rfl
  rfl

theorem det_timeMatrix_gaugeSymbol [Fintype α] :
    (timeMatrix p (gaugeSymbol g H α)).det =
      g.borderedMinors p p ^ Fintype.card α := by
  rw [timeMatrix_gaugeSymbol, det_smul, det_one, mul_one]

/-- Each colour contributes the same bordered-minor determinant. A scalar
sector contributes the determinant of its kinetic matrix and one time
factor per real scalar. -/
theorem det_evolutionMatrix_gaugeSymbol [Fintype α] [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Fintype τ] [DecidableEq τ] :
    (evolutionMatrix (gaugeSymbol g H α)).det =
      (g t₀ t₀ ^ (Fintype.card σ - 1) * g.det) ^ Fintype.card α *
        (g t₀ t₀ ^ Fintype.card τ * H.det) := by
  rw [evolutionMatrix_gaugeSymbol, det_fromBlocks_zero₂₁, det_kronecker, det_one,
    one_pow, one_mul, det_borderedMinors, det_unique, det_smul]
  rfl

end Symbol

/-- An admissible metric chart and nonsingular scalar kinetic matrix give the two
blocks simultaneously at every order. No field occurs in the hypotheses. -/
def gaugeBlocks (α : Type*) [Fintype α] [DecidableEq α] [Field 𝕜]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {p : σ} {g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜} {H : Matrix τ τ 𝕜}
    (ha : g (.inl ()) (.inl ()) ≠ 0) (hb : g.borderedMinors p p ≠ 0)
    (hg : g.det ≠ 0) (hh : H.det ≠ 0) :
    Blocks p (gaugeSymbol g H α) := by
  have : Nonempty σ := ⟨p⟩
  refine Blocks.ofMatrices ?_ ?_ (gaugeSymbol_cancel g H)
  · rw [isUnit_iff_isUnit_det, det_timeMatrix_gaugeSymbol]
    exact (isUnit_iff_ne_zero.mpr hb).pow _
  rw [isUnit_iff_isUnit_det, det_evolutionMatrix_gaugeSymbol, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) hg))
    (mul_ne_zero (pow_ne_zero _ ha) hh)

end TauCeti.YangMillsJet.Prolongation
