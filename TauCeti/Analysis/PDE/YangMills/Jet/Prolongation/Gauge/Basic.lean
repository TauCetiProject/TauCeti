/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Normalization
public import TauCeti.LinearAlgebra.Matrix.Determinant.Sylvester

/-!
# Gauge and scalar principal symbols

The gauge part is the contraction of the exterior derivative followed by
divergence with indices raised, after dividing out the density and the
pairing on the Lie algebra. Each colour sees the same spacetime symbol.
The scalar part uses a kinetic matrix `H`. Minimal couplings and derivatives
of background coefficients belong to lower field order. The block test
does not refer to any field value.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Matrix
open scoped Kronecker

variable {σ α τ 𝕜 : Type*}

section Symbol

variable [CommRing 𝕜] [DecidableEq α] (p : σ)
  (g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜) (H : Matrix τ τ 𝕜)

local notation "t₀" => Sum.inl (α := Unit) (β := σ) ()

/-- Identify the time entry of a derivative index with the first metric block. -/
def axis : Option σ → Unit ⊕ σ
  | none => .inl ()
  | some i => .inr i

@[simp] theorem axis_none : axis (σ := σ) none = .inl () := (rfl)

@[simp] theorem axis_some (i : σ) : axis (some i) = .inr i := (rfl)

/-- The uncontracted coefficient for a gauge equation `i`, component `j`
and ordered derivative axes `k,l`. -/
def gaugeCoeff (i j : Unit ⊕ σ) (k l : Option σ) : 𝕜 :=
  g (axis k) (axis l) * g i j - g (axis k) j * g i (axis l)

theorem gaugeCoeff_apply (i j : Unit ⊕ σ) (k l : Option σ) :
    gaugeCoeff g i j k l =
      g (axis k) (axis l) * g i j - g (axis k) j * g i (axis l) := (rfl)

/-- The normalized principal array. Use an empty scalar index for pure
Yang–Mills or two real scalars and one colour for scalar electrodynamics. -/
@[expose] def gaugeSymbol (α : Type*) [DecidableEq α] : Symbol σ α ((α × σ) ⊕ τ) 𝕜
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
  rcases j with _ | (⟨_, _⟩ | _) <;> simp [gaugeSymbol, gaugeCoeff, mul_comm]

/-- The coupling to a temporal leader is retained, even for a mixed metric. -/
theorem gaugeSymbol_coupling (a : α) (i : σ) :
    gaugeSymbol g H α (.inr (.inl (a, i))) (.inl a) (some p) (some p) =
      g (.inr p) (.inr p) * g (.inr i) t₀ - g (.inr p) t₀ * g (.inr i) (.inr p) := by
  simp [gaugeSymbol, gaugeCoeff]

/-- The chosen bordered minor is the temporal coefficient for every colour. -/
theorem timeMatrix_gaugeSymbol :
    timeMatrix p (gaugeSymbol g H α) = g.borderedMinors p p • (1 : Matrix α α 𝕜) := by
  ext a c
  rw [borderedMinors_unit_apply]
  by_cases h : a = c <;> simp [gaugeSymbol, gaugeCoeff, h, mul_comm]

/-- The evolution block consists of a copy of the bordered minors per
colour and the scalar kinetic matrix scaled by the time coefficient. -/
theorem evolutionMatrix_gaugeSymbol :
    evolutionMatrix (gaugeSymbol g H α) =
      fromBlocks ((1 : Matrix α α 𝕜) ⊗ₖ g.borderedMinors) 0 0 (g t₀ t₀ • H) := by
  ext (⟨a, i⟩ | a) (⟨c, j⟩ | c)
  · rw [fromBlocks_apply₁₁, kronecker_apply, borderedMinors_unit_apply, Matrix.one_apply]
    by_cases h : a = c <;> simp [gaugeSymbol, gaugeCoeff, h]
  · rw [evolutionMatrix_apply, fromBlocks_apply₁₂]
    rfl
  · rw [evolutionMatrix_apply, fromBlocks_apply₂₁]
    rfl
  rw [evolutionMatrix_apply, fromBlocks_apply₂₂, Matrix.smul_apply]
  simp [gaugeSymbol]

/-- The temporal determinant depends on a single chosen bordered minor. -/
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
blocks simultaneously at every order. Over a commutative ring the four
factors need to be units for this uniform criterion. For a field it suffices
that they are nonzero. Empty sectors can remove factors in the determinants. -/
def gaugeBlocks (α : Type*) [Fintype α] [DecidableEq α] [CommRing 𝕜]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {p : σ} {g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) 𝕜} {H : Matrix τ τ 𝕜}
    (ha : IsUnit (g (.inl ()) (.inl ()))) (hb : IsUnit (g.borderedMinors p p))
    (hg : IsUnit g.det) (hh : IsUnit H.det) :
    Blocks p (gaugeSymbol g H α) := by
  have : Nonempty σ := ⟨p⟩
  refine Blocks.ofMatrices ?_ ?_ (fun a b ↦ gaugeSymbol_cancel g H a (.inr b))
  · rw [isUnit_iff_isUnit_det, det_timeMatrix_gaugeSymbol]
    exact hb.pow _
  rw [isUnit_iff_isUnit_det, det_evolutionMatrix_gaugeSymbol]
  exact (((ha.pow _).mul hg).pow _).mul ((ha.pow _).mul hh)

end TauCeti.YangMillsJet.Prolongation
