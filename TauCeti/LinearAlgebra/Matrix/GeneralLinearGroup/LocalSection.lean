/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Dual.FinsumExtension
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameSection

/-!
# Local sections over cosets

Let `H` be a subgroup of `GL n A` with representatives `r` of the left cosets `GL n A ⧸ H`. The
local section at an `m × n` matrix `X` (`Matrix.localSection`) is the linear functional of a
complex datum `Ψ` that is the coset sum `∑ᶠ q, χ (det r_q) * Ψ (X r_q)` whenever only finitely
many summands are nonzero. It is defined on all data through a linear extension of finitely
supported sums (`TauCeti.finsumExtension`), so it is linear even when the coset sum is infinite.

## Main results

* `Matrix.localSection`: the local section, a linear functional.
* `Matrix.localSection_eq_frameSection`: with finitely many nonzero summands it is the weighted
  coset sum `Matrix.frameSection`.
* `Matrix.localSection_congr`: local sections agree when the data agree at every translated frame.

## Formalization source

Ported from `leanprover-community/riemann-hypothesis` at `bc0e48a9c6`,
`src/New/Determinant/Exchange/MatchingPartners.lean` (`New.localSection`), Apache 2.0, which
descends from `lsernau/grh-lean`. The representatives are explicit parameters here, as for
`Matrix.frameSection`, where the source fixes one choice of them.
-/

public section

namespace Matrix

open TauCeti (finsumExtension finsumExtension_apply)

section LocalSection

variable {A m n : Type*} [CommRing A] [Fintype n] [DecidableEq n] {H : Subgroup (GL n A)}

/-- The local section at `X`, for representatives `r` of the left cosets of `H` and a character
`χ`: the linear functional of a datum `Ψ` given by `TauCeti.finsumExtension` of
`q ↦ χ (det (r q)) * Ψ (X * r q)`. With finitely many nonzero terms it is the weighted coset sum
`Matrix.frameSection` (`Matrix.localSection_eq_frameSection`). -/
noncomputable def localSection (r : GL n A ⧸ H → GL n A) (χ : MulChar A ℂ) (X : Matrix m n A) :
    (Matrix m n A → ℂ) →ₗ[ℂ] ℂ :=
  finsumExtension ℂ _ ∘ₗ LinearMap.pi fun q ↦ χ (r q).val.det • LinearMap.proj (X * (r q).val)

/-- The local section is the extension of the sum of the weighted values at `X * r q`. -/
theorem localSection_apply (r : GL n A ⧸ H → GL n A) (χ : MulChar A ℂ) (X : Matrix m n A)
    (Ψ : Matrix m n A → ℂ) :
    localSection r χ X Ψ = finsumExtension ℂ _ fun q ↦ χ (r q).val.det * Ψ (X * (r q).val) :=
  -- Both sides unfold to the same composite of linear maps.
  (rfl)

/-- With finitely many nonzero summands, the local section is the weighted coset sum. -/
theorem localSection_eq_frameSection (r : GL n A ⧸ H → GL n A) (χ : MulChar A ℂ)
    (X : Matrix m n A) (Ψ : Matrix m n A → ℂ)
    (h : (Function.support fun q ↦ χ (r q).val.det * Ψ (X * (r q).val)).Finite) :
    localSection r χ X Ψ = X.frameSection r (fun g ↦ χ g.val.det) Ψ := by
  rw [localSection_apply, finsumExtension_apply _ h, frameSection_def]

/-- Two local sections agree when their data agree at every translated frame. -/
theorem localSection_congr {r : GL n A ⧸ H → GL n A} {χ : MulChar A ℂ} {X X' : Matrix m n A}
    {Ψ Ψ' : Matrix m n A → ℂ} (h : ∀ q, Ψ (X * (r q).val) = Ψ' (X' * (r q).val)) :
    localSection r χ X Ψ = localSection r χ X' Ψ' := by
  simp only [localSection_apply, h]

end LocalSection

end Matrix
