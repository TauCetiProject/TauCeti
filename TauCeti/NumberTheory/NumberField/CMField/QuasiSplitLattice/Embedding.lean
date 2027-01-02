/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.MatrixPoints

/-!
# Real points of the quasi-split unitary similitude group at a complex embedding

Let `F` be a CM field with complex conjugation `x ↦ star x`, and let `⟨x, y⟩ = xᵀ J (star y)` be the
skew-hermitian form of the quasi-split unitary similitude group on `V = F^(2n)`. An embedding
`φ : F → ℂ`, lying over the embedding `τ` of the maximal totally real subfield `F⁺` in `ℝ`,
identifies `V ⊗_(F⁺,τ) ℝ` with `ℂ^(2n)`, on which `⟨·,·⟩` extends to the skew-hermitian form with
the same formula. This file defines the component at `φ` of a real unitary similitude, a
similitude of this form on `ℂ^(2n)` with the same multiplier. The conjugate embedding of `F` gives
the opposite sign of the real quadratic form `TauCeti.quasiSplitQuadraticForm n` of `⟨·,·⟩`.

## Main definitions

* `TauCeti.quasiSplitUnitarySimilitudeMatricesAt n φ`: the component at `φ` of a real unitary
  similitude, a complex matrix with a real multiplier.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1.
-/

public section

noncomputable section

open Matrix NumberField
open scoped TensorProduct

namespace TauCeti

variable {n : ℕ} {F : Type*} [Field F] [NumberField F] [IsCMField F]

variable (n) in
/-- **The component at an embedding `φ` of a real unitary similitude** `(g, c)`: the pair of the
complex matrix `φ(g)`, for the evaluation `r ⊗ a ↦ r φ(a)`, and the real multiplier `c`. It is a
similitude of the skew-hermitian form `xᵀ J (star y)` on `ℂ^(2n)`. -/
def quasiSplitUnitarySimilitudeMatricesAt (φ : F →+* ℂ) :
    quasiSplitUnitarySimilitudeMatrices F n ℝ →*
      similitudeGroupOf ℝ (starRingEnd ℂ) (JAntidiag n ℂ) :=
  similitudeGroupOf.map (AlgHom.liftEquiv ℚ ℝ F ℂ φ.toRatAlgHom : ℝ ⊗[ℚ] F →+* ℂ) (RingHom.id ℝ)
    (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply])
    (liftEquiv_complexConjBaseChangeLeft φ) (JAntidiag_map _)

/-- The component at `φ` of a similitude as a pair of a matrix and a multiplier. This is not a
`simp` lemma: it would rewrite the component before `TauCeti.quasiSplitQuadraticForm_mulVec`
applies to it. -/
theorem coe_quasiSplitUnitarySimilitudeMatricesAt (φ : F →+* ℂ)
    (p : quasiSplitUnitarySimilitudeMatrices F n ℝ) :
    (quasiSplitUnitarySimilitudeMatricesAt n φ p : GL (Fin (n + n)) ℂ × ℝˣ) =
      (GeneralLinearGroup.map (AlgHom.liftEquiv ℚ ℝ F ℂ φ.toRatAlgHom : ℝ ⊗[ℚ] F →+* ℂ)
          (p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).1,
        (p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2) :=
  (similitudeGroupOf.coe_map p).trans <| Prod.ext rfl <| by simp

/-- The component at `φ` of a real similitude has the same multiplier. -/
@[simp]
theorem snd_quasiSplitUnitarySimilitudeMatricesAt (φ : F →+* ℂ)
    (p : quasiSplitUnitarySimilitudeMatrices F n ℝ) :
    (quasiSplitUnitarySimilitudeMatricesAt n φ p : GL (Fin (n + n)) ℂ × ℝˣ).2 =
      (p : GL (Fin (n + n)) (ℝ ⊗[ℚ] F) × ℝˣ).2 := by
  rw [coe_quasiSplitUnitarySimilitudeMatricesAt]

end TauCeti
