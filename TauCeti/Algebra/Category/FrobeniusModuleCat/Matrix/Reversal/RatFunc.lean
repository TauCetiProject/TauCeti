/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius.Basic

/-!
# Spatial reversal of rational matrix difference systems

For the rational `q`-shift `RatFunc.rescale q`, spatial reversal replaces `A(z)` by
`A(q⁻¹ z)⁻¹`. The formulas apply to a coefficient matrix, a family, and a system.
-/

public section

noncomputable section

open CategoryTheory Matrix

universe u

namespace TauCeti.MatrixDifferenceSystem

variable {K : Type u} [Field K] (q : Kˣ)

/-- The coefficient matrix for reversing the rational `q`-shift is `A(q⁻¹ z)⁻¹`. -/
theorem reverseMatrix_rescale {ι : Type*} [Fintype ι] [DecidableEq ι] (A : GL ι (RatFunc K)) :
    reverseMatrix (TauCeti.RatFunc.rescale q).toRingEquiv A =
      (Units.map (RingHom.mapMatrix (m := ι)
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) :
        Matrix _ _ (RatFunc K) →* Matrix _ _ (RatFunc K))
          A)⁻¹ := by
  rw [reverseMatrix_eq, TauCeti.RatFunc.rescale_toRingEquiv_symm]

/-- Over `RatFunc K` with `q`-rescaling, `reverseFamily` sends `A(t)` to `A(q⁻¹ z, t)⁻¹`. -/
theorem reverseFamily_rescale {τ : Type*} {n : ℕ}
    (A : τ → GL (Fin n) (RatFunc K)) (t : τ) :
    reverseFamily (TauCeti.RatFunc.rescale q).toRingEquiv A t =
      (Units.map (RingHom.mapMatrix (m := Fin n)
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) :
        Matrix _ _ (RatFunc K) →* Matrix _ _ (RatFunc K))
          (A t))⁻¹ := by
  rw [reverseFamily_apply, reverseMatrix_rescale]

/-- Over `RatFunc K` with `q`-rescaling, spatial reversal replaces `A(z)` by `A(q⁻¹ z)⁻¹`. -/
theorem reverse_obj_rescale
    (A : MatrixDifferenceSystem
      ((TauCeti.RatFunc.rescale q).toRingEquiv : RatFunc K →+* RatFunc K)) :
    (reverse (TauCeti.RatFunc.rescale q).toRingEquiv).obj A =
      ⟨A.size, (Units.map (RingHom.mapMatrix (m := Fin A.size)
        ((TauCeti.RatFunc.rescale q⁻¹).toRingEquiv : RatFunc K →+* RatFunc K) :
        Matrix _ _ (RatFunc K) →* Matrix _ _ (RatFunc K))
          A.matrix)⁻¹⟩ := by
  rw [reverse_obj_eq, reverseMatrix_rescale]

end TauCeti.MatrixDifferenceSystem
