/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.MatrixPoints
import Mathlib.Tactic.NormNum

/-!
# Matrix points of the quasi-split unitary similitude group: checks

For every unitary similitude datum, the scalar `2 ∈ ℚˣ` is a rational point of the similitude group
`G`, with similitude factor `4`. As `4 ≠ 1`, multiplication by `2` is not an isometry, so
`G⁰(ℚ) ≠ G(ℚ)`; likewise the scalar matrix `2` is not in the matrix group `{g | gᵀ J σ(g) = J}`,
where `σ` is the conjugation of `ℚ ⊗[ℚ] F`.
-/

public section

open Matrix NumberField
open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] [IsCMField F] {n : ℕ} [NeZero n]
  (D : UnitarySimilitudeDatum F n)

/-- The scalar `2` lies in `G(ℚ)`, with similitude factor `4`. -/
example : (D.similitudeMultiplier ℚ (D.scalarSimilitude (Units.mk0 2 two_ne_zero)) : ℚ) = 4 := by
  rw [D.similitudeMultiplier_scalarSimilitude]
  norm_num

/-- As a matrix the point is the scalar matrix `2`, with multiplier `2²`. -/
example : (D.similitudePointsEquivMatrices ℚ (D.scalarSimilitude (Units.mk0 (2 : ℚ) two_ne_zero)) :
      GL (Fin (n + n)) (ℚ ⊗[ℚ] F) × ℚˣ) =
    (GeneralLinearGroup.scalar _
      (Units.map (algebraMap ℚ (ℚ ⊗[ℚ] F)) (Units.mk0 (2 : ℚ) two_ne_zero)),
        (Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) :=
  D.similitudePointsEquivMatrices_scalarSimilitude _

/-- The scalar `2` does not lie in the kernel `G⁰(ℚ)` of the similitude character. -/
example : D.scalarSimilitude (Units.mk0 (2 : ℚ) two_ne_zero) ∉ (D.similitudeMultiplier ℚ).ker := by
  rw [MonoidHom.mem_ker, D.similitudeMultiplier_scalarSimilitude, Units.ext_iff]
  norm_num

include D in
/-- The scalar matrix `2` does not satisfy `gᵀ J σ(g) = J`. -/
example : GeneralLinearGroup.scalar _ (Units.map (algebraMap ℚ (ℚ ⊗[ℚ] F))
    (Units.mk0 (2 : ℚ) two_ne_zero)) ∉ unitaryMatrices F n ℚ := by
  intro h
  -- otherwise `1` and `4` would both be multipliers of the scalar matrix `2`
  let p : unitarySimilitudeMatrices F n ℚ := ⟨_, mk_one_mem_unitarySimilitudeMatrices_iff.mpr h⟩
  have hp : p = D.similitudePointsEquivMatrices ℚ (D.scalarSimilitude (Units.mk0 2 two_ne_zero)) :=
    similitudeGroupOf.toGL_injective (isUnit_JAntidiag _) (algebraMap ℚ (ℚ ⊗[ℚ] F)).injective <| by
      rw [similitudeGroupOf.toGL_apply, similitudeGroupOf.toGL_apply,
        D.similitudePointsEquivMatrices_scalarSimilitude]
  have h₂ := congrArg (fun q : unitarySimilitudeMatrices F n ℚ ↦
    ((q : GL (Fin (n + n)) (ℚ ⊗[ℚ] F) × ℚˣ).2 : ℚ)) hp
  simp only [p, D.similitudePointsEquivMatrices_scalarSimilitude] at h₂
  norm_num at h₂

end TauCeti
