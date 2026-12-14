/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Block

/-!
# Splitting off the last row and column of a Hermitian matrix

A complex Hermitian matrix `T` of size `k + 1` is determined by its upper left block of size `k`,
a Hermitian matrix, by its last column above the diagonal, a vector in `ℂ ^ k`, and by its real
corner entry. `TauCeti.hermitianCornerEquiv k` is this splitting, as a measurable equivalence
from the Hermitian matrices of size `k + 1` to the product of the Hermitian matrices of size
`k`, `Fin k → ℂ` and `ℝ`. It is the block splitting `TauCeti.hermitianBlockEquiv` along
`finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1)`, followed by reading the `k × 1` block as a vector
and the `1 × 1` block as a real number. Each step preserves Lebesgue measure, so it carries
`TauCeti.hermitianLebesgue (k + 1)` to the product of `TauCeti.hermitianLebesgue k` and Lebesgue
measure (`TauCeti.measurePreserving_hermitianCornerEquiv`).

## Main declarations

* `TauCeti.hermitianCornerEquiv`, with `TauCeti.coe_hermitianCornerEquiv_fst`,
  `TauCeti.hermitianCornerEquiv_snd_fst`, `TauCeti.hermitianCornerEquiv_snd_snd` for its
  components and `TauCeti.coe_hermitianCornerEquiv_symm_apply` for its inverse.
* `TauCeti.measurePreserving_hermitianCornerEquiv`, `TauCeti.continuous_hermitianCornerEquiv`.

## Provenance

The splitting plays the role of `New.exists_measurePreserving_hermCorner` in
`src/Lib/DiscreteSeries/Haar/GramCoordinates.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). There it is a
measure-preserving map between grh-lean's own real coordinates of Hermitian matrices
(`gramCoords`); here it is a case of the block splitting `TauCeti.hermitianBlockEquiv`.
-/

public section

noncomputable section

open MeasureTheory Matrix

namespace TauCeti

variable (k : ℕ)

/-- The splitting of a Hermitian matrix of size `k + 1` into its upper left block of size `k`,
its last column above the diagonal and its real corner entry. -/
def hermitianCornerEquiv :
    selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ≃ᵐ
      selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) × (Fin k → ℂ) × ℝ :=
  ((hermitianBlockEquiv finSumFinEquiv).toHomeomorph.trans <| (Homeomorph.refl _).prodCongr <|
    (Homeomorph.piCongrRight fun _ : Fin k ↦ Homeomorph.funUnique (Fin 1) ℂ).prodCongr
      hermitianFinOneEquiv.toHomeomorph).toMeasurableEquiv

variable {k}

/-- `hermitianCornerEquiv` reads the blocks of `hermitianBlockEquiv finSumFinEquiv`, the
`k × 1` block as a vector and the `1 × 1` block as a real number. -/
private theorem hermitianCornerEquiv_apply
    (T : selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :
    hermitianCornerEquiv k T = ((hermitianBlockEquiv finSumFinEquiv T).1,
      fun i ↦ (hermitianBlockEquiv finSumFinEquiv T).2.1 i 0,
      hermitianFinOneEquiv (hermitianBlockEquiv finSumFinEquiv T).2.2) := by
  simp only [hermitianCornerEquiv, Homeomorph.toMeasurableEquiv_coe, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_toHomeomorph]
  -- The remaining factor reads the `k × 1` block as a vector through `Homeomorph.piCongrRight`
  -- on `Fin k → Fin 1 → ℂ`, which is `Matrix (Fin k) (Fin 1) ℂ` only after unfolding `Matrix`.
  -- So `Homeomorph.coe_prodCongr` and `Homeomorph.piCongrRight_apply` do not match it, and it
  -- is evaluated by unfolding the definitions.
  rfl

/-- The first component of `hermitianCornerEquiv k T` is the upper left block of `T`. -/
@[simp] theorem coe_hermitianCornerEquiv_fst
    (T : selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :
    ((hermitianCornerEquiv k T).1 : Matrix (Fin k) (Fin k) ℂ) =
      (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  -- Mathlib's `finSumFinEquiv_symm_apply_castSucc`, read forwards, locates the block.
  simp only [hermitianCornerEquiv_apply, coe_hermitianBlockEquiv_fst, submatrix_apply,
    Function.comp_apply, ← finSumFinEquiv.symm_apply_eq.1 (finSumFinEquiv_symm_apply_castSucc _)]

/-- The second component of `hermitianCornerEquiv k T` is the last column of `T` above the
diagonal. -/
@[simp] theorem hermitianCornerEquiv_snd_fst
    (T : selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :
    (hermitianCornerEquiv k T).2.1 =
      fun a ↦ (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) a.castSucc (Fin.last k) := by
  funext a
  -- Mathlib's `finSumFinEquiv_symm_apply_castSucc` and `finSumFinEquiv_symm_last`, read
  -- forwards, locate the block.
  simp only [hermitianCornerEquiv_apply, hermitianBlockEquiv_snd_fst, submatrix_apply,
    Function.comp_apply, ← finSumFinEquiv.symm_apply_eq.1 (finSumFinEquiv_symm_apply_castSucc _),
    ← finSumFinEquiv.symm_apply_eq.1 finSumFinEquiv_symm_last]

/-- The third component of `hermitianCornerEquiv k T` is the corner entry of `T`. -/
@[simp] theorem hermitianCornerEquiv_snd_snd
    (T : selfAdjoint.submodule ℝ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :
    (hermitianCornerEquiv k T).2.2 =
      ((T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (Fin.last k) (Fin.last k)).re := by
  -- Mathlib's `finSumFinEquiv_symm_last`, read forwards, locates the corner.
  simp only [hermitianCornerEquiv_apply, hermitianFinOneEquiv_apply,
    coe_hermitianBlockEquiv_snd_snd, submatrix_apply, Function.comp_apply,
    ← finSumFinEquiv.symm_apply_eq.1 finSumFinEquiv_symm_last]

/-- The inverse of `hermitianCornerEquiv` assembles the Hermitian matrix with upper left block
`B`, last column `w` above the diagonal, last row `star w` left of the diagonal and corner `r`. -/
@[simp] theorem coe_hermitianCornerEquiv_symm_apply
    (B : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)) (w : Fin k → ℂ) (r : ℝ) :
    ((hermitianCornerEquiv k).symm (B, w, r) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      of fun i j ↦ Fin.lastCases (Fin.lastCases (r : ℂ) (fun b ↦ star (w b)) j)
        (fun a ↦ Fin.lastCases (w a) (fun b ↦ (B : Matrix (Fin k) (Fin k) ℂ) a b) j) i := by
  set T := (hermitianCornerEquiv k).symm (B, w, r)
  have h := (hermitianCornerEquiv k).apply_symm_apply (B, w, r)
  have h_block := congrArg (fun p ↦ (p.1 : Matrix (Fin k) (Fin k) ℂ)) h
  have h_col := congrArg (fun p ↦ p.2.1) h
  have h_corner := congrArg (fun p ↦ p.2.2) h
  simp only [coe_hermitianCornerEquiv_fst, hermitianCornerEquiv_snd_fst,
    hermitianCornerEquiv_snd_snd] at h_block h_col h_corner
  have hT : (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).IsHermitian := T.property
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · -- The corner of a Hermitian matrix is real.
    rw [of_apply, Fin.lastCases_last, Fin.lastCases_last]
    exact Complex.ext (by simpa using h_corner)
      (by rw [selfAdjoint.im_coe_apply_self, Complex.ofReal_im])
  · rw [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ← IsHermitian.apply hT,
      ← congrFun h_col]
  · rw [of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, ← congrFun h_col]
  · rw [of_apply, Fin.lastCases_castSucc, Fin.lastCases_castSucc, ← h_block, submatrix_apply]

variable (k)

/-- Splitting off the last row and column is continuous. -/
theorem continuous_hermitianCornerEquiv : Continuous (hermitianCornerEquiv k) :=
  Homeomorph.continuous _

/-- Splitting off the last row and column carries `hermitianLebesgue (k + 1)` to the product of
`hermitianLebesgue k` and Lebesgue measure on `(Fin k → ℂ) × ℝ`. -/
theorem measurePreserving_hermitianCornerEquiv :
    MeasurePreserving (hermitianCornerEquiv k) (hermitianLebesgue (k + 1))
      ((hermitianLebesgue k).prod volume) := by
  -- Reading a `k × 1` matrix as a vector inverts `replicateCol`.
  have hcol : MeasurePreserving (fun M : Matrix (Fin k) (Fin 1) ℂ ↦ fun i ↦ M i 0) :=
    (volume_preserving_replicateCol (Fin 1)).symm
      (Homeomorph.piCongrRight fun _ : Fin k ↦ (Homeomorph.funUnique (Fin 1) ℂ).symm :
        (Fin k → ℂ) ≃ₜ Matrix (Fin k) (Fin 1) ℂ).toMeasurableEquiv
  rw [funext hermitianCornerEquiv_apply]
  exact ((MeasurePreserving.id _).prod (hcol.prod measurePreserving_hermitianFinOneEquiv)).comp
    (measurePreserving_hermitianBlockEquiv finSumFinEquiv)

end TauCeti
