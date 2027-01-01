/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Translation

/-!
# The translation ideal at the cusp `0` of `Γ₀(𝔫, 𝔞)`

Let `A` be a domain with fraction field `K`, `𝔫` an ideal of `A` and `𝔞` a fractional ideal. The
cusps of the component group `Γ₀(𝔫, 𝔞)` are its orbits on `ℙ¹(K)`. At the cusp `0 = [0 : 1]`,
realized as `σ₀ ∞` for `σ₀ = !![0, -1; 1, 0]`, the translations of `Γ₀(𝔫, 𝔞)` are the matrices
`σ₀ !![1, b; 0, 1] σ₀⁻¹ = !![1, 0; -b, 1]` with `-b ∈ 𝔞 𝔫`, that is `b ∈ 𝔞 𝔫`. Hence the
translation ideal at `0` is `𝔞 * 𝔫` (`translationIdeal_cuspZero`), the companion of the formula
`translationIdeal_one : translationIdeal 𝔫 𝔞 1 = 𝔞⁻¹` at `∞`.

The computation is the `ℙ¹`-chart check at the two standard cusps: at `∞` the upper-right entry
`b` lies in `𝔞⁻¹`, while at `0` the lower-left entry `-b` lies in `𝔞𝔫`; sign does not change the
submodule `𝔞𝔫`.

## Main results

* `TauCeti.Gamma0Component.cuspZero`: the matrix `!![0, -1; 1, 0]` as an element of
  `GL(Fin 2, K)`, sending `∞` to `0`.
* `TauCeti.Gamma0Component.translationIdeal_cuspZero`:
  `translationIdeal 𝔫 𝔞 cuspZero = 𝔞 * 𝔫`.
-/

public section

noncomputable section

open Matrix FractionalIdeal Projectivization
open scoped LinearAlgebra.Projectivization nonZeroDivisors Pointwise
open Matrix.GeneralLinearGroup (upperRightHom)

namespace TauCeti.Gamma0Component

variable {K : Type*} [Field K]

/-- The matrix `!![0, -1; 1, 0]`, which sends the cusp `∞` to the cusp `0`. -/
def cuspZero : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mk'' !![0, -1; 1, 0] (by
    rw [Matrix.det_fin_two]
    simp)

private lemma cuspZero_val :
    (cuspZero (K := K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] :=
  Matrix.GeneralLinearGroup.val_mk'' _ _

/-- Conjugating a translation at `∞` by `σ₀ = !![0, -1; 1, 0]` gives the lower-left translation
`!![1, 0; -b, 1]` at `0`. -/
private lemma cuspZero_mul_upperRightHom_mul_inv (b : K) :
    ((cuspZero (K := K) * upperRightHom b * (cuspZero (K := K))⁻¹ : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = !![1, 0; -b, 1] := by
  let V : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mk'' !![1, 0; -b, 1] (by
      rw [Matrix.det_fin_two]
      simp)
  have hV : (V : Matrix (Fin 2) (Fin 2) K) = !![1, 0; -b, 1] :=
    Matrix.GeneralLinearGroup.val_mk'' _ _
  have hmul : cuspZero * upperRightHom b = V * cuspZero := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cuspZero_val, hV, Matrix.GeneralLinearGroup.upperRightHom_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : cuspZero * upperRightHom b * (cuspZero (K := K))⁻¹ = V := by
    calc cuspZero * upperRightHom b * (cuspZero (K := K))⁻¹
        = (V * cuspZero) * (cuspZero (K := K))⁻¹ := by rw [hmul]
      _ = V := by group
  rw [hconj, hV]

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- **The translation ideal at the cusp `0` is `𝔞 * 𝔫`.** The cusp `0 = σ₀ ∞` for
`σ₀ = !![0, -1; 1, 0]`; the conjugated translations are `!![1, 0; -b, 1]`, whose lower-left entry
`-b` must lie in `𝔞 * 𝔫`, equivalently `b ∈ 𝔞 * 𝔫`. -/
theorem translationIdeal_cuspZero (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) :
    translationIdeal 𝔫 𝔞 (cuspZero (K := K)) = 𝔞 * 𝔫 := by
  ext b
  rw [mem_translationIdeal_iff, Gamma0Component.mem_iff,
    cuspZero_mul_upperRightHom_mul_inv]
  constructor
  · rintro ⟨-, -, -, h10, -⟩
    have h10' : -b ∈ ((𝔞 * 𝔫 : FractionalIdeal A⁰ K) : Submodule A K) := h10
    have h := ((𝔞 * 𝔫 : FractionalIdeal A⁰ K) : Submodule A K).smul_mem (-1 : A) h10'
    have hb : b ∈ ((𝔞 * 𝔫 : FractionalIdeal A⁰ K) : Submodule A K) := by
      simpa using h
    exact FractionalIdeal.mem_coeToSubmodule.mp hb
  · intro hb
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · exact FractionalIdeal.zero_mem _
    · have hb' : b ∈ ((𝔞 * 𝔫 : FractionalIdeal A⁰ K) : Submodule A K) :=
        FractionalIdeal.mem_coeToSubmodule.mpr hb
      have h := ((𝔞 * 𝔫 : FractionalIdeal A⁰ K) : Submodule A K).smul_mem (-1 : A) hb'
      have hneg : -b ∈ ((𝔞 * 𝔫 : FractionalIdeal A⁰ K) : Submodule A K) := by
        simpa using h
      exact FractionalIdeal.mem_coeToSubmodule.mp hneg
    · refine ⟨1, ?_⟩
      simp [Matrix.det_fin_two]

end TauCeti.Gamma0Component
