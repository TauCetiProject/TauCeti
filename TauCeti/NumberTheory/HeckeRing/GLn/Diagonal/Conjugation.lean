/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Basic

import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Cosets

/-!
# Conjugation by `GL_n(ℤ)` and the double cosets of `SL_n(ℤ)`

The double coset `SL_n(ℤ) γ SL_n(ℤ)` of `γ ∈ Δ` does not change when `γ` is conjugated by an
element `u` of `GL_n(ℤ)`, also when `det u = -1`, that is when `u ∉ SL_n(ℤ)`. In particular it is
invariant under simultaneous sign changes: conjugating `γ` by a sign matrix `s = diag(±1)` changes
the signs of the `i`-th row and of the `i`-th column of `γ` together, for each `i` with `sᵢ = -1`.

The proof uses the positive Smith representatives with respect to `SL_n(ℤ)` changes of basis
(`HeckeRing.GLn.exists_diagonal_representative`): write `γ = σ₁ diag(a) σ₂` with
`σ₁, σ₂ ∈ SL_n(ℤ)`, and `u = w s⁻¹` with `w ∈ SL_n(ℤ)` and `s` a diagonal matrix in `GL_n(ℤ)`
(`TauCeti.exists_det_mul_diagGL_eq_one`), which commutes with `diag(a)`.

## Main results

* `HeckeRing.GLn.mul_mul_inv_mem_SLnZ`, `HeckeRing.GLn.mul_mul_inv_mem_posDetInt`: conjugation by
  `GL_n(ℤ)` preserves `SL_n(ℤ)` and `Δ`.
* `HeckeRing.GLn.mk_mul_mul_inv_of_mem_GLnZ`: `SL_n(ℤ) u γ u⁻¹ SL_n(ℤ) = SL_n(ℤ) γ SL_n(ℤ)` for
  `u ∈ GL_n(ℤ)` and `γ ∈ Δ`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.2.
-/

public section

open Matrix DoubleCoset TauCeti

namespace HeckeRing.GLn

variable {n : ℕ} {u : GL (Fin n) ℚ}

/-- `GL_n(ℤ)` normalizes `SL_n(ℤ)`. -/
theorem mul_mul_inv_mem_SLnZ (hu : u ∈ GLnZ n) {σ : GL (Fin n) ℚ} (hσ : σ ∈ SLnZ n) :
    u * σ * u⁻¹ ∈ SLnZ n := by
  refine mem_SLnZ_of_mem_GLnZ_of_det_eq_one n
    (mul_mem (mul_mem hu (SLnZ_le_GLnZ n hσ)) (inv_mem hu)) ?_
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, det_eq_one_of_mem_SLnZ n hσ, mul_one,
    ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]

/-- Conjugation by `GL_n(ℤ)` preserves Shimura's `Δ`: the conjugate has integer entries and the
same determinant. -/
theorem mul_mul_inv_mem_posDetInt (hu : u ∈ GLnZ n) {γ : GL (Fin n) ℚ} (hγ : γ ∈ posDetInt n) :
    u * γ * u⁻¹ ∈ posDetInt n := by
  obtain ⟨hint, hdet⟩ := (mem_posDetInt_iff n).mp hγ
  refine (mem_posDetInt_iff n).mpr ⟨((hasIntEntries_of_mem_GLnZ n hu).mul n hint).mul n
    (hasIntEntries_of_mem_GLnZ n (inv_mem hu)), ?_⟩
  rwa [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, det_one, one_mul]

/-- **Invariance under `GL_n(ℤ)`-conjugation**: conjugating `γ ∈ Δ` by `u ∈ GL_n(ℤ)` does not
change its double coset `SL_n(ℤ) γ SL_n(ℤ)`, also when `det u = -1`. For a diagonal sign matrix
`u = diag(±1)` this is the invariance under simultaneous sign changes of rows and columns. -/
theorem mk_mul_mul_inv_of_mem_GLnZ (hu : u ∈ GLnZ n) (γ : posDetInt n) :
    HeckeCoset.mk (SLnZ n) (SLnZ n) ⟨u * γ * u⁻¹, mul_mul_inv_mem_posDetInt hu γ.property⟩ =
      HeckeCoset.mk (SLnZ n) (SLnZ n) γ := by
  obtain ⟨U, hU⟩ := (mem_GLnZ_iff n).mp hu
  obtain ⟨ε, hε⟩ := exists_det_mul_diagGL_eq_one U
  have hs : GeneralLinearGroup.map (Int.castRingHom ℚ) (diagGL ε) ∈ GLnZ n :=
    map_intCast_mem_GLnZ n _
  have hw : u * GeneralLinearGroup.map (Int.castRingHom ℚ) (diagGL ε) ∈ SLnZ n := by
    refine mem_SLnZ_of_mem_GLnZ_of_det_eq_one n (mul_mem hu hs) ?_
    rw [← hU, ← map_mul, ← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det, hε,
      map_one, Units.val_one]
  obtain ⟨a, hpos, -, hD⟩ := exists_diagonal_representative (HeckeCoset.mk (SLnZ n) (SLnZ n) γ)
  have hγ : (γ : GL (Fin n) ℚ) ∈ doubleCoset (natDiagGL n a) (SLnZ n) (SLnZ n) := by
    rw [← diagCoset_toSet, ← hD, HeckeCoset.toSet_mk]
    exact mem_doubleCoset_self _ _ _
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hγeq⟩ := mem_doubleCoset.mp hγ
  set s := GeneralLinearGroup.map (Int.castRingHom ℚ) (diagGL ε) with hs_def
  have hsD : s * natDiagGL n a * s⁻¹ = natDiagGL n a := by
    have hc : s * natDiagGL n a = natDiagGL n a * s := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hs_def, map_diagGL, diagGL_coe, natDiagGL_coe n a hpos,
        diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i ↦ mul_comm _ _))
    rw [hc, mul_inv_cancel_right]
  have hconj (σ : GL (Fin n) ℚ) (hσ : σ ∈ SLnZ n) : s⁻¹ * σ * s ∈ SLnZ n := by
    simpa only [inv_inv] using mul_mul_inv_mem_SLnZ (inv_mem hs) hσ
  refine HeckeCoset.mk_eq_mk_of_mem (mem_doubleCoset.mpr
    ⟨u * s * (s⁻¹ * σ₁ * s) * σ₁⁻¹, mul_mem (mul_mem hw (hconj σ₁ hσ₁)) (inv_mem hσ₁),
      σ₂⁻¹ * (s⁻¹ * σ₂ * s) * (u * s)⁻¹, mul_mem (mul_mem (inv_mem hσ₂) (hconj σ₂ hσ₂))
        (inv_mem hw), ?_⟩)
  change u * (γ : GL (Fin n) ℚ) * u⁻¹ = _
  rw [hγeq]
  calc u * (σ₁ * natDiagGL n a * σ₂) * u⁻¹ =
      u * σ₁ * (s * natDiagGL n a * s⁻¹) * σ₂ * u⁻¹ := by
        rw [hsD]
        group
    _ = _ := by group

end HeckeRing.GLn
