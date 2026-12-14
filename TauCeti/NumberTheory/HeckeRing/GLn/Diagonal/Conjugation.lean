/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Cosets

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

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

Permutation matrices lie in `GL_n(ℤ)` and conjugate `diag(a)` to the diagonal matrix with permuted
entries, so `T(a₁, …, aₙ)` does not depend on the order of the `aᵢ`.

## Main results

* `HeckeRing.GLn.mk_mul_mul_inv_of_mem_GLnZ`: `SL_n(ℤ) u γ u⁻¹ SL_n(ℤ) = SL_n(ℤ) γ SL_n(ℤ)` for
  `u ∈ GL_n(ℤ)` and `γ ∈ Δ`.
* `HeckeRing.GLn.diagCoset_comp_perm`, `HeckeRing.GLn.diagElem_comp_perm`: `T(a ∘ σ) = T(a)` for
  every permutation `σ` of the entries.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.2.
-/

public section

open Matrix DoubleCoset TauCeti

namespace HeckeRing.GLn

variable {n : ℕ} {u : GL (Fin n) ℚ}

/-- **Invariance under `GL_n(ℤ)`-conjugation**: conjugating `γ ∈ Δ` by `u ∈ GL_n(ℤ)` does not
change its double coset `SL_n(ℤ) γ SL_n(ℤ)`, also when `det u = -1`. For a diagonal sign matrix
`u = diag(±1)` this is the invariance under simultaneous sign changes of rows and columns. -/
theorem mk_mul_mul_inv_of_mem_GLnZ (hu : u ∈ GLnZ n) (γ : posDetInt n) :
    HeckeCoset.mk (SLnZ n) (SLnZ n) ⟨u * γ * u⁻¹, mul_mul_inv_mem_posDetInt n hu γ.property⟩ =
      HeckeCoset.mk (SLnZ n) (SLnZ n) γ := by
  obtain ⟨U, hU⟩ := (mem_GLnZ_iff n).mp hu
  obtain ⟨ε, hε⟩ := exists_det_mul_diagGL_eq_one U
  have hs : GeneralLinearGroup.map (Int.castRingHom ℚ) (GeneralLinearGroup.diagonal ε) ∈ GLnZ n :=
    map_intCast_mem_GLnZ n _
  have hw : u * GeneralLinearGroup.map (Int.castRingHom ℚ) (GeneralLinearGroup.diagonal ε) ∈ SLnZ
      n := by
    refine mem_SLnZ_of_mem_GLnZ_of_det_eq_one n (mul_mem hu hs) ?_
    rw [← hU, ← map_mul, ← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det, hε,
      map_one, Units.val_one]
  obtain ⟨a, hpos, -, hD⟩ := exists_diagonal_representative (HeckeCoset.mk (SLnZ n) (SLnZ n) γ)
  obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hγeq⟩ :=
    mem_doubleCoset.mp (mem_doubleCoset_natDiagGL_of_mk_eq_diagCoset hD)
  set s := GeneralLinearGroup.map (Int.castRingHom ℚ) (GeneralLinearGroup.diagonal ε) with hs_def
  have hsD : s * natDiagGL n a * s⁻¹ = natDiagGL n a := by
    have hc : s * natDiagGL n a = natDiagGL n a * s := Units.ext <| by
      rw [Units.val_mul, Units.val_mul, hs_def, map_diagGL,
          GeneralLinearGroup.coe_diagonal_apply, natDiagGL_coe n a hpos]
      exact (commute_diagonal _ _).eq
    rw [hc, mul_inv_cancel_right]
  have hconj (σ : GL (Fin n) ℚ) (hσ : σ ∈ SLnZ n) : s⁻¹ * σ * s ∈ SLnZ n := by
    simpa only [inv_inv] using mul_mul_inv_mem_SLnZ n (inv_mem hs) hσ
  refine HeckeCoset.mk_eq_mk_of_mem (mem_doubleCoset.mpr
    ⟨u * s * (s⁻¹ * σ₁ * s) * σ₁⁻¹, mul_mem (mul_mem hw (hconj σ₁ hσ₁)) (inv_mem hσ₁),
      σ₂⁻¹ * (s⁻¹ * σ₂ * s) * (u * s)⁻¹, mul_mem (mul_mem (inv_mem hσ₂) (hconj σ₂ hσ₂))
        (inv_mem hw), ?_⟩)
  rw [Subtype.coe_mk, hγeq]
  calc u * (σ₁ * natDiagGL n a * σ₂) * u⁻¹ =
      u * σ₁ * (s * natDiagGL n a * s⁻¹) * σ₂ * u⁻¹ := by
        rw [hsD]
        group
    _ = _ := by group

/-- **Permuting the diagonal entries does not change the double coset**: `T(a ∘ σ) = T(a)`, by
conjugating `diag(a)` with the permutation matrix of `σ⁻¹`, which lies in `GL_n(ℤ)`. -/
theorem diagCoset_comp_perm (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    diagCoset (a ∘ σ) = diagCoset a := by
  by_cases ha : ∀ i, 0 < a i
  · -- `diag(a ∘ σ)` is `diag(a)` conjugated by the permutation matrix of `σ⁻¹`, which is integral.
    have hu : permutationGL (k := ℚ) σ⁻¹ ∈ GLnZ n :=
      map_permutationGL (Int.castRingHom ℚ) σ⁻¹ ▸ map_intCast_mem_GLnZ n _
    set t : Fin n → ℚˣ := fun i ↦ Units.mk0 (a i : ℚ) (Nat.cast_ne_zero.mpr (ha i).ne')
    have ht : natDiagGL n a = GeneralLinearGroup.diagonal t := Units.ext (by
      rw [natDiagGL_coe n a ha, GeneralLinearGroup.coe_diagonal_apply]
      simp only [t, Units.val_mk0])
    have htσ : natDiagGL n (a ∘ σ) = GeneralLinearGroup.diagonal fun i ↦ t (σ i) := Units.ext (by
      rw [natDiagGL_coe n (a ∘ σ) fun i ↦ ha (σ i), GeneralLinearGroup.coe_diagonal_apply]
      simp only [t, Units.val_mk0, Function.comp_apply])
    have key : natDiagGL n (a ∘ σ) =
        permutationGL σ⁻¹ * natDiagGL n a * (permutationGL σ⁻¹)⁻¹ := by
      rw [ht, htσ, permutationGL_mul_diagGL_mul_inv, inv_inv]
    rw [diagCoset_def, diagCoset_def]
    exact (HeckeCoset.mk_congr_val key).trans (mk_mul_mul_inv_of_mem_GLnZ hu _)
  · rw [diagCoset_of_not_pos ha, diagCoset_of_not_pos fun h ↦ ha fun i ↦ by simpa using h (σ⁻¹ i)]

/-- **Permuting the diagonal entries does not change the Hecke operator**: `T(a ∘ σ) = T(a)`. -/
theorem diagElem_comp_perm (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    diagElem (a ∘ σ) = diagElem a := by
  rw [diagElem_def, diagElem_def, diagCoset_comp_perm]

end HeckeRing.GLn
