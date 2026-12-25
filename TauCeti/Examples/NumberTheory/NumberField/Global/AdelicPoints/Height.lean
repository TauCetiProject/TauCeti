/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height

/-!
# Examples of heights on adelic points

The first example computes a value of the height on the adelic points of a group with a
representation, and the second explains the convention for that height in rank zero. The last two
compute the dual-augmented height of an explicit adelic matrix
(`Matrix.GeneralLinearGroup.dualAugmentedHeight`).

* The height of the identity of `GL₂(𝔸_ℚ)` for the standard representation is `√4 = 2`; its square
  satisfies the same inequalities as the height, but has the value `4` there.
* The Hilbert–Schmidt norm of the entries of an empty matrix and its inverse is `0`. This is why the
  height has a lower bound `1` in each local factor, which makes the height of a representation of
  rank zero equal to `1` (`TauCeti.AdelicPoints.height_of_rank_zero`).
* The dual-augmented height of the `1 × 1` matrix with entry an idele `u` has the factors
  `√(‖u‖ ^ 2 + ‖u⁻¹‖ ^ 2) ^ [K_w : ℝ]` at the infinite places and `max ‖u‖ ‖u⁻¹‖` at the finite
  places.
* The dual-augmented height of the matrix `[[1, t], [0, 1]]`, for an adele `t`, has the factors
  `√(4 + 2 ‖t‖ ^ 2) ^ [K_w : ℝ]` at the infinite places and `max 1 ‖t‖` at the finite places.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.AdelicHeight

open AdelicPoints GeneralLinear

/-- For the standard representation of `GL₂` over `ℚ`, the identity has height `2`. -/
theorem height_one_gl_two :
    height (BialgHom.id ℚ (coordinateHopfAlgebra ℚ 2))
      (1 : AdelicPoints (𝓞 ℚ) ℚ (coordinateHopfAlgebra ℚ 2)) = 2 := by
  rw [height_one, Module.finrank_self, pow_one, show (2 * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-- The empty Hilbert–Schmidt norm is `0`, while the height of a representation of rank zero is `1`
(`TauCeti.AdelicPoints.height_of_rank_zero`). -/
theorem sqrt_sum_entriesAndInv_fin_zero {F : Type*} [NormedField F] (g : GL (Fin 0) F) :
    √(∑ s, ‖g.entriesAndInv s‖ ^ 2) = 0 := by
  simp

variable {K : Type*} [Field K] [NumberField K]

/-- The dual-augmented height of the `1 × 1` adelic matrix with entry the idele `u`. -/
theorem dualAugmentedHeight_scalar_fin_one (u : 𝔸[K]ˣ) :
    (GeneralLinearGroup.scalar (Fin 1) u).dualAugmentedHeight =
      (∏ w : InfinitePlace K,
        √(‖(u : 𝔸[K]).1 w‖ ^ 2 + ‖(↑u⁻¹ : 𝔸[K]).1 w‖ ^ 2) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), max ‖(u : 𝔸[K]).2 v‖ ‖(↑u⁻¹ : 𝔸[K]).2 v‖ := by
  have hinl (p : Fin 1 × Fin 1) :
      (GeneralLinearGroup.scalar (Fin 1) u).entriesAndInv (.inl p) = u := by
    simp [Subsingleton.elim p.1 p.2]
  have hinr (p : Fin 1 × Fin 1) :
      (GeneralLinearGroup.scalar (Fin 1) u).entriesAndInv (.inr p) = ↑u⁻¹ := by
    rw [GeneralLinearGroup.entriesAndInv_inr, ← map_inv]
    simp [Subsingleton.elim p.1 p.2]
  rw [GeneralLinearGroup.dualAugmentedHeight_eq]
  congr 1
  · simp [Fintype.sum_sum_type, hinl, hinr]
  · refine finprod_congr fun v ↦ le_antisymm ?_ (max_le ?_ ?_)
    · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 ?_
      rintro (p | p)
      · rw [hinl]; exact le_max_left _ _
      · rw [hinr]; exact le_max_right _ _
    · simpa only [hinl] using norm_le_pi_norm
        (fun s ↦ ((GeneralLinearGroup.scalar (Fin 1) u).entriesAndInv s).2 v) (.inl (0, 0))
    · simpa only [hinr] using norm_le_pi_norm
        (fun s ↦ ((GeneralLinearGroup.scalar (Fin 1) u).entriesAndInv s).2 v) (.inr (0, 0))

/-- The dual-augmented height of the adelic matrix `[[1, t], [0, 1]]`. -/
theorem dualAugmentedHeight_upperRightHom (t : 𝔸[K]) :
    (GeneralLinearGroup.upperRightHom t).dualAugmentedHeight =
      (∏ w : InfinitePlace K, √(4 + 2 * ‖t.1 w‖ ^ 2) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), max 1 ‖t.2 v‖ := by
  have hl : ((GeneralLinearGroup.upperRightHom t : GL (Fin 2) 𝔸[K]) : Matrix _ _ 𝔸[K]) =
      !![1, t; 0, 1] := by
    simp
  have hr : (((GeneralLinearGroup.upperRightHom t)⁻¹ : GL (Fin 2) 𝔸[K]) : Matrix _ _ 𝔸[K]) =
      !![1, -t; 0, 1] := by
    rw [← AddChar.map_neg_eq_inv]
    simp
  rw [GeneralLinearGroup.dualAugmentedHeight_eq]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 2
    have h1 : ‖(1 : 𝔸[K]).1 w‖ = 1 := by
      rw [← AdeleRing.infiniteProj_apply, map_one, norm_one]
    have h0 : ‖(0 : 𝔸[K]).1 w‖ = 0 := by
      rw [← AdeleRing.infiniteProj_apply, map_zero, norm_zero]
    have hn : ‖(-t).1 w‖ = ‖t.1 w‖ := by
      rw [← AdeleRing.infiniteProj_apply, map_neg, norm_neg, AdeleRing.infiniteProj_apply]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      GeneralLinearGroup.entriesAndInv_inl, GeneralLinearGroup.entriesAndInv_inr, hl, hr,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, h1, h0, hn]
    ring
  · refine finprod_congr fun v ↦ ?_
    have h1 : ‖(1 : 𝔸[K]).2 v‖ = 1 := by
      rw [← AdeleRing.proj_apply, map_one, norm_one]
    have h0 : ‖(0 : 𝔸[K]).2 v‖ = 0 := by
      rw [← AdeleRing.proj_apply, map_zero, norm_zero]
    have hn : ‖(-t).2 v‖ = ‖t.2 v‖ := by
      rw [← AdeleRing.proj_apply, map_neg, norm_neg, AdeleRing.proj_apply]
    have hle (s) := norm_le_pi_norm
      (fun s ↦ ((GeneralLinearGroup.upperRightHom t).entriesAndInv s).2 v) s
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left _ _))).2 ?_
      simp only [Sum.forall, Prod.forall, Fin.forall_fin_two, GeneralLinearGroup.entriesAndInv_inl,
        GeneralLinearGroup.entriesAndInv_inr, hl, hr, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, h1, h0, hn, le_max_left, le_max_right,
        zero_le_one.trans (le_max_left _ _), and_self]
    · simpa only [GeneralLinearGroup.entriesAndInv_inl, hl, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, h1] using hle (.inl (0, 0))
    · simpa only [GeneralLinearGroup.entriesAndInv_inl, hl, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one] using hle (.inl (0, 1))

end TauCeti.AdelicHeight
