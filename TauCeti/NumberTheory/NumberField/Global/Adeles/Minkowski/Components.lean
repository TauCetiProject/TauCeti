/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.ProfileBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-!
# Bases of a given profile by archimedean and finite components

Reduction theory for `GL_n` over the adeles of a number field `K` gives, for each `y ∈ GL_n(𝔸)`,
rational bases `Y` of a profile `x ∈ ℤ^n` (`Matrix.GeneralLinearGroup.profileBases`):
`y⁻¹ Y δ_x⁻¹` lies in a compact set `M`, where `δ_x` is the dyadic diagonal. This file writes
this in the components `𝔸 = E_∞ × 𝔸_f`: `Y = y_∞ A₁ δ_x` over `E_∞` and `Y = y_f A₂` over `𝔸_f`,
for a pair `(A₁, A₂)` in the image of `M`. It also records two facts about the archimedean
component of `δ_x` used together with this: it is self-adjoint for any star structure, and the
entries of its inverse are bounded when the profile is bounded below.

## Main results

* `Matrix.GeneralLinearGroup.exists_mem_image_map_eq_of_mem_profileBases`: a basis of profile `x`
  by components.
* `TauCeti.star_dyadicDiagonal_fst`: `δ_x` is self-adjoint at the infinite places.
* `TauCeti.isCompact_matrix_univ_pi_closedBall`: the matrices over `E_∞` with entries in closed
  balls form a compact set.
* `TauCeti.norm_coe_inv_dyadicDiagonal_fst_apply_le`: the entries of `δ_x⁻¹` are bounded when the
  profile `x` is bounded below.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] {p : Type*} [Fintype p] [DecidableEq p]

/-- The archimedean component of a dyadic diagonal is self-adjoint, for any star structures on `E`
and `E_∞` compatible with `algebraMap`. -/
theorem star_dyadicDiagonal_fst [StarRing E] [StarRing (InfiniteAdeleRing E)]
    [StarModule E (InfiniteAdeleRing E)] (x : p → ℤ) :
    star (dyadicDiagonal E x).1 = (dyadicDiagonal E x).1 := by
  refine Units.ext ?_
  simp only [Units.coe_star, star_eq_conjTranspose, coe_dyadicDiagonal_fst,
    diagonal_conjTranspose]
  refine congrArg _ (funext fun i ↦ ?_)
  simp only [Pi.star_apply, ← algebraMap_star_comm, star_zpow₀, star_ofNat]

variable (E p) in
omit [NumberField E] [Fintype p] [DecidableEq p] in
/-- The matrices over `E_∞` whose entries have absolute value at most `r` at every infinite place
form a compact set. -/
theorem isCompact_matrix_univ_pi_closedBall (r : ℝ) :
    IsCompact ((Set.univ.pi fun w : InfinitePlace E ↦
      Metric.closedBall (0 : w.Completion) r).matrix : Set (Matrix p p (InfiniteAdeleRing E))) :=
  (isCompact_univ_pi fun w ↦ by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _).matrix

/-- If `d ≤ 2 x i`, then at every infinite place the entries of the row `i` of `δ_x⁻¹` have
absolute value at most `2 ^ (-(d / 2))`. -/
theorem norm_coe_inv_dyadicDiagonal_fst_apply_le {d : ℤ} {x : p → ℤ} {i : p} (h : d ≤ 2 * x i)
    (j : p) (w : InfinitePlace E) :
    ‖(((dyadicDiagonal E x).1⁻¹ : GL p (InfiniteAdeleRing E)) :
      Matrix p p (InfiniteAdeleRing E)) i j w‖ ≤ 2 ^ (-(d / 2)) := by
  have h_entry := norm_coe_dyadicDiagonal_fst_apply_le (E := E) (-x) i j w
  rw [dyadicDiagonal_neg, Prod.fst_inv] at h_entry
  refine h_entry.trans (zpow_le_zpow_right₀ (one_le_two (α := ℝ)) ?_)
  simp only [Pi.neg_apply]
  omega

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A basis of profile `x` by components.** If `Y` is a rational basis of profile `x` at `y` for
`M`, then `Y = y_∞ A₁ δ_x` over `E_∞` and `Y = y_f A₂` over `𝔸_f`, for a pair `(A₁, A₂)` in the
image of `M` in `GL_n(E_∞) × GL_n(𝔸_f)`. -/
theorem exists_mem_image_map_eq_of_mem_profileBases {M : Set (GL ι 𝔸[K])} {x : ι → ℤ}
    {y : GL ι 𝔸[K]} {Y : GL ι K} (hY : Y ∈ profileBases M x y) :
    ∃ A ∈ prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] '' M,
      map (algebraMap K (InfiniteAdeleRing K)) Y =
          (prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] y).1 * A.1 * (dyadicDiagonal K x).1 ∧
        map (algebraMap K 𝔸ᶠ[K]) Y = (prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] y).2 * A.2 := by
  let π := prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K]
  have h : (map (algebraMap K (InfiniteAdeleRing K)) Y, map (algebraMap K 𝔸ᶠ[K]) Y) =
      π y * π (y⁻¹ * map (algebraMap K 𝔸[K]) Y *
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹) * dyadicDiagonal K x := by
    have hYπ : π (map (algebraMap K 𝔸[K]) Y) =
        (map (algebraMap K (InfiniteAdeleRing K)) Y, map (algebraMap K 𝔸ᶠ[K]) Y) :=
      prodEquiv_apply ..
    rw [map_mul, map_mul, map_inv, map_inv, hYπ, dyadicDiagonal_def]
    simp only [π, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
  exact ⟨_, ⟨_, mem_profileBases.1 hY, rfl⟩, congrArg Prod.fst h,
    (congrArg Prod.snd h).trans (by rw [Prod.snd_mul, Prod.snd_mul, dyadicDiagonal_snd, mul_one])⟩

end Matrix.GeneralLinearGroup
