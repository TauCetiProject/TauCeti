/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# The gap between two subspaces

For submodules `U` and `V` of an inner product space admitting orthogonal projections `P_U` and
`P_V`, the *gap* between `U` and `V` is the operator norm `‖P_U - P_V‖`, and the *directed gap*
from `U` to `V` is `‖P_{Vᗮ} P_U‖`, which measures how far vectors of `U` of norm at most one can
stick out of `V`. The gap is symmetric, bounded by `1`, and vanishes exactly when `U = V`; it is
the quantity in which perturbation bounds for spectral subspaces are stated.

The main result is the sharp identity
`‖P_U - P_V‖ = max ‖P_{Vᗮ} P_U‖ ‖P_{Uᗮ} P_V‖`, with no completeness or dimension hypothesis.
It reduces gap estimates to estimates of the two directed gaps, and identifies the gap as a
measure of how far each subspace sticks out of the other. When `U` and `V` are finite-dimensional
of the same dimension, the two directed gaps coincide, so the gap is the single directed gap
`‖P_{Vᗮ} P_U‖`: the largest principal sine from `U` to `V`. This holds in an arbitrary ambient
inner product space, and fails without the dimension hypothesis, for instance for a line inside a
plane.

## Main definitions

* `Submodule.projectionGap U V`: the gap `‖P_U - P_V‖`.
* `Submodule.directedProjectionGap U V`: the directed gap `‖P_{Vᗮ} P_U‖`.

## Main results

* `Submodule.projectionGap_comm`: the gap is symmetric.
* `Submodule.directedProjectionGap_le_projectionGap`: each directed gap is at most the gap.
* `Submodule.projectionGap_eq_max`: the gap is the larger of the two directed gaps.
* `Submodule.directedProjectionGap_le_iff`: the directed gap from `U` to `V` is the least
  `s ≥ 0` with `‖P_{Vᗮ} u‖ ≤ s ‖u‖` for every `u ∈ U`.
* `Submodule.sqrt_one_sub_directedProjectionGap_sq_mul_norm_le` and
  `Submodule.directedProjectionGap_mul_le_mul_sqrt_iff`: the tangent form of the directed gap,
  `s c ≤ t √(1 - s²)` exactly when `c ‖P_{Vᗮ} u‖ ≤ t ‖P_V u‖` for every `u ∈ U`.
* `Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one`: if the directed gap from `U`
  to `V` is less than `1`, then `U ⊓ Vᗮ = ⊥`.
* `Submodule.rank_eq_of_projectionGap_lt_one`, `Submodule.finrank_eq_of_projectionGap_lt_one`:
  subspaces at gap less than `1` have the same rank, with no dimension hypothesis.
* `Submodule.directedProjectionGap_le_directedProjectionGap_of_rank_le`: for a
  finite-dimensional subspace and a subspace of at least its dimension, possibly infinite, the
  directed gap from the former is at most the directed gap from the latter.
* `Submodule.directedProjectionGap_comm_of_finrank_eq` and
  `Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq`: for finite-dimensional
  subspaces of equal dimension the two directed gaps agree, and the gap equals either of them.
* `Submodule.directedProjectionGap_eq_zero_iff`: the directed gap from `U` to `V` vanishes
  exactly when `U ≤ V`; consequently `Submodule.projectionGap_eq_zero_iff`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), §I.6.8.
* C. Davis, W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. **7** (1970).
* G. W. Stewart, J.-G. Sun, *Matrix Perturbation Theory*, Academic Press (1990), §I.5.
-/

public section

noncomputable section

namespace Submodule

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The gap `‖P_U - P_V‖` between two subspaces with orthogonal projections. -/
def projectionGap : ℝ :=
  ‖U.starProjection - V.starProjection‖

/-- The directed gap `‖P_{Vᗮ} P_U‖` from `U` to `V`: the supremum of the norm of the component
orthogonal to `V` of a vector of `U` with norm at most one. -/
def directedProjectionGap : ℝ :=
  ‖Vᗮ.starProjection ∘L U.starProjection‖

theorem projectionGap_def :
    projectionGap U V = ‖U.starProjection - V.starProjection‖ := (rfl)

theorem directedProjectionGap_def :
    directedProjectionGap U V = ‖Vᗮ.starProjection ∘L U.starProjection‖ := (rfl)

theorem projectionGap_nonneg : 0 ≤ projectionGap U V :=
  norm_nonneg _

theorem directedProjectionGap_nonneg : 0 ≤ directedProjectionGap U V :=
  norm_nonneg _

/-- The gap is symmetric. -/
theorem projectionGap_comm : projectionGap U V = projectionGap V U :=
  norm_sub_rev _ _

@[simp]
theorem projectionGap_self : projectionGap U U = 0 := by
  simp [projectionGap]

/-- Passing to orthogonal complements preserves the gap. -/
@[simp]
theorem projectionGap_orthogonal : projectionGap Uᗮ Vᗮ = projectionGap U V := by
  rw [projectionGap, starProjection_orthogonal', starProjection_orthogonal',
    sub_sub_sub_cancel_left, projectionGap_comm, projectionGap]

/-- Passing to orthogonal complements reverses the directed gap. -/
@[simp]
theorem directedProjectionGap_orthogonal :
    directedProjectionGap Vᗮ Uᗮ = directedProjectionGap U V := by
  rw [directedProjectionGap, directedProjectionGap, starProjection_orthogonal' Uᗮ,
    starProjection_orthogonal' U, sub_sub_cancel, norm_starProjection_comp_starProjection_comm]

/-- The directed gap from `U` to `V` is at most the gap. -/
theorem directedProjectionGap_le_projectionGap :
    directedProjectionGap U V ≤ projectionGap U V := by
  -- `P_{Vᗮ} P_U = P_{Vᗮ} (P_U - P_V)`, and `P_{Vᗮ}` has norm at most one.
  have h : Vᗮ.starProjection ∘L U.starProjection =
      Vᗮ.starProjection ∘L (U.starProjection - V.starProjection) := by
    rw [comp_sub, (isOrtho_orthogonal_left V).starProjection_comp_starProjection, sub_zero]
  rw [directedProjectionGap, h]
  exact (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (starProjection_norm_le _))

/-- The directed gap from `U` to `V` is at most `1`. -/
theorem directedProjectionGap_le_one : directedProjectionGap U V ≤ 1 :=
  (opNorm_comp_le _ _).trans <| (mul_le_mul (starProjection_norm_le _)
    (starProjection_norm_le _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- **The sharp projection-gap identity**: the gap between two subspaces is the larger of the two
directed gaps, `‖P_U - P_V‖ = max ‖P_{Vᗮ} P_U‖ ‖P_{Uᗮ} P_V‖`. -/
theorem projectionGap_eq_max :
    projectionGap U V = max (directedProjectionGap U V) (directedProjectionGap V U) := by
  -- Each directed term is a compression of `P_U - P_V`, which gives the lower bound. For the
  -- upper bound, `P_U - P_V = P_{Vᗮ} P_U - P_V P_{Uᗮ}`, where the two terms take values in the
  -- orthogonal subspaces `Vᗮ` and `V` and act on the orthogonal components `P_U x` and
  -- `P_{Uᗮ} x`, so the Pythagorean theorem applies; the adjoint-free identity
  -- `‖P_U P_V‖ = ‖P_V P_U‖` handles the second term.
  refine le_antisymm ?_ (max_le (directedProjectionGap_le_projectionGap U V)
    (projectionGap_comm U V ▸ directedProjectionGap_le_projectionGap V U))
  set m := max (directedProjectionGap U V) (directedProjectionGap V U)
  have hm : 0 ≤ m := le_max_of_le_left (directedProjectionGap_nonneg U V)
  refine opNorm_le_bound _ hm fun x => ?_
  -- Split `(P_U - P_V) x = s - t` with `s = P_{Vᗮ} P_U x ∈ Vᗮ` and `t = P_V P_{Uᗮ} x ∈ V`.
  set s := Vᗮ.starProjection (U.starProjection x)
  set t := V.starProjection (Uᗮ.starProjection x)
  have hsplit : (U.starProjection - V.starProjection) x = s - t := by
    simp only [s, t, sub_apply, starProjection_orthogonal_val, map_sub]
    abel
  have horth : ⟪s, t⟫_𝕜 = 0 :=
    inner_left_of_mem_orthogonal (V.starProjection_apply_mem _) (Vᗮ.starProjection_apply_mem _)
  -- `s` is the directed sine map of `U` applied to `P_U x`, and `t` the adjoint directed sine map
  -- of `V` applied to `P_{Uᗮ} x`.
  have hs : ‖s‖ ≤ m * ‖U.starProjection x‖ := by
    have : s = (Vᗮ.starProjection ∘L U.starProjection) (U.starProjection x) := by
      rw [comp_apply, starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x)]
    rw [this]
    exact (le_opNorm _ _).trans (by gcongr; exact le_max_left _ _)
  have ht : ‖t‖ ≤ m * ‖Uᗮ.starProjection x‖ := by
    have : t = (V.starProjection ∘L Uᗮ.starProjection) (Uᗮ.starProjection x) := by
      rw [comp_apply, starProjection_eq_self_iff.mpr (Uᗮ.starProjection_apply_mem x)]
    rw [this]
    refine (le_opNorm _ _).trans ?_
    rw [norm_starProjection_comp_starProjection_comm]
    gcongr
    exact le_max_right _ _
  have hsq : ‖(U.starProjection - V.starProjection) x‖ ^ 2 ≤ (m * ‖x‖) ^ 2 := by
    calc ‖(U.starProjection - V.starProjection) x‖ ^ 2 = ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
          rw [hsplit, norm_sub_eq_norm_add (inner_eq_zero_symm.mp horth), sq, sq, sq,
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      _ ≤ (m * ‖U.starProjection x‖) ^ 2 + (m * ‖Uᗮ.starProjection x‖) ^ 2 := by
          gcongr
      _ = (m * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← norm_sq_eq_add_norm_sq_starProjection]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- The gap between two subspaces is at most `1`. -/
theorem projectionGap_le_one : projectionGap U V ≤ 1 := by
  rw [projectionGap_eq_max]
  exact max_le (directedProjectionGap_le_one U V) (directedProjectionGap_le_one V U)

/-- The directed gap from `U` to `V` vanishes exactly when `U` is contained in `V`. -/
@[simp]
theorem directedProjectionGap_eq_zero_iff : directedProjectionGap U V = 0 ↔ U ≤ V := by
  rw [directedProjectionGap, norm_eq_zero, starProjection_comp_starProjection_eq_zero_iff,
    isOrtho_comm, isOrtho_iff_le, orthogonal_orthogonal]

@[simp]
theorem directedProjectionGap_self : directedProjectionGap U U = 0 :=
  (directedProjectionGap_eq_zero_iff U U).2 le_rfl

/-- The gap between `U` and `V` vanishes exactly when `U = V`. -/
@[simp]
theorem projectionGap_eq_zero_iff : projectionGap U V = 0 ↔ U = V := by
  rw [projectionGap_eq_max, le_antisymm_iff (b := V)]
  simp only [← directedProjectionGap_eq_zero_iff]
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left _ _) (directedProjectionGap_nonneg U V),
      le_antisymm (h ▸ le_max_right _ _) (directedProjectionGap_nonneg V U)⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, max_self]

/-- For `s ≥ 0`, the directed gap from `U` to `V` is at most `s` exactly when every vector of `U`
has its component orthogonal to `V` bounded by `s` times its norm. -/
theorem directedProjectionGap_le_iff {s : ℝ} (hs : 0 ≤ s) :
    directedProjectionGap U V ≤ s ↔ ∀ u ∈ U, ‖Vᗮ.starProjection u‖ ≤ s * ‖u‖ := by
  rw [directedProjectionGap, opNorm_le_iff hs]
  refine ⟨fun h u hu => ?_, fun h x => ?_⟩
  · simpa [starProjection_eq_self_iff.mpr hu] using h u
  · exact (h _ (U.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (U.norm_starProjection_apply_le x) hs)

/-- **The tangent form of the directed gap.** With `s` the directed gap from `U` to `V`, every
vector `u` of `U` satisfies `√(1 - s²) ‖P_{Vᗮ} u‖ ≤ s ‖P_V u‖`: when `s < 1` and `P_V u ≠ 0`, the
tangent of the angle between `u` and `V` is at most `s / √(1 - s²)`. -/
theorem sqrt_one_sub_directedProjectionGap_sq_mul_norm_le {u : E} (hu : u ∈ U) :
    √(1 - directedProjectionGap U V ^ 2) * ‖Vᗮ.starProjection u‖ ≤
      directedProjectionGap U V * ‖V.starProjection u‖ := by
  set s := directedProjectionGap U V
  have hs0 : 0 ≤ s := directedProjectionGap_nonneg U V
  have hs1 : s ≤ 1 := directedProjectionGap_le_one U V
  -- `‖P_{Vᗮ} u‖ ≤ s ‖u‖` and Pythagoras give `(1 - s²) ‖P_{Vᗮ} u‖² ≤ s² ‖P_V u‖²`.
  have hq := (directedProjectionGap_le_iff U V hs0).mp le_rfl u hu
  have hpq := norm_sq_eq_add_norm_sq_starProjection u V
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
  nlinarith [mul_self_le_mul_self (norm_nonneg _) hq]

/-- **The directed gap as a tangent bound.** For `t ≥ 0`, the directed gap `s` from `U` to `V`
satisfies `s c ≤ t √(1 - s²)` exactly when every vector `u` of `U` satisfies
`c ‖P_{Vᗮ} u‖ ≤ t ‖P_V u‖`. For `c > 0` and `s < 1` both sides say that the tangent
`s / √(1 - s²)` of the largest principal angle from `U` to `V` is at most `t / c`; for `c < 0`
both sides hold. -/
theorem directedProjectionGap_mul_le_mul_sqrt_iff {c t : ℝ} (ht : 0 ≤ t) :
    directedProjectionGap U V * c ≤ t * √(1 - directedProjectionGap U V ^ 2) ↔
      ∀ u ∈ U, c * ‖Vᗮ.starProjection u‖ ≤ t * ‖V.starProjection u‖ := by
  set s := directedProjectionGap U V
  have hs0 : 0 ≤ s := directedProjectionGap_nonneg U V
  rcases lt_or_ge c 0 with hc | hc
  · exact iff_of_true ((mul_nonpos_of_nonneg_of_nonpos hs0 hc.le).trans (by positivity))
      fun u _ ↦ (mul_nonpos_of_nonpos_of_nonneg hc.le (norm_nonneg _)).trans (by positivity)
  have hs1 : s ≤ 1 := directedProjectionGap_le_one U V
  have hr : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  constructor
  · intro h u hu
    have hW := sqrt_one_sub_directedProjectionGap_sq_mul_norm_le U V hu
    rcases (Real.sqrt_nonneg (1 - s ^ 2)).eq_or_lt with hr0 | hrpos
    · -- If `√(1 - s²) = 0`, then `s = 1` and the hypothesis forces `c = 0`.
      rw [← hr0] at h hr
      have hc0 : c = 0 := by nlinarith
      simpa [hc0] using mul_nonneg ht (norm_nonneg (V.starProjection u))
    · -- `√(1 - s²) c ‖P_{Vᗮ} u‖ ≤ c s ‖P_V u‖ ≤ √(1 - s²) t ‖P_V u‖`.
      refine le_of_mul_le_mul_left ?_ hrpos
      nlinarith [mul_le_mul_of_nonneg_left hW hc,
        mul_le_mul_of_nonneg_right h (norm_nonneg (V.starProjection u))]
  · intro h
    -- Squared, the hypothesis reads `c² ‖P_{Vᗮ} u‖² ≤ t² ‖P_V u‖²`; with Pythagoras this gives
    -- `‖P_{Vᗮ} u‖ ≤ t / √(c² + t²) ‖u‖`, so `s² (c² + t²) ≤ t²`.
    have h2 : s ^ 2 * c ^ 2 ≤ t ^ 2 * (1 - s ^ 2) := by
      rcases (add_nonneg (sq_nonneg c) (sq_nonneg t)).eq_or_lt with hct | hct
      · have hc0 : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg t]
        have ht0 : t = 0 := by nlinarith [sq_nonneg c, sq_nonneg t]
        simp [hc0, ht0]
      have hD : 0 < √(c ^ 2 + t ^ 2) := Real.sqrt_pos.2 hct
      have hD2 : √(c ^ 2 + t ^ 2) ^ 2 = c ^ 2 + t ^ 2 := Real.sq_sqrt hct.le
      have hle : s ≤ t / √(c ^ 2 + t ^ 2) := by
        refine (directedProjectionGap_le_iff U V (by positivity)).mpr fun u hu => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hD]
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
        have hpq := norm_sq_eq_add_norm_sq_starProjection u V
        have := mul_self_le_mul_self (by positivity) (h u hu)
        rw [mul_pow, mul_pow, hD2, hpq]
        nlinarith
      rw [le_div_iff₀ hD] at hle
      have := mul_self_le_mul_self (by positivity) hle
      nlinarith
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, hr]
    exact h2

/-- If the directed gap `‖P_{Vᗮ} P_U‖` from `U` to `V` is less than `1`, then no nonzero vector of
`U` is orthogonal to `V`. -/
theorem disjoint_orthogonal_of_directedProjectionGap_lt_one (h : directedProjectionGap U V < 1) :
    Disjoint U Vᗮ := by
  refine disjoint_def.2 fun x hxU hxV ↦ ?_
  -- `x = P_{Vᗮ} x`, so `‖x‖ ≤ s ‖x‖` with `s < 1`.
  have hx := (directedProjectionGap_le_iff U V (directedProjectionGap_nonneg U V)).1 le_rfl x hxU
  rw [starProjection_eq_self_iff.2 hxV] at hx
  exact norm_eq_zero.1 <| le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x)

/-- Two subspaces at gap less than `1` have the same rank. In particular, the rank of the range of
an orthogonal projection is locally constant in the operator norm. -/
theorem rank_eq_of_projectionGap_lt_one (h : projectionGap U V < 1) :
    Module.rank 𝕜 U = Module.rank 𝕜 V :=
  le_antisymm
    (rank_le_of_disjoint_orthogonal U V <| disjoint_orthogonal_of_directedProjectionGap_lt_one U V
      ((directedProjectionGap_le_projectionGap U V).trans_lt h))
    (rank_le_of_disjoint_orthogonal V U <| disjoint_orthogonal_of_directedProjectionGap_lt_one V U
      ((directedProjectionGap_le_projectionGap V U).trans_lt (projectionGap_comm U V ▸ h)))

/-- Two subspaces at gap less than `1` have the same `finrank`. Both sides are `0` when the
subspaces are infinite-dimensional. -/
theorem finrank_eq_of_projectionGap_lt_one (h : projectionGap U V < 1) :
    Module.finrank 𝕜 U = Module.finrank 𝕜 V :=
  congr_arg Cardinal.toNat (rank_eq_of_projectionGap_lt_one U V h)

/-- For a finite-dimensional subspace `V` and a subspace `U` with `dim V ≤ dim U`, the directed gap
from `V` to `U` is at most the directed gap from `U` to `V`: `‖P_{Uᗮ} P_V‖ ≤ ‖P_{Vᗮ} P_U‖`. The
subspace `U` may be infinite-dimensional. -/
theorem directedProjectionGap_le_directedProjectionGap_of_rank_le [FiniteDimensional 𝕜 V]
    (h : Module.rank 𝕜 V ≤ Module.rank 𝕜 U) :
    directedProjectionGap V U ≤ directedProjectionGap U V := by
  -- If the directed gap from `U` to `V` is less than `1`, then `U` embeds in `V`.
  rcases lt_or_ge (directedProjectionGap U V) 1 with h1 | h1
  swap
  · exact (directedProjectionGap_le_one V U).trans h1
  have : FiniteDimensional 𝕜 U := Module.rank_lt_aleph0_iff.1 <|
    (rank_le_of_disjoint_orthogonal U V
      (disjoint_orthogonal_of_directedProjectionGap_lt_one U V h1)).trans_lt
      (Module.rank_lt_aleph0 𝕜 V)
  -- By the Pythagorean theorem, `‖P_{Vᗮ} u‖ ≤ s ‖u‖` is `(1 - s²) ‖u‖² ≤ ‖P_V u‖²`.
  set s := directedProjectionGap U V
  have hs : 0 ≤ s := directedProjectionGap_nonneg U V
  have hU : ∀ u ∈ U, (1 - s ^ 2) * ‖u‖ ^ 2 ≤ ‖V.starProjection u‖ ^ 2 := fun u hu => by
    have h₁ := (directedProjectionGap_le_iff U V hs).mp le_rfl u hu
    have h₂ := norm_sq_eq_add_norm_sq_starProjection u V
    nlinarith [norm_nonneg (Vᗮ.starProjection u), norm_nonneg u]
  refine (directedProjectionGap_le_iff V U hs).mpr fun v hv => ?_
  have h₁ := mul_norm_sq_le_norm_starProjection_sq_of_finrank_le U V
    (Module.finrank_le_finrank_of_rank_le_rank (by simpa using h) (Module.rank_lt_aleph0 𝕜 U)) hU hv
  have h₂ := norm_sq_eq_add_norm_sq_starProjection v U
  have : ‖Uᗮ.starProjection v‖ ^ 2 ≤ (s * ‖v‖) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this

/-- For finite-dimensional subspaces of equal dimension, the directed gap from `U` to `V` equals
the directed gap from `V` to `U`: `‖P_{Vᗮ} P_U‖ = ‖P_{Uᗮ} P_V‖`. The ambient space is arbitrary.
Without the dimension hypothesis this fails: for a line `U` inside a plane `V` the first gap is
`0` and the second is `1`. -/
theorem directedProjectionGap_comm_of_finrank_eq [FiniteDimensional 𝕜 U]
    [FiniteDimensional 𝕜 V] (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    directedProjectionGap U V = directedProjectionGap V U := by
  have h' : Module.rank 𝕜 U = Module.rank 𝕜 V := by
    rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, h]
  exact le_antisymm (directedProjectionGap_le_directedProjectionGap_of_rank_le V U h'.le)
    (directedProjectionGap_le_directedProjectionGap_of_rank_le U V h'.ge)

/-- **The equal-rank sine identity**: for finite-dimensional subspaces of equal dimension, the
gap is the directed gap, `‖P_U - P_V‖ = ‖P_{Vᗮ} P_U‖`. -/
theorem projectionGap_eq_directedProjectionGap_of_finrank_eq [FiniteDimensional 𝕜 U]
    [FiniteDimensional 𝕜 V] (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    projectionGap U V = directedProjectionGap U V := by
  rw [projectionGap_eq_max, directedProjectionGap_comm_of_finrank_eq U V h, max_self]

end Submodule
