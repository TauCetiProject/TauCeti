/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# The centered scatter operator of a finite family

Let `z : ι → E` be a finite family of points in an inner product space over `ℝ` or `ℂ`, with
mean `m = TauCeti.finiteMean 𝕜 z`. Its (unnormalized) *centered scatter operator* is

`S(z) = ∑ᵢ (zᵢ - m) ⊗ (zᵢ - m)`, that is `S(z) x = ∑ᵢ ⟪zᵢ - m, x⟫ (zᵢ - m)`.

Divided by the number of points it is the empirical covariance operator of the sample `z`. It is
the frame operator of the centered family `zᵢ - m`, so it is positive with quadratic form
`Re ⟪S(z) x, x⟫ = ∑ᵢ ‖⟪zᵢ - m, x⟫‖²`.

The main identity is the exact rank-one update when a point `y` is appended to a family `z` of
`n` points: writing `(z, y)` for the extended family `Fin.snoc z y`,

`S(z, y) = S(z) + n / (n + 1) · (y - m) ⊗ (y - m)`,

so the scatter operator only grows, in the Loewner order, as points are added. It comes from the
decomposition of the scatter about an arbitrary centre `p`,
`∑ᵢ (zᵢ - p) ⊗ (zᵢ - p) = S(z) + card ι · (m - p) ⊗ (m - p)` (the König–Huygens identity),
together with the update `m + (n + 1)⁻¹ (y - m)` of the mean (`TauCeti.finiteMean_snoc`).

The same decomposition, applied to each fibre of a map `g : ι → κ` about the mean `m` of `z`,
splits the scatter into a within-group and a between-group part,

`S(z) = ∑ₖ S(z|ₖ) + ∑ₖ nₖ (mₖ - m) ⊗ (mₖ - m)`,

where `z|ₖ` is the subfamily of the `nₖ` points in the fibre over `k` and `mₖ` its mean. For two
groups the between-group part is the single rank-one operator `n₁ n₀ / n · (m₁ - m₀) ⊗ (m₁ - m₀)`.

## Main declarations

* `TauCeti.centeredScatter`: the centered scatter operator `S(z)`.
* `TauCeti.toLinearMap_centeredScatter`: `S(z)` is the frame operator of the centered family.
* `TauCeti.sum_rankOne_sub_eq_centeredScatter_add`: the scatter about an arbitrary centre.
* `TauCeti.centeredScatter_sub_finiteMean_fiber`: the sum of the scatter operators of the groups
  of a family is the scatter operator of the family centred at its group means.
* `TauCeti.re_inner_centeredScatter_apply_self`, `TauCeti.isPositive_centeredScatter`: the
  quadratic form of `S(z)`, and its positivity.
* `TauCeti.centeredScatter_eq_sum_centeredScatter_fiber_add_sum_rankOne`: the between-within
  decomposition over the fibres of a map.
* `TauCeti.centeredScatter_eq_sum_centeredScatter_fiber_add_rankOne`: its form for two groups.
* `TauCeti.centeredScatter_snoc`: the rank-one update when a point is appended.
* `TauCeti.re_inner_centeredScatter_snoc_apply_self`: the corresponding update of the quadratic
  form.
* `TauCeti.centeredScatter_le_centeredScatter_snoc`: appending a point increases `S(z)` in the
  Loewner order.

## References

* K. V. Mardia, J. T. Kent, J. M. Bibby, *Multivariate Analysis*, Academic Press (1979), §1.4
  (the sample covariance matrix).
-/

public section

open Finset InnerProductSpace
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The centered scatter operator `∑ᵢ (zᵢ - m) ⊗ (zᵢ - m)` of a finite family `z`, where
`m = finiteMean 𝕜 z` is its mean: it sends `x` to `∑ᵢ ⟪zᵢ - m, x⟫ (zᵢ - m)`. -/
noncomputable def centeredScatter (z : ι → E) : E →L[𝕜] E :=
  ∑ i, rankOne 𝕜 (z i - finiteMean 𝕜 z) (z i - finiteMean 𝕜 z)

theorem centeredScatter_def (z : ι → E) :
    centeredScatter 𝕜 z = ∑ i, rankOne 𝕜 (z i - finiteMean 𝕜 z) (z i - finiteMean 𝕜 z) :=
  (rfl)

@[simp]
theorem centeredScatter_apply (z : ι → E) (x : E) :
    centeredScatter 𝕜 z x = ∑ i, ⟪z i - finiteMean 𝕜 z, x⟫_𝕜 • (z i - finiteMean 𝕜 z) := by
  simp only [centeredScatter_def, _root_.sum_apply, rankOne_apply]

/-- The centered scatter operator is the frame operator of the centered family `zᵢ - m`,
where `m` is the mean of `z`. -/
theorem toLinearMap_centeredScatter (z : ι → E) :
    (centeredScatter 𝕜 z : E →ₗ[𝕜] E) = frameOperator 𝕜 fun i ↦ z i - finiteMean 𝕜 z := by
  ext x
  simp

/-- **The scatter about an arbitrary centre** (König–Huygens). Measured from a point `p`, the
scatter of a finite family exceeds the centered scatter by `card ι` times the rank-one operator
of the displacement `m - p` of the mean. -/
theorem sum_rankOne_sub_eq_centeredScatter_add (z : ι → E) (p : E) :
    ∑ i, rankOne 𝕜 (z i - p) (z i - p) =
      centeredScatter 𝕜 z +
        (Fintype.card ι : 𝕜) • rankOne 𝕜 (finiteMean 𝕜 z - p) (finiteMean 𝕜 z - p) := by
  rw [centeredScatter_def]
  set m := finiteMean 𝕜 z
  have hsum : ∑ i, (z i - m) = 0 := sum_sub_finiteMean z
  have hz : ∀ i, z i - p = (z i - m) + (m - p) := fun i ↦ by abel
  -- Expand `zᵢ - p = (zᵢ - m) + (m - p)` bilinearly: each cross term sums to a rank-one operator
  -- with `∑ᵢ (zᵢ - m) = 0` in one slot, so it vanishes.
  simp_rw [hz, map_add, add_apply, sum_add_distrib, ← _root_.sum_apply, ← map_sum, hsum]
  simp [← Nat.cast_smul_eq_nsmul 𝕜]

/-- **The within-group scatter.** For a family split into groups, the fibres of a map `g`, the
sum of the centered scatter operators of the groups is the scatter operator of the family centred
at its group means, `∑ᵢ (zᵢ - m_{g i}) ⊗ (zᵢ - m_{g i})`. -/
theorem centeredScatter_sub_finiteMean_fiber {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : ι → κ) (z : ι → E) :
    centeredScatter 𝕜 (fun i ↦ z i - finiteMean 𝕜 fun j : {j // g j = g i} ↦ z j) =
      ∑ k, centeredScatter 𝕜 fun i : {i // g i = k} ↦ z i := by
  simp only [centeredScatter_def, finiteMean_sub_finiteMean_fiber, sub_zero]
  exact (sum_fiberwise_apply g fun i k ↦ rankOne 𝕜 (z i - finiteMean 𝕜 fun j : {j // g j = k} ↦ z j)
    (z i - finiteMean 𝕜 fun j : {j // g j = k} ↦ z j)).symm

/-- **The quadratic form of the centered scatter operator.**
`Re ⟪S(z) x, x⟫ = ∑ᵢ ‖⟪zᵢ - m, x⟫‖²`, where `m` is the mean of `z`. -/
theorem re_inner_centeredScatter_apply_self (z : ι → E) (x : E) :
    RCLike.re ⟪centeredScatter 𝕜 z x, x⟫_𝕜 = ∑ i, ‖⟪z i - finiteMean 𝕜 z, x⟫_𝕜‖ ^ 2 := by
  rw [← ContinuousLinearMap.coe_coe, toLinearMap_centeredScatter,
    re_inner_frameOperator_apply_self]

/-- The centered scatter operator is positive. -/
theorem isPositive_centeredScatter (z : ι → E) : (centeredScatter 𝕜 z).IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, toLinearMap_centeredScatter]
  exact isPositive_frameOperator _

section Fiber

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The between-within decomposition of the scatter.** Split a finite family `z` into the
fibres of a map `g`. Its centered scatter operator is the sum of the centered scatter operators
of the fibres, each about its own mean (the within-group scatter), plus the sum over the fibres
of their sizes times the rank-one operators of the displacements of their means from the mean
of `z` (the between-group scatter). -/
theorem centeredScatter_eq_sum_centeredScatter_fiber_add_sum_rankOne (g : ι → κ) (z : ι → E) :
    centeredScatter 𝕜 z =
      ∑ k, centeredScatter 𝕜 (fun i : {i // g i = k} ↦ z i) +
        ∑ k, (Fintype.card {i // g i = k} : 𝕜) •
          rankOne 𝕜 (finiteMean 𝕜 (fun i : {i // g i = k} ↦ z i) - finiteMean 𝕜 z)
            (finiteMean 𝕜 (fun i : {i // g i = k} ↦ z i) - finiteMean 𝕜 z) := by
  rw [← sum_add_distrib, centeredScatter_def, ← Fintype.sum_fiberwise g]
  exact sum_congr rfl fun k _ ↦ sum_rankOne_sub_eq_centeredScatter_add _ _

/-- **The between-within decomposition of the scatter for two groups.** Split a finite family
`z` into the points with `g i = true`, `n₁` of them with mean `m₁`, and the points with
`g i = false`, `n₀` of them with mean `m₀`. Its centered scatter operator is the sum of the
centered scatter operators of the two groups plus `n₁ n₀ / n` times `(m₁ - m₀) ⊗ (m₁ - m₀)`,
where `n` is the size of `z`. When a group is empty both the factor `n₁ n₀ / n` and its
contribution vanish. -/
theorem centeredScatter_eq_sum_centeredScatter_fiber_add_rankOne (g : ι → Bool) (z : ι → E) :
    centeredScatter 𝕜 z =
      ∑ b, centeredScatter 𝕜 (fun i : {i // g i = b} ↦ z i) +
        ((Fintype.card {i // g i = true} * Fintype.card {i // g i = false} : 𝕜) /
            Fintype.card ι) •
          rankOne 𝕜
            (finiteMean 𝕜 (fun i : {i // g i = true} ↦ z i) -
              finiteMean 𝕜 (fun i : {i // g i = false} ↦ z i))
            (finiteMean 𝕜 (fun i : {i // g i = true} ↦ z i) -
              finiteMean 𝕜 (fun i : {i // g i = false} ↦ z i)) := by
  rw [centeredScatter_eq_sum_centeredScatter_fiber_add_sum_rankOne g z, Fintype.sum_bool
    (fun b ↦ (Fintype.card {i // g i = b} : 𝕜) • rankOne 𝕜 _ _)]
  congr 1
  set n₁ := Fintype.card {i // g i = true}
  set n₀ := Fintype.card {i // g i = false}
  set m₁ := finiteMean 𝕜 (fun i : {i // g i = true} ↦ z i)
  set m₀ := finiteMean 𝕜 (fun i : {i // g i = false} ↦ z i)
  set m := finiteMean 𝕜 z
  have hcard : n₁ + n₀ = Fintype.card ι := by
    simp only [n₁, n₀, Fintype.card_subtype, Bool.eq_false_iff]
    exact card_filter_add_card_filter_not _
  have hmean : (n₁ : 𝕜) • m₁ + (n₀ : 𝕜) • m₀ = (Fintype.card ι : 𝕜) • m := by
    simpa using sum_card_smul_finiteMean_fiber (R := 𝕜) g z
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · obtain ⟨h₁, h₀⟩ : n₁ = 0 ∧ n₀ = 0 := by omega
    simp [h₁, h₀]
  -- Measured from `m`, the group means are displaced by `(n₀ / n) • (m₁ - m₀)` and
  -- `-(n₁ / n) • (m₁ - m₀)`; we clear the denominator `n * n`.
  have hn' : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h₁ : (Fintype.card ι : 𝕜) • (m₁ - m) = (n₀ : 𝕜) • (m₁ - m₀) := by
    rw [smul_sub, ← hmean, ← hcard, Nat.cast_add]
    module
  have h₀ : (Fintype.card ι : 𝕜) • (m₀ - m) = (n₁ : 𝕜) • (m₀ - m₁) := by
    rw [smul_sub, ← hmean, ← hcard, Nat.cast_add]
    module
  have hr₁ := congrArg (fun v ↦ rankOne 𝕜 v v) h₁
  have hr₀ := congrArg (fun v ↦ rankOne 𝕜 v v) h₀
  simp only [map_smul, map_smulₛₗ, map_natCast, smul_apply, smul_smul] at hr₁ hr₀
  have hswap : rankOne 𝕜 (m₀ - m₁) (m₀ - m₁) = rankOne 𝕜 (m₁ - m₀) (m₁ - m₀) := by
    rw [← neg_sub m₁ m₀]
    simp only [map_neg, neg_apply, neg_neg]
  rw [hswap] at hr₀
  apply smul_right_injective _ (mul_ne_zero hn' hn')
  simp only [smul_add, smul_comm ((Fintype.card ι : 𝕜) * Fintype.card ι), hr₁, hr₀, smul_smul,
    ← add_smul]
  congr 1
  rw [← hcard, Nat.cast_add] at hn' ⊢
  field_simp
  ring

end Fiber

/-- The weight `n / (n + 1)` of the rank-one update is real. -/
private theorem natCast_div_natCast_add_one_eq_ofReal (n : ℕ) :
    (n : 𝕜) / ((n : 𝕜) + 1) = ((n / (n + 1) : ℝ) : 𝕜) := by
  simp only [RCLike.ofReal_div, RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_one]

/-- **Appending a point to a family.** If `y` is appended to a family `z` of `n` points with
mean `m`, the centered scatter operator grows by the rank-one operator
`n / (n + 1) · (y - m) ⊗ (y - m)`. -/
theorem centeredScatter_snoc {n : ℕ} (z : Fin n → E) (y : E) :
    centeredScatter 𝕜 (Fin.snoc z y : Fin (n + 1) → E) =
      centeredScatter 𝕜 z +
        ((n : 𝕜) / ((n : 𝕜) + 1)) • rankOne 𝕜 (y - finiteMean 𝕜 z) (y - finiteMean 𝕜 z) := by
  set m := finiteMean 𝕜 z
  set d := y - m with hd
  have hn : (n : 𝕜) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  -- The new mean is `m + c • d` with `c = (n + 1)⁻¹`; measured from it, the old points are
  -- displaced by `(-c) • d` and the new point by `(1 - c) • d`.
  have hmean : finiteMean 𝕜 (Fin.snoc z y : Fin (n + 1) → E) = m + ((n : 𝕜) + 1)⁻¹ • d :=
    finiteMean_snoc z y
  have hold : m - (m + ((n : 𝕜) + 1)⁻¹ • d) = (-((n : 𝕜) + 1)⁻¹) • d := by
    rw [neg_smul]; abel
  have hnew : y - (m + ((n : 𝕜) + 1)⁻¹ • d) = (1 - ((n : 𝕜) + 1)⁻¹) • d := by
    rw [sub_smul, one_smul, hd]; abel
  rw [centeredScatter_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hmean, sum_rankOne_sub_eq_centeredScatter_add, Fintype.card_fin, hold, hnew, add_assoc]
  simp only [map_smul, map_smulₛₗ, smul_apply, smul_smul, ← add_smul, map_neg, map_sub, map_one,
    map_inv₀, map_add, map_natCast]
  congr 2
  field_simp
  ring

/-- **The quadratic form after appending a point.** Appending `y` to a family `z` of `n` points
with mean `m` adds `n / (n + 1) · ‖⟪y - m, x⟫‖²` to the quadratic form of the centered scatter
operator. -/
theorem re_inner_centeredScatter_snoc_apply_self {n : ℕ} (z : Fin n → E) (y x : E) :
    RCLike.re ⟪centeredScatter 𝕜 (Fin.snoc z y : Fin (n + 1) → E) x, x⟫_𝕜 =
      RCLike.re ⟪centeredScatter 𝕜 z x, x⟫_𝕜 +
        n / (n + 1) * ‖⟪y - finiteMean 𝕜 z, x⟫_𝕜‖ ^ 2 := by
  rw [centeredScatter_snoc, natCast_div_natCast_add_one_eq_ofReal]
  simp only [add_apply, smul_apply, rankOne_apply, inner_add_left, inner_smul_left,
    RCLike.conj_ofReal, RCLike.conj_mul, map_add]
  norm_cast

/-- **Monotonicity of the scatter.** Appending a point to a family increases its centered scatter
operator in the Loewner order. -/
theorem centeredScatter_le_centeredScatter_snoc {n : ℕ} (z : Fin n → E) (y : E) :
    centeredScatter 𝕜 z ≤ centeredScatter 𝕜 (Fin.snoc z y : Fin (n + 1) → E) := by
  rw [ContinuousLinearMap.le_def, centeredScatter_snoc, add_sub_cancel_left]
  refine (isPositive_rankOne_self _).smul_of_nonneg ?_
  rw [natCast_div_natCast_add_one_eq_ofReal]
  exact RCLike.ofReal_nonneg.mpr (by positivity)

end TauCeti
