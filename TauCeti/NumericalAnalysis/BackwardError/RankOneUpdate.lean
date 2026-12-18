/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.InnerProduct
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rounding errors in rank-one updates and reflectors

The rank-one update `(I - a bᵀ) x = x - a (bᵀ x)` is the kernel of every Householder reflector.
It is computed by a computed inner product `s ≈ bᵀ x`, in any order of the additions, followed
by `yᵢ = ∘(xᵢ - ∘(aᵢ s))`. Under the standard model with unit roundoff `u` and `(m + 2) u < 1`
the computed `y` satisfies `|y - (x - a bᵀ x)| ≤ γ_(m+2) (|x| + |a| |b|ᵀ |x|)` entrywise, and
`‖y - (x - a bᵀ x)‖₂ ≤ γ_(m+2) (1 + ‖a‖₂ ‖b‖₂) ‖x‖₂`. Higham's Lemma 3.8 states these bounds
with `γ_(m+3)`; counting the `m` roundings of the inner product and the two of
`∘(xᵢ - ∘(aᵢ s))` gives `γ_(m+2)`, which implies them.

A reflector `P = I - v vᵀ`, `vᵀ v = 2`, is applied in practice with a computed vector `v'`. If
`|v' - v| ≤ η |v|` entrywise, applying `I - v' v'ᵀ` by a computed rank-one update gives
`‖y - P x‖₂ ≤ K ‖x‖₂` with `K = 2 η (2 + η) + (1 + 2 (1 + η)²) γ_(m+2)`. The reflector is
`Matrix.unitaryGroupOf.reflection` for the identity Gram matrix, so that `P` is orthogonal by
construction. Applied to each column, this bounds the error of one step of Householder QR in the
form that `TauCeti.exists_eq_prod_mul_of_column_steps` accumulates over the steps.

## Main definitions

* `TauCeti.IsComputedRankOneUpdate rnd u a b x y`: `y` is a computed value of `x - a (bᵀ x)`.

## Main results

* `TauCeti.IsComputedRankOneUpdate.exists_eq`: `yᵢ = xᵢ (1 + δᵢ) - aᵢ ∑ⱼ bⱼ xⱼ (1 + θᵢⱼ)` with
  `|δᵢ| ≤ u` and `|θᵢⱼ| ≤ γ_(m+2)`.
* `TauCeti.IsComputedRankOneUpdate.abs_sub_le`: the entrywise forward error.
* `TauCeti.IsComputedRankOneUpdate.norm_sub_le`: the forward error in the Euclidean norm.
* `TauCeti.IsComputedRankOneUpdate.norm_sub_reflection_mulVec_le`: a reflector applied with a
  computed vector.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 3.8, p. 81, and Lemma 18.2 with (18.3), pp. 366–367.
-/

public section

open Matrix

namespace TauCeti

variable {rnd : ℝ → ℝ} {u : ℝ} {m : ℕ}

/-- `y` is a computed value of the rank-one update `(I - a bᵀ) x = x - a (bᵀ x)` under the
standard model with unit roundoff `u`: a computed inner product `s` of `b` and `x`
(`TauCeti.IsComputedDot`, additions in any order), then for each `i` the rounded product
`∘(aᵢ s)` and the rounded difference `yᵢ = ∘(xᵢ - ∘(aᵢ s))`. -/
def IsComputedRankOneUpdate (rnd : ℝ → ℝ) (u : ℝ) {m : ℕ} (a b x y : Fin m → ℝ) : Prop :=
  ∃ s, IsComputedDot rnd u b x s ∧
    ∀ i, HasRelativeError u (a i * s) (rnd (a i * s)) ∧
      HasRelativeError u (x i - rnd (a i * s)) (y i)

/-- Unfolding `IsComputedRankOneUpdate`. -/
theorem isComputedRankOneUpdate_iff {a b x y : Fin m → ℝ} :
    IsComputedRankOneUpdate rnd u a b x y ↔ ∃ s, IsComputedDot rnd u b x s ∧
      ∀ i, HasRelativeError u (a i * s) (rnd (a i * s)) ∧
        HasRelativeError u (x i - rnd (a i * s)) (y i) := Iff.rfl

/-- The Euclidean norm of `|z|` is that of `z`. -/
private theorem norm_toLp_abs (z : Fin m → ℝ) : ‖WithLp.toLp 2 |z|‖ = ‖WithLp.toLp 2 z‖ := by
  simp [EuclideanSpace.norm_eq]

/-- An entrywise bound `|zᵢ| ≤ |wᵢ|` bounds the Euclidean norms. -/
private theorem norm_toLp_le_of_abs_le {z w : Fin m → ℝ} (h : ∀ i, |z i| ≤ |w i|) :
    ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 (h i)

/-- Cauchy–Schwarz for `⬝ᵥ`: `|w ⬝ᵥ x| ≤ ‖w‖₂ ‖x‖₂`. -/
private theorem abs_dotProduct_le_norm_toLp_mul (w x : Fin m → ℝ) :
    |w ⬝ᵥ x| ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 x‖ := by
  have := abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 x)
  rwa [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at this

namespace IsComputedRankOneUpdate

variable {a b x y : Fin m → ℝ}

/-- A computed rank-one update of positive length has a nonnegative unit roundoff. -/
theorem nonneg (h : IsComputedRankOneUpdate rnd u a b x y) (i : Fin m) : 0 ≤ u := by
  obtain ⟨s, -, hs⟩ := h
  exact (hs i).1.nonneg

/-- **Relative perturbation form of a computed rank-one update.** For `(m + 2) u < 1`,
`yᵢ = xᵢ (1 + δᵢ) - aᵢ ∑ⱼ bⱼ xⱼ (1 + θᵢⱼ)` with `|δᵢ| ≤ u` and `|θᵢⱼ| ≤ γ_(m+2)`: the inner
product contributes `γ_m`, and the product with `aᵢ` and the difference one rounding each. -/
theorem exists_eq (h : IsComputedRankOneUpdate rnd u a b x y)
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    ∃ δ : Fin m → ℝ, ∃ θ : Fin m → Fin m → ℝ, (∀ i, |δ i| ≤ u) ∧
      (∀ i j, |θ i j| ≤ roundingGamma u (m + 2)) ∧
      ∀ i, y i = x i * (1 + δ i) - a i * ∑ j, b j * x j * (1 + θ i j) := by
  obtain ⟨s, hs, hi⟩ := h
  have h2 : ((1 + 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le (by omega) hm
  have hu1 : u ≤ roundingGamma u 1 :=
    le_roundingGamma_one (lt_one_of_natCast_mul_lt_one (by omega) hm)
  obtain ⟨φ, hφ, hseq⟩ := hs.exists_eq_sum_mul_one_add (natCast_mul_lt_one_of_le (by omega) hm)
  choose δ₁ hδ₁ hδ₁eq using fun i ↦ hasRelativeError_iff.1 (hi i).1
  choose δ₂ hδ₂ hδ₂eq using fun i ↦ hasRelativeError_iff.1 (hi i).2
  refine ⟨δ₂, fun i j ↦ (1 + φ j) * ((1 + δ₁ i) * (1 + δ₂ i)) - 1, hδ₂, fun i j ↦ ?_,
    fun i ↦ ?_⟩
  · have hδ := abs_one_add_mul_one_add_sub_one_le h2 ((hδ₁ i).trans hu1) ((hδ₂ i).trans hu1)
    simpa only [add_sub_cancel] using abs_one_add_mul_one_add_sub_one_le hm (hφ j) hδ
  · rw [hδ₂eq i, hδ₁eq i, hseq]
    simp only [add_sub_cancel, ← mul_assoc, ← Finset.sum_mul]
    ring

/-- **Entrywise forward error of a computed rank-one update.** For `(m + 2) u < 1`,
`|yᵢ - (xᵢ - aᵢ bᵀ x)| ≤ γ_(m+2) (|xᵢ| + |aᵢ| |b|ᵀ |x|)`. -/
theorem abs_sub_le (h : IsComputedRankOneUpdate rnd u a b x y)
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) (i : Fin m) :
    |y i - (x i - a i * (b ⬝ᵥ x))| ≤
      roundingGamma u (m + 2) * (|x i| + |a i| * (|b| ⬝ᵥ |x|)) := by
  obtain ⟨δ, θ, hδ, hθ, hy⟩ := h.exists_eq hm
  have hu := h.nonneg i
  have hγ : u ≤ roundingGamma u (m + 2) :=
    (le_roundingGamma_one (lt_one_of_natCast_mul_lt_one (by omega) hm)).trans
      (roundingGamma_mono hu (by omega) hm)
  have hS : |∑ j, b j * x j * θ i j| ≤ roundingGamma u (m + 2) * (|b| ⬝ᵥ |x|) := by
    rw [dotProduct, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, Pi.abs_apply, Pi.abs_apply, mul_comm]
    exact mul_le_mul_of_nonneg_right (hθ i j) (by positivity)
  have hkey : y i - (x i - a i * (b ⬝ᵥ x)) = x i * δ i - a i * ∑ j, b j * x j * θ i j := by
    simp only [hy i, dotProduct, mul_one_add, Finset.sum_add_distrib]
    ring
  rw [hkey]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add, mul_comm _ |x i|, mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hδ i).trans hγ) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hS (abs_nonneg _))

/-- **Forward error of a computed rank-one update in the Euclidean norm.** For
`(m + 2) u < 1`, `‖y - (x - (bᵀ x) a)‖₂ ≤ γ_(m+2) (1 + ‖a‖₂ ‖b‖₂) ‖x‖₂`. -/
theorem norm_sub_le (h : IsComputedRankOneUpdate rnd u a b x y)
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    ‖WithLp.toLp 2 (y - (x - (b ⬝ᵥ x) • a))‖ ≤
      roundingGamma u (m + 2) * (1 + ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) *
        ‖WithLp.toLp 2 x‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hz (z : EuclideanSpace ℝ (Fin 0)) : ‖z‖ = 0 := by rw [Subsingleton.elim z 0, norm_zero]
    simp only [hz, mul_zero, le_refl]
  set γ := roundingGamma u (m + 2)
  have hγ : 0 ≤ γ := roundingGamma_nonneg (h.nonneg ⟨0, hm0⟩) hm
  set t := |b| ⬝ᵥ |x|
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  -- Cauchy–Schwarz for `|b|` and `|x|`.
  have ht : t ≤ ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2 x‖ := by
    simpa only [norm_toLp_abs] using
      (le_abs_self t).trans (abs_dotProduct_le_norm_toLp_mul |b| |x|)
  have h1 : ‖WithLp.toLp 2 (y - (x - (b ⬝ᵥ x) • a))‖ ≤
      ‖WithLp.toLp 2 (γ • (|x| + t • |a|))‖ := by
    refine norm_toLp_le_of_abs_le fun i ↦ ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.abs_apply, abs_mul,
      abs_of_nonneg hγ, mul_comm (b ⬝ᵥ x), mul_comm t]
    exact (h.abs_sub_le hm i).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hγ)
  have h2 : ‖WithLp.toLp 2 (γ • (|x| + t • |a|))‖ ≤
      γ * (‖WithLp.toLp 2 x‖ + t * ‖WithLp.toLp 2 a‖) := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hγ]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    rw [WithLp.toLp_add]
    refine (norm_add_le _ _).trans_eq ?_
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht0, norm_toLp_abs, norm_toLp_abs]
  refine h1.trans (h2.trans ?_)
  have := mul_le_mul_of_nonneg_left ht (norm_nonneg (WithLp.toLp 2 a))
  nlinarith [norm_nonneg (WithLp.toLp 2 x)]

end IsComputedRankOneUpdate

/-- The exact part of the reflector bound: for `vᵀ v = 2` and `|v' - v| ≤ η |v|` with `η ≥ 0`,
`‖v'‖₂² ≤ 2 (1 + η)²`, and the exact updates `x - (v'ᵀ x) v'` and `x - (vᵀ x) v` differ by at
most `2 η (2 + η) ‖x‖₂`. -/
private theorem norm_sub_reflection_exact_le {η : ℝ} {v v' x : Fin m → ℝ} (hv : v ⬝ᵥ v = 2)
    (hv' : ∀ i, |v' i - v i| ≤ η * |v i|) (hη : 0 ≤ η) :
    ‖WithLp.toLp 2 v'‖ * ‖WithLp.toLp 2 v'‖ ≤ 2 * (1 + η) ^ 2 ∧
      ‖WithLp.toLp 2 ((x - (v' ⬝ᵥ x) • v') - (x - (v ⬝ᵥ x) • v))‖ ≤
        2 * η * (2 + η) * ‖WithLp.toLp 2 x‖ := by
  set X := ‖WithLp.toLp 2 x‖
  set N := ‖WithLp.toLp 2 v‖
  have hN : N ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← hv, dotProduct]
    simp [sq]
  -- `‖v' - v‖₂ ≤ η ‖v‖₂` and `‖v'‖₂ ≤ (1 + η) ‖v‖₂`.
  have hd : ‖WithLp.toLp 2 (v' - v)‖ ≤ η * N := by
    have : ‖WithLp.toLp 2 (v' - v)‖ ≤ ‖WithLp.toLp 2 (η • |v|)‖ :=
      norm_toLp_le_of_abs_le fun i ↦ by simpa [abs_mul, abs_of_nonneg hη] using hv' i
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hη, norm_toLp_abs] at this
    exact this
  have hv'N : ‖WithLp.toLp 2 v'‖ ≤ (1 + η) * N := by
    have := norm_add_le (WithLp.toLp 2 (v' - v)) (WithLp.toLp 2 v)
    rw [← WithLp.toLp_add, sub_add_cancel] at this
    linarith
  refine ⟨by nlinarith [norm_nonneg (WithLp.toLp 2 v'), norm_nonneg (WithLp.toLp 2 v)], ?_⟩
  have heq : (x - (v' ⬝ᵥ x) • v') - (x - (v ⬝ᵥ x) • v) =
      -((v ⬝ᵥ x) • (v' - v) + ((v' - v) ⬝ᵥ x) • v') := by
    rw [sub_dotProduct, smul_sub, sub_smul]
    abel
  rw [heq, WithLp.toLp_neg, norm_neg, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ N * X * (η * N) + η * N * X * ((1 + η) * N) :=
        add_le_add
          (mul_le_mul (abs_dotProduct_le_norm_toLp_mul v x) hd (norm_nonneg _) (by positivity))
          (mul_le_mul ((abs_dotProduct_le_norm_toLp_mul (v' - v) x).trans
              (mul_le_mul_of_nonneg_right hd (by positivity)))
            hv'N (norm_nonneg _) (by positivity))
    _ = η * (2 + η) * X * N ^ 2 := by ring
    _ = 2 * η * (2 + η) * X := by rw [hN]; ring

/-- **A reflector applied with a computed vector.** Let `P = I - v vᵀ` be the reflector in `v`,
normalised by `vᵀ v = 2`, and let `v'` satisfy `|v' - v| ≤ η |v|` entrywise. If `y` is a computed
rank-one update `(I - v' v'ᵀ) x` and `(m + 2) u < 1`, then
`‖y - P x‖₂ ≤ (2 η (2 + η) + (1 + 2 (1 + η)²) γ_(m+2)) ‖x‖₂`. -/
theorem IsComputedRankOneUpdate.norm_sub_reflection_mulVec_le {η : ℝ} {v v' x y : Fin m → ℝ}
    (h : IsComputedRankOneUpdate rnd u v' v' x y) (hv : v ⬝ᵥ v = 2)
    (hv' : ∀ i, |v' i - v i| ≤ η * |v i|) (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    ‖WithLp.toLp 2 (y - ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) *ᵥ x)‖ ≤
      (2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (m + 2)) *
        ‖WithLp.toLp 2 x‖ := by
  have hP : ((unitaryGroupOf.reflection isHermitian_one v : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) *ᵥ x = x - (v ⬝ᵥ x) • v := by
    rw [unitaryGroupOf.reflection_mulVec]
    simp [hv]
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv0
  have hγ : 0 ≤ roundingGamma u (m + 2) := roundingGamma_nonneg (h.nonneg i₀) hm
  have hη : 0 ≤ η := by
    by_contra! hη
    have := (abs_nonneg _).trans (hv' i₀)
    nlinarith [abs_pos.2 hi₀]
  obtain ⟨hsq, hexact⟩ := norm_sub_reflection_exact_le (x := x) hv hv' hη
  -- Split `y - P x` into the rounding error of the update with `v'` and the exact difference.
  have := norm_add_le (WithLp.toLp 2 (y - (x - (v' ⬝ᵥ x) • v')))
    (WithLp.toLp 2 ((x - (v' ⬝ᵥ x) • v') - (x - (v ⬝ᵥ x) • v)))
  rw [← WithLp.toLp_add, sub_add_sub_cancel] at this
  rw [hP]
  nlinarith [h.norm_sub_le hm, mul_le_mul_of_nonneg_left hsq hγ,
    norm_nonneg (WithLp.toLp 2 x)]

end TauCeti
