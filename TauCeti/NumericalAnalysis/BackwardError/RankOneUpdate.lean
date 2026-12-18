/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
public import TauCeti.NumericalAnalysis.BackwardError.InnerProduct
import TauCeti.Analysis.InnerProductSpace.Euclidean.DotProduct

/-!
# Rounding errors of rank-one updates, reflectors and plane rotations

The update `(I - a bᵀ) x = x - a (bᵀ x)` is computed in floating-point arithmetic as a computed
inner product `s ≈ bᵀ x`, followed by `yᵢ = ∘(xᵢ - ∘(aᵢ s))`. Under the standard model with unit
roundoff `u`, each computed entry carries the `m` roundings of the inner product, the rounding
of the product `aᵢ s` and that of the subtraction. So, for `(m + 2) u < 1`, the computed `y`
satisfies `|y - (I - a bᵀ) x| ≤ γ_(m+2) (|x| + |a| |b|ᵀ|x|)` entrywise and
`‖y - (I - a bᵀ) x‖₂ ≤ γ_(m+2) (1 + ‖a‖₂ ‖b‖₂) ‖x‖₂`.

A Householder reflector `P = I - v vᵀ` with `vᵀ v = 2` (Tau Ceti's `reflectionMatrix v 1`) is
applied in practice with a computed vector `v'` with `|v' - v| ≤ η |v|`, as the rank-one update
`I - v' v'ᵀ`. Then the computed `y` satisfies
`‖y - P x‖₂ ≤ (2η(2 + η) + (1 + 2(1 + η)²) γ_(m+2)) ‖x‖₂`.

A plane rotation `G` in the coordinates `p, q`, with `c² + s² = 1`, is applied with computed
`c', s'` with relative errors at most `η` by two rounded products and one rounded sum in each of
the two rotated coordinates. Then the computed `y` satisfies
`‖y - G x‖₂ ≤ √2 ((1 + η)(1 + γ₂) - 1) ‖x‖₂`, for `2u < 1`.

## Main definitions

* `TauCeti.IsComputedRankOneUpdate rnd u a b x y`: `y` is a computed value of `x - a (bᵀ x)`.
* `TauCeti.givens p q c s`: the plane rotation in the coordinates `p, q`.
* `TauCeti.IsComputedRotation u p q c s x y`: `y` is a computed value of `givens p q c s *ᵥ x`.

## Main results

* `TauCeti.IsComputedRankOneUpdate.abs_sub_le`: the entrywise and Euclidean error bounds of a
  computed rank-one update.
* `TauCeti.IsComputedRankOneUpdate.norm_sub_reflectionMatrix_le`: the error of a reflector
  applied with a computed vector.
* `TauCeti.IsComputedRotation.norm_sub_givens_le`: the error of a plane rotation applied with
  computed `c` and `s`.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 3.8, p. 81, Lemma 18.2 with (18.3), pp. 366–367, and Lemmas 18.6–18.7, p. 373.
-/

public section

open Matrix EuclideanSpace

namespace TauCeti

/-! ### Definitions -/

/-- `y` is a computed value of the rank-one update `(I - a bᵀ) x = x - a (bᵀ x)` under the
standard model with unit roundoff `u`: a computed inner product `s` of `b` and `x`, then the
rounded products `aᵢ s` and the rounded differences `yᵢ = ∘(xᵢ - ∘(aᵢ s))`. -/
def IsComputedRankOneUpdate (rnd : ℝ → ℝ) (u : ℝ) {m : ℕ} (a b x y : Fin m → ℝ) : Prop :=
  ∃ s, IsComputedDot rnd u b x s ∧
    ∀ i, HasRelativeError u (a i * s) (rnd (a i * s)) ∧
      HasRelativeError u (x i - rnd (a i * s)) (y i)

/-- Unfolding `IsComputedRankOneUpdate`. -/
theorem isComputedRankOneUpdate_iff {rnd : ℝ → ℝ} {u : ℝ} {m : ℕ} {a b x y : Fin m → ℝ} :
    IsComputedRankOneUpdate rnd u a b x y ↔ ∃ s, IsComputedDot rnd u b x s ∧
      ∀ i, HasRelativeError u (a i * s) (rnd (a i * s)) ∧
        HasRelativeError u (x i - rnd (a i * s)) (y i) := Iff.rfl

section Givens

variable {n R : Type*} [DecidableEq n]

/-- The plane rotation in the coordinates `p ≠ q`: the identity matrix except for the entries
`c` at `(p, p)` and `(q, q)`, `s` at `(p, q)` and `-s` at `(q, p)`. For `p = q` it is the identity
matrix with the entry `(p, p)` replaced by `c`. -/
def givens [Zero R] [One R] [Neg R] (p q : n) (c s : R) : Matrix n n R :=
  Matrix.of fun i j ↦
    if i = p ∧ j = p ∨ i = q ∧ j = q then c
    else if i = p ∧ j = q then s
    else if i = q ∧ j = p then -s
    else if i = j then 1 else 0

/-- Unfolding `givens`. -/
theorem givens_def [Zero R] [One R] [Neg R] (p q : n) (c s : R) :
    givens p q c s = Matrix.of fun i j ↦
      if i = p ∧ j = p ∨ i = q ∧ j = q then c
      else if i = p ∧ j = q then s
      else if i = q ∧ j = p then -s
      else if i = j then 1 else 0 := (rfl)

/-- The entries of `givens p q c s`. -/
theorem givens_apply [Zero R] [One R] [Neg R] (p q : n) (c s : R) (i j : n) :
    givens p q c s i j =
      if i = p ∧ j = p ∨ i = q ∧ j = q then c
      else if i = p ∧ j = q then s
      else if i = q ∧ j = p then -s
      else if i = j then 1 else 0 := by
  rw [givens_def, of_apply]

variable [Fintype n] [NonAssocRing R] {p q i : n} {c s : R} {x : n → R}

/-- A plane rotation does not change the coordinates outside its plane. -/
@[simp]
theorem givens_mulVec_apply_of_ne (hp : i ≠ p) (hq : i ≠ q) : (givens p q c s *ᵥ x) i = x i := by
  simp [mulVec, dotProduct, givens_apply, hp, hq]

/-- The first rotated coordinate: `(G x)_p = c x_p + s x_q`. -/
theorem givens_mulVec_apply_left (hpq : p ≠ q) :
    (givens p q c s *ᵥ x) p = c * x p + s * x q := by
  rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq fun j hj ↦ ?_]
  · simp [givens_apply, hpq, hpq.symm]
  · simp [givens_apply, hpq, hj.1, hj.2, hj.1.symm]

/-- The second rotated coordinate: `(G x)_q = -s x_p + c x_q`. -/
theorem givens_mulVec_apply_right (hpq : p ≠ q) :
    (givens p q c s *ᵥ x) q = -s * x p + c * x q := by
  rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq fun j hj ↦ ?_]
  · simp [givens_apply, hpq, hpq.symm]
  · simp [givens_apply, hpq.symm, hj.1, hj.2, hj.2.symm]

/-- In the degenerate case `p = q` the matrix scales the coordinate `p` by `c`. -/
@[simp]
theorem givens_self_mulVec_apply_self : (givens p p c s *ᵥ x) p = c * x p := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single p fun j hj ↦ ?_]
  · simp [givens_apply]
  · simp [givens_apply, hj, Ne.symm hj]

end Givens

/-- `y` is a computed value of the rotation `givens p q c s *ᵥ x` under the standard model with
unit roundoff `u`, for the (computed) `c` and `s`: each of the two coordinates in the plane is a
rounded sum of two rounded products, and the other coordinates are copied. -/
def IsComputedRotation (u : ℝ) {m : ℕ} (p q : Fin m) (c s : ℝ) (x y : Fin m → ℝ) : Prop :=
  (∃ α β, HasRelativeError u (c * x p) α ∧ HasRelativeError u (s * x q) β ∧
      HasRelativeError u (α + β) (y p)) ∧
    (∃ α β, HasRelativeError u (-(s * x p)) α ∧ HasRelativeError u (c * x q) β ∧
      HasRelativeError u (α + β) (y q)) ∧
    ∀ i, i ≠ p → i ≠ q → y i = x i

/-- Unfolding `IsComputedRotation`. -/
theorem isComputedRotation_iff {u : ℝ} {m : ℕ} {p q : Fin m} {c s : ℝ} {x y : Fin m → ℝ} :
    IsComputedRotation u p q c s x y ↔
      (∃ α β, HasRelativeError u (c * x p) α ∧ HasRelativeError u (s * x q) β ∧
        HasRelativeError u (α + β) (y p)) ∧
      (∃ α β, HasRelativeError u (-(s * x p)) α ∧ HasRelativeError u (c * x q) β ∧
        HasRelativeError u (α + β) (y q)) ∧
      ∀ i, i ≠ p → i ≠ q → y i = x i := Iff.rfl

/-! ### Auxiliary bounds -/

/-- A relative error bound `|a' - a| ≤ η |a|` at a nonzero `a` forces `0 ≤ η`. -/
private theorem nonneg_of_abs_sub_le_mul_abs {a a' η : ℝ} (h : |a' - a| ≤ η * |a|) (ha : a ≠ 0) :
    0 ≤ η :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (abs_pos.2 ha)

/-! ### Rank-one updates -/

namespace IsComputedRankOneUpdate

variable {rnd : ℝ → ℝ} {u : ℝ} {m : ℕ} {a b x y : Fin m → ℝ}

/-- The entrywise part of `IsComputedRankOneUpdate.abs_sub_le`. -/
private theorem abs_apply_sub_le (h : IsComputedRankOneUpdate rnd u a b x y)
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) (i : Fin m) :
    |y i - (x i - a i * (b ⬝ᵥ x))| ≤
      roundingGamma u (m + 2) * (|x i| + |a i| * (|b| ⬝ᵥ |x|)) := by
  obtain ⟨s, hs, hy⟩ := h
  have hu1 : u < 1 := lt_one_of_natCast_mul_lt_one (by omega) hm
  obtain ⟨θ, hθ, rfl⟩ := hs.exists_eq_sum_mul_one_add (natCast_mul_lt_one_of_le (by omega) hm)
  obtain ⟨⟨δ₁, hδ₁, e₁⟩, ⟨δ₂, hδ₂, e₂⟩⟩ := hy i
  have hu : 0 ≤ u := (abs_nonneg _).trans hδ₁
  set φ := (1 + δ₁) * (1 + δ₂)
  have hφ : |(1 + δ₁) * (1 + δ₂) - 1| ≤ roundingGamma u (1 + 1) :=
    abs_one_add_mul_one_add_sub_one_le (natCast_mul_lt_one_of_le (by omega) hm)
      (hδ₁.trans (le_roundingGamma_one hu1)) (hδ₂.trans (le_roundingGamma_one hu1))
  -- Each term of the computed `aᵢ s` carries the factor `(1 + θⱼ) φ = 1 + (within γ_(m+2))`.
  have hsum := abs_sum_sub_sum_one_add_mul_le Finset.univ (f := fun j ↦ b j * x j)
    (θ := fun j ↦ (1 + θ j) * φ - 1) fun j _ ↦
      (abs_mul_sub_one_le (by simpa using hθ j) hφ).trans (roundingGamma_add_add_mul_le hm)
  have hS : (∑ j, b j * x j * (1 + θ j)) * φ = ∑ j, (1 + ((1 + θ j) * φ - 1)) * (b j * x j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have herr : y i - (x i - a i * (b ⬝ᵥ x)) = x i * δ₂ +
      a i * (∑ j, b j * x j - ∑ j, (1 + ((1 + θ j) * φ - 1)) * (b j * x j)) := by
    rw [e₂, e₁, dotProduct]
    linear_combination (-a i) * hS
  have habs : ∑ j, |b j * x j| = |b| ⬝ᵥ |x| := by simp [dotProduct, abs_mul]
  have hγ : u ≤ roundingGamma u (m + 2) :=
    (le_roundingGamma_one hu1).trans (roundingGamma_mono hu (by omega) hm)
  rw [herr]
  calc |x i * δ₂ + a i * (∑ j, b j * x j - ∑ j, (1 + ((1 + θ j) * φ - 1)) * (b j * x j))|
      ≤ |x i| * roundingGamma u (m + 2) + |a i| * (roundingGamma u (m + 2) * (|b| ⬝ᵥ |x|)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · gcongr
          exact hδ₂.trans hγ
        · rw [← habs]
          gcongr
    _ = roundingGamma u (m + 2) * (|x i| + |a i| * (|b| ⬝ᵥ |x|)) := by ring

/-- **Rounding errors of a rank-one update.** If `(m + 2) u < 1`, a computed value `y` of
`(I - a bᵀ) x` satisfies `|y - (I - a bᵀ) x| ≤ γ_(m+2) (|x| + |a| |b|ᵀ|x|)` entrywise and
`‖y - (I - a bᵀ) x‖₂ ≤ γ_(m+2) (1 + ‖a‖₂ ‖b‖₂) ‖x‖₂`. -/
theorem abs_sub_le (h : IsComputedRankOneUpdate rnd u a b x y)
    (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    (∀ i, |y i - (x i - a i * (b ⬝ᵥ x))| ≤
      roundingGamma u (m + 2) * (|x i| + |a i| * (|b| ⬝ᵥ |x|))) ∧
    ‖WithLp.toLp 2 (y - (x - (b ⬝ᵥ x) • a))‖ ≤
      roundingGamma u (m + 2) * (1 + ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) *
        ‖WithLp.toLp 2 x‖ := by
  have hent := h.abs_apply_sub_le hm
  refine ⟨hent, ?_⟩
  rcases isEmpty_or_nonempty (Fin m) with hm0 | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  obtain ⟨s, -, hy⟩ := h
  set g := roundingGamma u (m + 2)
  set c := |b| ⬝ᵥ |x|
  have hg : 0 ≤ g := roundingGamma_nonneg (hy i₀).1.nonneg hm
  have hc : c ≤ ‖WithLp.toLp 2 b‖ * ‖WithLp.toLp 2 x‖ := by
    simpa using (le_abs_self c).trans (abs_dotProduct_le_norm_toLp_mul_norm_toLp |b| |x|)
  have hc0 : 0 ≤ c := dotProduct_nonneg_of_nonneg (fun _ ↦ abs_nonneg _) fun _ ↦ abs_nonneg _
  calc ‖WithLp.toLp 2 (y - (x - (b ⬝ᵥ x) • a))‖
      ≤ ‖WithLp.toLp 2 (g • (|x| + c • |a|))‖ := norm_toLp_le_norm_toLp_of_abs_le fun i ↦ by
        refine le_trans ?_ (le_abs_self _)
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.abs_apply, smul_eq_mul]
        rw [mul_comm (b ⬝ᵥ x), mul_comm c]
        exact hent i
    _ ≤ g * (‖WithLp.toLp 2 x‖ + c * ‖WithLp.toLp 2 a‖) := by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hg, WithLp.toLp_add,
          WithLp.toLp_smul]
        gcongr
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg hc0, norm_toLp_abs, norm_toLp_abs]
    _ ≤ g * (1 + ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) * ‖WithLp.toLp 2 x‖ := by
        nlinarith [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc (norm_nonneg (WithLp.toLp 2 a))) hg]

/-- **A reflector applied with a computed vector.** Let `P = I - v vᵀ` with `vᵀ v = 2`, the
Householder reflector `reflectionMatrix v 1`, and let `v'` satisfy `|v' - v| ≤ η |v|` entrywise.
If `(m + 2) u < 1`, a computed value `y` of the rank-one update `(I - v' v'ᵀ) x` satisfies
`‖y - P x‖₂ ≤ (2η(2 + η) + (1 + 2(1 + η)²) γ_(m+2)) ‖x‖₂`. -/
theorem norm_sub_reflectionMatrix_le {η : ℝ} {v v' : Fin m → ℝ}
    (h : IsComputedRankOneUpdate rnd u v' v' x y) (hv : ∑ i, v i ^ 2 = 2)
    (hv' : ∀ i, |v' i - v i| ≤ η * |v i|) (hm : ((m + 2 : ℕ) : ℝ) * u < 1) :
    ‖WithLp.toLp 2 (y - reflectionMatrix v 1 *ᵥ x)‖ ≤
      (2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (m + 2)) *
        ‖WithLp.toLp 2 x‖ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h0
    simp [h0] at hv
  have hη : 0 ≤ η := nonneg_of_abs_sub_le_mul_abs (hv' i₀) hi₀
  have hg : 0 ≤ roundingGamma u (m + 2) := by
    obtain ⟨s, -, hy⟩ := h
    exact roundingGamma_nonneg (hy i₀).1.nonneg hm
  set N : (Fin m → ℝ) → ℝ := fun w ↦ ‖WithLp.toLp 2 w‖ with hN
  have hNx : 0 ≤ N x := norm_nonneg _
  have hNv : N v ^ 2 = 2 := (EuclideanSpace.real_norm_sq_eq _).trans hv
  have hd : N (v' - v) ≤ η * N v := by
    refine (norm_toLp_le_norm_toLp_of_abs_le (w := η • |v|) fun i ↦ ?_).trans ?_
    · simpa using (hv' i).trans (le_abs_self _)
    · rw [hN, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hη, norm_toLp_abs]
  have hv'N : N v' ≤ (1 + η) * N v := by
    have := norm_add_le (WithLp.toLp 2 (v' - v)) (WithLp.toLp 2 v)
    rw [← WithLp.toLp_add, sub_add_cancel] at this
    linarith
  have hd0 : 0 ≤ N (v' - v) := norm_nonneg _
  have hv0 : 0 ≤ N v := norm_nonneg _
  have hv'0 : 0 ≤ N v' := norm_nonneg _
  -- `y - P x` is the error of the computed update minus `(v' v'ᵀ - v vᵀ) x`.
  have hsplit : y - reflectionMatrix v 1 *ᵥ x = (y - (x - (v' ⬝ᵥ x) • v')) -
      ((v' ⬝ᵥ x) • (v' - v) + ((v' - v) ⬝ᵥ x) • v) := by
    ext i
    simp only [reflectionMatrix_mulVec, one_mul, sub_dotProduct, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : N (y - (x - (v' ⬝ᵥ x) • v')) ≤
      roundingGamma u (m + 2) * (1 + N v' * N v') * N x := (h.abs_sub_le hm).2
  have h2 : N v' * N v' ≤ 2 * (1 + η) ^ 2 := by nlinarith
  have h3 : N v' * N (v' - v) ≤ 2 * η * (1 + η) := by nlinarith
  have h4 : N (v' - v) * N v ≤ 2 * η := by nlinarith
  calc N (y - reflectionMatrix v 1 *ᵥ x)
      ≤ N (y - (x - (v' ⬝ᵥ x) • v')) +
          (|v' ⬝ᵥ x| * N (v' - v) + |(v' - v) ⬝ᵥ x| * N v) := by
        simp only [hN]
        rw [hsplit, WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans_eq ?_))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ roundingGamma u (m + 2) * (1 + N v' * N v') * N x +
          (N v' * N x * N (v' - v) + N (v' - v) * N x * N v) := by
        gcongr
        · exact abs_dotProduct_le_norm_toLp_mul_norm_toLp v' x
        · exact abs_dotProduct_le_norm_toLp_mul_norm_toLp (v' - v) x
    _ ≤ (2 * η * (2 + η) + (1 + 2 * (1 + η) ^ 2) * roundingGamma u (m + 2)) * N x := by
        nlinarith [mul_nonneg (mul_nonneg hg (sub_nonneg.2 h2)) hNx,
          mul_nonneg (sub_nonneg.2 h3) hNx, mul_nonneg (sub_nonneg.2 h4) hNx]

end IsComputedRankOneUpdate

/-! ### Plane rotations -/

/-- A computed coefficient `a'` with `|a' - a| ≤ η |a|`, multiplied by a factor `w` within `g` of
`1`, is within `((1 + η)(1 + g) - 1) |a|` of `a`. -/
private theorem abs_mul_sub_le_of_abs_sub_le {a a' w η g : ℝ} (ha : |a' - a| ≤ η * |a|)
    (hw : |w - 1| ≤ g) : |a' * w - a| ≤ ((1 + η) * (1 + g) - 1) * |a| := by
  have hw' : |w| ≤ 1 + g := by
    have := abs_sub_abs_le_abs_sub w 1
    rw [abs_one] at this
    linarith
  rw [show a' * w - a = (a' - a) * w + a * (w - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul ha hw' (abs_nonneg w) ((abs_nonneg _).trans ha)
  have h₂ := mul_le_mul_of_nonneg_left hw (abs_nonneg a)
  linarith [show ((1 + η) * (1 + g) - 1) * |a| = η * |a| * (1 + g) + |a| * g by ring]

/-- One rotated coordinate: a rounded sum of the rounded products `a' x₁` and `b' x₂`, with
`|a' - a| ≤ η |a|` and `|b' - b| ≤ η |b|`, is within `((1 + η)(1 + γ₂) - 1) (|a| |x₁| + |b| |x₂|)`
of `a x₁ + b x₂`. -/
private theorem abs_sub_add_le {u η a a' b b' x₁ x₂ α β z : ℝ}
    (hα : HasRelativeError u (a' * x₁) α) (hβ : HasRelativeError u (b' * x₂) β)
    (hz : HasRelativeError u (α + β) z) (ha : |a' - a| ≤ η * |a|) (hb : |b' - b| ≤ η * |b|)
    (h2 : 2 * u < 1) :
    |z - (a * x₁ + b * x₂)| ≤
      ((1 + η) * (1 + roundingGamma u 2) - 1) * (|a| * |x₁| + |b| * |x₂|) := by
  obtain ⟨δ₁, hδ₁, rfl⟩ := hα
  obtain ⟨δ₂, hδ₂, rfl⟩ := hβ
  obtain ⟨δ₃, hδ₃, rfl⟩ := hz
  have hu1 : u < 1 := by linarith [(abs_nonneg δ₁).trans hδ₁]
  have hφ {δ : ℝ} (hδ : |δ| ≤ u) : |(1 + δ) * (1 + δ₃) - 1| ≤ roundingGamma u 2 :=
    abs_one_add_mul_one_add_sub_one_le (k := 1) (j := 1) (by norm_num; linarith)
      (hδ.trans (le_roundingGamma_one hu1)) (hδ₃.trans (le_roundingGamma_one hu1))
  rw [show (a' * x₁ * (1 + δ₁) + b' * x₂ * (1 + δ₂)) * (1 + δ₃) - (a * x₁ + b * x₂) =
    (a' * ((1 + δ₁) * (1 + δ₃)) - a) * x₁ + (b' * ((1 + δ₂) * (1 + δ₃)) - b) * x₂ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ ((1 + η) * (1 + roundingGamma u 2) - 1) * |a| * |x₁| +
        ((1 + η) * (1 + roundingGamma u 2) - 1) * |b| * |x₂| := by
        gcongr
        · exact abs_mul_sub_le_of_abs_sub_le ha (hφ hδ₁)
        · exact abs_mul_sub_le_of_abs_sub_le hb (hφ hδ₂)
    _ = _ := by ring

/-- The sum of squares form of `IsComputedRotation.norm_sub_givens_le`, from the bounds on the
two rotated coordinates. -/
private theorem sum_sq_sub_givens_mulVec_le {K c s : ℝ} {m : ℕ} {p q : Fin m}
    {x y : Fin m → ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hp : |y p - (c * x p + s * x q)| ≤ K * (|c| * |x p| + |s| * |x q|))
    (hq : |y q - (-s * x p + c * x q)| ≤ K * (|s| * |x p| + |c| * |x q|))
    (hrest : ∀ i, i ≠ p → i ≠ q → y i = x i) :
    ∑ i, (y - givens p q c s *ᵥ x) i ^ 2 ≤ 2 * K ^ 2 * ∑ i, x i ^ 2 := by
  have hsq {e T : ℝ} (he : |e| ≤ K * T) : e ^ 2 ≤ K ^ 2 * T ^ 2 := by
    rw [← mul_pow, ← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg e) he 2
  have hc2 := sq_abs c
  have hs2 := sq_abs s
  rcases eq_or_ne p q with rfl | hpq
  · rw [Fintype.sum_eq_single p fun i hi ↦ by simp [hrest i hi hi, hi]]
    simp only [Pi.sub_apply, givens_self_mulVec_apply_self]
    -- `y p - c x p` is the mean of the two coordinate errors.
    have hmean : |y p - c * x p| ≤ K * ((|c| + |s|) * |x p|) := by
      rw [show y p - c * x p = ((y p - (c * x p + s * x p)) + (y p - (-s * x p + c * x p))) / 2
        by ring, abs_div, abs_two]
      linarith [abs_add_le (y p - (c * x p + s * x p)) (y p - (-s * x p + c * x p))]
    have hx := Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ p)
    have h₁ := hsq hmean
    rw [mul_pow, sq_abs] at h₁
    have h₂ : (|c| + |s|) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (|c| - |s|)]
    calc _ ≤ K ^ 2 * ((|c| + |s|) ^ 2 * x p ^ 2) := h₁
      _ ≤ K ^ 2 * (2 * ∑ i, x i ^ 2) := by gcongr
      _ = _ := by ring
  · rw [Fintype.sum_eq_add p q hpq fun i hi ↦ by
      simp [hrest i hi.1 hi.2, givens_mulVec_apply_of_ne hi.1 hi.2]]
    simp only [Pi.sub_apply, givens_mulVec_apply_left hpq, givens_mulVec_apply_right hpq]
    have hx : x p ^ 2 + x q ^ 2 ≤ ∑ i, x i ^ 2 :=
      (Finset.sum_pair hpq).symm.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun i _ _ ↦ sq_nonneg (x i)
    -- Cauchy–Schwarz in the plane, with `c² + s² = 1`.
    have h₁ : (|c| * |x p| + |s| * |x q|) ^ 2 ≤ x p ^ 2 + x q ^ 2 := by
      nlinarith [sq_nonneg (|c| * |x q| - |s| * |x p|), sq_abs (x p), sq_abs (x q)]
    have h₂ : (|s| * |x p| + |c| * |x q|) ^ 2 ≤ x p ^ 2 + x q ^ 2 := by
      nlinarith [sq_nonneg (|s| * |x q| - |c| * |x p|), sq_abs (x p), sq_abs (x q)]
    calc _ ≤ K ^ 2 * (|c| * |x p| + |s| * |x q|) ^ 2 +
          K ^ 2 * (|s| * |x p| + |c| * |x q|) ^ 2 := add_le_add (hsq hp) (hsq hq)
      _ ≤ K ^ 2 * (x p ^ 2 + x q ^ 2) + K ^ 2 * (x p ^ 2 + x q ^ 2) := by gcongr
      _ ≤ K ^ 2 * (∑ i, x i ^ 2) + K ^ 2 * (∑ i, x i ^ 2) := by gcongr
      _ = _ := by ring

/-- **A rotation applied with computed `c` and `s`.** If `c² + s² = 1`, `|c' - c| ≤ η |c|`,
`|s' - s| ≤ η |s|` and `2u < 1`, a computed value `y` of the rotation of `x` in the plane `(p, q)`
with the computed `c'`, `s'` satisfies `‖y - G x‖₂ ≤ √2 ((1 + η)(1 + γ₂) - 1) ‖x‖₂` for
`G = givens p q c s`. This includes the degenerate case `p = q`. -/
theorem IsComputedRotation.norm_sub_givens_le {u η c s c' s' : ℝ} {m : ℕ} {p q : Fin m}
    {x y : Fin m → ℝ} (h : IsComputedRotation u p q c' s' x y) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : |c' - c| ≤ η * |c|) (hs : |s' - s| ≤ η * |s|) (h2 : 2 * u < 1) :
    ‖WithLp.toLp 2 (y - givens p q c s *ᵥ x)‖ ≤
      Real.sqrt 2 * ((1 + η) * (1 + roundingGamma u 2) - 1) * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨⟨α, β, hα, hβ, hp⟩, ⟨α', β', hα', hβ', hq⟩, hrest⟩ := h
  have hη : 0 ≤ η := by
    by_cases hc0 : c = 0
    · exact nonneg_of_abs_sub_le_mul_abs hs fun hs0 ↦ by simp [hc0, hs0] at hcs
    · exact nonneg_of_abs_sub_le_mul_abs hc hc0
  have hγ := roundingGamma_nonneg (n := 2) hα.nonneg (by push_cast; linarith)
  have hK : 0 ≤ (1 + η) * (1 + roundingGamma u 2) - 1 := by nlinarith
  have hq' := abs_sub_add_le (a := -s) (a' := -s') (by rwa [neg_mul]) hβ' hq
    (by rwa [neg_sub_neg, abs_sub_comm, abs_neg]) hc h2
  rw [abs_neg] at hq'
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    EuclideanSpace.real_norm_sq_eq]
  -- The coordinates of `WithLp.toLp 2 v` are those of `v`.
  exact sum_sq_sub_givens_mulVec_le hcs (abs_sub_add_le hα hβ hp hc hs h2) hq' hrest

end TauCeti
