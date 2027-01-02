/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Convex.FourPoint

/-!
# Two-dimensional variation and the covariance of fractional Brownian motion

For a function `R` of two variables, the rectangle increment of `R` over `[a, b] × [c, d]` is
`R b d - R a d - R b c + R a c`. The `ρ`-th power of the two-dimensional `ρ`-variation of `R` on
`[s, t]²`, `TauCeti.rectVariation ρ R s t`, is the supremum over all pairs of partitions of `[s, t]`
of the sum of the `ρ`-th powers of the norms of the rectangle increments over the grid. For the
covariance of a Gaussian process this is the quantity that controls the existence of a rough path
lift.

The covariance of fractional Brownian motion with Hurst index `H`,

`R_H(u, v) = (|u|^{2H} + |v|^{2H} - |u - v|^{2H}) / 2`,

has finite `1/(2H)`-variation for `0 < H ≤ 1/2`, bounded on `[s, t]²` by a multiple of the length
`t - s` (`TauCeti.rectVariation_fbmCov_le`).

## The proof

Write `α = 2H ∈ (0, 1]` and `ρ = 1/α`. The rectangle increment `J` over `[a, b] × [c, d]` is `(G(c)
- G(d)) / 2` with `G(y) = |b - y|^α - |a - y|^α`, and it is bounded both by `(b - a)^α` and by `(d -
c)^α`, since `|x|^α` is subadditive. Fix `[a, b]`, of length `δ`. If `[c, d]` lies outside `(a, b)`,
then `J` is not positive, since `|x|^α` is concave on `[0, ∞)`: increments of fractional Brownian
motion over disjoint intervals are negatively correlated. There `|J|^ρ ≤ δ^{1-α} |J| = δ^{1-α} (G(d)
- G(c)) / 2`, and these bounds telescope. If `[c, d] ⊆ [a, b]`, then `|J|^ρ ≤ d - c`, and in the
remaining cases, where `[c, d]` contains `a` or `b` in its interior, `|J|^ρ ≤ δ`. All these bounds
are differences `Ψ(d) - Ψ(c)` of one function `Ψ` whose oscillation is at most `5 δ`. So the sum
over a partition in the second variable is at most `5 δ`, and the sum over both partitions at most
`5 (t - s)`.

## Main definitions

* `TauCeti.rectVariation`: the `ρ`-th power of the two-dimensional `ρ`-variation.

## Main results

* `TauCeti.sum_le_rectVariation` and `TauCeti.rectVariation_le_iff`: the defining property as a
  supremum.
* `TauCeti.rectVariation_fbmCov_le_five_mul`: the bound `5 (t - s)` for the covariance of fractional
  Brownian motion with Hurst index `0 < H ≤ 1/2`.
* `TauCeti.rectVariation_fbmCov_le`: the same with an unspecified constant.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, (10.13), p. 171.
* P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  University Press, 2010, §5.5, p. 104, and Proposition 15.5, p. 405.
-/

public section

open scoped ENNReal

namespace TauCeti

section Defs

variable {ι E : Type*} [Preorder ι] [SeminormedAddCommGroup E] {ρ : ℝ} {R : ι → ι → E} {s t : ι}

/-- The `ρ`-th power of the two-dimensional `ρ`-variation of `R` on `[s, t]²`: the supremum, over
partitions `s = u₀ ≤ ⋯ ≤ u_k = t` and `s = v₀ ≤ ⋯ ≤ v_n = t`, of the sum of the `ρ`-th powers of the
norms of the rectangle increments of `R` over `[u_i, u_{i+1}] × [v_j, v_{j+1}]`. It is `0` if there
is no partition, that is, if `¬ s ≤ t`. -/
noncomputable def rectVariation (ρ : ℝ) (R : ι → ι → E) (s t : ι) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (n : ℕ) (u : Fin (k + 1) → ι) (v : Fin (n + 1) → ι)
    (_ : Monotone u ∧ u 0 = s ∧ u (Fin.last k) = t ∧ Monotone v ∧ v 0 = s ∧ v (Fin.last n) = t),
    ∑ i : Fin k, ∑ j : Fin n,
      ‖R (u i.succ) (v j.succ) - R (u i.castSucc) (v j.succ) - R (u i.succ) (v j.castSucc) +
        R (u i.castSucc) (v j.castSucc)‖ₑ ^ ρ

/-- `rectVariation ρ R s t` is at most `C` exactly when the sum of the `ρ`-th powers of the norms of
the rectangle increments is at most `C` for every pair of partitions of `[s, t]`. -/
theorem rectVariation_le_iff {C : ℝ≥0∞} :
    rectVariation ρ R s t ≤ C ↔ ∀ (k n : ℕ) (u : Fin (k + 1) → ι) (v : Fin (n + 1) → ι),
      Monotone u → u 0 = s → u (Fin.last k) = t → Monotone v → v 0 = s → v (Fin.last n) = t →
        ∑ i : Fin k, ∑ j : Fin n,
          ‖R (u i.succ) (v j.succ) - R (u i.castSucc) (v j.succ) - R (u i.succ) (v j.castSucc) +
            R (u i.castSucc) (v j.castSucc)‖ₑ ^ ρ ≤ C := by
  simp only [rectVariation, iSup_le_iff, and_imp]

/-- The sum over a grid of the `ρ`-th powers of the norms of the rectangle increments of `R` is at
most `rectVariation ρ R`. -/
theorem sum_le_rectVariation {k n : ℕ} {u : Fin (k + 1) → ι} {v : Fin (n + 1) → ι}
    (hu : Monotone u) (hv : Monotone v) (h₀ : u 0 = v 0) (h₁ : u (Fin.last k) = v (Fin.last n)) :
    ∑ i : Fin k, ∑ j : Fin n,
        ‖R (u i.succ) (v j.succ) - R (u i.castSucc) (v j.succ) - R (u i.succ) (v j.castSucc) +
          R (u i.castSucc) (v j.castSucc)‖ₑ ^ ρ ≤
      rectVariation ρ R (v 0) (v (Fin.last n)) :=
  rectVariation_le_iff.1 le_rfl k n u v hu h₀ h₁ hv rfl rfl

/-- The variation of a constant function vanishes. -/
@[simp]
theorem rectVariation_const (hρ : 0 < ρ) (c : E) (s t : ι) :
    rectVariation ρ (fun _ _ ↦ c) s t = 0 :=
  le_antisymm (rectVariation_le_iff.2 fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [hρ]) zero_le

end Defs

/-! ### Fractional Brownian motion -/

/-- The covariance of fractional Brownian motion, with `α` twice the Hurst index. -/
private noncomputable def fbmCov (α u v : ℝ) : ℝ := (|u| ^ α + |v| ^ α - |u - v| ^ α) / 2

/-- The function whose differences are the rectangle increments of `fbmCov` over
`[a, b] × [c, d]`. -/
private noncomputable def fbmAux (α a b y : ℝ) : ℝ := |b - y| ^ α - |a - y| ^ α

variable {α a b c d : ℝ}

private theorem fbmCov_increment (α a b c d : ℝ) :
    fbmCov α b d - fbmCov α a d - fbmCov α b c + fbmCov α a c =
      (fbmAux α a b c - fbmAux α a b d) / 2 := by
  simp only [fbmCov, fbmAux]
  ring

/-- `|G(y)| ≤ (b - a)^α`. -/
private theorem abs_fbmAux_le (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (hab : a ≤ b) (y : ℝ) :
    |fbmAux α a b y| ≤ (b - a) ^ α := by
  have key (p q : ℝ) (h : |p| ≤ |q| + (b - a)) : |p| ^ α ≤ |q| ^ α + (b - a) ^ α :=
    (Real.rpow_le_rpow (abs_nonneg _) h h₀).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (sub_nonneg.2 hab) h₀ h₁)
  have hba : |b - a| = b - a := abs_of_nonneg (sub_nonneg.2 hab)
  have h2 := key (b - y) (a - y) (by
    simpa [hba] using abs_add_le (a - y) (b - a))
  have h3 := key (a - y) (b - y) (by
    simpa [hba, abs_sub_comm a b] using abs_add_le (b - y) (a - b))
  rw [fbmAux, abs_le]
  constructor <;> linarith

/-- The rectangle increments are symmetric in the two intervals. -/
private theorem fbmAux_sub_symm (α a b c d : ℝ) :
    fbmAux α a b c - fbmAux α a b d = fbmAux α c d a - fbmAux α c d b := by
  simp only [fbmAux, abs_sub_comm c, abs_sub_comm d]
  ring

/-- `G` increases on `(-∞, a]`. -/
private theorem fbmAux_le_of_le_left (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (hab : a ≤ b) (hcd : c ≤ d)
    (hda : d ≤ a) : fbmAux α a b c ≤ fbmAux α a b d := by
  have h := Real.rpow_add_rpow_le_of_add_eq h₀ h₁ (a := a - c) (b := b - d) (c := a - d)
    (d := b - c) (by linarith) (by linarith) (by linarith) (by ring)
  rw [fbmAux, fbmAux, abs_of_nonneg (by linarith : 0 ≤ b - c), abs_of_nonneg
    (by linarith : 0 ≤ a - c), abs_of_nonneg (by linarith : 0 ≤ b - d),
    abs_of_nonneg (by linarith : 0 ≤ a - d)]
  linarith

/-- `G` increases on `[b, ∞)`. -/
private theorem fbmAux_le_of_le_right (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (hab : a ≤ b) (hcd : c ≤ d)
    (hbc : b ≤ c) : fbmAux α a b c ≤ fbmAux α a b d := by
  have h := Real.rpow_add_rpow_le_of_add_eq h₀ h₁ (a := c - a) (b := d - b) (c := c - b)
    (d := d - a) (by linarith) (by linarith) (by linarith) (by ring)
  rw [fbmAux, fbmAux, abs_of_nonpos (by linarith : b - c ≤ 0), abs_of_nonpos
    (by linarith : a - c ≤ 0), abs_of_nonpos (by linarith : b - d ≤ 0),
    abs_of_nonpos (by linarith : a - d ≤ 0)]
  simp only [neg_sub]
  linarith

/-- The function `Ψ` whose differences bound the `1/α`-th powers of the rectangle increments. -/
private noncomputable def fbmPot (α a b y : ℝ) : ℝ :=
  (if a < y then b - a else 0) + (if b < y then b - a else 0) + min (max y a) b +
    (b - a) ^ (1 - α) / 2 * (fbmAux α a b (min y a) + fbmAux α a b (max y b))

/-- The oscillation of `Ψ` is at most `5 (b - a)`. -/
private theorem fbmPot_sub_le (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (hab : a ≤ b) (c d : ℝ) :
    fbmPot α a b d - fbmPot α a b c ≤ 5 * (b - a) := by
  have hδ : 0 ≤ b - a := sub_nonneg.2 hab
  have hG (y : ℝ) := abs_le.1 (abs_fbmAux_le h₀ h₁ hab y)
  have hpow : (b - a) ^ (1 - α) * (b - a) ^ α = b - a := by
    rw [← Real.rpow_add' hδ (by simp), sub_add_cancel, Real.rpow_one]
  have hmul : (b - a) ^ (1 - α) / 2 * (fbmAux α a b (min d a) + fbmAux α a b (max d b) -
      (fbmAux α a b (min c a) + fbmAux α a b (max c b))) ≤ 2 * (b - a) := by
    calc _ ≤ (b - a) ^ (1 - α) / 2 * (4 * (b - a) ^ α) := by
          gcongr
          linarith [hG (min d a), hG (max d b), hG (min c a), hG (max c b)]
      _ = 2 * (b - a) := by linear_combination 2 * hpow
  have hmin : min (max d a) b - min (max c a) b ≤ b - a := by
    linarith [min_le_right (max d a) b, le_min (le_max_right c a) hab]
  have hite (p q : ℝ) : (if p < d then b - a else 0) - (if q < c then b - a else 0) ≤ b - a := by
    split_ifs <;> linarith
  rw [fbmPot, fbmPot]
  linarith [hite a a, hite b b]

/-- A rectangle increment over `[a, b] × [c, d]` is at most `(b - a)^α` in absolute value. -/
private theorem abs_fbmAux_sub_div_two_le (h₀ : 0 ≤ α) (h₁ : α ≤ 1) (hab : a ≤ b) (c d : ℝ) :
    |(fbmAux α a b c - fbmAux α a b d) / 2| ≤ (b - a) ^ α := by
  have hc := abs_le.1 (abs_fbmAux_le h₀ h₁ hab c)
  have hd := abs_le.1 (abs_fbmAux_le h₀ h₁ hab d)
  rw [abs_le]
  constructor <;> linarith

/-- The bound that telescopes: for a nonpositive rectangle increment `J` over `[a, b] × [c, d]`,
`|J|^{1/α} ≤ (b - a)^{1-α} |J|`. -/
private theorem abs_rpow_inv_le_of_fbmAux_le (h₀ : 0 < α) (h₁ : α ≤ 1) (hab : a ≤ b)
    (h : fbmAux α a b c ≤ fbmAux α a b d) :
    |(fbmAux α a b c - fbmAux α a b d) / 2| ^ α⁻¹ ≤
      (b - a) ^ (1 - α) / 2 * (fbmAux α a b d - fbmAux α a b c) := by
  have hJ := abs_fbmAux_sub_div_two_le h₀.le h₁ hab c d
  have habs : |(fbmAux α a b c - fbmAux α a b d) / 2| =
      (fbmAux α a b d - fbmAux α a b c) / 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  set J := (fbmAux α a b c - fbmAux α a b d) / 2
  calc |J| ^ α⁻¹ = |J| ^ (α⁻¹ - 1) * |J| := by
        rw [← Real.rpow_add_one' (abs_nonneg _) (by simpa using h₀.ne'), sub_add_cancel]
    _ ≤ ((b - a) ^ α) ^ (α⁻¹ - 1) * |J| := by
        gcongr
        exact sub_nonneg.2 ((one_le_inv₀ h₀).2 h₁)
    _ = (b - a) ^ (1 - α) * |J| := by
        rw [← Real.rpow_mul (sub_nonneg.2 hab), mul_sub, mul_inv_cancel₀ h₀.ne', mul_one]
    _ = _ := by rw [habs]; ring

/-- The `1/α`-th power of a rectangle increment is bounded by the difference of `Ψ`. -/
private theorem abs_rpow_inv_le_fbmPot_sub (h₀ : 0 < α) (h₁ : α ≤ 1) (hab : a ≤ b) (hcd : c ≤ d) :
    |(fbmAux α a b c - fbmAux α a b d) / 2| ^ α⁻¹ ≤ fbmPot α a b d - fbmPot α a b c := by
  have hδ : 0 ≤ b - a := sub_nonneg.2 hab
  have hJ₁ := abs_fbmAux_sub_div_two_le h₀.le h₁ hab c d
  have hJ₂ := abs_fbmAux_sub_div_two_le h₀.le h₁ hcd a b
  rw [← fbmAux_sub_symm] at hJ₂
  have hroot {r : ℝ} (hr : 0 ≤ r) (h : |(fbmAux α a b c - fbmAux α a b d) / 2| ≤ r ^ α) :
      |(fbmAux α a b c - fbmAux α a b d) / 2| ^ α⁻¹ ≤ r :=
    (Real.rpow_le_rpow (abs_nonneg _) h (inv_nonneg.2 h₀.le)).trans_eq
      (Real.rpow_rpow_inv hr h₀.ne')
  -- the summands of `Ψ` are monotone
  have hite (p : ℝ) : 0 ≤ (if p < d then b - a else 0) - (if p < c then b - a else 0) := by
    split_ifs <;> linarith
  have hmin : min (max c a) b ≤ min (max d a) b := by gcongr
  have hpos : 0 ≤ (b - a) ^ (1 - α) / 2 := by positivity
  have hleft := mul_le_mul_of_nonneg_left (fbmAux_le_of_le_left h₀.le h₁ hab
    (min_le_min_right a hcd) (min_le_right d a)) hpos
  have hright := mul_le_mul_of_nonneg_left (fbmAux_le_of_le_right h₀.le h₁ hab
    (max_le_max_right b hcd) (le_max_right c b)) hpos
  rw [fbmPot, fbmPot]
  rcases le_or_gt d a with hda | had
  · rw [min_eq_left hda, min_eq_left (hcd.trans hda)] at hleft ⊢
    linarith [abs_rpow_inv_le_of_fbmAux_le h₀ h₁ hab (fbmAux_le_of_le_left h₀.le h₁ hab hcd hda),
      hite a, hite b]
  rcases le_or_gt b c with hbc | hcb
  · rw [max_eq_left hbc, max_eq_left (hbc.trans hcd)] at hright ⊢
    linarith [abs_rpow_inv_le_of_fbmAux_le h₀ h₁ hab (fbmAux_le_of_le_right h₀.le h₁ hab hcd hbc),
      hite a, hite b]
  rcases lt_or_ge c a with hca | hac
  · have h := hite b
    rw [ite_eq_left had, ite_eq_right hca.le.not_gt]
    linarith [hroot hδ hJ₁]
  rcases lt_or_ge b d with hbd | hdb
  · have h := hite a
    rw [ite_eq_left hbd, ite_eq_right hcb.le.not_gt]
    linarith [hroot hδ hJ₁]
  · rw [max_eq_left hac, max_eq_left had.le, min_eq_left hcb.le, min_eq_left hdb] at hmin ⊢
    linarith [hroot (sub_nonneg.2 hcd) hJ₂, hite a, hite b]

/-- **The covariance of fractional Brownian motion has finite two-dimensional variation**, with an
explicit constant: for Hurst index `0 < H ≤ 1/2`, the `1/(2H)`-th power of its two-dimensional
`1/(2H)`-variation on `[s, t]²` is at most `5 (t - s)`. -/
theorem rectVariation_fbmCov_le_five_mul {H : ℝ} (hH : 0 < H) (hH2 : H ≤ 1 / 2) (s t : ℝ) :
    rectVariation (1 / (2 * H))
      (fun u v ↦ (|u| ^ (2 * H) + |v| ^ (2 * H) - |u - v| ^ (2 * H)) / 2) s t ≤
        ENNReal.ofReal (5 * (t - s)) := by
  have h₀ : 0 < 2 * H := by linarith
  have h₁ : 2 * H ≤ 1 := by linarith
  refine rectVariation_le_iff.2 fun k n u v hu hu0 hu1 hv _ _ ↦ ?_
  have hsum {m : ℕ} (g : Fin (m + 1) → ℝ) :
      ∑ j : Fin m, (g j.succ - g j.castSucc) = g (Fin.last m) - g 0 := by
    rw [Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]
  -- the sum over the second partition
  have hinner (i : Fin k) : ∑ j : Fin n,
      ‖fbmCov (2 * H) (u i.succ) (v j.succ) - fbmCov (2 * H) (u i.castSucc) (v j.succ) -
        fbmCov (2 * H) (u i.succ) (v j.castSucc) +
        fbmCov (2 * H) (u i.castSucc) (v j.castSucc)‖ₑ ^ (1 / (2 * H)) ≤
          ENNReal.ofReal (5 * (u i.succ - u i.castSucc)) := by
    have hi : u i.castSucc ≤ u i.succ := hu i.castSucc_lt_succ.le
    have hterm (j : Fin n) := abs_rpow_inv_le_fbmPot_sub h₀ h₁ hi (hv j.castSucc_lt_succ.le)
    calc _ ≤ ∑ j : Fin n, ENNReal.ofReal (fbmPot (2 * H) (u i.castSucc) (u i.succ) (v j.succ) -
            fbmPot (2 * H) (u i.castSucc) (u i.succ) (v j.castSucc)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [fbmCov_increment, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity), one_div]
          exact ENNReal.ofReal_le_ofReal (hterm j)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
            (Real.rpow_nonneg (abs_nonneg _) _).trans (hterm j),
            hsum fun j ↦ fbmPot (2 * H) (u i.castSucc) (u i.succ) (v j)]
          exact ENNReal.ofReal_le_ofReal (fbmPot_sub_le h₀.le h₁ hi _ _)
  refine (Finset.sum_le_sum fun i _ ↦ hinner i).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (by norm_num) (sub_nonneg.2 (hu i.castSucc_lt_succ.le)), ← Finset.mul_sum,
    hsum u, hu0, hu1]

/-- **The covariance of fractional Brownian motion has finite two-dimensional variation** (Friz and
Victoir, Proposition 15.5): for Hurst index `0 < H ≤ 1/2` there is a constant `K` such that the
`1/(2H)`-th power of its two-dimensional `1/(2H)`-variation on `[s, t]²` is at most `K (t - s)`, for
all real `s` and `t`. By `TauCeti.rectVariation_fbmCov_le_five_mul` one can take `K = 5`. -/
theorem rectVariation_fbmCov_le {H : ℝ} (hH : 0 < H) (hH2 : H ≤ 1 / 2) :
    ∃ K, ∀ s t, rectVariation (1 / (2 * H))
      (fun u v ↦ (|u| ^ (2 * H) + |v| ^ (2 * H) - |u - v| ^ (2 * H)) / 2) s t ≤
        ENNReal.ofReal (K * (t - s)) :=
  ⟨5, rectVariation_fbmCov_le_five_mul hH hH2⟩

end TauCeti
