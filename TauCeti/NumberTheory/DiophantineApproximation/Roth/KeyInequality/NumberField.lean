/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.ApproximationClass
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.WeightedIndex
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.MvPolynomial.Abv.Taylor

/-!
# The key inequality of Roth's theorem over a number field

Let `K` be a number field, `F` a field extension of `K`, and fix finite sets `Sinf` of infinite
places and `Sfin` of finite places of `K`, and at each such place `v` an absolute value `w v` of
`F` lying over `v`. Let `Q` be a polynomial over `K` in variables indexed by `ι`, with partial
degrees `degreeOf j Q ≤ d j`, and let `β : ι → K` be a point with `Q(β) ≠ 0`. Suppose that at every
place `v` of `Sinf` and `Sfin` the image of `Q` over `F` has weighted index at least `t`, with the
weights `d`, at a point `(α j v)_j` of targets in `F`, and that every coordinate `β j` is close to
its target there: its local approximation factor `min 1 (w v (β j - α j v)) ^ mult` is at most
`H(β j) ^ (-θ v)`, where `H` is the relative height. If `D ≤ d j h(β j)` for every `j`, then

```text
t D ∑ v, θ v ≤ h(Q) + ∑ j, d j h(β j) + 2 ∑ j, d j ∑ v, mult v log (2 max(w v (α j v), 1))
              + 2 [K : ℚ] ∑ j, log (d j + 1)
```

in relative logarithmic heights (`NumberField.mul_mul_sum_le_logHeight_add_of_le_weightedIndex`).
This is Bombieri–Gubler's comparison of an upper bound for `Q(β)` at every place with the product
formula, Steps III–V of the proof of Theorem 6.4.1. At a place of `Sinf` or `Sfin` the value
`Q(β)` is bounded through the Taylor expansion of `Q` at the target point, where only multi-indices
of weight at least `t` survive; at every other place it is bounded trivially. Both bounds carry the
local factor of the coefficients of `Q` and the factors `max (v (β j), 1) ^ d j`, so their product
over all places is `H(Q) ∏ j, H(β j) ^ d j` by the product formula, and no height is charged twice.

In Roth's proof the polynomial `Q` is a Hasse derivative of an auxiliary polynomial `P` with a large
index at the targets, chosen not to vanish at `β` and of order the index of `P` at `β`.
`NumberField.mul_mul_sum_le_logHeight_add_of_weightedIndex_le` states the inequality for `P`
itself: if `P` has index at least `t` at the targets and at most `s` at `β`, then `t - s` takes the
place of `t`, at the cost of `[K : ℚ] log 2 ∑ j, d j` in the height.

With `θ v = κ c v / N` for an approximation class `c` of side `1 / N`, the sum `∑ v, θ v` is at
least `(1 - |S| / N) κ`, while `t` is close to half the number of variables and the remaining
terms are small against `D`; for `κ > 2` this is the contradiction that proves Roth's theorem.

## Main results

* `NumberField.mul_mul_sum_le_logHeight_add_of_le_weightedIndex`: the key inequality for a
  polynomial that does not vanish at `β`.
* `NumberField.mul_mul_sum_le_logHeight_add_of_weightedIndex_le`: the key inequality for a
  polynomial of index at most `s` at `β`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), Theorem 6.4.1, Steps III–V of the proof.
-/

public section

open Finset Real Height Module MvPolynomial
open scoped NNReal

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-! ### The multiplication table of the coefficients and the monomials -/

section Table

variable {Q : MvPolynomial ι K} {d : ι → ℕ} {β : ι → K}

/-- The local sup norm of the multiplication table `(c_s ∏ j, β j ^ e j)_{s, e}`, with `s` running
over the monomials of `Q` and `e ≤ d`, is at least the largest coefficient of `Q` times
`∏ j, max (v (β j), 1) ^ d j`. -/
private theorem iSup_coeff_mul_prod_le (v : AbsoluteValue K ℝ) :
    (⨆ s : Q.support, v (Q.coeff s)) * ∏ j, max (v (β j)) 1 ^ d j ≤
      ⨆ p : Q.support × (∀ j, Fin (d j + 1)), v (Q.coeff p.1 * ∏ j, β j ^ (p.2 j : ℕ)) := by
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun s : Q.support ↦ Q.coeff s)
    (fun e : ∀ j, Fin (d j + 1) ↦ ∏ j, β j ^ (e j : ℕ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  simp_rw [map_prod]
  rw [Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass v (x := fun j (k : Fin (d j + 1)) ↦
    β j ^ (k : ℕ))]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  rcases le_total (v (β j)) 1 with h | h
  · rw [max_eq_right h, one_pow]
    exact Finite.le_ciSup_of_le 0 (by simp)
  · rw [max_eq_left h]
    exact Finite.le_ciSup_of_le (Fin.last (d j)) (by simp [map_pow])

variable [Height.AdmissibleAbsValues K]

/-- The multiplication table `(c_s ∏ j, β j ^ e j)_{s, e}` of the coefficients of `Q ≠ 0` and the
monomials `e ≤ d` at `β` has height `H(Q) ∏ j, H(β j) ^ d j`. -/
private theorem mulHeight_coeff_mul_prod (hQ : Q ≠ 0) :
    mulHeight (fun p : Q.support × (∀ j, Fin (d j + 1)) ↦ Q.coeff p.1 * ∏ j, β j ^ (p.2 j : ℕ)) =
      Q.mulHeight * ∏ j, mulHeight₁ (β j) ^ d j := by
  obtain ⟨s, hs⟩ := support_nonempty.2 hQ
  have hc : (fun s : Q.support ↦ Q.coeff s) ≠ 0 :=
    Function.ne_iff.2 ⟨⟨s, hs⟩, mem_support_iff.1 hs⟩
  have hpow (j : ι) : (fun k : Fin (d j + 1) ↦ β j ^ (k : ℕ)) ≠ 0 :=
    Function.ne_iff.2 ⟨0, by simp⟩
  have hm : (fun e : ∀ j, Fin (d j + 1) ↦ ∏ j, β j ^ (e j : ℕ)) ≠ 0 :=
    Function.ne_iff.2 ⟨0, by simp⟩
  rw [mulHeight_fun_mul_eq hc hm, mulHeight_fun_prod_eq hpow, ← mulHeight_eq_support]
  simp_rw [mulHeight_pow_range]

end Table

/-! ### The local bounds -/

section Local

variable {F : Type*} [Field F] [Algebra K F]

/-- If `D ≤ d j h j` for every `j` with `0 ≤ D`, then a multi-index `μ ≤ d` of weight
`∑ j, μ j / d j ≥ t` has `t D ≤ ∑ j, μ j h j`. -/
private theorem mul_le_sum_mul {d : ι → ℕ} {h : ι → ℝ} {t D : ℝ} (hD : 0 ≤ D)
    (hDh : ∀ j, D ≤ d j * h j) {μ : ι →₀ ℕ} (hμd : ∀ j, μ j ≤ d j)
    (hμt : t ≤ ∑ j, (μ j : ℝ) / d j) : t * D ≤ ∑ j, μ j * h j := by
  calc t * D ≤ (∑ j, (μ j : ℝ) / d j) * D := mul_le_mul_of_nonneg_right hμt hD
    _ = ∑ j, (μ j : ℝ) / d j * D := sum_mul ..
    _ ≤ ∑ j, μ j * h j := sum_le_sum fun j _ ↦ by
        rcases (Nat.zero_le (d j)).eq_or_lt with h₀ | h₀
        · have : μ j = 0 := Nat.le_zero.1 (h₀ ▸ hμd j)
          simp [this]
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast h₀)]
          have := mul_le_mul_of_nonneg_left (hDh j) (Nat.cast_nonneg (μ j))
          linarith

/-- If `min 1 (w (β j - a j)) ^ n ≤ H(β j) ^ (-θ)` for every `j`, with `D ≤ d j h(β j)`, then every
multi-index `μ ≤ d` of weight `∑ j, μ j / d j ≥ t` has
`∏ j, w (β j - a j) ^ μ j ≤ ∏ j, (2 max (v (β j), 1) max (w (a j), 1)) ^ d j ·
exp (-(θ / n) t D)`. -/
private theorem prod_apply_sub_pow_le [NumberField K] {v : AbsoluteValue K ℝ}
    {w : AbsoluteValue F ℝ} [w.LiesOver v] {n : ℕ} (hn : 0 < n) {d : ι → ℕ} {β : ι → K}
    {a : ι → F} {θ t D : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j))
    (hβ : ∀ j, min 1 (w (algebraMap K F (β j) - a j)) ^ n ≤ mulHeight₁ (β j) ^ (-θ))
    {μ : ι →₀ ℕ} (hμd : ∀ j, μ j ≤ d j) (hμt : t ≤ ∑ j, (μ j : ℝ) / d j) :
    ∏ j, w (algebraMap K F (β j) - a j) ^ μ j ≤
      (∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j) * exp (-(θ / n * (t * D))) := by
  set u : ι → ℝ := fun j ↦ w (algebraMap K F (β j) - a j)
  have hu (j : ι) : 0 ≤ u j := w.nonneg _
  -- The part of `u j` above `1` is at most `2 max (v (β j), 1) max (w (a j), 1)`.
  have hmax (j : ι) : max 1 (u j) ^ μ j ≤ (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j := by
    have hβj : w (algebraMap K F (β j)) = v (β j) := AbsoluteValue.LiesOver.apply_algebraMap v _
    have h₁ : u j ≤ 2 * max (v (β j)) 1 * max (w (a j)) 1 := by
      have := (w.sub_le_add (algebraMap K F (β j)) (a j)).trans_eq (by rw [hβj])
      nlinarith [le_max_left (v (β j)) 1, le_max_right (v (β j)) 1, le_max_left (w (a j)) 1,
        le_max_right (w (a j)) 1, w.nonneg (a j), v.nonneg (β j)]
    have h₂ : 1 ≤ 2 * max (v (β j)) 1 * max (w (a j)) 1 := by
      nlinarith [le_max_right (v (β j)) 1, le_max_right (w (a j)) 1]
    exact (pow_le_pow_right₀ (le_max_left _ _) (hμd j)).trans
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le h₂ h₁) _)
  -- The part of `u j` below `1` is at most `H(β j) ^ (-θ / n)`.
  have hmin (j : ι) : min 1 (u j) ^ μ j ≤ exp (-(θ / n) * (μ j * logHeight₁ (β j))) := by
    have hH := mulHeight₁_pos (β j)
    have h₀ : 0 ≤ min 1 (u j) := le_min zero_le_one (hu j)
    have h₁ : min 1 (u j) ≤ mulHeight₁ (β j) ^ (-θ / n) := by
      calc min 1 (u j) = (min 1 (u j) ^ n) ^ ((n : ℝ)⁻¹) :=
            (pow_rpow_inv_natCast h₀ hn.ne').symm
        _ ≤ (mulHeight₁ (β j) ^ (-θ)) ^ ((n : ℝ)⁻¹) :=
            rpow_le_rpow (pow_nonneg h₀ _) (hβ j) (by positivity)
        _ = mulHeight₁ (β j) ^ (-θ / n) := by rw [← rpow_mul hH.le, div_eq_mul_inv]
    refine (pow_le_pow_left₀ h₀ h₁ _).trans_eq ?_
    rw [← rpow_natCast, ← rpow_mul hH.le, rpow_def_of_pos hH, logHeight₁_eq_log_mulHeight₁]
    ring_nf
  have hsum := mul_le_sum_mul hD hDβ hμd hμt
  calc ∏ j, u j ^ μ j = (∏ j, min 1 (u j) ^ μ j) * ∏ j, max 1 (u j) ^ μ j := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [← mul_pow, min_mul_max, one_mul]
    _ ≤ exp (∑ j, -(θ / n) * (μ j * logHeight₁ (β j))) *
          ∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j := by
        rw [exp_sum]
        exact mul_le_mul (prod_le_prod₀ (fun j _ ↦ pow_nonneg (le_min zero_le_one (hu j)) _)
          fun j _ ↦ hmin j) (prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ hmax j)
          (by positivity) (by positivity)
    _ ≤ exp (-(θ / n * (t * D))) * ∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j := by
        refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ θ / n)
        rw [← mul_sum]
        linarith
    _ = _ := mul_comm _ _

variable [NumberField K] {v : AbsoluteValue K ℝ} {w : AbsoluteValue F ℝ} [w.LiesOver v] {n : ℕ}
  {Q : MvPolynomial ι K} {d : ι → ℕ} {a : ι → F} {t : ℝ} {β : ι → K} {θ D : ℝ}

/-- **The value of `Q` at `β` at a place of `S`.** If the image of `Q` over `F` has weighted index
at least `t` at `a`, and `β` approximates `a` at `w` as in `prod_apply_sub_pow_le`, then `v (Q(β))`
is at most the largest coefficient of `Q` times `∏ j, max (v (β j), 1) ^ d j`, times
`(∏ j, (d j + 1)) ^ 2 (∏ j, (2 max (w (a j), 1)) ^ d j) ^ 2 · exp (-(θ / n) t D)`. -/
private theorem apply_eval_le_of_liesOver (hn : 0 < n) (hd : ∀ j, Q.degreeOf j ≤ d j)
    (ht : ENNReal.ofReal t ≤ weightedIndex d a (Q.map (algebraMap K F))) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j))
    (hβ : ∀ j, min 1 (w (algebraMap K F (β j) - a j)) ^ n ≤ mulHeight₁ (β j) ^ (-θ)) :
    v (eval β Q) ≤ ((⨆ s : Q.support, v (Q.coeff s)) * ∏ j, max (v (β j)) 1 ^ d j) *
      ((∏ j, ((d j : ℝ) + 1)) ^ 2 *
        ((∏ j, (2 * max (w (a j)) 1) ^ d j) ^ 2 * exp (-(θ / n * (t * D))))) := by
  refine (AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex w v hd
    (abv_coeff_le_iSup_support v Q) ht β (by positivity)
    fun μ hμd hμt ↦ prod_apply_sub_pow_le (v := v) hn hθ hD hDβ hβ hμd hμt).trans_eq ?_
  simp only [mul_pow, prod_mul_distrib]
  ring

/-- **The value of `Q` at `β` at a nonarchimedean place of `S`**, as `apply_eval_le_of_liesOver`
without the factor `(∏ j, (d j + 1)) ^ 2`. -/
private theorem apply_eval_le_of_liesOver_of_isNonarchimedean (hw : IsNonarchimedean w)
    (hn : 0 < n) (hd : ∀ j, Q.degreeOf j ≤ d j)
    (ht : ENNReal.ofReal t ≤ weightedIndex d a (Q.map (algebraMap K F))) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j))
    (hβ : ∀ j, min 1 (w (algebraMap K F (β j) - a j)) ^ n ≤ mulHeight₁ (β j) ^ (-θ)) :
    v (eval β Q) ≤ ((⨆ s : Q.support, v (Q.coeff s)) * ∏ j, max (v (β j)) 1 ^ d j) *
      ((∏ j, (2 * max (w (a j)) 1) ^ d j) ^ 2 * exp (-(θ / n * (t * D)))) := by
  refine (AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex_of_isNonarchimedean hw v hd
    (abv_coeff_le_iSup_support v Q) ht β (by positivity)
    fun μ hμd hμt ↦ prod_apply_sub_pow_le (v := v) hn hθ hD hDβ hβ hμd hμt).trans ?_
  have hB : 0 ≤ ⨆ s : Q.support, v (Q.coeff s) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hle : ∏ j, max (w (a j)) 1 ^ d j ≤ ∏ j, (2 * max (w (a j)) 1) ^ d j :=
    prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) one_le_two) _
  calc (⨆ s : Q.support, v (Q.coeff s)) * (∏ j, max (w (a j)) 1 ^ d j) *
        ((∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j) * exp (-(θ / n * (t * D))))
      ≤ (⨆ s : Q.support, v (Q.coeff s)) * (∏ j, (2 * max (w (a j)) 1) ^ d j) *
        ((∏ j, (2 * max (v (β j)) 1 * max (w (a j)) 1) ^ d j) * exp (-(θ / n * (t * D)))) := by
        gcongr
    _ = _ := by
        simp only [mul_pow, prod_mul_distrib]
        ring

end Local

/-! ### The product formula -/

section ProductFormula

variable [NumberField K] {κ : Type*} [Finite κ]

/-- **The product formula against a tuple, with typed bounds.** This is
`NumberField.one_le_mulHeight_mul_prod_of_apply_le` with the bounds at the infinite and at the
finite places given as functions on the two types of places. -/
private theorem one_le_mulHeight_mul_prod_of_apply_le' {x : κ → K} {y : K} (hy : y ≠ 0)
    (S₀ : Finset (FinitePlace K)) (Binf : InfinitePlace K → ℝ) (Bfin : FinitePlace K → ℝ)
    (hinf : ∀ v : InfinitePlace K, v y ≤ Binf v * ⨆ i, v (x i))
    (hfin : ∀ v ∈ S₀, v y ≤ Bfin v * ⨆ i, v (x i))
    (hout : ∀ v : FinitePlace K, v ∉ S₀ → v y ≤ ⨆ i, v (x i)) :
    1 ≤ mulHeight x * ((∏ v : InfinitePlace K, Binf v ^ v.mult) * ∏ v ∈ S₀, Bfin v) := by
  classical
  -- Spread the bounds to all absolute values; an infinite place and a finite place never share
  -- their underlying absolute value.
  have hne (v : InfinitePlace K) (u : FinitePlace K) : v.val ≠ u.val := fun h ↦
    v.not_isNonarchimedean (h ▸ fun x y ↦ u.add_le x y)
  set B : AbsoluteValue K ℝ → ℝ := fun u ↦
    if h : ∃ v : InfinitePlace K, v.val = u then Binf h.choose
    else if h : ∃ v : FinitePlace K, v.val = u then Bfin h.choose else 0
  have hBinf (v : InfinitePlace K) : B v.val = Binf v := by
    have h : ∃ v' : InfinitePlace K, v'.val = v.val := ⟨v, rfl⟩
    simp only [B, dite_eq_left h, Subtype.ext h.choose_spec]
  have hBfin (v : FinitePlace K) : B v.val = Bfin v := by
    have h : ∃ v' : FinitePlace K, v'.val = v.val := ⟨v, rfl⟩
    have h' : ¬∃ v' : InfinitePlace K, v'.val = v.val := fun ⟨v', hv'⟩ ↦ hne v' v hv'
    simp only [B, dite_eq_right h', dite_eq_left h, Subtype.ext h.choose_spec]
  simpa only [hBinf, hBfin] using one_le_mulHeight_mul_prod_of_apply_le hy S₀ B
    (fun v ↦ hBinf v ▸ hinf v) (fun v hv ↦ hBfin v ▸ hfin v hv) hout

/-- The bounds of the key inequality at the places, with a factor `c` at every infinite place and a
factor `G a` at every place `a` of `Sinf` and `Sfin`, multiply to
`c ^ [K : ℚ] ∏ a, G a ^ weight`. -/
private theorem prod_pow_mult_mul_prod_eq {Sinf : Finset (InfinitePlace K)}
    {Sfin : Finset (FinitePlace K)} [DecidablePred (· ∈ Sinf)] [DecidablePred (· ∈ Sfin)] (c : ℝ)
    (G : Sinf ⊕ Sfin → ℝ) :
    (∏ v : InfinitePlace K, (c * if h : v ∈ Sinf then G (.inl ⟨v, h⟩) else 1) ^ v.mult) *
        ∏ v ∈ Sfin, (if h : v ∈ Sfin then G (.inr ⟨v, h⟩) else 1) =
      c ^ finrank ℚ K * ∏ a, G a ^ sPlaceWeight Sinf Sfin a := by
  have hinf : ∏ v : InfinitePlace K, (if h : v ∈ Sinf then G (.inl ⟨v, h⟩) else 1) ^ v.mult =
      ∏ v : Sinf, G (.inl v) ^ v.val.mult := by
    rw [← prod_subset (subset_univ Sinf) fun v _ hv ↦ by simp [hv], ← prod_coe_sort Sinf]
    exact prod_congr rfl fun v _ ↦ by simp [v.property]
  have hfin :
      ∏ v ∈ Sfin, (if h : v ∈ Sfin then G (.inr ⟨v, h⟩) else 1) = ∏ v : Sfin, G (.inr v) := by
    rw [← prod_coe_sort Sfin]
    exact prod_congr rfl fun v _ ↦ by simp [v.property]
  simp_rw [mul_pow, prod_mul_distrib]
  rw [hinf, hfin, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Fintype.prod_sum_type]
  simp only [sPlaceWeight_inl, sPlaceWeight_inr, pow_one]
  ring

end ProductFormula

/-! ### The key inequality -/

variable [NumberField K] {F : Type*} [Field F] [Algebra K F]
  {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
  (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)

/-- **The product formula against the local bounds for `Q(β)`.** Under the hypotheses of the key
inequality, `1` is at most `H(Q) ∏ j, H(β j) ^ d j` times `(∏ j, (d j + 1)) ^ (2 [K : ℚ])` times
the product over the places `v` of `Sinf` and `Sfin` of
`((∏ j, (2 max (w v (α j v), 1)) ^ d j) ^ 2 exp (-(θ v / weight v) t D)) ^ weight v`. -/
private theorem one_le_mulHeight_mul_pow_mul_prod
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : ι → AbsoluteValue K ℝ → F) {Q : MvPolynomial ι K} {d : ι → ℕ}
    (hd : ∀ j, Q.degreeOf j ≤ d j) {t : ℝ}
    (ht : ∀ a, ENNReal.ofReal t ≤
      weightedIndex d (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) (Q.map (algebraMap K F)))
    {β : ι → K} (hQβ : eval β Q ≠ 0) {θ : Sinf ⊕ Sfin → ℝ} (hθ : ∀ a, 0 ≤ θ a)
    (hβ : ∀ j a, approxFactor Sinf Sfin w (α j) (β j) a ≤ mulHeight₁ (β j) ^ (-θ a))
    {D : ℝ} (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j)) :
    1 ≤ (Q.mulHeight * ∏ j, mulHeight₁ (β j) ^ d j) *
      (((∏ j, ((d j : ℝ) + 1)) ^ 2) ^ finrank ℚ K *
        ∏ a, ((∏ j, (2 * max (w (sPlaceAbsValue Sinf Sfin a)
          (α j (sPlaceAbsValue Sinf Sfin a))) 1) ^ d j) ^ 2 *
            exp (-(θ a / sPlaceWeight Sinf Sfin a * (t * D)))) ^ sPlaceWeight Sinf Sfin a) := by
  classical
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hQβ (map_zero _)
  rw [← mulHeight_coeff_mul_prod hQ, ← prod_pow_mult_mul_prod_eq]
  set C : ℝ := ∏ j, ((d j : ℝ) + 1) with hC_def
  have hC : 1 ≤ C := one_le_prod₀ fun j _ ↦ by simp
  -- The bound at a place of `Sinf` or `Sfin`, apart from the factor `C ^ 2` at an infinite place.
  set G : Sinf ⊕ Sfin → ℝ := fun a ↦
    (∏ j, (2 * max (w (sPlaceAbsValue Sinf Sfin a)
      (α j (sPlaceAbsValue Sinf Sfin a))) 1) ^ d j) ^ 2 *
      exp (-(θ a / sPlaceWeight Sinf Sfin a * (t * D)))
  set x := fun p : Q.support × (∀ j, Fin (d j + 1)) ↦ Q.coeff p.1 * ∏ j, β j ^ (p.2 j : ℕ)
    with hx_def
  have hx (v : AbsoluteValue K ℝ) :=
    iSup_coeff_mul_prod_le (Q := Q) (d := d) (β := β) v
  refine one_le_mulHeight_mul_prod_of_apply_le' (x := x) hQβ Sfin
    (fun v ↦ C ^ 2 * if h : v ∈ Sinf then G (.inl ⟨v, h⟩) else 1)
    (fun v ↦ if h : v ∈ Sfin then G (.inr ⟨v, h⟩) else 1) (fun v ↦ ?_) (fun v hv ↦ ?_)
    fun v _ ↦ ?_
  · by_cases h : v ∈ Sinf
    · have := hwInf v h
      have ht' := ht (.inl ⟨v, h⟩)
      simp only [sPlaceAbsValue_inl] at ht'
      simp only [h, ↓reduceDIte, G, sPlaceAbsValue_inl, sPlaceWeight_inl]
      exact (apply_eval_le_of_liesOver (v := v.val) (w := w v.val) InfinitePlace.mult_pos hd
        ht' (hθ _) hD hDβ fun j ↦ by simpa using hβ j (.inl ⟨v, h⟩)).trans
        ((mul_le_mul_of_nonneg_right (hx v.val) (by positivity)).trans_eq
          (by simp only [hC_def, hx_def, InfinitePlace.coe_apply]; ring))
    · simp only [h, ↓reduceDIte, mul_one]
      refine (v.val.apply_eval_le hd (abv_coeff_le_iSup_support v.val Q) β).trans ?_
      rw [mul_right_comm]
      refine (mul_le_mul_of_nonneg_right (hx v.val) (by positivity)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero)
        (Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
  · have := hwFin v hv
    have ht' := ht (.inr ⟨v, hv⟩)
    simp only [sPlaceAbsValue_inr] at ht'
    simp only [hv, ↓reduceDIte, G, sPlaceAbsValue_inr, sPlaceWeight_inr]
    have hw : IsNonarchimedean (w v.val) :=
      AbsoluteValue.isNonarchimedean_of_liesOver (u := v.val) v.add_le
    refine (apply_eval_le_of_liesOver_of_isNonarchimedean (v := v.val) hw one_pos hd
      ht' (hθ _) hD hDβ fun j ↦ by simpa using hβ j (.inr ⟨v, hv⟩)).trans
      ((mul_le_mul_of_nonneg_right (hx v.val) (by positivity)).trans_eq
        (by simp only [hx_def, FinitePlace.coe_apply]; ring))
  · have hv' : IsNonarchimedean v.val := v.add_le
    exact (hv'.apply_eval_le hd (abv_coeff_le_iSup_support v.val Q) β).trans (hx v.val)

/-- **The key inequality of Roth's theorem over a number field** (Bombieri–Gubler, Theorem 6.4.1,
Steps III–V of the proof). Let `w v` lie over `v` at every place of `Sinf` and `Sfin`, and let `Q`
have partial degrees `degreeOf j Q ≤ d j` and its image over `F` weighted index at least `t` at the
point `(α j v)_j` of targets at every such place `v`. Let `β : ι → K` with `Q(β) ≠ 0` approximate
the targets: `approxFactor (α j) (β j) v ≤ H(β j) ^ (-θ v)` with `θ v ≥ 0`, at every place `v` and
for every `j`. If `0 ≤ D ≤ d j h(β j)` for every `j`, then, in relative logarithmic heights,
`t D ∑ v, θ v` is at most
`h(Q) + ∑ j, d j h(β j) + 2 ∑ j, d j ∑ v, mult v log (2 max (w v (α j v), 1)) +
2 [K : ℚ] ∑ j, log (d j + 1)`, the sum over `v` running over the places of `Sinf` and `Sfin` with
weight `mult v` at an infinite place and `1` at a finite one. -/
theorem mul_mul_sum_le_logHeight_add_of_le_weightedIndex
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : ι → AbsoluteValue K ℝ → F) {Q : MvPolynomial ι K} {d : ι → ℕ}
    (hd : ∀ j, Q.degreeOf j ≤ d j) {t : ℝ}
    (ht : ∀ a, ENNReal.ofReal t ≤
      weightedIndex d (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) (Q.map (algebraMap K F)))
    {β : ι → K} (hQβ : eval β Q ≠ 0) {θ : Sinf ⊕ Sfin → ℝ} (hθ : ∀ a, 0 ≤ θ a)
    (hβ : ∀ j a, approxFactor Sinf Sfin w (α j) (β j) a ≤ mulHeight₁ (β j) ^ (-θ a))
    {D : ℝ} (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j)) :
    t * D * ∑ a, θ a ≤ Q.logHeight + ∑ j, d j * logHeight₁ (β j) +
      2 * ∑ j, d j * ∑ a, sPlaceWeight Sinf Sfin a *
        log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α j (sPlaceAbsValue Sinf Sfin a))) 1) +
      2 * finrank ℚ K * ∑ j, log (d j + 1) := by
  have hmain := one_le_mulHeight_mul_pow_mul_prod w hwInf hwFin α hd ht hQβ hθ hβ hD hDβ
  set C : ℝ := ∏ j, ((d j : ℝ) + 1) with hC_def
  have hC : 1 ≤ C := one_le_prod₀ fun j _ ↦ by simp
  set G : Sinf ⊕ Sfin → ℝ := fun a ↦
    (∏ j, (2 * max (w (sPlaceAbsValue Sinf Sfin a)
      (α j (sPlaceAbsValue Sinf Sfin a))) 1) ^ d j) ^ 2 *
      exp (-(θ a / sPlaceWeight Sinf Sfin a * (t * D)))
  -- Take logarithms in the product formula.
  have hGpos (a : Sinf ⊕ Sfin) : 0 < G a := by
    simp only [G]
    positivity
  have hG (a : Sinf ⊕ Sfin) : sPlaceWeight Sinf Sfin a * log (G a) =
      2 * ∑ j, d j * (sPlaceWeight Sinf Sfin a *
        log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α j (sPlaceAbsValue Sinf Sfin a))) 1)) -
        θ a * (t * D) := by
    have hn : (sPlaceWeight Sinf Sfin a : ℝ) ≠ 0 := by
      rcases a with v | v <;> simp [InfinitePlace.mult_ne_zero]
    simp only [G]
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_pow,
      log_prod (fun j _ ↦ by positivity)]
    simp_rw [log_pow]
    set n : ℝ := (sPlaceWeight Sinf Sfin a : ℝ)
    set u := sPlaceAbsValue Sinf Sfin a
    have hs : ∑ j, (d j : ℝ) * (n * log (2 * max (w u (α j u)) 1)) =
        n * ∑ j, (d j : ℝ) * log (2 * max (w u (α j u)) 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [hs]
    field_simp
    push_cast
    ring
  have hC₀ : (C ^ 2) ^ finrank ℚ K ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by linarith))
  have hG₀ : ∏ a, G a ^ sPlaceWeight Sinf Sfin a ≠ 0 :=
    (prod_pos fun a _ ↦ pow_pos (hGpos a) _).ne'
  have hlog := log_le_log one_pos hmain
  have hH₀ : ∏ j, mulHeight₁ (β j) ^ d j ≠ 0 :=
    (prod_pos fun j _ ↦ pow_pos (mulHeight₁_pos _) _).ne'
  rw [log_one, log_mul (mul_ne_zero Q.mulHeight_pos.ne' hH₀) (mul_ne_zero hC₀ hG₀),
    log_mul Q.mulHeight_pos.ne' hH₀, log_mul hC₀ hG₀, log_prod (fun j _ ↦ by positivity),
    log_prod (fun a _ ↦ (pow_pos (hGpos a) _).ne'), ← MvPolynomial.logHeight_eq_log_mulHeight,
    log_pow, log_pow, hC_def, log_prod (fun j _ ↦ by positivity)] at hlog
  simp_rw [log_pow, ← logHeight₁_eq_log_mulHeight₁, hG, sum_sub_distrib, ← mul_sum] at hlog
  rw [sum_comm] at hlog
  simp_rw [← mul_sum] at hlog
  rw [← sum_mul, mul_comm (∑ a, θ a), Nat.cast_ofNat] at hlog
  linarith


/-- **The key inequality of Roth's theorem over a number field, for the auxiliary polynomial**
(Bombieri–Gubler, Theorem 6.4.1, Steps III–V of the proof). Let `w v` lie over `v` at every place
of `Sinf` and `Sfin`, and let `P` have partial degrees `degreeOf j P ≤ d j`, its image over `F`
weighted index at least `t` at the point `(α j v)_j` of targets at every such place `v`, and
weighted index at most `s` at `β : ι → K`. Let `β` approximate the targets:
`approxFactor (α j) (β j) v ≤ H(β j) ^ (-θ v)` with `θ v ≥ 0`, at every place `v` and for every
`j`. If `0 ≤ D ≤ d j h(β j)` for every `j`, then, in relative logarithmic heights,
`(t - s) D ∑ v, θ v` is at most
`h(P) + [K : ℚ] log 2 ∑ j, d j + ∑ j, d j h(β j) +
2 ∑ j, d j ∑ v, mult v log (2 max (w v (α j v), 1)) +
2 [K : ℚ] ∑ j, log (d j + 1)`. -/
theorem mul_mul_sum_le_logHeight_add_of_weightedIndex_le
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : ι → AbsoluteValue K ℝ → F) {P : MvPolynomial ι K} {d : ι → ℕ}
    (hd : ∀ j, P.degreeOf j ≤ d j) {t : ℝ}
    (ht : ∀ a, ENNReal.ofReal t ≤
      weightedIndex d (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) (P.map (algebraMap K F)))
    {β : ι → K} {s : ℝ≥0} (hs : weightedIndex d β P ≤ s) {θ : Sinf ⊕ Sfin → ℝ}
    (hθ : ∀ a, 0 ≤ θ a)
    (hβ : ∀ j a, approxFactor Sinf Sfin w (α j) (β j) a ≤ mulHeight₁ (β j) ^ (-θ a))
    {D : ℝ} (hD : 0 ≤ D) (hDβ : ∀ j, D ≤ d j * logHeight₁ (β j)) :
    (t - s) * D * ∑ a, θ a ≤ P.logHeight + finrank ℚ K * (∑ j, d j) * log 2 +
      ∑ j, d j * logHeight₁ (β j) +
      2 * ∑ j, d j * ∑ a, sPlaceWeight Sinf Sfin a *
        log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α j (sPlaceAbsValue Sinf Sfin a))) 1) +
      2 * finrank ℚ K * ∑ j, log (d j + 1) := by
  -- Choose a Hasse derivative `Q` of `P` of order the index of `P` at `β` with `Q(β) ≠ 0`.
  obtain ⟨μ, hμβ, hμ⟩ := exists_weightedIndex_eq_weight (r := d)
    (mt (weightedIndex_eq_top_of_taylor_eq_zero d) (ne_top_of_le_ne_top ENNReal.coe_ne_top hs))
  have ht' (a : Sinf ⊕ Sfin) : ENNReal.ofReal (t - s) ≤ weightedIndex d
      (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) ((hasseDeriv μ P).map (algebraMap K F)) := by
    have h := weightedIndex_le_weightedIndex_hasseDeriv_add d
      (fun j ↦ α j (sPlaceAbsValue Sinf Sfin a)) μ (P.map (algebraMap K F))
    rw [hasseDeriv_map, ← hμ] at h
    calc ENNReal.ofReal (t - s) = ENNReal.ofReal t - s := by
          rw [ENNReal.ofReal_sub _ s.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ _ - weightedIndex d β P := tsub_le_tsub (ht a) hs
      _ ≤ _ := tsub_le_iff_right.2 h
  have hkey := mul_mul_sum_le_logHeight_add_of_le_weightedIndex w hwInf hwFin α
    (degreeOf_hasseDeriv_le_of_le hd μ) ht' hμβ hθ hβ hD hDβ
  -- The height of `Q` exceeds that of `P` by at most `[K : ℚ] log 2 ∑ j, d j`.
  have htot : P.totalDegree ≤ ∑ j, d j := by
    refine Finset.sup_le fun m hm ↦ ?_
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact sum_le_sum fun j _ ↦ (monomial_le_degreeOf j hm).trans (hd j)
  have hQ := logHeight_hasseDeriv_le μ P
  rw [totalWeight_eq_finrank] at hQ
  have : (P.totalDegree : ℝ) * log 2 ≤ (∑ j, d j : ℕ) * log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast htot) (log_nonneg one_le_two)
  push_cast at this hkey ⊢
  nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (finrank ℚ K))]

end NumberField
