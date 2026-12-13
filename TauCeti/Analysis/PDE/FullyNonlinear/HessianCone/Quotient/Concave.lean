/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Derivative
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Concavity of Hessian quotients

For `0 ≤ l < k ≤ n`, the normalized Hessian quotient `(σ_k/σ_l)^(1/(k-l))` is concave on the
Hessian cone `Γ_k` (`TauCeti.concaveOn_hessianQuotient`). This is the concavity input for the
Hessian quotient operators `σ_k/σ_l` of fully nonlinear elliptic equations and for their tangent
inequalities: a concave function lies below its tangent planes.

The adjacent quotient `σ_{k+1}/σ_k` is concave on the Hessian cone `Γ_{k+1}`.
The induction uses the recurrence
`(k+2) σ_{k+2}/σ_{k+1} = Σᵢ (λᵢ − λᵢ²/(λᵢ + (σ_{k+1}/σ_k)(λ|i)))`.
Here `λ|i` is obtained by zeroing coordinate `i`. Deletion positivity puts `λ|i` in
`Γ_{k+1}` when `λ ∈ Γ_{k+2}`. Each denominator is positive and concave, so
each square-over-denominator term is convex (`TauCeti.mul_add_mul_sq_div_le`).
The general normalized quotient is the geometric mean of the intervening adjacent quotients.

The file also records the basic properties of `TauCeti.hessianQuotient` on `Γ_k`: smoothness
(`TauCeti.contDiffOn_hessianQuotient`), symmetry (`TauCeti.hessianQuotient_comp_perm`) and, for
`l < k`, positive homogeneity of degree one (`TauCeti.hessianQuotient_smul`).

## References

* J. Spruck, *Geometric aspects of the theory of fully nonlinear elliptic equations*, in
  *Global theory of minimal surfaces*, Clay Math. Proc. 2 (2005), Proposition 2.15 and
  Theorem 2.16.
-/

public section

noncomputable section

open Finset Function MvPolynomial

namespace TauCeti

variable {n k : ℕ}

/-- The adjacent elementary symmetric quotient `σ_{k+1}/σ_k`, on `Γ_{k+1}`. -/
def hessianAdjacentRatio (k : ℕ) (μ : Fin n → ℝ) : ℝ :=
  eval μ (esymm (Fin n) ℝ (k + 1)) / eval μ (esymm (Fin n) ℝ k)

/-- The defining equation of `hessianAdjacentRatio`. -/
theorem hessianAdjacentRatio_def (k : ℕ) (μ : Fin n → ℝ) :
    hessianAdjacentRatio k μ =
      eval μ (esymm (Fin n) ℝ (k + 1)) / eval μ (esymm (Fin n) ℝ k) := (rfl)

/-- The adjacent quotient `σ_{k+1}/σ_k` is positive on `Γ_{k+1}`. -/
theorem hessianAdjacentRatio_pos {μ : Fin n → ℝ} (hμ : μ ∈ hessianCone n (k + 1)) :
    0 < hessianAdjacentRatio k μ :=
  div_pos (eval_esymm_pos_of_mem_hessianCone hμ)
    (eval_esymm_pos_of_mem_hessianCone (hessianCone_subset_hessianCone (Nat.le_succ k) hμ))

private theorem eval_update_zero_esymm_pos_of_mem_succ_succ {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 2)) (i : Fin n) :
    0 < eval (update μ i 0) (esymm (Fin n) ℝ k) :=
  eval_update_zero_esymm_pos_of_mem_hessianCone
    (hessianCone_subset_hessianCone (Nat.le_succ _) hμ) i

private def adjacentDenominator (k : ℕ) (i : Fin n) (μ : Fin n → ℝ) : ℝ :=
  μ i + hessianAdjacentRatio k (update μ i 0)

private theorem adjacentDenominator_eq {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 2)) (i : Fin n) :
    adjacentDenominator k i μ =
      eval μ (esymm (Fin n) ℝ (k + 1)) / eval (update μ i 0) (esymm (Fin n) ℝ k) := by
  rw [adjacentDenominator, hessianAdjacentRatio, eval_esymm_succ_eq_mul_add μ i k]
  field_simp [(eval_update_zero_esymm_pos_of_mem_succ_succ hμ i).ne']

private theorem adjacentDenominator_pos {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 2)) (i : Fin n) :
    0 < adjacentDenominator k i μ := by
  rw [adjacentDenominator_eq hμ]
  exact div_pos (mem_hessianCone.mp hμ _ (mem_Icc.mpr ⟨by omega, by omega⟩))
    (eval_update_zero_esymm_pos_of_mem_succ_succ hμ i)

private theorem adjacentRatio_succ_eq {μ : Fin n → ℝ} (hμ : μ ∈ hessianCone n (k + 2)) :
    (k + 2 : ℝ) * hessianAdjacentRatio (k + 1) μ =
      ∑ i, (μ i - μ i ^ 2 / adjacentDenominator k i μ) := by
  have hpos : 0 < eval μ (esymm (Fin n) ℝ (k + 1)) :=
    mem_hessianCone.mp hμ _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hterm (i : Fin n) : μ i - μ i ^ 2 / adjacentDenominator k i μ =
      (μ i * eval (update μ i 0) (esymm (Fin n) ℝ (k + 1))) /
        eval μ (esymm (Fin n) ℝ (k + 1)) := by
    rw [adjacentDenominator_eq hμ]
    field_simp [hpos.ne', (eval_update_zero_esymm_pos_of_mem_succ_succ hμ i).ne']
    linear_combination μ i * eval_esymm_succ_eq_mul_add μ i k
  simp_rw [hterm]
  rw [← sum_div, sum_mul_eval_update_zero_esymm, hessianAdjacentRatio, mul_div_assoc]
  push_cast
  ring

private theorem adjacentDenominator_jensen
    (hk : ConcaveOn ℝ (hessianCone n (k + 1)) (hessianAdjacentRatio k))
    {μ ν : Fin n → ℝ} (hμ : μ ∈ hessianCone n (k + 2)) (hν : ν ∈ hessianCone n (k + 2))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin n) :
    a * adjacentDenominator k i μ + b * adjacentDenominator k i ν ≤
      adjacentDenominator k i (a • μ + b • ν) := by
  have hu : update (a • μ + b • ν) i 0 = a • update μ i 0 + b • update ν i 0 := by
    ext j
    by_cases hj : j = i <;> simp [hj, update_of_ne]
  have hh := hk.2 (update_zero_mem_hessianCone hμ i) (update_zero_mem_hessianCone hν i) ha hb hab
  simp only [smul_eq_mul] at hh
  simp only [adjacentDenominator, hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Every adjacent elementary symmetric quotient `σ_{k+1}/σ_k` is concave on `Γ_{k+1}`. -/
theorem concaveOn_hessianAdjacentRatio (n k : ℕ) :
    ConcaveOn ℝ (hessianCone n (k + 1)) (hessianAdjacentRatio k) := by
  induction k with
  | zero =>
    refine ⟨convex_hessianCone n 1, fun μ _ ν _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp [hessianAdjacentRatio, esymm_one, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      mul_sum]
  | succ k ih =>
    refine ⟨convex_hessianCone n (k + 2), fun μ hμ ν hν a b ha hb hab ↦ ?_⟩
    let w := a • μ + b • ν
    have hw := (convex_hessianCone n (k + 2)) hμ hν ha hb hab
    have hterm (i : Fin n) :
        a * (μ i - μ i ^ 2 / adjacentDenominator k i μ) +
            b * (ν i - ν i ^ 2 / adjacentDenominator k i ν) ≤
          w i - w i ^ 2 / adjacentDenominator k i w := by
      have hμi := adjacentDenominator_pos hμ i
      have hνi := adjacentDenominator_pos hν i
      have hwden : 0 < a * adjacentDenominator k i μ + b * adjacentDenominator k i ν := by
        rcases ha.eq_or_lt with ha | ha
        · simp only [← ha, zero_add] at hab
          simpa [← ha, hab] using hνi
        · positivity
      have hj := adjacentDenominator_jensen ih hμ hν ha hb hab i
      have hle := (div_le_div_of_nonneg_left (sq_nonneg (w i)) hwden hj).trans
        (mul_add_mul_sq_div_le ha hb hμi hνi)
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle ⊢
      linarith
    have hsum := sum_le_sum (fun i (_ : i ∈ univ) ↦ hterm i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← adjacentRatio_succ_eq hμ,
      ← adjacentRatio_succ_eq hν, ← adjacentRatio_succ_eq hw] at hsum
    simp only [smul_eq_mul]
    exact le_of_mul_le_mul_left (by linarith only [hsum] : (k + 2 : ℝ) *
      (a * hessianAdjacentRatio (k + 1) μ + b * hessianAdjacentRatio (k + 1) ν) ≤
        (k + 2 : ℝ) * hessianAdjacentRatio (k + 1) w) (by positivity)

/-- The normalized Hessian quotient `(σ_k/σ_l)^(1/(k-l))`. -/
def hessianQuotient (k l : ℕ) (μ : Fin n → ℝ) : ℝ :=
  (eval μ (esymm (Fin n) ℝ k) / eval μ (esymm (Fin n) ℝ l)) ^ ((k - l : ℕ) : ℝ)⁻¹

/-- The defining equation of `hessianQuotient`. -/
theorem hessianQuotient_def (k l : ℕ) (μ : Fin n → ℝ) :
    hessianQuotient k l μ =
      (eval μ (esymm (Fin n) ℝ k) / eval μ (esymm (Fin n) ℝ l)) ^ ((k - l : ℕ) : ℝ)⁻¹ := (rfl)

/-- In the degenerate case `k ≤ l`, the zero exponent makes the totalized quotient `1`. -/
@[simp]
theorem hessianQuotient_of_le {l : ℕ} (hkl : k ≤ l) (μ : Fin n → ℝ) :
    hessianQuotient k l μ = 1 := by
  simp [hessianQuotient_def, Nat.sub_eq_zero_of_le hkl]

/-- The normalized Hessian quotient is positive on `Γ_k`. -/
theorem hessianQuotient_pos {l : ℕ} {μ : Fin n → ℝ} (hμ : μ ∈ hessianCone n k) :
    0 < hessianQuotient k l μ := by
  by_cases hkl : k ≤ l
  · simp [hessianQuotient_of_le hkl]
  rw [hessianQuotient_def]
  exact Real.rpow_pos_of_pos (div_pos (eval_esymm_pos_of_mem_hessianCone hμ)
    (eval_esymm_pos_of_mem_hessianCone (hessianCone_subset_hessianCone (by omega) hμ))) _

/-- The normalized Hessian quotient is smooth on `Γ_k`. In the degenerate case `k ≤ l` it is the
constant `1`. -/
theorem contDiffOn_hessianQuotient (n k l : ℕ) {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (hessianQuotient (n := n) k l) (hessianCone n k) := by
  by_cases hkl : k ≤ l
  · exact contDiffOn_const.congr fun μ _ ↦ hessianQuotient_of_le hkl μ
  intro μ hμ
  have hk := eval_esymm_pos_of_mem_hessianCone hμ
  have hl := eval_esymm_pos_of_mem_hessianCone
    (hessianCone_subset_hessianCone (Nat.le_of_not_ge hkl) hμ)
  have hp (j : ℕ) : ContDiff ℝ m fun ν : Fin n → ℝ ↦ eval ν (esymm (Fin n) ℝ j) :=
    (AnalyticOnNhd.eval_mvPolynomial (esymm (Fin n) ℝ j)).contDiff
  exact (((hp k).contDiffAt.div (hp l).contDiffAt hl.ne').rpow_const_of_ne
    (div_pos hk hl).ne').contDiffWithinAt

/-- The normalized Hessian quotient is symmetric. -/
@[simp]
theorem hessianQuotient_comp_perm (k l : ℕ) (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℝ) :
    hessianQuotient k l (μ ∘ σ) = hessianQuotient k l μ := by
  simp only [hessianQuotient_def, eval_comp_perm_esymm]

/-- The normalized Hessian quotient is positively homogeneous of degree one on `Γ_k`, for
`l < k`. -/
theorem hessianQuotient_smul {l : ℕ} (hlk : l < k) {t : ℝ} (ht : 0 < t) {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) :
    hessianQuotient k l (t • μ) = t * hessianQuotient k l μ := by
  have hk := eval_esymm_pos_of_mem_hessianCone hμ
  have hl := eval_esymm_pos_of_mem_hessianCone (hessianCone_subset_hessianCone hlk.le hμ)
  have hkl : 0 < k - l := Nat.sub_pos_of_lt hlk
  have ht' : t ^ k / t ^ l = t ^ (k - l) := (pow_sub₀ t ht.ne' hlk.le).symm
  rw [hessianQuotient_def, hessianQuotient_def, (isHomogeneous_esymm k).eval_smul,
    (isHomogeneous_esymm l).eval_smul, mul_div_mul_comm, ht',
    Real.mul_rpow (pow_nonneg ht.le _) (div_pos hk hl).le, Real.pow_rpow_inv_natCast ht.le hkl.ne']

/-- For adjacent degrees the exponent is `1`, so the normalized quotient is the adjacent
quotient `σ_{k+1}/σ_k`. -/
@[simp]
theorem hessianQuotient_succ_self (k : ℕ) (μ : Fin n → ℝ) :
    hessianQuotient (k + 1) k μ = hessianAdjacentRatio k μ := by
  simp [hessianQuotient_def, hessianAdjacentRatio_def]

/-- The product of the adjacent quotients from degree `l` to degree `k` telescopes to
`σ_k/σ_l` on `Γ_k`. -/
theorem prod_hessianAdjacentRatio_eq {l : ℕ} (hlk : l ≤ k) {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) :
    ∏ j ∈ Ico l k, hessianAdjacentRatio j μ =
      eval μ (esymm (Fin n) ℝ k) / eval μ (esymm (Fin n) ℝ l) := by
  let u (j : ℕ) : ℝˣ := if h : j ≤ k then
    Units.mk0 _ (eval_esymm_pos_of_mem_hessianCone (hessianCone_subset_hessianCone h hμ)).ne'
  else 1
  have hu (j : ℕ) (hj : j ≤ k) : (u j : ℝ) = eval μ (esymm (Fin n) ℝ j) := by
    simp [u, hj]
  have hh := congrArg (fun x : ℝˣ ↦ (x : ℝ)) (Finset.prod_Ico_div u hlk)
  simp only [Units.coe_prod, Units.val_div_eq_div_val, hu k le_rfl, hu l hlk] at hh
  rw [← hh]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [hessianAdjacentRatio, hu (j + 1) (mem_Ico.mp hj).2, hu j (mem_Ico.mp hj).2.le]

/-- The normalized Hessian quotient is concave on `Γ_k`. In the degenerate case
`k ≤ l`, the zero exponent makes the totalized quotient constant. -/
theorem concaveOn_hessianQuotient (n k l : ℕ) :
    ConcaveOn ℝ (hessianCone n k) (hessianQuotient k l) := by
  by_cases hkl : k ≤ l
  · exact (concaveOn_const (c := (1 : ℝ)) (convex_hessianCone n k)).congr fun μ _ ↦
      (hessianQuotient_of_le hkl μ).symm
  have hlk : l < k := Nat.lt_of_not_ge hkl
  let s := Ico l k
  let ratios (μ : Fin n → ℝ) (j : s) := hessianAdjacentRatio j μ
  have hcard : Fintype.card s = k - l := by simp [s, Nat.card_Ico]
  have hgeom {μ : Fin n → ℝ} (hμ : μ ∈ hessianCone n k) :
      (∏ j : s, ratios μ j) ^ (Fintype.card s : ℝ)⁻¹ = hessianQuotient k l μ := by
    rw [hcard, hessianQuotient, ← prod_hessianAdjacentRatio_eq hlk.le hμ]
    congr 1
    exact s.prod_coe_sort (hessianAdjacentRatio · μ)
  have hpos {μ : Fin n → ℝ} (hμ : μ ∈ hessianCone n k) (j : s) : 0 ≤ ratios μ j :=
    (hessianAdjacentRatio_pos (hessianCone_subset_hessianCone (mem_Ico.mp j.property).2 hμ)).le
  refine ⟨convex_hessianCone n k, fun μ hμ ν hν a b ha hb hab ↦ ?_⟩
  have hw := (convex_hessianCone n k) hμ hν ha hb hab
  have hJ := Real.concaveOn_prod_rpow.2 (x := ratios μ) (y := ratios ν) (hpos hμ) (hpos hν)
    ha hb hab
  dsimp only at hJ
  rw [hgeom hμ, hgeom hν] at hJ
  refine hJ.trans ?_
  rw [← hgeom hw]
  have hmix (j : s) : 0 ≤ a * ratios μ j + b * ratios ν j :=
    add_nonneg (mul_nonneg ha (hpos hμ j)) (mul_nonneg hb (hpos hν j))
  apply Real.rpow_le_rpow (prod_nonneg fun j _ ↦ hmix j) _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine prod_le_prod₀ (fun j _ ↦ hmix j) fun j _ ↦ ?_
  have hj := (mem_Ico.mp j.property).2
  exact (concaveOn_hessianAdjacentRatio n j).2 (hessianCone_subset_hessianCone hj hμ)
    (hessianCone_subset_hessianCone hj hν) ha hb hab

end TauCeti
