/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Derivative
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.Monotone
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin

/-!
# Strict ellipticity of normalized Hessian quotients

On `Γ_k`, each coordinate derivative of `(σ_k/σ_l)^(1/(k-l))` is strictly positive
for `l < k`. Newton's inequality and the strict log-concavity of binomial coefficients
make the successive quotients of the elementary symmetric functions of the deleted vector
strictly decreasing. The quotient rule then gives a positive numerator, since the terms
involving the deleted coordinate cancel.
-/

public section

open Finset Function MvPolynomial

namespace TauCeti

private theorem choose_mul_choose_lt_sq {n j : ℕ} (hj : j + 1 ≤ n) :
    (n.choose j : ℝ) * n.choose (j + 2) < (n.choose (j + 1) : ℝ) ^ 2 := by
  let q : ℝ := ((n - (j + 1) : ℕ) : ℝ)
  have hq : 0 ≤ q := by positivity
  have hc : (n - j : ℕ) = (n - (j + 1)) + 1 := by omega
  have h₁ : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (q + 1) := by
    have h := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.choose_succ_right_eq n j)
    push_cast [hc] at h
    simpa only [q] using h
  have h₂ : (n.choose (j + 2) : ℝ) * (j + 2) = n.choose (j + 1) * q := by
    have h := congrArg (fun t : ℕ ↦ (t : ℝ)) (Nat.choose_succ_right_eq n (j + 1))
    push_cast at h
    simpa only [q, add_assoc, one_add_one_eq_two] using h
  have hscale : 0 < (q + 1) * (j + 2) := by positivity
  apply (mul_lt_mul_iff_of_pos_right hscale).mp
  calc
    _ = ((n.choose j : ℝ) * (q + 1)) * (n.choose (j + 2) * (j + 2)) := by ring
    _ = (n.choose (j + 1) : ℝ) ^ 2 * ((j + 1) * q) := by rw [← h₁, h₂]; ring
    _ < _ := by
      have hpos : 0 < (n.choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos hj
      apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos hpos)
      nlinarith

private theorem eval_esymm_mul_eval_esymm_lt_sq_of_ne_zero {n j : ℕ} (μ : Fin n → ℝ)
    (hmid : eval μ (esymm (Fin n) ℝ (j + 1)) ≠ 0) :
    eval μ (esymm (Fin n) ℝ j) * eval μ (esymm (Fin n) ℝ (j + 2)) <
      eval μ (esymm (Fin n) ℝ (j + 1)) ^ 2 := by
  by_cases hj : j + 2 ≤ n
  · let a : ℝ := n.choose j
    let b : ℝ := n.choose (j + 1)
    let c : ℝ := n.choose (j + 2)
    have ha : 0 < a := by
      dsimp [a]
      exact_mod_cast Nat.choose_pos (by omega : j ≤ n)
    have hb : 0 < b := by
      dsimp [b]
      exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ n)
    have hc : 0 < c := by
      dsimp [c]
      exact_mod_cast Nat.choose_pos hj
    have hnew := normalizedEsymm_mul_normalizedEsymm_le_sq μ j
    simp only [normalizedEsymm_def, Fintype.card_fin, div_mul_div_comm, div_pow] at hnew
    have hab : a * c < b ^ 2 := choose_mul_choose_lt_sq (by omega)
    apply (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hb)).mp
    calc
      _ ≤ eval μ (esymm (Fin n) ℝ (j + 1)) ^ 2 * (a * c) :=
        (div_le_div_iff₀ (mul_pos ha hc) (sq_pos_of_pos hb)).mp hnew
      _ < _ := mul_lt_mul_of_pos_left hab (sq_pos_of_ne_zero hmid)
  · have hz : esymm (Fin n) ℝ (j + 2) = 0 :=
      esymm_eq_zero_of_card_lt (by simpa using Nat.lt_of_not_ge hj)
    simpa [hz] using sq_pos_of_ne_zero hmid

private theorem deleted_esymm_pos {n k j : ℕ} {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) (hj : j < k) (i : Fin n) :
    0 < eval (update μ i 0) (esymm (Fin n) ℝ j) :=
  eval_update_zero_esymm_pos_of_mem_hessianCone
    (mem_hessianCone.mpr fun d hd ↦ mem_hessianCone.mp hμ d
      (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hj⟩)) i

private theorem deleted_esymm_ratio_strictAnti {n k : ℕ} {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n (k + 1)) (i : Fin n) :
    StrictAntiOn (fun j ↦ eval (update μ i 0) (esymm (Fin n) ℝ (j + 1)) /
      eval (update μ i 0) (esymm (Fin n) ℝ j)) (Set.Iic k) := by
  refine strictAntiOn_Iic_of_succ_lt fun j hj ↦ ?_
  simp only [Nat.succ_eq_succ, Nat.succ_eq_add_one, add_assoc, one_add_one_eq_two]
  apply (div_lt_div_iff₀ (deleted_esymm_pos hμ (by omega) i)
    (deleted_esymm_pos hμ (by omega) i)).mpr
  rw [mul_comm (eval (update μ i 0) (esymm (Fin n) ℝ (j + 2))), ← pow_two]
  exact eval_esymm_mul_eval_esymm_lt_sq_of_ne_zero _ (deleted_esymm_pos hμ (by omega) i).ne'

private theorem hasDerivAt_esymm_coordinate {n : ℕ} (μ : Fin n → ℝ) (i : Fin n) (j : ℕ) :
    HasDerivAt (fun t : ℝ ↦ eval (μ + t • Pi.single i 1) (esymm (Fin n) ℝ (j + 1)))
      (eval (update μ i 0) (esymm (Fin n) ℝ j)) 0 := by
  simp_rw [eval_add_smul_single_esymm_succ]
  simpa only [id_eq, one_mul] using
    (((hasDerivAt_id (0 : ℝ)).const_add (μ i)).mul_const
      (eval (update μ i 0) (esymm (Fin n) ℝ j))).add_const
      (eval (update μ i 0) (esymm (Fin n) ℝ (j + 1)))

private theorem deriv_hessianQuotient_coordinate_pos {n k l : ℕ} {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) (hlk : l < k) (i : Fin n) :
    0 < deriv (fun t : ℝ ↦
      (eval (μ + t • Pi.single i 1) (esymm (Fin n) ℝ k) /
        eval (μ + t • Pi.single i 1) (esymm (Fin n) ℝ l)) ^ ((k - l : ℕ) : ℝ)⁻¹) 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let f (d : ℕ) (t : ℝ) := eval (μ + t • Pi.single i 1) (esymm (Fin n) ℝ d)
  let δ (d : ℕ) := eval (update μ i 0) (esymm (Fin n) ℝ d)
  have hf (d : ℕ) (hd : d ≤ j + 1) : 0 < f d 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · simp [f]
    simpa [f] using mem_hessianCone.mp hμ d (mem_Icc.mpr ⟨hd', hd⟩)
  have hquot : ∃ c > 0, HasDerivAt (fun t ↦ f (j + 1) t / f l t) c 0 := by
    by_cases hl : l = 0
    · subst l
      exact ⟨δ j, deleted_esymm_pos hμ (by omega) i, by
        simpa [f] using hasDerivAt_esymm_coordinate μ i j⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    have hd := (hasDerivAt_esymm_coordinate μ i j).div
      (hasDerivAt_esymm_coordinate μ i m) (hf (m + 1) hlk.le).ne'
    refine ⟨_, div_pos ?_ (sq_pos_of_pos (hf (m + 1) hlk.le)), hd⟩
    have hh : δ (j + 1) / δ j < δ (m + 1) / δ m := by
      simpa only [δ] using deleted_esymm_ratio_strictAnti hμ i
        (Set.mem_Iic.mpr (by omega : m ≤ j)) (Set.mem_Iic.mpr le_rfl) (by omega : m < j)
    have hh' : δ (j + 1) * δ m < δ (m + 1) * δ j :=
      (div_lt_div_iff₀ (deleted_esymm_pos hμ (by omega) i)
        (deleted_esymm_pos hμ (by omega) i)).mp hh
    -- Expand both values at zero on the coordinate line. The terms containing `μ i` cancel.
    have hline (d : ℕ) : f (d + 1) 0 = μ i * δ d + δ (d + 1) := by
      simp only [f, δ, eval_add_smul_single_esymm_succ, add_zero]
    have hnum : 0 < δ j * f (m + 1) 0 - f (j + 1) 0 * δ m := by
      rw [hline m, hline j]
      nlinarith only [hh']
    simpa only [f, δ] using hnum
  obtain ⟨c, hc, hd⟩ := hquot
  have hbase := div_pos (hf (j + 1) le_rfl) (hf l hlk.le)
  have hexp : 0 < (((j + 1 - l : ℕ) : ℝ)⁻¹) :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlk))
  have hpow := hd.rpow_const (p := ((j + 1 - l : ℕ) : ℝ)⁻¹) (Or.inl hbase.ne')
  have hpos := mul_pos (mul_pos hc hexp) (Real.rpow_pos_of_pos hbase (((j + 1 - l : ℕ) : ℝ)⁻¹ - 1))
  rw [← hpow.deriv] at hpos
  simpa only [f] using hpos

/-- Every coordinate derivative of the normalized quotient `(σ_k/σ_l)^(1/(k-l))`
is positive on `Γ_k` for `l < k`. -/
theorem fderiv_hessianQuotient_single_pos {n k l : ℕ} {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) (hlk : l < k) (i : Fin n) :
    0 < fderiv ℝ (fun ν ↦ (eval ν (esymm (Fin n) ℝ k) /
      eval ν (esymm (Fin n) ℝ l)) ^ ((k - l : ℕ) : ℝ)⁻¹) μ (Pi.single i 1) := by
  let e : Fin n → ℝ := Pi.single i 1
  have hkpos := eval_esymm_pos_of_mem_hessianCone hμ
  have hlpos : 0 < eval μ (esymm (Fin n) ℝ l) :=
    eval_esymm_pos_of_mem_hessianCone (mem_hessianCone.mpr fun d hd ↦ mem_hessianCone.mp hμ d
      (mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hlk.le⟩))
  have hk := ((esymm (Fin n) ℝ k).hasFDerivAt_eval μ).differentiableAt
  have hl := ((esymm (Fin n) ℝ l).hasFDerivAt_eval μ).differentiableAt
  have hdiv := hk.mul (hl.inv hlpos.ne')
  simp only [← div_eq_mul_inv] at hdiv
  have hpow := hdiv.hasFDerivAt.rpow_const (p := ((k - l : ℕ) : ℝ)⁻¹)
    (Or.inl (div_pos hkpos hlpos).ne')
  have hline : HasDerivAt (fun t : ℝ ↦ μ + t • e) e 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add μ
  simp only [Pi.div_apply] at hpow
  have hcomp := hpow.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hpow.fderiv, ← hcomp.deriv]
  exact deriv_hessianQuotient_coordinate_pos hμ hlk i

end TauCeti
