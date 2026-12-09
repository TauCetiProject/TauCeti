/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.DysonBrownianMotion.Lyapunov
import TauCeti.RingTheory.Polynomial.Jacobi.Equilibrium
import TauCeti.Topology.Constructions.Pi

/-!
# The Stieltjes energy and the zeros of the Jacobi polynomials

Place a charge `p` at `1`, a charge `q` at `-1`, and `n` unit charges at points `y₁, …, yₙ` of
`[-1, 1]`, every pair of charges repelling with the logarithmic interaction. The exponential of
minus the energy of the configuration is

`stieltjesEnergy p q y = ∏ᵢ (1 - yᵢ) ^ p (1 + yᵢ) ^ q ∏_{i < j} |yᵢ - yⱼ|`.

Stieltjes proved that for the charges `p = (α + 1) / 2` and `q = (β + 1) / 2`, with `α, β > -1`,
this function is maximal on the cube `[-1, 1]ⁿ` exactly at the configurations whose points are
the zeros of the Jacobi polynomial `Pₙ^{(α,β)}`. This is `Polynomial.isMaxOn_stieltjesEnergy_iff`:
up to the order of the charges, the maximum is attained at exactly one configuration.

The file develops the energy itself first. It is continuous for `p, q ≥ 0`
(`Polynomial.continuous_stieltjesEnergy`), invariant under permutations of the charges
(`Polynomial.stieltjesEnergy_comp_perm`, through its expression by the Vandermonde determinant
`Polynomial.stieltjesEnergy_eq_mul_abs_det_vandermonde`), and, for nonzero charges, positive on
the cube exactly at the configurations of distinct points inside the open cube
(`Polynomial.stieltjesEnergy_pos_iff`).
There its logarithm is differentiable, and its partial derivative in `yᵢ` is the force
`∑_{j ≠ i} 1 / (yᵢ - yⱼ) + p / (yᵢ - 1) + q / (yᵢ + 1)` on the charge at `yᵢ`
(`Polynomial.hasFDerivAt_log_stieltjesEnergy`); the logarithmic pair interaction is
`TauCeti.Probability.logVandermonde`.

The proof of the characterization is Stieltjes'. The cube is compact, so a maximum exists. A
maximum is positive, so its points are distinct and lie in the open cube; it is then a critical
point of the logarithm of the energy, that is a configuration in equilibrium, and the
electrostatic characterization of the Jacobi zeros (`Polynomial.jacobi_equilibrium_iff_real`)
identifies its points with the zeros. Conversely every configuration of the zeros is a
permutation of a maximum, and has the same energy.

## References

* T. J. Stieltjes, *Sur certains polynômes qui vérifient une équation différentielle linéaire du
  second ordre et sur la théorie des fonctions de Lamé*, Acta Math. 6 (1885), 321–326.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, §6.7, Theorem 6.7.1.
-/

public section

noncomputable section

open Finset Filter Topology Matrix
open ContinuousLinearMap (proj)

namespace Polynomial

variable {n : ℕ}

/-- **The Stieltjes energy.** The exponential of minus the logarithmic energy of `n` unit charges
at the points `y i`, with a charge `p` at `1` and a charge `q` at `-1`:
`∏ᵢ (1 - yᵢ) ^ p (1 + yᵢ) ^ q ∏_{i < j} |yᵢ - yⱼ|`. -/
def stieltjesEnergy (p q : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∏ i, (1 - y i) ^ p * (1 + y i) ^ q) * ∏ i, ∏ j ∈ Ioi i, |y i - y j|

/-- Unfolding `stieltjesEnergy`. -/
theorem stieltjesEnergy_def (p q : ℝ) (y : Fin n → ℝ) :
    stieltjesEnergy p q y =
      (∏ i, (1 - y i) ^ p * (1 + y i) ^ q) * ∏ i, ∏ j ∈ Ioi i, |y i - y j| :=
  (rfl)

/-- The pair interaction in the Stieltjes energy is the absolute value of the Vandermonde
determinant. -/
theorem stieltjesEnergy_eq_mul_abs_det_vandermonde (p q : ℝ) (y : Fin n → ℝ) :
    stieltjesEnergy p q y =
      (∏ i, (1 - y i) ^ p * (1 + y i) ^ q) * |(vandermonde y).det| := by
  rw [stieltjesEnergy_def, det_vandermonde, abs_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [abs_prod]
  exact prod_congr rfl fun j _ ↦ abs_sub_comm _ _

/-- The Stieltjes energy does not depend on the labelling of the charges. -/
@[simp]
theorem stieltjesEnergy_comp_perm (p q : ℝ) (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    stieltjesEnergy p q (y ∘ σ) = stieltjesEnergy p q y := by
  have hV : vandermonde (y ∘ σ) = (vandermonde y).submatrix σ id := by
    ext i j
    simp [vandermonde_apply]
  rw [stieltjesEnergy_eq_mul_abs_det_vandermonde, stieltjesEnergy_eq_mul_abs_det_vandermonde, hV,
    det_permute, abs_mul]
  simp only [Function.comp_apply, Equiv.prod_comp σ fun i ↦ (1 - y i) ^ p * (1 + y i) ^ q]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- For nonnegative charges at `±1` the Stieltjes energy is continuous. -/
@[fun_prop]
theorem continuous_stieltjesEnergy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Continuous (stieltjesEnergy p q (n := n)) := by
  have h : stieltjesEnergy p q (n := n) = fun y ↦
      (∏ i, (1 - y i) ^ p * (1 + y i) ^ q) * ∏ i, ∏ j ∈ Ioi i, |y i - y j| :=
    funext (stieltjesEnergy_def p q)
  rw [h]
  fun_prop

/-- On the cube `[-1, 1]ⁿ` the Stieltjes energy is nonnegative. -/
theorem stieltjesEnergy_nonneg (p q : ℝ) {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-1) 1) :
    0 ≤ stieltjesEnergy p q y := by
  rw [stieltjesEnergy_def]
  refine mul_nonneg (prod_nonneg fun i _ ↦ mul_nonneg ?_ ?_) (by positivity)
  · exact Real.rpow_nonneg (by linarith [(hy i).2]) p
  · exact Real.rpow_nonneg (by linarith [(hy i).1]) q

/-- For nonzero charges at `±1`, the Stieltjes energy of a configuration in the cube `[-1, 1]ⁿ` is
positive exactly when its points are distinct and lie in the open cube `(-1, 1)ⁿ`. -/
theorem stieltjesEnergy_pos_iff {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Set.Icc (-1) 1) :
    0 < stieltjesEnergy p q y ↔ Function.Injective y ∧ ∀ i, y i ∈ Set.Ioo (-1) 1 := by
  rw [(stieltjesEnergy_nonneg p q hy).lt_iff_ne', stieltjesEnergy_eq_mul_abs_det_vandermonde,
    mul_ne_zero_iff, abs_ne_zero, det_vandermonde_ne_zero_iff, prod_ne_zero_iff, and_comm]
  refine and_congr_right' ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := mul_ne_zero_iff.mp (h i (mem_univ i))
    refine ⟨lt_of_le_of_ne (hy i).1 fun he ↦ hi.2 ?_, lt_of_le_of_ne (hy i).2 fun he ↦ hi.1 ?_⟩
    · rw [← he]
      norm_num [Real.zero_rpow hq]
    · rw [he, sub_self, Real.zero_rpow hp]
  · exact mul_ne_zero (Real.rpow_pos_of_pos (by linarith [(h i).2]) p).ne'
      (Real.rpow_pos_of_pos (by linarith [(h i).1]) q).ne'

/-- Inside the open cube, the logarithm of the Stieltjes energy of distinct points is the sum of
the logarithms of the distances to the fixed charges, weighted by those charges, and the
logarithmic pair interaction `TauCeti.Probability.logVandermonde`. -/
private theorem log_stieltjesEnergy {p q : ℝ} {y : Fin n → ℝ} (hy : Function.Injective y)
    (hy' : ∀ i, y i ∈ Set.Ioo (-1) 1) :
    Real.log (stieltjesEnergy p q y) =
      ∑ i, (p * Real.log (1 - y i) + q * Real.log (1 + y i)) +
        TauCeti.Probability.logVandermonde n y := by
  have h₁ (i : Fin n) : 0 < 1 - y i := by linarith [(hy' i).2]
  have h₂ (i : Fin n) : 0 < 1 + y i := by linarith [(hy' i).1]
  have hf (i : Fin n) : (1 - y i) ^ p * (1 + y i) ^ q ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (h₁ i) p) (Real.rpow_pos_of_pos (h₂ i) q)).ne'
  have hV : (vandermonde y).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hy
  rw [stieltjesEnergy_eq_mul_abs_det_vandermonde,
    Real.log_mul (prod_ne_zero_iff.mpr fun i _ ↦ hf i) (abs_ne_zero.mpr hV),
    Real.log_prod fun i _ ↦ hf i,
    TauCeti.Probability.logVandermonde_eq_log_abs_det_vandermonde hy]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_mul (Real.rpow_pos_of_pos (h₁ i) p).ne' (Real.rpow_pos_of_pos (h₂ i) q).ne',
    Real.log_rpow (h₁ i), Real.log_rpow (h₂ i)]

/-- **The force on each charge is the gradient of the logarithm of the energy.** At distinct
points `y i` inside the open cube `(-1, 1)ⁿ`, the logarithm of the Stieltjes energy is
differentiable, and its partial derivative in `y i` is the force
`∑_{j ≠ i} 1 / (y i - y j) + p / (y i - 1) + q / (y i + 1)` on the charge at `y i`. -/
theorem hasFDerivAt_log_stieltjesEnergy (p q : ℝ) {y : Fin n → ℝ} (hy : Function.Injective y)
    (hy' : ∀ i, y i ∈ Set.Ioo (-1) 1) :
    HasFDerivAt (fun z ↦ Real.log (stieltjesEnergy p q z))
      (∑ i, (∑ j ∈ univ.erase i, (y i - y j)⁻¹ + p / (y i - 1) + q / (y i + 1)) •
        (proj i : (Fin n → ℝ) →L[ℝ] ℝ)) y := by
  have h₁ (i : Fin n) : 1 - y i ≠ 0 := by linarith [(hy' i).2]
  have h₂ (i : Fin n) : 1 + y i ≠ 0 := by linarith [(hy' i).1]
  -- Near `y` the logarithm of the energy is given by `log_stieltjesEnergy`.
  have hev : (fun z ↦ Real.log (stieltjesEnergy p q z)) =ᶠ[𝓝 y] fun z ↦
      ∑ i, (p * Real.log (1 - z i) + q * Real.log (1 + z i)) +
        TauCeti.Probability.logVandermonde n z := by
    have hpi : Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ∈ 𝓝 y :=
      set_pi_mem_nhds Set.finite_univ fun i _ ↦ Ioo_mem_nhds (hy' i).1 (hy' i).2
    filter_upwards [TauCeti.isOpen_setOf_injective.mem_nhds hy, hpi] with z hz hz'
    exact log_stieltjesEnergy hz fun i ↦ hz' i (Set.mem_univ i)
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hfix : HasFDerivAt
      (fun z : Fin n → ℝ ↦ ∑ i, (p * Real.log (1 - z i) + q * Real.log (1 + z i)))
      (∑ i, (p * (1 - y i)⁻¹ * -1 + q * (1 + y i)⁻¹) • (proj i : (Fin n → ℝ) →L[ℝ] ℝ)) y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi := hasFDerivAt_apply (𝕜 := ℝ) i y
    convert (((hi.const_sub 1).log (h₁ i)).const_mul p).add
      (((hi.const_add 1).log (h₂ i)).const_mul q) using 1
    ext v
    simp only [mul_neg, mul_one, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      smul_neg, add_apply, neg_apply]
    ring
  convert hfix.add (TauCeti.Probability.hasFDerivAt_logVandermonde hy) using 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul, TauCeti.Probability.dysonDrift_apply,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Fin.pos i).ne')]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← neg_sub (1 : ℝ) (y i), inv_neg, add_comm (y i) 1]
  congr 1
  ring

/-- For nonzero charges at `±1`, some configuration in the cube has positive Stieltjes energy: the
points `i / (n + 1)` are distinct and lie in `[0, 1)`. -/
private theorem exists_stieltjesEnergy_pos {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ z : Fin n → ℝ, (∀ i, z i ∈ Set.Icc (-1) 1) ∧ 0 < stieltjesEnergy p q z := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hz (i : Fin n) : (i : ℝ) / (n + 1) ∈ Set.Ioo (-1) 1 := by
    have hi : (i : ℝ) < n + 1 := by exact_mod_cast i.isLt.trans (Nat.lt_succ_self n)
    constructor
    · exact lt_of_lt_of_le (by norm_num) (div_nonneg (Nat.cast_nonneg _) hn.le)
    · exact (div_lt_one hn).mpr hi
  refine ⟨fun i ↦ (i : ℝ) / (n + 1), fun i ↦ Set.Ioo_subset_Icc_self (hz i), ?_⟩
  refine (stieltjesEnergy_pos_iff hp hq fun i ↦ Set.Ioo_subset_Icc_self (hz i)).mpr ⟨?_, hz⟩
  intro i j h
  simp only [div_left_inj₀ hn.ne'] at h
  exact Fin.ext (by exact_mod_cast h)

/-- A maximum of the Stieltjes energy on the cube, for positive charges at `±1`, is a
configuration of distinct points of `(-1, 1)` in equilibrium. -/
private theorem equilibrium_of_isMaxOn_stieltjesEnergy {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1) 1)
    (hmax : IsMaxOn (stieltjesEnergy p q) (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1) 1) x) :
    Function.Injective x ∧ (∀ i, x i ∈ Set.Ioo (-1) 1) ∧
      ∀ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ + p / (x i - 1) + q / (x i + 1) = 0 := by
  obtain ⟨z, hz, hz₀⟩ := exists_stieltjesEnergy_pos (n := n) hp.ne' hq.ne'
  have hpos : 0 < stieltjesEnergy p q x :=
    hz₀.trans_le (hmax (Set.mem_univ_pi.mpr hz))
  obtain ⟨hinj, hint⟩ := (stieltjesEnergy_pos_iff hp.ne' hq.ne' hx).mp hpos
  refine ⟨hinj, hint, fun i ↦ ?_⟩
  -- The cube is a neighbourhood of `x`, so `x` is a local maximum of the energy, and of its
  -- logarithm since the energy is positive near `x`.
  have hloc : IsLocalMax (stieltjesEnergy p q) x :=
    hmax.isLocalMax (set_pi_mem_nhds Set.finite_univ fun i _ ↦
      Icc_mem_nhds (hint i).1 (hint i).2)
  have hcont := (continuous_stieltjesEnergy (n := n) hp.le hq.le).continuousAt (x := x)
  have hlog : IsLocalMax (fun z ↦ Real.log (stieltjesEnergy p q z)) x := by
    filter_upwards [hloc, hcont.eventually (lt_mem_nhds hpos)] with z h₁ h₂
    exact Real.log_le_log h₂ h₁
  have h := congrArg (fun L ↦ L (Pi.single i 1))
    (hlog.hasFDerivAt_eq_zero (hasFDerivAt_log_stieltjesEnergy p q hinj hint))
  simpa [Pi.single_apply] using h

/-- **Stieltjes' theorem: the zeros of the Jacobi polynomials maximize the energy.** For
`α, β > -1`, with charges `(α + 1) / 2` at `1` and `(β + 1) / 2` at `-1`, a configuration `x` of
`n` points of `[-1, 1]` maximizes the Stieltjes energy on the cube `[-1, 1]ⁿ` exactly when its
points are the zeros of `Pₙ^{(α,β)}`: its monic nodal polynomial is the normalized
`jacobi α β n`. -/
theorem isMaxOn_stieltjesEnergy_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {x : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) :
    IsMaxOn (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2))
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) x ↔
      ∏ i, (X - C (x i)) = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
  have hp : 0 < (α + 1) / 2 := by linarith
  have hq : 0 < (β + 1) / 2 := by linarith
  have hαβ : -2 < α + β := by linarith
  -- A maximum is in equilibrium, so by Stieltjes' electrostatic theorem its points are the zeros.
  have key {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-1) 1)
      (hmax : IsMaxOn (stieltjesEnergy ((α + 1) / 2) ((β + 1) / 2))
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) y) :
      Function.Injective y ∧
        ∏ i, (X - C (y i)) = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
    obtain ⟨hinj, hint, heq⟩ := equilibrium_of_isMaxOn_stieltjesEnergy hp hq hy hmax
    refine ⟨hinj, (jacobi_equilibrium_iff_real hαβ hinj (fun i ↦ (hint i).2.ne)
      (fun i ↦ (hint i).1.ne')).mp heq⟩
  rw [Set.mem_univ_pi] at hx
  refine ⟨fun hmax ↦ (key hx hmax).2, fun h ↦ ?_⟩
  -- Conversely, a maximum `y` exists by compactness, and its points are the zeros, so `x` is a
  -- permutation of `y` and has the same energy.
  obtain ⟨y, hy, hymax⟩ :=
    (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨(fun _ ↦ 0 : Fin n → ℝ), Set.mem_univ_pi.mpr fun _ ↦ by norm_num⟩
    (continuous_stieltjesEnergy hp.le hq.le).continuousOn
  obtain ⟨hyinj, hyeq⟩ := key (Set.mem_univ_pi.mp hy) hymax
  have hroot (j : Fin n) : ∃ i, x i = y j := by
    have h0 : (∏ i, (X - C (x i))).eval (y j) = 0 := by
      rw [h, ← hyeq, eval_prod]
      exact prod_eq_zero (mem_univ j) (by simp)
    rw [eval_prod, prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    exact ⟨i, by simpa [sub_eq_zero, eq_comm] using hi⟩
  choose g hg using hroot
  have hginj : Function.Injective g := fun j j' h ↦ hyinj (by rw [← hg, ← hg, h])
  let σ := Equiv.ofBijective g hginj.bijective_of_finite
  have hxy : x ∘ σ = y := funext hg
  intro z hz
  rw [Set.mem_ofPred_eq, ← stieltjesEnergy_comp_perm _ _ σ x, hxy]
  exact hymax hz

end Polynomial
