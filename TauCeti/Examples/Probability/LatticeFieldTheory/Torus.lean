/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LatticeFieldTheory.Torus.StructureFactor

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock

/-!
# Ising spins on the smallest one-dimensional tori

These examples fix the normalizations of the periodic coupling, of the symbol of the lattice
Laplacian and of the structure factor.

* At the dual point `(π, …, π)` the symbol is `4 d`.
* The torus with `d = 1` and `L = 1` has two sites, joined by two bonds of strength `J`. So
  `⟨σ₀ σ₁⟩ = tanh (2 J)`, and the structure factor is `1 + tanh (2 J)` at `p = 0` and
  `1 - tanh (2 J)` at `p = π`.
* The torus with `d = 1` and `L = 2` is the 4-cycle. There `⟨σ₀ σ₁⟩ = (t + t³) / (1 + t⁴)` with
  `t = tanh J`: the two sites are joined by one path of length `1` and one of length `3`.
-/

public section

noncomputable section

open Finset MeasureTheory TauCeti.LatticeFieldTheory TauCeti.Probability

namespace TauCeti.Examples.Torus

/-- At the dual point `(π, …, π)` the symbol of the lattice Laplacian is `4 d`. -/
theorem torusSymbol_natCast (d L : ℕ) [NeZero L] :
    torusSymbol L (fun _ : Fin d ↦ ((L : ℕ) : ZMod (2 * L))) = 4 * d := by
  have h : ‖(-1 : ℂ) - 1‖ = 2 := by
    have h2 : (-1 : ℂ) - 1 = -2 := by norm_num
    rw [h2, norm_neg, Complex.norm_ofNat]
  simp only [torusSymbol_eq_sum_norm_sq, ZMod.stdAddChar_natCast_self, h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

variable {m n : ℕ} [NeZero m]

/-- The `n` sites of a one-dimensional torus, as residues. The equality `m = n` lets the sites be
indexed by a literal, such as `Fin 4` for `n = 2 * 2`. -/
private def sites (h : m = n) : Fin m ≃+* (Fin 1 → ZMod n) :=
  ((ZMod.finEquiv m).trans (ZMod.ringEquivCongr h)).trans
    (RingEquiv.piUnique fun _ : Fin 1 ↦ ZMod n).symm

open Fin.CommRing in
private theorem sites_zero (h : m = n) : (sites h).toEquiv 0 = 0 :=
  map_zero (sites h)

open Fin.CommRing in
private theorem sites_one (h : m = n) : (sites h).toEquiv 1 = Pi.single 0 1 := by
  refine (map_one (sites h)).trans (funext fun i ↦ ?_)
  rw [Subsingleton.elim i 0, Pi.single_eq_same, Pi.one_apply]

open Fin.CommRing in
private theorem sites_add_single (h : m = n) (i : Fin m) :
    (sites h).toEquiv i + Pi.single 0 1 = (sites h).toEquiv (i + 1) := by
  rw [← sites_one h]
  exact (map_add (sites h) i 1).symm

/-! ### Two sites: `d = 1` and `L = 1` -/

/-- The two sites of the torus with `d = 1` and `L = 1`. -/
private abbrev twoSites : Fin 2 ≃ (Fin 1 → ZMod (2 * 1)) :=
  (sites rfl).toEquiv

/-- On two sites the periodic coupling is `2 J`, so the two-point function of Ising spins is
`tanh (2 J)`. -/
theorem integral_mul_torusGibbs_one (J : ℝ) :
    ∫ σ, σ 0 * σ (Pi.single 0 1) ∂torusGibbs 1 1 J rademacherMeasure = Real.tanh (2 * J) := by
  have hJ : torusCoupling 1 1 J s(0, Pi.single 0 1) = 2 * J := by
    have h := torusCoupling_one_add_single (d := 1) J 0 0
    rwa [zero_add] at h
  have h := IsingBlock.integral_mul_gibbsMeasure_fin_two
    (torusCoupling 1 1 J ∘ Sym2.map twoSites)
  rw [integral_gibbsMeasure_comp_equiv] at h
  simpa only [Function.comp_apply, Sym2.map_mk, sites_zero, sites_one, hJ] using h

/-- The structure factor of Ising spins on two sites is `1 + cos p tanh (2 J)` at `p = π k`. -/
theorem structureFactor_one_one (J : ℝ) (k : Fin 1 → ZMod (2 * 1)) :
    structureFactor 1 1 J rademacherMeasure k =
      1 + Real.cos (Real.pi * (k 0).val) * Real.tanh (2 * J) := by
  have : Fact (1 < 2 * 1) := ⟨by norm_num⟩
  have hval : ((Pi.single 0 1 : Fin 1 → ZMod (2 * 1)) 0).val = 1 := by
    rw [Pi.single_eq_same, ZMod.val_one]
  rw [structureFactor_def, ← twoSites.sum_comp, Fin.sum_univ_two, sites_zero,
    sites_one, integral_mul_self_gibbsMeasure_rademacherMeasure, integral_mul_torusGibbs_one]
  simp only [Fin.sum_univ_one, Pi.zero_apply, ZMod.val_zero, hval, Nat.cast_zero, Nat.cast_one,
    mul_zero, Real.cos_zero, mul_one, div_one]

/-- At `p = 0` the structure factor of Ising spins on two sites is `1 + tanh (2 J)`. -/
theorem structureFactor_one_one_zero (J : ℝ) :
    structureFactor 1 1 J rademacherMeasure 0 = 1 + Real.tanh (2 * J) := by
  rw [structureFactor_one_one, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
    Real.cos_zero, one_mul]

/-- At `p = π` the structure factor of Ising spins on two sites is `1 - tanh (2 J)`. -/
theorem structureFactor_one_one_one (J : ℝ) :
    structureFactor 1 1 J rademacherMeasure 1 = 1 - Real.tanh (2 * J) := by
  have : Fact (1 < 2 * 1) := ⟨by norm_num⟩
  rw [structureFactor_one_one, Pi.one_apply, ZMod.val_one, Nat.cast_one, mul_one, Real.cos_pi,
    neg_one_mul, ← sub_eq_add_neg]

/-! ### The 4-cycle: `d = 1` and `L = 2` -/

/-- The four sites of the torus with `d = 1` and `L = 2`. -/
private abbrev fourSites : Fin 4 ≃ (Fin 1 → ZMod (2 * 2)) :=
  (sites rfl).toEquiv

/-- The periodic Hamiltonian on the 4-cycle. -/
private theorem hamiltonian_fourSites (J : ℝ) (σ : Fin 4 → ℝ) :
    hamiltonian (torusCoupling 1 2 J ∘ Sym2.map fourSites) σ =
      -(J * (σ 0 * σ 1 + σ 1 * σ 2 + σ 2 * σ 3 + σ 3 * σ 0)) := by
  have hσ : σ = (σ ∘ fourSites.symm) ∘ fourSites := by
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have h01 : (0 + 1 : Fin 4) = 1 := by decide
  have h12 : (1 + 1 : Fin 4) = 2 := by decide
  have h23 : (2 + 1 : Fin 4) = 3 := by decide
  have h30 : (3 + 1 : Fin 4) = 0 := by decide
  calc hamiltonian (torusCoupling 1 2 J ∘ Sym2.map fourSites) σ
      = hamiltonian (torusCoupling 1 2 J ∘ Sym2.map fourSites)
          ((σ ∘ fourSites.symm) ∘ fourSites) := congrArg _ hσ
    _ = hamiltonian (torusCoupling 1 2 J) (σ ∘ fourSites.symm) :=
        hamiltonian_comp_equiv fourSites _ _
    _ = -(J * (σ 0 * σ 1 + σ 1 * σ 2 + σ 2 * σ 3 + σ 3 * σ 0)) := by
        rw [hamiltonian_torusCoupling, ← fourSites.sum_comp]
        simp only [Fin.sum_univ_one, sites_add_single, Function.comp_apply,
          Equiv.symm_apply_apply, Fin.sum_univ_four, h01, h12, h23, h30]

/-- The Boltzmann weight of the 4-cycle, expanded in the bonds. -/
private theorem exp_neg_hamiltonian_fourSites (J : ℝ) (s : Fin 4 → ℤˣ) :
    Real.exp (-hamiltonian (torusCoupling 1 2 J ∘ Sym2.map fourSites)
        fun x ↦ ((s x : ℤ) : ℝ)) =
      (Real.cosh J + ((s 0 : ℤ) : ℝ) * ((s 1 : ℤ) : ℝ) * Real.sinh J) *
        (Real.cosh J + ((s 1 : ℤ) : ℝ) * ((s 2 : ℤ) : ℝ) * Real.sinh J) *
        (Real.cosh J + ((s 2 : ℤ) : ℝ) * ((s 3 : ℤ) : ℝ) * Real.sinh J) *
        (Real.cosh J + ((s 3 : ℤ) : ℝ) * ((s 0 : ℤ) : ℝ) * Real.sinh J) := by
  have hs (i j : Fin 4) : ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ) = 1 ∨
      ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ) = -1 := by
    rw [← Int.cast_mul, ← Units.val_mul]
    rcases Int.units_eq_one_or (s i * s j) with h | h <;> rw [h] <;> simp
  have hbond (i j : Fin 4) : Real.exp (J * (((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ))) =
      Real.cosh J + ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ) * Real.sinh J :=
    Real.exp_mul_eq_cosh_add_mul_sinh (hs i j) J
  -- The weight is the product of the weights of the bonds.
  simp only [← hbond, ← Real.exp_add, ← mul_add, hamiltonian_fourSites, neg_neg]

/-- On the 4-cycle, neighbouring Ising spins have the two-point function `(t + t³) / (1 + t⁴)` with
`t = tanh J`. -/
theorem integral_mul_torusGibbs_two (J : ℝ) :
    ∫ σ, σ 0 * σ (Pi.single 0 1) ∂torusGibbs 1 2 J rademacherMeasure =
      (Real.tanh J + Real.tanh J ^ 3) / (1 + Real.tanh J ^ 4) := by
  have hc : Real.cosh J ≠ 0 := (Real.cosh_pos J).ne'
  have h := integral_gibbsMeasure_comp_equiv (ρ := rademacherMeasure) fourSites
    (torusCoupling 1 2 J) fun σ ↦ σ 0 * σ 1
  simp only [Function.comp_apply, sites_zero, sites_one] at h
  rw [← h, integral_gibbsMeasure_rademacherMeasure]
  simp only [exp_neg_hamiltonian_fourSites, ← Real.tanh_mul_cosh J, Fintype.sum_finFourArrow,
    Int.sum_univ_units, smul_eq_mul]
  generalize Real.tanh J = t
  generalize Real.cosh J = c at hc ⊢
  -- The partition function is `16 c⁴ (1 + t⁴)`, and the numerator is `16 c⁴ (t + t³)`.
  have hcancel : (16 * c ^ 4 * (1 + t ^ 4))⁻¹ * (16 * c ^ 4 * (t + t ^ 3)) =
      (t + t ^ 3) / (1 + t ^ 4) := by
    rw [inv_mul_eq_div, mul_div_mul_left _ _ (by positivity)]
  rw [← hcancel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_one,
    Units.val_neg, Int.cast_one, Int.cast_neg]
  congr 1
  · congr 1
    ring
  · ring

end TauCeti.Examples.Torus
