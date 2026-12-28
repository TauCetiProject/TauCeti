/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LatticeFieldTheory.Torus.StructureFactor

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
import TauCeti.Probability.LatticeFieldTheory.Ising.Basic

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

/-- The two-point function of a Gibbs measure after relabelling the sites. -/
private theorem integral_mul_gibbsMeasure_comp_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (J : Sym2 V → ℝ) (ρ : Measure ℝ) (x y : W) :
    ∫ σ, σ x * σ y ∂gibbsMeasure (J ∘ Sym2.map e) ρ =
      ∫ φ, φ (e x) * φ (e y) ∂gibbsMeasure J ρ := by
  rw [← gibbsMeasure_map_comp_equiv, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [Function.comp_apply]

/-- The square of an Ising spin has expectation `1`. -/
private theorem integral_mul_self_gibbsMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (J : Sym2 V → ℝ) (x : V) : ∫ σ, σ x * σ x ∂gibbsMeasure J rademacherMeasure = 1 := by
  have h : ∀ᵐ σ ∂gibbsMeasure J rademacherMeasure, σ x * σ x = 1 := by
    filter_upwards [ae_gibbsMeasure_rademacherMeasure_mem_range J] with σ hσ
    obtain ⟨s, hs⟩ := hσ
    have hx : σ x = ((s x : ℤ) : ℝ) := (congrFun hs x).symm
    rw [hx]
    rcases Int.units_eq_one_or (s x) with h | h <;> simp [h]
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-! ### Two sites: `d = 1` and `L = 1` -/

/-- The two sites of the torus with `d = 1` and `L = 1`. -/
private def twoSites : Fin 2 ≃ (Fin 1 → ZMod (2 * 1)) :=
  (ZMod.finEquiv (2 * 1)).toEquiv.trans (Equiv.funUnique (Fin 1) (ZMod (2 * 1))).symm

private theorem twoSites_zero : twoSites 0 = 0 := by decide

private theorem twoSites_one : twoSites 1 = Pi.single 0 1 := by decide

/-- On two sites the periodic coupling is `2 J`, so the two-point function of Ising spins is
`tanh (2 J)`. -/
theorem integral_mul_torusGibbs_one (J : ℝ) :
    ∫ σ, σ 0 * σ (Pi.single 0 1) ∂torusGibbs 1 1 J rademacherMeasure = Real.tanh (2 * J) := by
  have hJ : torusCoupling 1 1 J s(0, Pi.single 0 1) = 2 * J := by
    have h := torusCoupling_one_add_single (d := 1) J 0 0
    rwa [zero_add] at h
  have h := IsingBlock.integral_mul_gibbsMeasure_fin_two (torusCoupling 1 1 J ∘ Sym2.map twoSites)
  rwa [integral_mul_gibbsMeasure_comp_equiv, Function.comp_apply, Sym2.map_mk, twoSites_zero,
    twoSites_one, hJ] at h

/-- The structure factor of Ising spins on two sites is `1 + cos p tanh (2 J)` at `p = π k`. -/
theorem structureFactor_one_one (J : ℝ) (k : Fin 1 → ZMod (2 * 1)) :
    structureFactor 1 1 J rademacherMeasure k =
      1 + Real.cos (Real.pi * (k 0).val) * Real.tanh (2 * J) := by
  have : Fact (1 < 2 * 1) := ⟨by norm_num⟩
  have hval : ((Pi.single 0 1 : Fin 1 → ZMod (2 * 1)) 0).val = 1 := by
    rw [Pi.single_eq_same, ZMod.val_one]
  rw [structureFactor_def, ← twoSites.sum_comp, Fin.sum_univ_two, twoSites_zero, twoSites_one,
    integral_mul_self_gibbsMeasure, integral_mul_torusGibbs_one]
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
private def fourSites : Fin 4 ≃ (Fin 1 → ZMod (2 * 2)) :=
  (ZMod.finEquiv (2 * 2)).toEquiv.trans (Equiv.funUnique (Fin 1) (ZMod (2 * 2))).symm

private theorem fourSites_zero : fourSites 0 = 0 := by decide

private theorem fourSites_one : fourSites 1 = Pi.single 0 1 := by decide

private theorem fourSites_add_single (i : Fin 4) :
    fourSites i + Pi.single 0 1 = fourSites (i + 1) := by
  revert i
  decide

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
        simp only [Fin.sum_univ_one, fourSites_add_single, Function.comp_apply,
          Equiv.symm_apply_apply, Fin.sum_univ_four, h01, h12, h23, h30]

private theorem sum_intUnits (f : ℤˣ → ℝ) : ∑ a, f a = f 1 + f (-1) := by
  rw [UnitsInt.univ, sum_pair (show (1 : ℤˣ) ≠ -1 by decide)]

private theorem sum_fin_four_arrow (f : (Fin 4 → ℤˣ) → ℝ) :
    ∑ s, f s = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [Fintype.sum_piFinSucc]
  exact sum_congr rfl fun a _ ↦ Fintype.sum_finThreeArrow fun v ↦ f (Fin.cons a v)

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
    rcases Int.units_eq_one_or (s i) with hi | hi <;>
      rcases Int.units_eq_one_or (s j) with hj | hj <;> simp [hi, hj]
  rw [hamiltonian_fourSites, neg_neg, mul_add, mul_add, mul_add, Real.exp_add, Real.exp_add,
    Real.exp_add, Real.exp_mul_eq_cosh_add_mul_sinh (hs 0 1),
    Real.exp_mul_eq_cosh_add_mul_sinh (hs 1 2), Real.exp_mul_eq_cosh_add_mul_sinh (hs 2 3),
    Real.exp_mul_eq_cosh_add_mul_sinh (hs 3 0)]

/-- On the 4-cycle, neighbouring Ising spins have the two-point function `(t + t³) / (1 + t⁴)` with
`t = tanh J`. -/
theorem integral_mul_torusGibbs_two (J : ℝ) :
    ∫ σ, σ 0 * σ (Pi.single 0 1) ∂torusGibbs 1 2 J rademacherMeasure =
      (Real.tanh J + Real.tanh J ^ 3) / (1 + Real.tanh J ^ 4) := by
  have hc : Real.cosh J ≠ 0 := (Real.cosh_pos J).ne'
  have hsinh : Real.sinh J = Real.tanh J * Real.cosh J := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc]
  have h := integral_mul_gibbsMeasure_comp_equiv fourSites (torusCoupling 1 2 J)
    rademacherMeasure 0 1
  rw [fourSites_zero, fourSites_one] at h
  rw [← h, integral_gibbsMeasure_rademacherMeasure]
  simp only [exp_neg_hamiltonian_fourSites, hsinh, sum_fin_four_arrow, sum_intUnits, smul_eq_mul]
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
