/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates

/-!
# Polynomial characters of unipotent subgroups

Values of a polynomial along the natural powers of a unipotent matrix
are polynomial in the exponent. For a character the samples at opposite
powers multiply to one. Both polynomials must therefore be constant.
-/

public section

open TauCeti TauCeti.Polynomial

open MvPolynomial Set Polynomial
open scoped Polynomial

namespace MvPolynomial

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}

/-- Evaluation of a polynomial along the natural powers of a unipotent
element is polynomial in the exponent. -/
theorem exists_polynomial_eval_unipotent_pow {u : G}
    (hu : IsNilpotent ((ρ u).val - 1)) (p : MvPolynomial (ι × ι) ℝ) :
    ∃ q : ℝ[X], ∀ n : ℕ, q.eval (n : ℝ) = eval (matrixCoordinates ρ (u ^ n)) p := by
  obtain ⟨d, hd⟩ := hu
  let f (t : ℝ) (ij : ι × ι) :=
    (newtonPolyPow d (ρ u).val (Matrix.entryAddMonoidHom ℝ ij.1 ij.2)).eval t
  have hf : IsPolynomialPath (d - 1) f := ⟨fun ij ↦
    ⟨_, natDegree_newtonPolyPow_le d (ρ u).val (Matrix.entryAddMonoidHom ℝ ij.1 ij.2),
      fun _ ↦ rfl⟩⟩
  obtain ⟨q, _, he⟩ := hf.exists_polynomial_mvPolynomial_eval p
  refine ⟨q, fun n ↦ ?_⟩
  have hfn : f n = matrixCoordinates ρ (u ^ n) := by
    ext ij
    rw [matrixCoordinates_def, map_pow, Units.val_pow_eq_pow_val]
    exact eval_newtonPolyPow_natCast hd (Matrix.entryAddMonoidHom ℝ ij.1 ij.2) n
  rw [he, hfn]

/-- A polynomial that is multiplicative on a unipotent subgroup and
takes the value one at the identity is constant on the subgroup. -/
theorem eval_eq_one_of_unipotent_character {U : Subgroup G}
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) {p : MvPolynomial (ι × ι) ℝ}
    (h1 : eval (matrixCoordinates ρ 1) p = 1)
    (hm : ∀ x ∈ U, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
      eval (matrixCoordinates ρ x) p * eval (matrixCoordinates ρ u) p)
    {u : G} (hu : u ∈ U) : eval (matrixCoordinates ρ u) p = 1 := by
  obtain ⟨q, hq⟩ := exists_polynomial_eval_unipotent_pow (hn u hu) p
  obtain ⟨r, hr⟩ := exists_polynomial_eval_unipotent_pow (hn u⁻¹ (U.inv_mem hu)) p
  have he : q * r = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n, rfl⟩
    change (q * r).eval (n : ℝ) = Polynomial.eval (n : ℝ) 1
    rw [Polynomial.eval_mul, hq, hr, ← hm _ (U.pow_mem hu n) _ (U.pow_mem (U.inv_mem hu) n),
      inv_pow, mul_inv_cancel, h1, Polynomial.eval_one]
  have hc := Polynomial.eq_C_of_natDegree_eq_zero
    (Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one r he))
  have hq₀ := hq 0
  have hq₁ := hq 1
  rw [hc, Polynomial.eval_C, pow_zero, h1] at hq₀
  rw [hc, Polynomial.eval_C, pow_one] at hq₁
  exact hq₁.symm.trans hq₀

end MvPolynomial
