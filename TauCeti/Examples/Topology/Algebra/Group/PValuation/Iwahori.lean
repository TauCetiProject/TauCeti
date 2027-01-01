/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.RingTheory.Huber.Padic.Basic
public import TauCeti.Topology.Algebra.Group.PValuation.Iwahori
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Values of the `p`-valuation of the pro-`p` Iwahori subgroup of `SL₂(ℤ_p)`

For a prime `p > 3` the `p`-valuation `ω` of the pro-`p` Iwahori subgroup of `SL₂(ℤ_p)` takes the
value `1/2` at `u = (1, 1; 0, 1)` and at `l = (1, 0; p, 1)`, the value `1` at
`diag(1 + p, (1 + p)⁻¹)`, and the value `1` at the commutator of `u` and `l`. So `ω` takes values
which are not integers, and the inequality `ω(g) + ω(h) ≤ ω([g, h])` is sharp.
-/

public section

open Ideal IsLocalRing Matrix TauCeti
open scoped ENNReal commutatorElement MatrixGroups

namespace TauCeti.Examples.PValuationIwahori

variable {p : ℕ} [hp : Fact p.Prime]

/-- The matrices in `SL₂(ℤ_p)` which are upper unitriangular modulo `p`. -/
noncomputable abbrev proPIwahori (p : ℕ) [Fact p.Prime] : Subgroup SL(2, ℤ_[p]) :=
  (iwahoriOne (Fin 2) ℤ_[p]).comap SpecialLinearGroup.toGL

/-- The `p`-valuation of the pro-`p` Iwahori subgroup of `SL₂(ℤ_p)`, for `p > 3`. -/
noncomputable abbrev valuation (h3 : 2 + 1 < p) : PValuation p (proPIwahori p) :=
  iwahoriPValuationSL PadicInt.maximalIdeal_eq_span_p Huber.PadicInt.isAdic_maximalIdeal
    (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp.out.ne_zero)) h3

/-- The matrix `(1 + pa, b; pc, 1 + pd)`. -/
noncomputable abbrev mat (a b c d : ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1 + p * a, b; p * c, 1 + p * d]

private theorem mem_proPIwahori {s : SL(2, ℤ_[p])} {a b c d : ℤ_[p]}
    (hs : (s : Matrix (Fin 2) (Fin 2) ℤ_[p]) = mat a b c d) : s ∈ proPIwahori p := by
  rw [Subgroup.mem_comap, mem_upperUnitriangularCongruenceSubgroup_iff,
    SpecialLinearGroup.coe_GL_coe_matrix, hs]
  simp only [PadicInt.maximalIdeal_eq_span_p, mem_span_singleton]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i <;> simp

/-- The matrix `(1 + pa, b; pc, 1 + pd)` of determinant `1`, as an element of the pro-`p` Iwahori
subgroup of `SL₂(ℤ_p)`. -/
noncomputable def element (a b c d : ℤ_[p]) (h : (mat a b c d).det = 1) : proPIwahori p :=
  ⟨⟨mat a b c d, h⟩, mem_proPIwahori rfl⟩

@[simp]
theorem coe_element (a b c d : ℤ_[p]) (h : (mat a b c d).det = 1) :
    ((element a b c d h : SL(2, ℤ_[p])) : Matrix (Fin 2) (Fin 2) ℤ_[p]) = mat a b c d :=
  (rfl)

theorem valuation_element (h3 : 2 + 1 < p) (a b c d : ℤ_[p]) (h : (mat a b c d).det = 1) :
    valuation h3 (element a b c d h) =
      min (min (1 + (emultiplicity (p : ℤ_[p]) a : ℝ≥0∞))
          (2⁻¹ + (emultiplicity (p : ℤ_[p]) b : ℝ≥0∞)))
        (min (2⁻¹ + (emultiplicity (p : ℤ_[p]) c : ℝ≥0∞))
          (1 + (emultiplicity (p : ℤ_[p]) d : ℝ≥0∞))) :=
  iwahoriPValuationSL_fin_two_apply _ _ _ _ (coe_element a b c d h)

/-- The upper unipotent matrix `u = (1, 1; 0, 1)`. -/
noncomputable def upper (p : ℕ) [Fact p.Prime] : proPIwahori p := element 0 1 0 0 (by simp)

@[simp]
theorem coe_upper :
    ((upper p : SL(2, ℤ_[p])) : Matrix (Fin 2) (Fin 2) ℤ_[p]) = !![1, 1; 0, 1] := by
  simp [upper]

/-- The lower unipotent matrix `l = (1, 0; p, 1)`. -/
noncomputable def lower (p : ℕ) [Fact p.Prime] : proPIwahori p := element 0 0 1 0 (by simp)

@[simp]
theorem coe_lower :
    ((lower p : SL(2, ℤ_[p])) : Matrix (Fin 2) (Fin 2) ℤ_[p]) = !![1, 0; (p : ℤ_[p]), 1] := by
  simp [lower]

theorem valuation_upper (h3 : 2 + 1 < p) : valuation h3 (upper p) = 2⁻¹ := by
  rw [upper, valuation_element,
    emultiplicity_of_isUnit_right PadicInt.prime_p.not_isUnit isUnit_one]
  simp

theorem valuation_lower (h3 : 2 + 1 < p) : valuation h3 (lower p) = 2⁻¹ := by
  rw [lower, valuation_element,
    emultiplicity_of_isUnit_right PadicInt.prime_p.not_isUnit isUnit_one]
  simp

/-- The diagonal matrix `diag(1 + p, (1 + p)⁻¹)`, with second entry written as `1 + pd`, has
value `1`. -/
theorem valuation_diagonal (h3 : 2 + 1 < p) (d : ℤ_[p])
    (h : (mat 1 0 0 d).det = 1) :
    valuation h3 (element 1 0 0 d h) = 1 := by
  rw [valuation_element, emultiplicity_of_isUnit_right PadicInt.prime_p.not_isUnit isUnit_one]
  simp

/-- The commutator inequality of the `p`-valuation is an equality at `u` and `l`. -/
theorem valuation_commutator (h3 : 2 + 1 < p) :
    valuation h3 ⁅upper p, lower p⁆ = valuation h3 (upper p) + valuation h3 (lower p) := by
  have hcomm : ⁅upper p, lower p⁆ = element (1 + p) (-p) p (-1) (by simp; ring) := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Subtype.ext (Subtype.ext ?_)
    simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, coe_upper, coe_lower, coe_element]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hunit : IsUnit (1 + p : ℤ_[p]) := PadicInt.isUnit_one_add_of_dvd dvd_rfl
  have hp1 : emultiplicity (p : ℤ_[p]) p = 1 := by
    simpa using emultiplicity_pow_self_of_prime PadicInt.prime_p 1
  have ha : emultiplicity (p : ℤ_[p]) (1 + p) = 0 :=
    emultiplicity_of_isUnit_right PadicInt.prime_p.not_isUnit hunit
  have hd : emultiplicity (p : ℤ_[p]) (-1) = 0 :=
    emultiplicity_of_isUnit_right PadicInt.prime_p.not_isUnit isUnit_one.neg
  rw [valuation_upper, valuation_lower, ENNReal.inv_two_add_inv_two, hcomm, valuation_element]
  simp [ha, hd, emultiplicity_neg, hp1]

end TauCeti.Examples.PValuationIwahori
