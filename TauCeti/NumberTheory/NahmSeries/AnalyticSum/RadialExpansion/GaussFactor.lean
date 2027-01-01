/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Nahm.GaussFactor
public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.RadialExpansion.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.MulCastHom.Sum

/-!
# The Gauss factor in the radial expansion of a Nahm sum

Let `D = (A, B, C)` be a rational analytic Nahm datum with `N` variables, positive solution `x` of
the Nahm equations of `A` and Rogers value `Λ`, and put `Q(n) = ½ nᵀAn + B ⬝ n`. Let `m` be odd and
prime to a denominator and strong period `d` of `Q`, let `a` be prime to `m`, and put
`ζ = e(a / m)` and `θ i = x i ^ (1 / m)`. This file proves that, as `ε → 0⁺`,

`exp (-Λ / (m ε)) f_{A,B,C}(a / m + i ε / (2π m)) ∼ e(C a / m) χ ^ N m ^ (-N/2) c G S(ε)`,

where `χ` is the Dedekind phase of `ζ`, `G = G(Q, a / m)` is the Gauss factor
`TauCeti.nahmGaussFactor`,

`c = det H ^ (-1/2) ∏ i, θ i ^ B i (1 - x i) ^ (1/2 - 1/m)`, `H = A + diag (x / (1 - x))`,

is a positive constant, and

`S(ε) = ∏ i, D_ζ(ζ θ i) ^ (-1/m) ∑_{k mod m} ζ ^ Q(k) ∏ i, θ i ^ (A k) i / (ζ θ i; ζ)_{k i} I_k(ε)`

is a sum over the residues modulo `m` only. Here `D_ζ` is the cyclic dilogarithm, and `I_k` is the
series `TauCeti.nahmSaddleGaussianSeries` of Gaussian means, which contains the factor
`exp (-C ε / m)`.

The expansion of the Nahm sum in `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_add_sub` is a sum over
the residues modulo `m d`. By the Chinese remainder theorem the phase of a term is the product of a
function of the residue modulo `d` and a function of the residue modulo `m`, and the other factors
depend only on the residue modulo `m`. The sum over the residues modulo `d` is the Gauss factor.

The expansion is additive: the error of the truncation below `ε ^ K` is `O(ε ^ K)`, and nothing is
divided by `G` or by the constant term of `S`. The Gauss factor can vanish, for instance for
`A = 1`, `B = 0` and `a / m = 1 / 3`. Then the Nahm sum is `O(ε ^ K exp (Λ / (m ε)))` for every `K`.

## Main definitions

* `TauCeti.nahmRadialConstant A B m`: the positive constant `c`.
* `TauCeti.nahmRadialSeries D a m`: the series `S`.

## Main results

* `TauCeti.nahmRadialClassSeries_eq`: the series of a residue class in terms of finite products.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_toReal_sub_nahmGaussFactor_mul`: the expansion.
* `TauCeti.isBigO_exp_neg_mul_analyticNahmSum_toReal_of_nahmGaussFactor_eq_zero`: if the Gauss
  factor vanishes, then the normalised Nahm sum is `O(ε ^ K)` for every `K`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238; arXiv:1812.07690, Theorem 3.1 and §4.3. The phase is the Dedekind phase here.
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887, Theorem 7.1.
-/

public section

open Asymptotics Complex Filter Finset Matrix
open scoped PowerSeries Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-! ### The constant -/

/-- The constant `c = det H ^ (-1/2) ∏ i, x i ^ (B i / m) (1 - x i) ^ (1/2 - 1/m)` in the radial
expansion of a Nahm sum at a root of unity of order `m`, where `x` is the positive solution of the
Nahm equations of `A` and `H = A + diag (x / (1 - x))`. -/
noncomputable def nahmRadialConstant (A : Matrix ι ι ℝ) (B : ι → ℝ) (m : ℕ) : ℝ :=
  (nahmHessian A (nahmSolution A)).det ^ (-(1 / 2) : ℝ) *
    ∏ i, nahmSolution A i ^ (B i / m) * (1 - nahmSolution A i) ^ (1 / 2 - 1 / m : ℝ)

theorem nahmRadialConstant_def (A : Matrix ι ι ℝ) (B : ι → ℝ) (m : ℕ) :
    nahmRadialConstant A B m = (nahmHessian A (nahmSolution A)).det ^ (-(1 / 2) : ℝ) *
      ∏ i, nahmSolution A i ^ (B i / m) * (1 - nahmSolution A i) ^ (1 / 2 - 1 / m : ℝ) :=
  (rfl)

/-- The constant `c` in terms of the leading constant `TauCeti.nahmLeadingConstant` of the
asymptotics on the imaginary axis, for the linear part `B / m`. -/
theorem nahmRadialConstant_eq_nahmLeadingConstant_mul {A : Matrix ι ι ℝ} (h : ∃! x, NahmEq A x)
    (B : ι → ℝ) (m : ℕ) :
    nahmRadialConstant A B m = nahmLeadingConstant A (fun i ↦ B i / m) *
      ∏ i, (1 - nahmSolution A i) ^ (1 - 1 / m : ℝ) := by
  have hx := nahmEq_nahmSolution_of_existsUnique h
  rw [nahmRadialConstant_def, nahmLeadingConstant_def, mul_assoc, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ ↦ ?_)
  rw [mul_assoc, ← Real.rpow_add (sub_pos.2 (hx.lt_one i))]
  congr 2
  ring

/-- The constant `c` of a positive semidefinite matrix is positive if the Nahm equations have
exactly one solution, as they do for a positive definite matrix
(`TauCeti.existsUnique_nahmEq`). -/
theorem nahmRadialConstant_pos {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (h : ∃! x, NahmEq A x)
    (B : ι → ℝ) (m : ℕ) : 0 < nahmRadialConstant A B m := by
  rw [nahmRadialConstant_eq_nahmLeadingConstant_mul h]
  exact mul_pos (nahmLeadingConstant_pos hA h _) <| prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (sub_pos.2 ((nahmEq_nahmSolution_of_existsUnique h).lt_one i)) _

/-- At order one the constant is the leading constant `TauCeti.nahmLeadingConstant` of the
asymptotics on the imaginary axis. -/
@[simp]
theorem nahmRadialConstant_one_eq_nahmLeadingConstant (A : Matrix ι ι ℝ) (B : ι → ℝ) :
    nahmRadialConstant A B 1 = nahmLeadingConstant A B := by
  rw [nahmRadialConstant_def, nahmLeadingConstant_def]
  norm_num

/-- With no coordinates the constant is `1`. -/
@[simp]
theorem nahmRadialConstant_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) (B : ι → ℝ) (m : ℕ) :
    nahmRadialConstant A B m = 1 := by
  simp [nahmRadialConstant_def]

/-- The constant is invariant under a simultaneous permutation of the coordinates. -/
@[simp]
theorem nahmRadialConstant_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℝ) (B : ι → ℝ) (m : ℕ) :
    nahmRadialConstant (A.submatrix e.symm e.symm) (B ∘ e.symm) m = nahmRadialConstant A B m := by
  rw [nahmRadialConstant_def, nahmRadialConstant_def, nahmSolution_reindex, nahmHessian_reindex,
    det_submatrix_equiv_self]
  exact congrArg _ (e.symm.prod_comp fun i ↦
    nahmSolution A i ^ (B i / m) * (1 - nahmSolution A i) ^ (1 / 2 - 1 / m : ℝ))

/-! ### The series of a residue class in terms of finite products -/

/-- **The series of a residue class in terms of finite products.** Let `ζ` be a primitive `m`-th
root of unity and put `θ i = x i ^ (1 / m)`. Then

`S_k(ε) = χ ^ N m ^ (N/2) c ∏ i, D_ζ(ζ θ i) ^ (-1/m) ∏ i, θ i ^ (A k) i / (ζ θ i; ζ)_{k i} I_k(ε)`,

where the power of the cyclic dilogarithm `D_ζ` is taken with the principal logarithms of its
factors. -/
theorem nahmRadialClassSeries_eq (D : NahmDatum ℝ ι) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (k : ι → ℕ) :
    nahmRadialClassSeries D m ζ k =
      PowerSeries.C (dedekindPhase m ζ ^ Fintype.card ι *
        ((m : ℝ) ^ (Fintype.card ι / 2 : ℝ) * nahmRadialConstant D.A D.B m : ℝ) *
        ((∏ i, cexp (-(∑ r ∈ range m,
          r * log (1 - ζ ^ r * (ζ * (nahmSolution D.A i ^ (m : ℝ)⁻¹ : ℝ)))) / m)) *
        ∏ i, (((nahmSolution D.A i ^ (m : ℝ)⁻¹) ^ (D.A *ᵥ fun j ↦ (k j : ℝ)) i : ℝ) : ℂ) /
          qPochhammer (ζ * (nahmSolution D.A i ^ (m : ℝ)⁻¹ : ℝ)) ζ (k i))) *
        nahmSaddleGaussianSeries D m ζ k := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- The Dedekind phase of order `0` is `0`.
    cases isEmpty_or_nonempty ι <;> simp [nahmRadialClassSeries_def, nahmSaddleConstant_def]
  have hx := nahmEq_nahmSolution D.posDef
  have hdet : ((m : ℝ)⁻¹ • nahmHessian D.A (nahmSolution D.A)).det ^ (-(1 / 2) : ℝ) =
      (m : ℝ) ^ (Fintype.card ι / 2 : ℝ) *
        (nahmHessian D.A (nahmSolution D.A)).det ^ (-(1 / 2) : ℝ) := by
    rw [det_smul, Real.mul_rpow (by positivity) (det_nahmHessian_pos D.posDef fun i ↦
      ⟨(hx.pos i).le, (hx.lt_one i).le⟩).le, inv_pow, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by positivity)]
    congr 2
    ring
  rw [nahmRadialClassSeries_def, hdet, nahmSaddleConstant_eq_prod_div_qPochhammer D hζ hm,
    nahmRadialConstant_def, prod_mul_distrib, prod_mul_distrib]
  congr 2
  push_cast
  ring

/-! ### The series over the residues modulo `m` -/

/-- The power series

`S(ε) = ∏ i, D_ζ(ζ θ i) ^ (-1/m) ∑_{k mod m} ζ ^ Q(k) ∏ i, θ i ^ (A k) i / (ζ θ i; ζ)_{k i} I_k(ε)`

of a rational Nahm datum `(A, B, C)` at `a / m`, where `ζ = e(a / m)`, `θ i = x i ^ (1 / m)` for the
positive solution `x` of the Nahm equations, `Q(k) = ½ kᵀAk + B ⬝ k`, and `I_k` is
`TauCeti.nahmSaddleGaussianSeries`. The power of the cyclic dilogarithm `D_ζ` is taken with the
principal logarithms of its factors. The rational number `Q(k)` is read modulo `m` by inverting its
denominator, so the definition is meaningful when `m` is prime to a denominator of `Q`. -/
noncomputable def nahmRadialSeries (D : NahmDatum ℚ ι) (a : ℤ) (m : ℕ) [NeZero m] : ℂ⟦X⟧ :=
  PowerSeries.C (∏ i, cexp (-(∑ r ∈ range m, r * log (1 - cexp (2 * π * I * (a / m : ℝ)) ^ r *
      (cexp (2 * π * I * (a / m : ℝ)) * (nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹ : ℝ)))) / m)) *
    ∑ k : ι → ZMod m,
      PowerSeries.C (ZMod.stdAddChar ((a : ZMod m) *
          (((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).num : ZMod m) *
            ((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).den : ZMod m)⁻¹)) *
        ∏ i, (((nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹) ^
            (D.toReal.A *ᵥ fun j ↦ ((k j).val : ℝ)) i : ℝ) : ℂ) /
          qPochhammer (cexp (2 * π * I * (a / m : ℝ)) * (nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹ : ℝ))
            (cexp (2 * π * I * (a / m : ℝ))) (k i).val) *
        nahmSaddleGaussianSeries D.toReal m (cexp (2 * π * I * (a / m : ℝ))) fun i ↦ (k i).val

theorem nahmRadialSeries_def (D : NahmDatum ℚ ι) (a : ℤ) (m : ℕ) [NeZero m] :
    nahmRadialSeries D a m =
      PowerSeries.C (∏ i, cexp (-(∑ r ∈ range m, r * log (1 - cexp (2 * π * I * (a / m : ℝ)) ^ r *
          (cexp (2 * π * I * (a / m : ℝ)) * (nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹ : ℝ)))) / m)) *
        ∑ k : ι → ZMod m,
          PowerSeries.C (ZMod.stdAddChar ((a : ZMod m) *
              (((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).num : ZMod m) *
                ((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).den : ZMod m)⁻¹)) *
            ∏ i, (((nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹) ^
                (D.toReal.A *ᵥ fun j ↦ ((k j).val : ℝ)) i : ℝ) : ℂ) /
              qPochhammer
                (cexp (2 * π * I * (a / m : ℝ)) * (nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹ : ℝ))
                (cexp (2 * π * I * (a / m : ℝ))) (k i).val) *
            nahmSaddleGaussianSeries D.toReal m (cexp (2 * π * I * (a / m : ℝ)))
              fun i ↦ (k i).val :=
  (rfl)

/-- The constant term of `S` is obtained by replacing every `I_k` by `1`. -/
@[simp]
theorem constantCoeff_nahmRadialSeries (D : NahmDatum ℚ ι) (a : ℤ) (m : ℕ) [NeZero m] :
    PowerSeries.constantCoeff (nahmRadialSeries D a m) =
      (∏ i, cexp (-(∑ r ∈ range m, r * log (1 - cexp (2 * π * I * (a / m : ℝ)) ^ r *
          (cexp (2 * π * I * (a / m : ℝ)) * (nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹ : ℝ)))) / m)) *
        ∑ k : ι → ZMod m,
          ZMod.stdAddChar ((a : ZMod m) *
              (((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).num : ZMod m) *
                ((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).den : ZMod m)⁻¹)) *
            ∏ i, (((nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹) ^
                (D.toReal.A *ᵥ fun j ↦ ((k j).val : ℝ)) i : ℝ) : ℂ) /
              qPochhammer
                (cexp (2 * π * I * (a / m : ℝ)) * (nahmSolution D.toReal.A i ^ (m : ℝ)⁻¹ : ℝ))
                (cexp (2 * π * I * (a / m : ℝ))) (k i).val := by
  simp [nahmRadialSeries_def]

/-- The series `S` depends only on `a` modulo `m`. This does not hold for the Gauss factor
`TauCeti.nahmGaussFactor`, which depends on `a` modulo `m d`. -/
theorem nahmRadialSeries_congr (D : NahmDatum ℚ ι) {a b : ℤ} [NeZero m] (h : a ≡ b [ZMOD m]) :
    nahmRadialSeries D a m = nahmRadialSeries D b m := by
  have hζ : cexp (2 * π * I * (a / m : ℝ)) = cexp (2 * π * I * (b / m : ℝ)) := by
    have h' := congrArg ZMod.stdAddChar ((ZMod.intCast_eq_intCast_iff a b m).2 h)
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe] at h'
    push_cast
    simpa only [mul_div_assoc] using h'
  rw [nahmRadialSeries_def, nahmRadialSeries_def, hζ, (ZMod.intCast_eq_intCast_iff a b m).2 h]

/-- At order one the series is the series `I_0` of the expansion on the imaginary axis. -/
@[simp]
theorem nahmRadialSeries_one (D : NahmDatum ℚ ι) (a : ℤ) :
    nahmRadialSeries D a 1 = nahmSaddleGaussianSeries D.toReal 1 1 0 := by
  have hζ : cexp (2 * π * I * (a / (1 : ℕ) : ℝ)) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨a, by push_cast; ring⟩
  have h (z : ZMod 1) : ZMod.stdAddChar z = 1 := by
    rw [Subsingleton.elim z 0, AddChar.map_zero_eq_one]
  rw [nahmRadialSeries_def, hζ, Fintype.sum_subsingleton _ 0]
  simp [h, ← Pi.zero_def]

/-! ### The expansion -/

/-- The sum over the residues modulo `m d` in the expansion of the Nahm sum, in terms of the Gauss
factor and the series over the residues modulo `m`. -/
private theorem sum_nahmRadialClassSeries_eq (D : NahmDatum ℚ ι) {d : ℕ} [NeZero d] [NeZero m]
    (hden : IsQuadraticDenominator D.A D.B 0 d) (hper : IsQuadraticStrongPeriod D.A D.B 0 d)
    (hm : Odd m) (hmd : m.Coprime d) {a : ℤ} (ha : IsCoprime a m) (p : ℕ) :
    (((m * d : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ * ∑ r : ι → Fin (m * d),
        cexp (2 * π * I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
          fun i ↦ (r i : ℝ) : ℝ) * (a / m : ℝ)) *
            PowerSeries.coeff p (nahmRadialClassSeries D.toReal m (cexp (2 * π * I * (a / m : ℝ)))
              fun i ↦ r i) =
      cexp (2 * π * I * (D.C * (a / m))) *
        dedekindPhase m (cexp (2 * π * I * (a / m : ℝ))) ^ Fintype.card ι *
          ((m : ℝ) ^ (-(Fintype.card ι / 2) : ℝ) * nahmRadialConstant D.toReal.A D.toReal.B m : ℝ) *
            nahmGaussFactor D.A D.B 0 d a m * PowerSeries.coeff p (nahmRadialSeries D a m) := by
  have hζ : IsPrimitiveRoot (cexp (2 * π * I * (a / m : ℝ))) m := by
    exact_mod_cast Complex.isPrimitiveRoot_exp_of_isCoprime a m (NeZero.ne m) ha
  set ζ := cexp (2 * π * I * (a / m : ℝ)) with hζ_def
  -- The term of `r` is a function of the residues of `r` modulo `m` and modulo `d`.
  let F (k : ι → ZMod m) (s : ι → ZMod d) : ℂ :=
    cexp (2 * π * I * (D.C * (a / m))) *
      (ZMod.stdAddChar ((a : ZMod m) *
          (((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).num : ZMod m) *
            ((quadraticExponent D.A D.B 0 fun i ↦ ((k i).val : ℚ)).den : ZMod m)⁻¹)) *
        ZMod.stdAddChar ((a : ZMod d) * (m : ZMod d)⁻¹ *
          ((d * quadraticExponent D.A D.B 0 fun i ↦ ((s i).val : ℚ)).num : ZMod d))) *
      PowerSeries.coeff p (nahmRadialClassSeries D.toReal m ζ fun i ↦ (k i).val)
  have hsum : ∑ r : ι → Fin (m * d),
      cexp (2 * π * I * (quadraticExponent D.toReal.A D.toReal.B D.toReal.C
        fun i ↦ (r i : ℝ) : ℝ) * (a / m : ℝ)) *
          PowerSeries.coeff p (nahmRadialClassSeries D.toReal m ζ fun i ↦ r i) =
      ∑ k, ∑ s, F k s := by
    rw [← ZMod.sum_comp_castHom_castHom hmd]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv (m * d)).toEquiv) _ _
      fun r ↦ ?_
    have hr : nahmRadialClassSeries D.toReal m ζ (fun i ↦ r i) =
        nahmRadialClassSeries D.toReal m ζ fun i ↦ ((r i : ℕ) : ZMod m).val :=
      nahmRadialClassSeries_congr _ hζ.pow_eq_one fun i ↦ by
        rw [ZMod.val_natCast]
        exact (Nat.mod_modEq _ _).symm
    rw [D.exp_quadraticExponent_toReal_mul_div hden hper hm hmd a fun i ↦ (r i : ℕ), hr]
    simp only [F, RingEquiv.toEquiv_eq_coe, Equiv.piCongrRight_apply, Pi.map_apply,
      EquivLike.coe_coe, ZMod.finEquiv_apply, map_natCast]
  have hpow : ((m : ℝ) ^ Fintype.card ι)⁻¹ * (m : ℝ) ^ (Fintype.card ι / 2 : ℝ) =
      (m : ℝ) ^ (-(Fintype.card ι / 2) : ℝ) := by
    have := NeZero.pos m
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [hsum, nahmGaussFactor_def, nahmRadialSeries_def, ← hζ_def, PowerSeries.coeff_C_mul, map_sum,
    ← hpow]
  simp only [F, nahmRadialClassSeries_eq D.toReal hζ, PowerSeries.coeff_C_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun s _ ↦ ?_
  push_cast
  rw [mul_pow, mul_inv]
  ring

/-- **The radial expansion of a Nahm sum with its Gauss factor.** Let `D = (A, B, C)` be a rational
Nahm datum with positive solution `x` and Rogers value `Λ`. Let `d` be a denominator and a strong
period of `Q(n) = ½ nᵀAn + B ⬝ n`, let `m` be odd and prime to `d`, let `a` be prime to `m`, and put
`ζ = e(a / m)`. Then, for every `K`,

`exp (-Λ / (m ε)) f(a / m + i ε / (2π m))
= e(C a / m) χ ^ N m ^ (-N/2) c G ∑_{p < K} s_p ε ^ p + O(ε ^ K)`

as `ε → 0⁺`, where `χ` is the Dedekind phase of `ζ`, `c > 0` is `TauCeti.nahmRadialConstant`, `G` is
the Gauss factor `TauCeti.nahmGaussFactor` of `Q` at `a / m`, and `s_p` are the coefficients of
`TauCeti.nahmRadialSeries D a m`. The factor `G` may vanish. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_toReal_sub_nahmGaussFactor_mul (D : NahmDatum ℚ ι)
    {d : ℕ} [NeZero d] [NeZero m] (hden : IsQuadraticDenominator D.A D.B 0 d)
    (hper : IsQuadraticStrongPeriod D.A D.B 0 d) (hm : Odd m) (hmd : m.Coprime d) {a : ℤ}
    (ha : IsCoprime a m) (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.toReal.A / (m * ε))) : ℂ) *
        analyticNahmSum D.toReal ((a / m : ℝ) + I * ((ε / (2 * π * m) : ℝ) : ℂ)) -
      cexp (2 * π * I * (D.C * (a / m))) *
        dedekindPhase m (cexp (2 * π * I * (a / m : ℝ))) ^ Fintype.card ι *
          ((m : ℝ) ^ (-(Fintype.card ι / 2) : ℝ) * nahmRadialConstant D.toReal.A D.toReal.B m : ℝ) *
            nahmGaussFactor D.A D.B 0 d a m *
              ∑ p ∈ range K, PowerSeries.coeff p (nahmRadialSeries D a m) * (ε : ℂ) ^ p)
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  refine (isBigO_exp_neg_mul_analyticNahmSum_add_sub D.toReal (θ := a / m) (M := m * d) ?_
    (NeZero.ne _) (Nat.dvd_mul_right m d) (fun r l ↦ ?_) K).congr_left fun ε ↦ ?_
  · exact_mod_cast Complex.isPrimitiveRoot_exp_of_isCoprime a m (NeZero.ne m) ha
  · rw [D.exp_quadraticExponent_toReal_mul_div hden hper hm hmd a (r + (m * d) • l),
      D.exp_quadraticExponent_toReal_mul_div hden hper hm hmd a r]
    simp
  · rw [mul_sum, mul_sum]
    simp only [← mul_assoc, sum_nahmRadialClassSeries_eq D hden hper hm hmd ha]

/-- **Vanishing Gauss factor.** In the situation of
`TauCeti.isBigO_exp_neg_mul_analyticNahmSum_toReal_sub_nahmGaussFactor_mul`, if the Gauss factor of
`Q` at `a / m` vanishes, then `exp (-Λ / (m ε)) f(a / m + i ε / (2π m))` is `O(ε ^ K)` for every
`K`. -/
theorem isBigO_exp_neg_mul_analyticNahmSum_toReal_of_nahmGaussFactor_eq_zero (D : NahmDatum ℚ ι)
    {d : ℕ} [NeZero d] [NeZero m] (hden : IsQuadraticDenominator D.A D.B 0 d)
    (hper : IsQuadraticStrongPeriod D.A D.B 0 d) (hm : Odd m) (hmd : m.Coprime d) {a : ℤ}
    (ha : IsCoprime a m) (hG : nahmGaussFactor D.A D.B 0 d a m = 0) (K : ℕ) :
    (fun ε : ℝ ↦ (Real.exp (-(nahmRogersValue D.toReal.A / (m * ε))) : ℂ) *
        analyticNahmSum D.toReal ((a / m : ℝ) + I * ((ε / (2 * π * m) : ℝ) : ℂ)))
      =O[𝓝[>] 0] fun ε ↦ ε ^ K := by
  simpa [hG] using
    isBigO_exp_neg_mul_analyticNahmSum_toReal_sub_nahmGaussFactor_mul D hden hper hm hmd ha K

end TauCeti
