/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The multivariate Gamma function

The multivariate Gamma function of dimension `p` is

`Γ_p(a) = π ^ (p * (p - 1) / 4) * ∏_{i < p} Γ(a - i / 2)`.

It is the normalizing constant of the Wishart density, because for `(p - 1) / 2 < a` it is the
integral of `(det A) ^ (a - (p + 1) / 2) * exp (-trace A)` over the cone of positive-definite
symmetric `p × p` matrices, taken against `TauCeti.symmetricLebesgue p`. That integral identity
is the subject of `TauCeti/Analysis/SpecialFunctions/MultivariateGamma/Integral.lean`, which
proves its dimension-zero case and is where the symmetric-matrix measure theory enters.

The exponent of `π` is real, not the truncated natural-number quotient `p * (p - 1) / 4`, and so
is the shift `i / 2` in each Gamma factor; `Γ_p` interpolates the classical constants in half
steps. Outside the range `(p - 1) / 2 < a` the definition still makes sense and takes the value
`0` exactly when some factor sits at a pole of `Γ`
(`TauCeti.multivariateGamma_eq_zero_iff`), which is the behaviour the totalized Wishart laws
inherit.

## Main definitions

* `TauCeti.multivariateGamma` — the multivariate Gamma function.

* `TauCeti.SelfAdjointMatrix.coneGammaVec` and `TauCeti.SelfAdjointMatrix.coneGamma` extend the
  product to vector and scalar complex parameters on real and complex matrix cones.

## Main results

* `TauCeti.multivariateGamma_add` — the dimensions add,
  `Γ_{p + q}(a) = π ^ (p * q / 2) * Γ_p(a) * Γ_q(a - p / 2)`, with the classical one-step
  recursion `TauCeti.multivariateGamma_succ` as a special case;
* `TauCeti.multivariateGamma_eq_prod` — `Γ_p(a)` as a product of one factor
  `π ^ (i / 2) * Γ(a - i / 2)` per row;
* `TauCeti.multivariateGamma_one` — dimension one recovers `Real.Gamma`;
* `TauCeti.multivariateGamma_add_half_mul_Gamma` — a half step in the shape parameter
  telescopes, `Γ_p(a + 1 / 2) * Γ(a - (p - 1) / 2) = Γ(a + 1 / 2) * Γ_p(a)`;
* `TauCeti.multivariateGamma_pos` — positivity on the classical range `(p - 1) / 2 < a`;
* `TauCeti.multivariateGamma_eq_zero_iff` — the vanishing locus outside that range;
* `TauCeti.measurable_multivariateGamma` — measurability in the parameter, as the parameter
  measurability of the Wishart laws needs.

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, Chapter 5.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Section 2.1.
-/

public section

noncomputable section

open Real

namespace TauCeti

/-- The **multivariate Gamma function** of dimension `p`,
`Γ_p(a) = π ^ (p * (p - 1) / 4) * ∏_{i < p} Γ(a - i / 2)`. Both the exponent of `π` and the
shifts of the Gamma factors are real, so this is not the truncated natural-number quotient. -/
def multivariateGamma (p : ℕ) (a : ℝ) : ℝ :=
  π ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) * ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2)

/-- The defining formula of the multivariate Gamma function. -/
theorem multivariateGamma_def (p : ℕ) (a : ℝ) :
    multivariateGamma p a =
      π ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) * ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2) := (rfl)

/-- In dimension zero there are no Gamma factors and the constant is `1`. -/
@[simp]
theorem multivariateGamma_zero (a : ℝ) : multivariateGamma 0 a = 1 := by
  simp [multivariateGamma_def]

/-- In dimension one the multivariate Gamma function is Euler's. -/
@[simp]
theorem multivariateGamma_one (a : ℝ) : multivariateGamma 1 a = Real.Gamma a := by
  simp [multivariateGamma_def]

/-- Splitting the dimension: the first `p` Gamma factors assemble into `Γ_p(a)` and the last `q`
into `Γ_q(a - p / 2)`, at the cost of the cross term `π ^ (p * q / 2)` in the exponent. -/
theorem multivariateGamma_add (p q : ℕ) (a : ℝ) :
    multivariateGamma (p + q) a = π ^ ((p : ℝ) * (q : ℝ) / 2) *
      multivariateGamma p a * multivariateGamma q (a - (p : ℝ) / 2) := by
  have hprod : (∏ i : Fin (p + q), Real.Gamma (a - (i.val : ℝ) / 2)) =
      (∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2)) *
        ∏ j : Fin q, Real.Gamma (a - (p : ℝ) / 2 - (j.val : ℝ) / 2) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  have hexp : ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) / 4 =
      (p : ℝ) * (q : ℝ) / 2 + ((p : ℝ) * ((p : ℝ) - 1) / 4 + (q : ℝ) * ((q : ℝ) - 1) / 4) := by
    push_cast
    ring
  rw [multivariateGamma_def, multivariateGamma_def, multivariateGamma_def, hprod, hexp,
    Real.rpow_add pi_pos, Real.rpow_add pi_pos]
  ring

/-- The classical one-step recursion of the multivariate Gamma function. -/
theorem multivariateGamma_succ (p : ℕ) (a : ℝ) :
    multivariateGamma (p + 1) a =
      π ^ ((p : ℝ) / 2) * multivariateGamma p a * Real.Gamma (a - (p : ℝ) / 2) := by
  rw [multivariateGamma_add, multivariateGamma_one]
  norm_num

/-- The multivariate Gamma function as a product over its rows: row `i` contributes the Gamma
factor `Γ(a - i / 2)` together with the share `π ^ (i / 2)` of the power of `π`. -/
theorem multivariateGamma_eq_prod (p : ℕ) (a : ℝ) :
    multivariateGamma p a = ∏ i : Fin p, π ^ ((i.val : ℝ) / 2) * Real.Gamma (a - (i.val : ℝ) / 2)
        := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [multivariateGamma_succ, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- On the classical range of the shape parameter every Gamma factor is evaluated to the right of
its rightmost pole, so `Γ_p(a)` is positive. This is the range on which it normalizes a Wishart
density. -/
theorem multivariateGamma_pos {p : ℕ} {a : ℝ} (ha : ((p : ℝ) - 1) / 2 < a) :
    0 < multivariateGamma p a := by
  rw [multivariateGamma_def]
  refine mul_pos (rpow_pos_of_pos pi_pos _) (Finset.prod_pos fun i _ => Gamma_pos_of_pos ?_)
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  linarith

/-- `Γ_p` does not vanish on the classical range of its shape parameter. -/
theorem multivariateGamma_ne_zero {p : ℕ} {a : ℝ} (ha : ((p : ℝ) - 1) / 2 < a) :
    multivariateGamma p a ≠ 0 :=
  (multivariateGamma_pos ha).ne'

/-- Off the classical range, `Γ_p(a)` vanishes exactly when one of its Gamma factors sits at a
pole, that is, when `a - i / 2` is a nonpositive integer for some `i < p`. -/
theorem multivariateGamma_eq_zero_iff (p : ℕ) (a : ℝ) :
    multivariateGamma p a = 0 ↔ ∃ i : Fin p, ∃ m : ℕ, a - (i.val : ℝ) / 2 = -m := by
  rw [multivariateGamma_def, mul_eq_zero,
    or_iff_right (rpow_pos_of_pos pi_pos _).ne', Finset.prod_eq_zero_iff]
  simp [Real.Gamma_eq_zero_iff]

/-- A ratio of multivariate Gamma values of the same dimension is the product of the ratios of
their Gamma factors, since the powers of `π` cancel. -/
theorem multivariateGamma_div_multivariateGamma (p : ℕ) (a b : ℝ) :
    multivariateGamma p a / multivariateGamma p b =
      ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2) / Real.Gamma (b - (i.val : ℝ) / 2) := by
  rw [multivariateGamma_def, multivariateGamma_def,
    mul_div_mul_left _ _ (rpow_pos_of_pos pi_pos _).ne', Finset.prod_div_distrib]

/-- **A half step in the shape parameter telescopes.** Shifting `a` by `1 / 2` moves every Gamma
factor of `Γ_p` onto its neighbour, so only the two extreme factors survive:
`Γ_p(a + 1 / 2) * Γ(a - (p - 1) / 2) = Γ(a + 1 / 2) * Γ_p(a)`. Stated as a product, it needs no
hypothesis on `a`, poles included. -/
theorem multivariateGamma_add_half_mul_Gamma (p : ℕ) (a : ℝ) :
    multivariateGamma p (a + 1 / 2) * Real.Gamma (a - ((p : ℝ) - 1) / 2) =
      Real.Gamma (a + 1 / 2) * multivariateGamma p a := by
  induction p with
  | zero =>
    rw [multivariateGamma_zero, multivariateGamma_zero]
    norm_num
  | succ p ih =>
    have h₁ : a + 1 / 2 - (p : ℝ) / 2 = a - ((p : ℝ) - 1) / 2 := by ring
    have h₂ : a - (((p + 1 : ℕ) : ℝ) - 1) / 2 = a - (p : ℝ) / 2 := by push_cast; ring
    rw [multivariateGamma_succ, multivariateGamma_succ, h₁, h₂]
    linear_combination π ^ ((p : ℝ) / 2) * Real.Gamma (a - (p : ℝ) / 2) * ih

/-- `Γ_p` is Borel measurable in its shape parameter, including at the poles of its factors. The
Wishart laws need this to be measurable in their degree parameter. -/
@[fun_prop]
theorem measurable_multivariateGamma (p : ℕ) : Measurable (multivariateGamma p) := by
  have hfun : multivariateGamma p = fun a => π ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) *
      ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2) := funext (multivariateGamma_def p)
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
    Real.measurable_Gamma.comp (measurable_id.sub_const _))

namespace SelfAdjointMatrix

open Module

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

variable (𝕜 m) in
/-- The gamma function of the cone for a vector of complex exponents, normalized using
the independent entries. The product defines it also outside the convergence region,
with the same convention at poles as `Complex.Gamma`. -/
def coneGammaVec (s : Fin m → ℂ) : ℂ :=
  (↑(π ^ (finrank ℝ 𝕜 * (m : ℝ) * (m - 1) / 4) : ℝ) : ℂ) *
    ∏ i, Complex.Gamma (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val))

/-- The product formula for the vector gamma function of the cone. -/
theorem coneGammaVec_def (s : Fin m → ℂ) :
    coneGammaVec 𝕜 m s = (↑(π ^ (finrank ℝ 𝕜 * (m : ℝ) * (m - 1) / 4) : ℝ) : ℂ) *
      ∏ i, Complex.Gamma (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) := (rfl)

/-- The empty product in rank zero is one. -/
@[simp] theorem coneGammaVec_zero (s : Fin 0 → ℂ) : coneGammaVec 𝕜 0 s = 1 := by
  simp [coneGammaVec_def]

/-- In rank one the vector gamma function reduces to Euler's gamma function. -/
@[simp] theorem coneGammaVec_one (s : Fin 1 → ℂ) :
    coneGammaVec 𝕜 1 s = Complex.Gamma (s 0) := by
  simp [coneGammaVec_def]

/-- The vector gamma product is nonzero precisely when all shifted parameters avoid poles. -/
theorem coneGammaVec_ne_zero_iff (s : Fin m → ℂ) :
    coneGammaVec 𝕜 m s ≠ 0 ↔
      ∀ i, ∀ n : ℕ, s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val) ≠ -(n : ℂ) := by
  rw [coneGammaVec_def, mul_ne_zero_iff, and_iff_right (Complex.ofReal_ne_zero.mpr
    (by positivity)), Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, Complex.Gamma_eq_zero_iff, not_exists]

/-- The gamma constant does not vanish in the region of absolute convergence. -/
theorem coneGammaVec_ne_zero {s : Fin m → ℂ}
    (hs : ∀ i, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < (s i).re) :
    coneGammaVec 𝕜 m s ≠ 0 := by
  refine (coneGammaVec_ne_zero_iff s).mpr fun i ↦ Complex.ne_neg_natCast_of_re_pos ?_
  simpa using sub_pos.mpr (hs i)

variable (𝕜 m) in
/-- The scalar gamma function of the cone, given by a constant exponent vector. -/
def coneGamma (a : ℂ) : ℂ := coneGammaVec 𝕜 m fun _ ↦ a

/-- A constant exponent vector gives the scalar gamma function. -/
@[simp] theorem coneGammaVec_const (a : ℂ) :
    coneGammaVec 𝕜 m (fun _ ↦ a) = coneGamma 𝕜 m a := (rfl)

/-- The product formula for the scalar gamma function of the cone. -/
theorem coneGamma_def (a : ℂ) :
    coneGamma 𝕜 m a = (↑(π ^ (finrank ℝ 𝕜 * (m : ℝ) * (m - 1) / 4) : ℝ) : ℂ) *
      ∏ i : Fin m, Complex.Gamma (a - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) :=
  coneGammaVec_def (fun _ ↦ a)

/-- The scalar gamma product is nonzero precisely when all shifted arguments avoid poles. -/
theorem coneGamma_ne_zero_iff (a : ℂ) :
    coneGamma 𝕜 m a ≠ 0 ↔
      ∀ i : Fin m, ∀ n : ℕ, a - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val) ≠ -(n : ℂ) :=
  coneGammaVec_ne_zero_iff (fun _ ↦ a)

/-- The scalar gamma function does not vanish in the region of absolute convergence. -/
theorem coneGamma_ne_zero {a : ℂ}
    (ha : ∀ i : Fin m, (finrank ℝ 𝕜 : ℝ) / 2 * i.val < a.re) :
    coneGamma 𝕜 m a ≠ 0 :=
  coneGammaVec_ne_zero (s := fun _ ↦ a) ha

/-- The scalar gamma function in rank zero. -/
@[simp] theorem coneGamma_zero (a : ℂ) : coneGamma 𝕜 0 a = 1 := by
  rw [← coneGammaVec_const, coneGammaVec_zero]

/-- The scalar gamma function in rank one. -/
@[simp] theorem coneGamma_one (a : ℂ) : coneGamma 𝕜 1 a = Complex.Gamma a := by
  rw [← coneGammaVec_const, coneGammaVec_one]

/-- On real symmetric matrices with a real parameter this is the multivariate gamma function. -/
theorem coneGamma_real (a : ℝ) :
    coneGamma ℝ m a = (multivariateGamma m a : ℂ) := by
  rw [coneGamma_def, multivariateGamma_def]
  simp only [finrank_self, Nat.cast_one, one_mul, one_div, inv_mul_eq_div,
    Complex.ofReal_mul, Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.Gamma_ofReal]

/-- Shifting every exponent by one gives the product of the shifted parameters as a factor. -/
theorem coneGammaVec_add_one {s : Fin m → ℂ}
    (hs : ∀ i, s i ≠ ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) :
    coneGammaVec 𝕜 m (fun i ↦ s i + 1) =
      coneGammaVec 𝕜 m s * ∏ i, (s i - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) := by
  simp only [coneGammaVec_def, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_sub_right_comm, Complex.Gamma_add_one _ (sub_ne_zero.mpr (hs i)), mul_comm]

/-- The scalar gamma recurrence away from the initial pole of each factor. -/
theorem coneGamma_add_one {a : ℂ}
    (ha : ∀ i : Fin m, a ≠ ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) :
    coneGamma 𝕜 m (a + 1) =
      coneGamma 𝕜 m a * ∏ i : Fin m, (a - ↑((finrank ℝ 𝕜 : ℝ) / 2 * i.val)) := by
  exact coneGammaVec_add_one (s := fun _ ↦ a) ha

end SelfAdjointMatrix

end TauCeti
