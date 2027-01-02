/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Selberg.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.Landau

/-!
# Selberg's integral on its full range of convergence

For complex `a`, `b`, `c` with `0 < Re a`, `0 < Re b` and
`Re c > -min (1 / n) (Re a / (n - 1)) (Re b / (n - 1))`, Selberg's integral is

`∫_{(0, 1)ⁿ} ∏ᵢ xᵢ ^ (a - 1) (1 - xᵢ) ^ (b - 1) · |∏_{i<j} (xⱼ - xᵢ)| ^ (2 c) dx =
  ∏_{j<n} Γ(a + j c) Γ(b + j c) Γ(1 + (j + 1) c) / (Γ(a + b + (n + j - 1) c) Γ(1 + c))`.

`TauCeti.integral_selberg` is the case of real parameters with `0 ≤ c`. The condition on `c` is
stated as `0 < 1 + n Re c`, `0 < Re a + (n - 1) Re c` and `0 < Re b + (n - 1) Re c`, which needs no
division for `n = 1`.

## Main results

* `TauCeti.integrableOn_selberg_of_pos` and `TauCeti.integral_selberg_of_pos`: convergence and value
  for real parameters in the full range, which includes negative `γ`.
* `TauCeti.integrableOn_selberg_cpow` and `TauCeti.integral_selberg_cpow`: the same for complex
  parameters.

## Proof

For real `α` and `β` the integral is `∫ w * g ^ γ` with `w ≥ 0` and `g = |Δ| ^ 2 > 0` almost
everywhere, and the product of Gamma functions is holomorphic in `γ` near the real points of the
range. Landau's theorem (`TauCeti.integrable_mul_rpow_and_integral_eq_of_analyticAt`) extends
convergence and value from `0 < γ` to the range.

For complex parameters, consider the complex line `z ↦ Re p + z Im p` through the real parts of the
three parameters `p`. The integral along it is the complex moment-generating function of a
combination of logarithms, for the positive measure whose density is the integrand at the real
parts. It agrees with the product of Gamma functions at real `z` near `0`, hence on a vertical strip
around `0`, which contains the point `z = i` with the given parameters.

## References

* A. Selberg, *Bemerkninger om et multipelt integral*, Norsk Mat. Tidsskr. 26 (1944), 71–78.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 8.1.1.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/5.14), (5.14.4).
-/

public section

noncomputable section

open Finset MeasureTheory Matrix Set ProbabilityTheory

namespace TauCeti

variable {n : ℕ} {α β γ : ℝ}

/-- The range of convergence of Selberg's integral, for real parameters. -/
private def SelbergRange (n : ℕ) (α β γ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < 1 + n * γ ∧ 0 < α + (n - 1 : ℕ) * γ ∧ 0 < β + (n - 1 : ℕ) * γ

/-- The value of Selberg's integral. -/
private def selbergValue (n : ℕ) (a b c : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, Complex.Gamma (a + j * c) * Complex.Gamma (b + j * c) *
    Complex.Gamma (1 + (j + 1) * c) /
      (Complex.Gamma (a + b + (n + j - 1) * c) * Complex.Gamma (1 + c))

/-- An affine function of `t` that is positive at `0` and at `N` is positive in between. -/
private theorem add_natCast_mul_pos {p q : ℝ} {j N : ℕ} (hj : j ≤ N) (hp : 0 < p)
    (hN : 0 < p + N * q) : 0 < p + j * q := by
  rcases le_or_gt 0 q with hq | hq
  · positivity
  · have hj' : (j : ℝ) ≤ N := mod_cast hj
    linarith [mul_le_mul_of_nonpos_right hj' hq.le]

/-- The value of Selberg's integral is holomorphic in the range of convergence. -/
private theorem analyticAt_selbergValue {a b c : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z)
    (hb : AnalyticAt ℂ b z) (hc : AnalyticAt ℂ c z)
    (h : SelbergRange n (a z).re (b z).re (c z).re) :
    AnalyticAt ℂ (fun z ↦ selbergValue n (a z) (b z) (c z)) z := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hΓ {u : ℂ → ℂ} (hu : AnalyticAt ℂ u z) (h0 : 0 < (u z).re) :
      AnalyticAt ℂ (fun z ↦ Complex.Gamma (u z)) z :=
    (Complex.analyticAt_Gamma (Complex.ne_neg_natCast_of_re_pos h0)).fun_comp hu
  have hΓ' {u : ℂ → ℂ} (hu : AnalyticAt ℂ u z) :
      AnalyticAt ℂ (fun z ↦ (Complex.Gamma (u z))⁻¹) z :=
    AnalyticAt.fun_comp (f := u) (Complex.differentiable_one_div_Gamma.analyticAt (u z)) hu
  unfold selbergValue
  refine Finset.analyticAt_fun_prod _ fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  simp only [div_eq_mul_inv, mul_inv]
  refine (((hΓ (by fun_prop) ?_).mul (hΓ (by fun_prop) ?_)).mul (hΓ (by fun_prop) ?_)).mul
    ((hΓ' (by fun_prop)).mul (hΓ' (by fun_prop)))
  · simpa using add_natCast_mul_pos (Nat.le_sub_one_of_lt hj) h₁ h₄
  · simpa using add_natCast_mul_pos (Nat.le_sub_one_of_lt hj) h₂ h₅
  · simpa using add_natCast_mul_pos (Nat.succ_le_of_lt hj) one_pos h₃

private theorem ofReal_prod_Gamma (n : ℕ) (α β γ : ℝ) :
    ((∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
      Real.Gamma (1 + (j + 1) * γ) /
        (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ)) : ℝ) : ℂ) =
      selbergValue n α β γ := by
  simp only [selbergValue, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast]

/-- The Vandermonde determinant does not vanish almost everywhere on the cube. -/
private theorem ae_cube (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
      (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ 0 < |(vandermonde x).det| := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
    ae_restrict_of_ae
      (Probability.ae_injective_pi fun _ : Fin n ↦ (volume : Measure ℝ))] with x hx hi
  exact ⟨fun i ↦ hx i trivial, abs_pos.2 (det_vandermonde_ne_zero_iff.2 hi)⟩

/-- The points of a real line whose parameters lie in the range of convergence form an open convex
set. -/
private theorem isOpen_and_convex_selbergRange_line (n : ℕ) (α β γ α' β' γ' : ℝ) :
    IsOpen {t : ℝ | SelbergRange n (α + t * α') (β + t * β') (γ + t * γ')} ∧
      Convex ℝ {t : ℝ | SelbergRange n (α + t * α') (β + t * β') (γ + t * γ')} := by
  have hline (p q : ℝ) : IsOpen {t : ℝ | 0 < p + t * q} ∧ Convex ℝ {t : ℝ | 0 < p + t * q} := by
    refine ⟨isOpen_lt continuous_const (by fun_prop), convex_iff_forall_pos.2 ?_⟩
    intro s hs t ht u v hu hv huv
    obtain rfl : u = 1 - v := by linarith
    simp only [mem_ofPred_eq, smul_eq_mul] at hs ht ⊢
    linarith [mul_pos hu hs, mul_pos hv ht]
  have h : {t : ℝ | SelbergRange n (α + t * α') (β + t * β') (γ + t * γ')} =
      {t : ℝ | 0 < α + t * α'} ∩ ({t : ℝ | 0 < β + t * β'} ∩
        ({t : ℝ | 0 < 1 + n * γ + t * (n * γ')} ∩
          ({t : ℝ | 0 < α + (n - 1 : ℕ) * γ + t * (α' + (n - 1 : ℕ) * γ')} ∩
            {t : ℝ | 0 < β + (n - 1 : ℕ) * γ + t * (β' + (n - 1 : ℕ) * γ')}))) := by
    ext t
    simp only [SelbergRange, mem_ofPred_eq, mem_inter_iff]
    ring_nf
  rw [h]
  exact ⟨(hline _ _).1.inter ((hline _ _).1.inter ((hline _ _).1.inter
      ((hline _ _).1.inter (hline _ _).1))),
    (hline _ _).2.inter ((hline _ _).2.inter ((hline _ _).2.inter
      ((hline _ _).2.inter (hline _ _).2)))⟩

private theorem selberg_aux (h : SelbergRange n α β γ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1)) *
      |(vandermonde x).det| ^ (2 * γ)) (Set.univ.pi fun _ ↦ Ioo 0 1) ∧
    ((∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
      (∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1)) * |(vandermonde x).det| ^ (2 * γ) : ℝ) : ℂ) =
        selbergValue n α β γ := by
  have hconv : Convex ℝ {s | SelbergRange n α β s} := by
    simpa using (isOpen_and_convex_selbergRange_line n α β 0 0 0 1).2
  have hpow (x : Fin n → ℝ) (s : ℝ) :
      (|(vandermonde x).det| ^ (2 : ℝ)) ^ s = |(vandermonde x).det| ^ (2 * s) :=
    (Real.rpow_mul (abs_nonneg _) _ _).symm
  have key := integrable_mul_rpow_and_integral_eq_of_analyticAt
    (μ := volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1))
    (w := fun x ↦ ∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1))
    (g := fun x ↦ |(vandermonde x).det| ^ (2 : ℝ)) (F := fun s ↦ selbergValue n α β s)
    (I := {s | SelbergRange n α β s}) (a := 0) (b := 1) (s := γ)
    ((ae_cube n).mono fun x hx ↦ Finset.prod_nonneg fun i _ ↦ mul_nonneg
      (Real.rpow_nonneg (hx.1 i).1.le _) (Real.rpow_nonneg (sub_nonneg.2 (hx.1 i).2.le) _))
    ((ae_cube n).mono fun x hx ↦ Real.rpow_pos_of_pos hx.2 _) one_pos hconv.isPreconnected
    (fun s hs ↦ by
      have := hs.1
      obtain ⟨h₁, h₂, -⟩ := h
      exact ⟨h₁, h₂, by positivity, by positivity, by positivity⟩)
    (fun s hs ↦ analyticAt_selbergValue analyticAt_const analyticAt_const analyticAt_id
      (by simpa using hs))
    (fun s hs ↦ by
      simpa only [IntegrableOn, hpow, sub_zero] using
        integrableOn_selberg_Ioo 0 1 h.1 h.2.1 hs.1.le n)
    (fun s hs ↦ by
      simp only [hpow]
      rw [integral_selberg h.1 h.2.1 hs.1.le, ofReal_prod_Gamma]) h
  simpa only [hpow, IntegrableOn] using key

/-- **Convergence of Selberg's integral** for real parameters, possibly with `γ < 0`. -/
theorem integrableOn_selberg_of_pos (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < 1 + n * γ)
    (hαγ : 0 < α + (n - 1 : ℕ) * γ) (hβγ : 0 < β + (n - 1 : ℕ) * γ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1)) *
      |(vandermonde x).det| ^ (2 * γ)) (Set.univ.pi fun _ ↦ Ioo 0 1) :=
  (selberg_aux ⟨hα, hβ, hγ, hαγ, hβγ⟩).1

/-- **Selberg's integral** for real parameters in the full range of convergence. This is
`TauCeti.integral_selberg` with the hypothesis `0 ≤ γ` weakened to `0 < 1 + n γ`,
`0 < α + (n - 1) γ` and `0 < β + (n - 1) γ`. -/
theorem integral_selberg_of_pos (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < 1 + n * γ)
    (hαγ : 0 < α + (n - 1 : ℕ) * γ) (hβγ : 0 < β + (n - 1 : ℕ) * γ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
        (∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1)) * |(vandermonde x).det| ^ (2 * γ) =
      ∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
        Real.Gamma (1 + (j + 1) * γ) /
          (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ)) :=
  Complex.ofReal_injective <|
    (selberg_aux ⟨hα, hβ, hγ, hαγ, hβγ⟩).2.trans (ofReal_prod_Gamma n α β γ).symm

variable {a b c : ℂ}

private theorem ofReal_cpow_add_mul_mul_I {x : ℝ} (hx : 0 < x) (p q : ℝ) (z : ℂ) :
    (x : ℂ) ^ (p + z * q) = (x ^ p : ℝ) * Complex.exp (z * (q * Real.log x : ℝ)) := by
  have hx' : (x : ℂ) ≠ 0 := mod_cast hx.ne'
  rw [Complex.cpow_add _ _ hx', Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero hx' (z * q),
    ← Complex.ofReal_log hx.le]
  push_cast
  ring_nf

/-- The logarithm of the integrand on the complex line through the real parts of the parameters is
`z` times this function, up to a term that does not depend on `z`. -/
private def selbergPhase (a b c : ℂ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (a.im * Real.log (x i) + b.im * Real.log (1 - x i)) +
    2 * c.im * Real.log |(vandermonde x).det|

/-- The integrand on the complex line through the real parts of the parameters. -/
private theorem selberg_integrand_line {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hdet : 0 < |(vandermonde x).det|) (a b c z : ℂ) :
    (∏ i, (x i : ℂ) ^ (a.re + z * a.im - 1) * (1 - (x i : ℂ)) ^ (b.re + z * b.im - 1)) *
        ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * (c.re + z * c.im)) =
      ((∏ i, x i ^ (a.re - 1) * (1 - x i) ^ (b.re - 1)) *
          |(vandermonde x).det| ^ (2 * c.re) : ℝ) •
        Complex.exp (z * selbergPhase a b c x) := by
  have h1 (i : Fin n) :
      (x i : ℂ) ^ (a.re + z * a.im - 1) * (1 - (x i : ℂ)) ^ (b.re + z * b.im - 1) =
        ((x i ^ (a.re - 1) * (1 - x i) ^ (b.re - 1) : ℝ) : ℂ) *
        Complex.exp (z * (a.im * Real.log (x i) + b.im * Real.log (1 - x i) : ℝ)) := by
    have ha := ofReal_cpow_add_mul_mul_I (hx i).1 (a.re - 1) a.im z
    have hb := ofReal_cpow_add_mul_mul_I (sub_pos.2 (hx i).2) (b.re - 1) b.im z
    push_cast at ha hb
    rw [add_sub_right_comm, add_sub_right_comm (b.re : ℂ), ha, hb]
    push_cast
    rw [mul_add, Complex.exp_add]
    ring
  have h2 := ofReal_cpow_add_mul_mul_I hdet (2 * c.re) (2 * c.im) z
  rw [show 2 * ((c.re : ℂ) + z * c.im) = ((2 * c.re : ℝ) : ℂ) + z * ((2 * c.im : ℝ) : ℂ) by
    push_cast; ring, h2, Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Finset.mul_sum, Complex.real_smul, selbergPhase, Complex.ofReal_add,
    mul_add, Complex.exp_add]
  push_cast
  ring

/-- The integrand at complex parameters is the integrand at their real parts times a factor
`exp (i X)` with `X` real. -/
private theorem selberg_integrand_eq {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hdet : 0 < |(vandermonde x).det|) (a b c : ℂ) :
    (∏ i, (x i : ℂ) ^ (a - 1) * (1 - (x i : ℂ)) ^ (b - 1)) *
        ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * c) =
      ((∏ i, x i ^ (a.re - 1) * (1 - x i) ^ (b.re - 1)) *
          |(vandermonde x).det| ^ (2 * c.re) : ℝ) •
        Complex.exp (Complex.I * selbergPhase a b c x) := by
  simpa only [mul_comm Complex.I ((_ : ℝ) : ℂ), Complex.re_add_im] using
    selberg_integrand_line hx hdet a b c Complex.I

/-- For real `t`, the exponential factor on the line gives the real integrand. -/
private theorem selberg_integrand_line_ofReal {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hdet : 0 < |(vandermonde x).det|) (a b c : ℂ) (t : ℝ) :
    ((∏ i, x i ^ (a.re - 1) * (1 - x i) ^ (b.re - 1)) * |(vandermonde x).det| ^ (2 * c.re)) •
        Real.exp (t * selbergPhase a b c x) =
      (∏ i, x i ^ (a.re + t * a.im - 1) * (1 - x i) ^ (b.re + t * b.im - 1)) *
        |(vandermonde x).det| ^ (2 * (c.re + t * c.im)) := by
  apply Complex.ofReal_injective
  have h := (selberg_integrand_line hx hdet a b c t).symm
  rw [Complex.real_smul] at h
  rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul t, h,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_cpow hdet.le]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (hx i).1.le,
      Complex.ofReal_cpow (sub_nonneg.2 (hx i).2.le)]
    push_cast
    rfl
  · push_cast
    rfl

private theorem selberg_cpow_aux (h : SelbergRange n a.re b.re c.re) :
    IntegrableOn (fun x : Fin n → ℝ ↦
      (∏ i, (x i : ℂ) ^ (a - 1) * (1 - (x i : ℂ)) ^ (b - 1)) *
        ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * c)) (Set.univ.pi fun _ ↦ Ioo 0 1) ∧
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
      (∏ i, (x i : ℂ) ^ (a - 1) * (1 - (x i : ℂ)) ^ (b - 1)) *
        ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * c) = selbergValue n a b c := by
  set μ := volume.restrict (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1)
  set w : (Fin n → ℝ) → ℝ := fun x ↦ (∏ i, x i ^ (a.re - 1) * (1 - x i) ^ (b.re - 1)) *
    |(vandermonde x).det| ^ (2 * c.re)
  have hw : Integrable w μ := (selberg_aux h).1
  have hw0 : 0 ≤ᵐ[μ] w := (ae_cube n).mono fun x hx ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx.1 i).1.le _)
      (Real.rpow_nonneg (sub_nonneg.2 (hx.1 i).2.le) _)) (Real.rpow_nonneg hx.2.le _)
  have hX : Measurable (selbergPhase a b c : (Fin n → ℝ) → ℝ) := by
    unfold selbergPhase
    fun_prop
  have heq : (fun x : Fin n → ℝ ↦ (∏ i, (x i : ℂ) ^ (a - 1) * (1 - (x i : ℂ)) ^ (b - 1)) *
      ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * c)) =ᵐ[μ]
        fun x ↦ w x • Complex.exp (Complex.I * selbergPhase a b c x) :=
    (ae_cube n).mono fun x hx ↦ selberg_integrand_eq hx.1 hx.2 a b c
  refine ⟨(hw.mono' (hw.aestronglyMeasurable.smul (by fun_prop)) (hw0.mono fun x hx ↦ ?_)).congr
    heq.symm, ?_⟩
  · rw [Pi.smul_apply', norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hx]
  -- The integral is a complex moment-generating function for the measure of density `w`.
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hline (t : ℝ) : (fun x ↦ w x • Real.exp (t * selbergPhase a b c x)) =ᵐ[μ] fun x ↦
      (∏ i, x i ^ (a.re + t * a.im - 1) * (1 - x i) ^ (b.re + t * b.im - 1)) *
        |(vandermonde x).det| ^ (2 * (c.re + t * c.im)) :=
    (ae_cube n).mono fun x hx ↦ selberg_integrand_line_ofReal hx.1 hx.2 a b c t
  obtain ⟨hopen, hconv⟩ :=
    isOpen_and_convex_selbergRange_line n a.re b.re c.re a.im b.im c.im
  have hcont := eqOn_complexMGF_of_eqOn_mgf (X := selbergPhase a b c) (μ := ν)
    (g := fun z ↦ selbergValue n (a.re + z * a.im) (b.re + z * b.im) (c.re + z * c.im))
    hopen hconv
    (fun t ht ↦ (MeasureTheory.integrable_withDensity_ofReal_iff hw.aemeasurable hw0).2
      ((selberg_aux ht).1.congr (hline t).symm))
    (fun z hz ↦ analyticAt_selbergValue (by fun_prop) (by fun_prop) (by fun_prop)
      (by simpa using hz))
    (fun t ht ↦ by
      rw [mgf, MeasureTheory.integral_withDensity_ofReal hw.aemeasurable hw0,
        integral_congr_ae (hline t), (selberg_aux ht).2]
      push_cast
      rfl)
  have hI := hcont (x := Complex.I) (by simpa using h)
  rw [complexMGF, MeasureTheory.integral_withDensity_ofReal hw.aemeasurable hw0] at hI
  rw [integral_congr_ae heq, hI]
  simp only [mul_comm Complex.I, Complex.re_add_im]

/-- **Convergence of Selberg's integral** for complex parameters. -/
theorem integrableOn_selberg_cpow (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < 1 + n * c.re)
    (hac : 0 < a.re + (n - 1 : ℕ) * c.re) (hbc : 0 < b.re + (n - 1 : ℕ) * c.re) :
    IntegrableOn (fun x : Fin n → ℝ ↦
      (∏ i, (x i : ℂ) ^ (a - 1) * (1 - (x i : ℂ)) ^ (b - 1)) *
        ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * c)) (Set.univ.pi fun _ ↦ Ioo 0 1) :=
  (selberg_cpow_aux ⟨ha, hb, hc, hac, hbc⟩).1

/-- **Selberg's integral** for complex parameters. If `0 < Re a`, `0 < Re b`, `0 < 1 + n Re c`,
`0 < Re a + (n - 1) Re c` and `0 < Re b + (n - 1) Re c`, the integral over the open unit cube of
`∏ xᵢ ^ (a - 1) (1 - xᵢ) ^ (b - 1) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 c)` is
`∏_{j < n} Γ(a + j c) Γ(b + j c) Γ(1 + (j + 1) c) / (Γ(a + b + (n + j - 1) c) Γ(1 + c))`. -/
theorem integral_selberg_cpow (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < 1 + n * c.re)
    (hac : 0 < a.re + (n - 1 : ℕ) * c.re) (hbc : 0 < b.re + (n - 1 : ℕ) * c.re) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
        (∏ i, (x i : ℂ) ^ (a - 1) * (1 - (x i : ℂ)) ^ (b - 1)) *
          ((|(vandermonde x).det| : ℝ) : ℂ) ^ (2 * c) =
      ∏ j ∈ Finset.range n, Complex.Gamma (a + j * c) * Complex.Gamma (b + j * c) *
        Complex.Gamma (1 + (j + 1) * c) /
          (Complex.Gamma (a + b + (n + j - 1) * c) * Complex.Gamma (1 + c)) :=
  (selberg_cpow_aux ⟨ha, hb, hc, hac, hbc⟩).2

end TauCeti
