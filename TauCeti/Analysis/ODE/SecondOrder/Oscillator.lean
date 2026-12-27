/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.ODE.Wronskian

/-!
# The equation `φ'' + λ² φ = 0` on an interval

For a complex number `λ`, this file finds every complex-valued `C²` solution of the constant
coefficient equation `φ'' + λ² φ = 0` on a real interval `(a, b)`. When `λ ≠ 0` it is the
combination of `cos (λ (θ - a))` and `sin (λ (θ - a))` fixed by the Cauchy data at `a`,

`φ θ = φ a cos (λ (θ - a)) + (φ' a / λ) sin (λ (θ - a))` for `θ ∈ [a, b]`

(`TauCeti.eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero`, and
`TauCeti.eqOn_deriv_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero` for `φ'`), and when `λ = 0` it
is the affine function `φ a + φ' a (θ - a)` (`TauCeti.eqOn_add_mul_of_deriv_deriv_eq_zero`,
`TauCeti.eqOn_deriv_of_deriv_deriv_eq_zero`). The equation is only assumed on the open interval,
and the Cauchy data are taken at its end `a`, where the equation is not assumed; the identities
hold on the closed interval.

Separating variables `r^λ φ(θ)` in the Laplacian in a plane sector of opening `ω` leads to this
equation on `(0, ω)`, and the boundary conditions on the two sides of the sector then select the
admissible exponents `λ`; this is how the eigenvalues of the operator pencil of a sector are
computed.

The proof compares Wronskians: for two solutions `f`, `g` the Wronskian `f g' - f' g` is constant
on `(a, b)` (`TauCeti.wronskian_eq_of_iteratedDeriv_eq_mul`), hence by continuity on `[a, b]`, and a
solution is recovered from its Wronskians with the fundamental pair `cos (λ (θ - a))`,
`sin (λ (θ - a)) / λ`, whose own Wronskian is `1`.

## References

* E. A. Coddington, N. Levinson, *Theory of Ordinary Differential Equations*, McGraw–Hill,
  1955, Chapter 3.
-/

public section

open Set

namespace TauCeti

/-- The shifted wave `s ↦ cos (c (s - a))` of a real variable with complex frequency `c` has
derivative `-c sin (c (t - a))`. -/
theorem hasDerivAt_ccos_mul_sub (c : ℂ) (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (c * (s - a))) (-c * Complex.sin (c * (t - a))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * ((s : ℂ) - a)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.sub_const (a : ℂ)).const_mul c
  exact ((Complex.hasDerivAt_cos _).comp t h).congr_deriv (by ring)

/-- The shifted wave `s ↦ sin (c (s - a))` of a real variable with complex frequency `c` has
derivative `c cos (c (t - a))`. -/
theorem hasDerivAt_csin_mul_sub (c : ℂ) (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (c * (s - a))) (c * Complex.cos (c * (t - a))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ c * ((s : ℂ) - a)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.sub_const (a : ℂ)).const_mul c
  exact ((Complex.hasDerivAt_sin _).comp t h).congr_deriv (by ring)

/-- The shifted wave `s ↦ cos (c (s - a))` of a real variable is smooth. -/
theorem contDiff_ccos_mul_sub (c : ℂ) (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.cos (c * (s - a))) :=
  (Complex.contDiff_cos.restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const))

/-- The shifted wave `s ↦ sin (c (s - a))` of a real variable is smooth. -/
theorem contDiff_csin_mul_sub (c : ℂ) (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.sin (c * (s - a))) :=
  (Complex.contDiff_sin.restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const))

variable {a b : ℝ}

/-- The Wronskian `f g' - f' g` of two `C²` solutions of `φ'' = q φ` on `(a, b)` is constant on
`[a, b]`: it is constant on `(a, b)` (`TauCeti.wronskian_eq_of_iteratedDeriv_eq_mul`), and it is
continuous. -/
private lemma wronskian_eq_of_forall_mem_Ioo (hab : a < b) {q : ℂ} {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfq : ∀ θ ∈ Ioo a b, deriv (deriv f) θ = q * f θ)
    (hgq : ∀ θ ∈ Ioo a b, deriv (deriv g) θ = q * g θ) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    f θ * deriv g θ - deriv f θ * g θ = f a * deriv g a - deriv f a * g a := by
  have hW : Continuous fun t ↦ f t * deriv g t - deriv f t * g t :=
    (hf.continuous.mul (hg.continuous_deriv one_le_two)).sub
      ((hf.continuous_deriv one_le_two).mul hg.continuous)
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hEq : EqOn (fun t ↦ f t * deriv g t - deriv f t * g t)
      (fun _ ↦ f ((a + b) / 2) * deriv g ((a + b) / 2) - deriv f ((a + b) / 2) * g ((a + b) / 2))
      (Ioo a b) := fun t ht ↦
    wronskian_eq_of_iteratedDeriv_eq_mul (q := fun _ ↦ q) isOpen_Ioo isPreconnected_Ioo
      hf.contDiffOn (fun x hx ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hfq x hx)
      hg.contDiffOn (fun x hx ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hgq x hx)
      ht hm
  have hcl := hEq.of_subset_closure (hW.continuousOn (s := Icc a b)) continuousOn_const
    Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  exact (hcl hθ).trans (hcl ⟨le_rfl, hab.le⟩).symm

/-- **Solutions through a fundamental pair.** Let `c`, `s` be `C²` solutions of `φ'' = q φ` on
`ℝ` with Cauchy data `(1, 0)` and `(0, 1)` at `a`. Every `C²` solution `φ` on `(a, b)` equals
`φ a c + φ' a s` on `[a, b]`, and so does its derivative with `c'`, `s'`. -/
private lemma eq_and_deriv_eq_of_fundamental_pair {q : ℂ} {c s φ : ℝ → ℂ} (hc : ContDiff ℝ 2 c)
    (hs : ContDiff ℝ 2 s) (hφ : ContDiff ℝ 2 φ) (hcq : ∀ θ, deriv (deriv c) θ = q * c θ)
    (hsq : ∀ θ, deriv (deriv s) θ = q * s θ) (hφq : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = q * φ θ)
    (hc0 : c a = 1) (hc1 : deriv c a = 0) (hs0 : s a = 0) (hs1 : deriv s a = 1) {θ : ℝ}
    (hθ : θ ∈ Icc a b) :
    φ θ = φ a * c θ + deriv φ a * s θ ∧
      deriv φ θ = φ a * deriv c θ + deriv φ a * deriv s θ := by
  rcases eq_or_lt_of_le (hθ.1.trans hθ.2) with rfl | hab
  · obtain rfl : θ = a := le_antisymm hθ.2 hθ.1
    simp [hc0, hc1, hs0, hs1]
  have e1 := wronskian_eq_of_forall_mem_Ioo hab hc hs (fun t _ ↦ hcq t) (fun t _ ↦ hsq t) hθ
  have e2 := wronskian_eq_of_forall_mem_Ioo hab hφ hs hφq (fun t _ ↦ hsq t) hθ
  have e3 := wronskian_eq_of_forall_mem_Ioo hab hφ hc hφq (fun t _ ↦ hcq t) hθ
  rw [hc0, hc1, hs0, hs1] at e1
  rw [hs0, hs1] at e2
  rw [hc0, hc1] at e3
  constructor
  · linear_combination (-φ θ) * e1 + c θ * e2 - s θ * e3
  · linear_combination (-deriv φ θ) * e1 + deriv c θ * e2 - deriv s θ * e3

section Nonzero

variable {lam : ℂ} (hlam : lam ≠ 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
  (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ + lam ^ 2 * φ θ = 0)
include hlam hφ h

/-- The two identities of the general solution for `λ ≠ 0`, proved together. -/
private lemma eq_and_deriv_eq_cos_add_sin {θ : ℝ} (hθ : θ ∈ Icc a b) :
    φ θ = φ a * Complex.cos (lam * (θ - a)) + deriv φ a / lam * Complex.sin (lam * (θ - a)) ∧
      deriv φ θ = deriv φ a * Complex.cos (lam * (θ - a)) -
        lam * φ a * Complex.sin (lam * (θ - a)) := by
  set c : ℝ → ℂ := fun t ↦ Complex.cos (lam * (t - a))
  set s : ℝ → ℂ := fun t ↦ Complex.sin (lam * (t - a)) / lam
  have hdc (t : ℝ) : HasDerivAt c (-lam * Complex.sin (lam * (t - a))) t :=
    hasDerivAt_ccos_mul_sub lam a t
  have hds (t : ℝ) : HasDerivAt s (Complex.cos (lam * (t - a))) t := by
    convert (hasDerivAt_csin_mul_sub lam a t).div_const lam using 1
    field_simp
  have hc' : deriv c = fun t : ℝ ↦ -lam * Complex.sin (lam * (t - a)) :=
    funext fun t ↦ (hdc t).deriv
  have hs' : deriv s = c := funext fun t ↦ (hds t).deriv
  have hc'' (t : ℝ) : deriv (deriv c) t = -lam ^ 2 * c t := by
    rw [hc', ((hasDerivAt_csin_mul_sub lam a t).const_mul (-lam)).deriv]
    ring
  have hs'' (t : ℝ) : deriv (deriv s) t = -lam ^ 2 * s t := by
    rw [hs', hc']
    simp only [s]
    field_simp
  obtain ⟨h1, h2⟩ := eq_and_deriv_eq_of_fundamental_pair (c := c) (s := s)
    (contDiff_ccos_mul_sub lam a) ((contDiff_csin_mul_sub lam a).div_const lam) hφ hc'' hs''
    (fun t ht ↦ by linear_combination h t ht) (by simp [c]) (by simp [hc'])
    (by simp [s]) (by simp [hs', c]) hθ
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · simp only [c, s]
    ring
  · rw [hc', hs']
    simp only [c]
    ring

/-- **The general solution of `φ'' + λ² φ = 0`, `λ ≠ 0`.** A `C²` solution `φ` on `(a, b)` is
`φ θ = φ a cos (λ (θ - a)) + (φ' a / λ) sin (λ (θ - a))` on `[a, b]`. -/
theorem eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero :
    EqOn φ (fun θ ↦ φ a * Complex.cos (lam * (θ - a)) +
      deriv φ a / lam * Complex.sin (lam * (θ - a))) (Icc a b) :=
  fun _ hθ ↦ (eq_and_deriv_eq_cos_add_sin hlam hφ h hθ).1

/-- **The derivative of the general solution of `φ'' + λ² φ = 0`, `λ ≠ 0`.** A `C²` solution `φ`
on `(a, b)` has `φ' θ = φ' a cos (λ (θ - a)) - λ φ a sin (λ (θ - a))` on `[a, b]`. -/
theorem eqOn_deriv_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero :
    EqOn (deriv φ) (fun θ ↦ deriv φ a * Complex.cos (lam * (θ - a)) -
      lam * φ a * Complex.sin (lam * (θ - a))) (Icc a b) :=
  fun _ hθ ↦ (eq_and_deriv_eq_cos_add_sin hlam hφ h hθ).2

end Nonzero

section Zero

variable {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (h : ∀ θ ∈ Ioo a b, deriv (deriv φ) θ = 0)
include hφ h

/-- The two identities of the general solution for `λ = 0`, proved together. -/
private lemma eq_and_deriv_eq_add_mul {θ : ℝ} (hθ : θ ∈ Icc a b) :
    φ θ = φ a + deriv φ a * (θ - a) ∧ deriv φ θ = deriv φ a := by
  have hds (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - a) 1 t :=
    (hasDerivAt_id t).ofReal_comp.sub_const (a : ℂ)
  have hs' : deriv (fun t : ℝ ↦ (t : ℂ) - a) = fun _ ↦ 1 := funext fun t ↦ (hds t).deriv
  obtain ⟨h1, h2⟩ := eq_and_deriv_eq_of_fundamental_pair (q := 0) (c := fun _ ↦ 1)
    (s := fun t : ℝ ↦ (t : ℂ) - a) contDiff_const
    (Complex.ofRealCLM.contDiff.sub contDiff_const) hφ (by simp) (by simp [hs'])
    (fun t ht ↦ by simpa using h t ht) rfl (by simp) (by simp) (by simp [hs']) hθ
  exact ⟨h1.trans (by ring), h2.trans (by simp [hs'])⟩

/-- **The general solution of `φ'' = 0`.** A `C²` solution `φ` on `(a, b)` is the affine function
`φ a + φ' a (θ - a)` on `[a, b]`. This is the case `λ = 0` of
`TauCeti.eqOn_cos_add_sin_of_deriv_deriv_add_sq_mul_eq_zero`. -/
theorem eqOn_add_mul_of_deriv_deriv_eq_zero :
    EqOn φ (fun θ ↦ φ a + deriv φ a * (θ - a)) (Icc a b) :=
  fun _ hθ ↦ (eq_and_deriv_eq_add_mul hφ h hθ).1

/-- **The derivative of the general solution of `φ'' = 0`.** A `C²` solution `φ` on `(a, b)` has
constant derivative `φ' a` on `[a, b]`. -/
theorem eqOn_deriv_of_deriv_deriv_eq_zero : EqOn (deriv φ) (fun _ ↦ deriv φ a) (Icc a b) :=
  fun _ hθ ↦ (eq_and_deriv_eq_add_mul hφ h hθ).2

end Zero

end TauCeti
