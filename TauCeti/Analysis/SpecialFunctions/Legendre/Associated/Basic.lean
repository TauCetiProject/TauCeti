/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Values
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Ferrers functions and the associated Legendre functions

This file defines the principal solutions of the associated Legendre equation for complex degree
`ν`, order `μ` and argument `z`, from Olver's regularized hypergeometric function
`𝐅 = Complex.regularizedGaussHypergeometric`:

* the Ferrers functions `ferrersP ν μ z` and `ferrersQ ν μ z`, which are holomorphic on the doubly
  cut plane `{z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} = ℂ \ ((-∞, -1] ∪ [1, ∞))`;
* the associated Legendre functions `P^μ_ν(z)` and `Q^μ_ν(z)` and Olver's `𝑸^μ_ν(z)`, which are
  holomorphic on the cut plane `{z | z - 1 ∈ slitPlane} = ℂ \ (-∞, 1]`.

All powers are principal, reciprocals of `Γ` vanish at its poles, and `(z² - 1)^{μ/2}` is written as
`(z - 1)^{μ/2} (z + 1)^{μ/2}`, which unlike the principal power of `z² - 1` is continuous across the
imaginary axis. `ferrersQ ν μ` is defined by its even and odd parts (DLMF 14.3.12) rather than by
the quotient by `sin (μ π)` (DLMF 14.3.2), which is `0 / 0` at integers `μ`. The functions
`ferrersQ ν μ` and `Q^μ_ν` are undefined for `ν + μ ∈ {-1, -2, …}`; their values there are junk. So
are the values of all five functions off their domains.

It is proved that the functions are jointly holomorphic in `(ν, μ, z)`, hence holomorphic in the
argument and, for `ferrersP`, `P` and `𝑸`, entire in the degree and in the order. The functions
`ferrersP`, `ferrersQ`, `P` and `𝑸` commute with complex conjugation and are therefore real for
real degree, order and argument in their domains. The factor `e^{μπi}` prevents both conclusions
in general for `Q^μ_ν`. `ferrersP` and `P` are symmetric under `ν ↦ -ν - 1`. The definitions are
checked against the Legendre polynomials and against elementary values of `ferrersQ` and `𝑸`.

## Main definitions

* `Complex.ferrersP`, `Complex.ferrersQ`: the Ferrers functions (DLMF 14.3.1, 14.3.12), and
  `Complex.ferrersW₁`, `Complex.ferrersW₂`, the even and odd functions in `ferrersQ` (DLMF 14.3.13,
  14.3.14).
* `Complex.associatedLegendreP`, `Complex.associatedLegendreQ`, `Complex.olverLegendreQ`: the
  associated Legendre functions (DLMF 14.3.6, 14.3.7, 14.3.10).

## Main results

* `AnalyticAt.ferrersP`, `AnalyticAt.ferrersQ`, `AnalyticAt.associatedLegendreP`,
  `AnalyticAt.olverLegendreQ`, `AnalyticAt.associatedLegendreQ`: joint holomorphy in the degree, the
  order and the argument.
* `Complex.ferrersP_conj`, `Complex.ferrersQ_conj`, `Complex.associatedLegendreP_conj`,
  `Complex.olverLegendreQ_conj`: conjugation.
* `Complex.ferrersP_neg_sub_one`, `Complex.associatedLegendreP_neg_sub_one`: the symmetry in the
  degree (DLMF 14.9.5, 14.9.11).
* `Complex.ferrersP_nat_eq_shiftedLegendre`, `Complex.associatedLegendreP_nat_eq_shiftedLegendre`:
  the Legendre polynomials (DLMF 14.7.1).
* `Complex.ferrersQ_zero_zero`, `Complex.olverLegendreQ_zero_one`: the values `ferrersQ 0 0` and
  `𝑸^1_0` (DLMF 14.5.7, 14.6.5).

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, §12.2, pp. 169–171, and §15.1–15.2,
  pp. 185–187.
* N. N. Lebedev, *Special Functions and Their Applications*, §7.3 and §7.12.
* NIST *Digital Library of Mathematical Functions*, §14.3 and §14.21,
  <https://dlmf.nist.gov/14.3>, <https://dlmf.nist.gov/14.21>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Legendre/Basic/Functions.lean`, `DLMF/Legendre/Basic/Associated.lean`,
`DLMF/Legendre/Basic/Properties.lean` and `DLMF/Legendre/FirstKindProperties.lean`.
-/

public section

open Set Filter
open scoped Topology Real ComplexConjugate

namespace Complex

/-! ### Definitions -/

/-- The **Ferrers function of the first kind** `ferrersP ν μ z` (DLMF 14.3.1), for `1 - z` and
`1 + z` in the slit plane; in particular on `(-1, 1)`. -/
noncomputable def ferrersP (ν μ z : ℂ) : ℂ :=
  ((1 + z) / (1 - z)) ^ (μ / 2) *
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)

/-- The even function `w₁(ν, μ, z)` in the definition of `ferrersQ ν μ z` (DLMF 14.3.13). -/
noncomputable def ferrersW₁ (ν μ z : ℂ) : ℂ :=
  2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) * (Gamma (ν / 2 - μ / 2 + 1))⁻¹ * (1 - z ^ 2) ^ (-μ / 2) *
    regularizedGaussHypergeometric (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (z ^ 2)

/-- The odd function `w₂(ν, μ, z)` in the definition of `ferrersQ ν μ z` (DLMF 14.3.14). -/
noncomputable def ferrersW₂ (ν μ z : ℂ) : ℂ :=
  2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * z *
    (1 - z ^ 2) ^ (-μ / 2) *
      regularizedGaussHypergeometric (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2) (z ^ 2)

/-- The **Ferrers function of the second kind** `ferrersQ ν μ z`, by its even and odd parts
(DLMF 14.3.12), for `1 - z` and `1 + z` in the slit plane. For `ν + μ ∈ {-1, -2, …}` the function
is undefined and the value is junk. -/
noncomputable def ferrersQ (ν μ z : ℂ) : ℂ :=
  -(π / 2) * sin ((ν + μ) * π / 2) * ferrersW₁ ν μ z +
    (π / 2) * cos ((ν + μ) * π / 2) * ferrersW₂ ν μ z

/-- The **associated Legendre function of the first kind** `P^μ_ν(z)` (DLMF 14.3.6), for `z - 1` in
the slit plane; in particular on `(1, ∞)`. -/
noncomputable def associatedLegendreP (ν μ z : ℂ) : ℂ :=
  ((z + 1) / (z - 1)) ^ (μ / 2) *
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2)

/-- **Olver's associated Legendre function** `𝑸^μ_ν(z)` (DLMF 14.3.7 with 14.3.10), for `z - 1` in
the slit plane, with `(z² - 1)^{μ/2}` written as `(z - 1)^{μ/2} (z + 1)^{μ/2}`. -/
noncomputable def olverLegendreQ (ν μ z : ℂ) : ℂ :=
  (Real.sqrt π : ℂ) * (z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) * (2 ^ (ν + 1) * z ^ (ν + μ + 1))⁻¹ *
    regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1) (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2)
      ((z ^ 2)⁻¹)

/-- The **associated Legendre function of the second kind**
`Q^μ_ν(z) = e^{μπi} Γ(ν + μ + 1) 𝑸^μ_ν(z)` (DLMF 14.3.10), for `z - 1` in the slit plane. For
`ν + μ ∈ {-1, -2, …}` the function is undefined and the value is the junk value `0`. -/
noncomputable def associatedLegendreQ (ν μ z : ℂ) : ℂ :=
  exp (μ * π * I) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z

/-- The defining formula of `ferrersP ν μ z`. -/
theorem ferrersP_def (ν μ z : ℂ) : ferrersP ν μ z = ((1 + z) / (1 - z)) ^ (μ / 2) *
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := (rfl)

/-- The defining formula of `w₁(ν, μ, z)`. -/
theorem ferrersW₁_def (ν μ z : ℂ) : ferrersW₁ ν μ z =
    2 ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) * (Gamma (ν / 2 - μ / 2 + 1))⁻¹ *
      (1 - z ^ 2) ^ (-μ / 2) *
        regularizedGaussHypergeometric (-ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1 / 2) (1 / 2) (z ^ 2) :=
  (rfl)

/-- The defining formula of `w₂(ν, μ, z)`. -/
theorem ferrersW₂_def (ν μ z : ℂ) : ferrersW₂ ν μ z =
    2 ^ μ * Gamma (ν / 2 + μ / 2 + 1) * (Gamma (ν / 2 - μ / 2 + 1 / 2))⁻¹ * z *
      (1 - z ^ 2) ^ (-μ / 2) *
        regularizedGaussHypergeometric (1 / 2 - ν / 2 - μ / 2) (ν / 2 - μ / 2 + 1) (3 / 2)
          (z ^ 2) := (rfl)

/-- The defining formula of `ferrersQ ν μ z`. -/
theorem ferrersQ_def (ν μ z : ℂ) : ferrersQ ν μ z =
    -(π / 2) * sin ((ν + μ) * π / 2) * ferrersW₁ ν μ z +
      (π / 2) * cos ((ν + μ) * π / 2) * ferrersW₂ ν μ z := (rfl)

/-- The defining formula of `P^μ_ν(z)`. -/
theorem associatedLegendreP_def (ν μ z : ℂ) : associatedLegendreP ν μ z =
    ((z + 1) / (z - 1)) ^ (μ / 2) *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) ((1 - z) / 2) := (rfl)

/-- The defining formula of `𝑸^μ_ν(z)`. -/
theorem olverLegendreQ_def (ν μ z : ℂ) : olverLegendreQ ν μ z =
    (Real.sqrt π : ℂ) * (z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2) *
      (2 ^ (ν + 1) * z ^ (ν + μ + 1))⁻¹ *
        regularizedGaussHypergeometric (ν / 2 + μ / 2 + 1) (ν / 2 + μ / 2 + 1 / 2) (ν + 3 / 2)
          ((z ^ 2)⁻¹) := (rfl)

/-- The defining formula of `Q^μ_ν(z)`. -/
theorem associatedLegendreQ_def (ν μ z : ℂ) : associatedLegendreQ ν μ z =
    exp (μ * π * I) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z := (rfl)

/-- The first component of the Ferrers formula is even in the argument. -/
@[simp] theorem ferrersW₁_neg (ν μ z : ℂ) : ferrersW₁ ν μ (-z) = ferrersW₁ ν μ z := by
  simp only [ferrersW₁_def, neg_sq]

/-- The second component of the Ferrers formula is odd in the argument. -/
@[simp] theorem ferrersW₂_neg (ν μ z : ℂ) : ferrersW₂ ν μ (-z) = -ferrersW₂ ν μ z := by
  simp only [ferrersW₂_def, neg_sq, mul_neg, neg_mul]

/-! ### Joint holomorphy -/

section Joint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {d m f : E → ℂ} {x : E}

/-- `ferrersP (d(y)) (m(y)) (f(y))` is holomorphic in `y` for holomorphic `d`, `m` and `f` with
values of `f` in the doubly cut plane. -/
theorem _root_.AnalyticAt.ferrersP (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h₁ : 1 - f x ∈ slitPlane) (h₂ : 1 + f x ∈ slitPlane) :
    AnalyticAt ℂ (fun y => Complex.ferrersP (d y) (m y) (f y)) x := by
  simp only [ferrersP_def]
  refine AnalyticAt.mul (AnalyticAt.cpow (AnalyticAt.div (by fun_prop) (by fun_prop)
    (slitPlane_ne_zero h₁)) (by fun_prop) (one_add_div_one_sub_mem_slitPlane_iff.2 ⟨h₁, h₂⟩)) ?_
  exact (analyticAt_regularizedGaussHypergeometric
    (x := (d x + 1, -d x, 1 - m x, (1 - f x) / 2))
    (one_sub_one_sub_div_two_mem_slitPlane_iff.2 h₂)).comp
    (f := fun y => (d y + 1, -d y, 1 - m y, (1 - f y) / 2)) (by fun_prop)

/-- `P^{m(y)}_{d(y)}(f(y))` is holomorphic in `y` for holomorphic `d`, `m` and `f` with values of
`f` in the cut plane. -/
theorem _root_.AnalyticAt.associatedLegendreP (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h : f x - 1 ∈ slitPlane) :
    AnalyticAt ℂ (fun y => Complex.associatedLegendreP (d y) (m y) (f y)) x := by
  simp only [associatedLegendreP_def]
  refine AnalyticAt.mul (AnalyticAt.cpow (AnalyticAt.div (by fun_prop) (by fun_prop)
    (slitPlane_ne_zero h)) (by fun_prop) (add_one_div_sub_one_mem_slitPlane h)) ?_
  exact (analyticAt_regularizedGaussHypergeometric
    (x := (d x + 1, -d x, 1 - m x, (1 - f x) / 2))
    (one_sub_one_sub_div_two_mem_slitPlane h)).comp
    (f := fun y => (d y + 1, -d y, 1 - m y, (1 - f y) / 2)) (by fun_prop)

/-- `𝑸^{m(y)}_{d(y)}(f(y))` is holomorphic in `y` for holomorphic `d`, `m` and `f` with values of
`f` in the cut plane. -/
theorem _root_.AnalyticAt.olverLegendreQ (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h : f x - 1 ∈ slitPlane) :
    AnalyticAt ℂ (fun y => Complex.olverLegendreQ (d y) (m y) (f y)) x := by
  have hz := mem_slitPlane_of_sub_one_mem_slitPlane h
  have hz₀ := slitPlane_ne_zero hz
  have hi : AnalyticAt ℂ (fun y => (f y ^ 2)⁻¹) x := (hf.pow 2).inv (pow_ne_zero 2 hz₀)
  simp only [olverLegendreQ_def]
  refine AnalyticAt.mul (AnalyticAt.mul (AnalyticAt.mul (AnalyticAt.mul analyticAt_const
    (AnalyticAt.cpow (by fun_prop) (by fun_prop) h)) (AnalyticAt.cpow (by fun_prop) (by fun_prop)
      (add_one_mem_slitPlane_of_sub_one_mem_slitPlane h))) (AnalyticAt.inv (AnalyticAt.mul
        (AnalyticAt.cpow analyticAt_const (by fun_prop) (by simp))
        (AnalyticAt.cpow (by fun_prop) (by fun_prop) hz)) ?_)) ?_
  · simp [cpow_eq_zero_iff, hz₀]
  · exact (analyticAt_regularizedGaussHypergeometric
      (x := (d x / 2 + m x / 2 + 1, d x / 2 + m x / 2 + 1 / 2, d x + 3 / 2, (f x ^ 2)⁻¹))
      (one_sub_inv_sq_mem_slitPlane h)).comp
      (f := fun y => (d y / 2 + m y / 2 + 1, d y / 2 + m y / 2 + 1 / 2, d y + 3 / 2, (f y ^ 2)⁻¹))
      (by fun_prop)

/-- `Q^{m(y)}_{d(y)}(f(y))` is holomorphic in `y` for holomorphic `d`, `m` and `f` with values of
`f` in the cut plane, away from `d + m ∈ {-1, -2, …}`. -/
theorem _root_.AnalyticAt.associatedLegendreQ (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h : f x - 1 ∈ slitPlane) (hx : ∀ n : ℕ, d x + m x + 1 ≠ -n) :
    AnalyticAt ℂ (fun y => Complex.associatedLegendreQ (d y) (m y) (f y)) x := by
  simp only [associatedLegendreQ_def]
  exact (AnalyticAt.mul (by fun_prop) ((analyticAt_Gamma hx).comp
    (f := fun y => d y + m y + 1) (by fun_prop))).mul (hd.olverLegendreQ hm hf h)

/-- The common form of `w₁` and `w₂`: a product of functions `G`, `(Γ(H))⁻¹` and `g`, a power of
`1 - z²` and a value of `𝐅` at `z²` is holomorphic where the factors are. -/
private theorem analyticAt_ferrersW_aux {G H A B g : E → ℂ} (c : ℂ) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h₁ : 1 - f x ∈ slitPlane) (h₂ : 1 + f x ∈ slitPlane)
    (hG : AnalyticAt ℂ G x) (hH : AnalyticAt ℂ H x) (hA : AnalyticAt ℂ A x)
    (hB : AnalyticAt ℂ B x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => 2 ^ m y * G y * (Gamma (H y))⁻¹ * g y *
      (1 - f y ^ 2) ^ (-m y / 2) *
        regularizedGaussHypergeometric (A y) (B y) c (f y ^ 2)) x := by
  have hz := one_sub_sq_mem_slitPlane_iff.2 ⟨h₁, h₂⟩
  refine AnalyticAt.mul (AnalyticAt.mul (AnalyticAt.mul (AnalyticAt.mul (AnalyticAt.mul
    (AnalyticAt.cpow analyticAt_const hm (by simp)) hG)
    ((differentiable_one_div_Gamma.analyticAt _).comp hH)) hg)
    (AnalyticAt.cpow (by fun_prop) (by fun_prop) hz)) ?_
  exact (analyticAt_regularizedGaussHypergeometric (x := (A x, B x, c, f x ^ 2)) hz).comp
    (f := fun y => (A y, B y, c, f y ^ 2)) (by fun_prop)

/-- The Ferrers component `w₁` is holomorphic on the doubly cut plane wherever its
numerator Gamma factor is holomorphic. -/
theorem _root_.AnalyticAt.ferrersW₁ (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h₁ : 1 - f x ∈ slitPlane) (h₂ : 1 + f x ∈ slitPlane)
    (hΓ : AnalyticAt ℂ (fun y => Gamma (d y / 2 + m y / 2 + 1 / 2)) x) :
    AnalyticAt ℂ (fun y => Complex.ferrersW₁ (d y) (m y) (f y)) x := by
  have hW₁ := analyticAt_ferrersW_aux (1 / 2) hm hf h₁ h₂ hΓ
    (H := fun y => d y / 2 - m y / 2 + 1) (A := fun y => -d y / 2 - m y / 2)
    (B := fun y => d y / 2 - m y / 2 + 1 / 2) (g := fun _ => 1)
    (by fun_prop) (by fun_prop) (by fun_prop) analyticAt_const
  simpa only [ferrersW₁_def, mul_one] using hW₁

/-- The Ferrers component `w₂` is holomorphic on the doubly cut plane wherever its
numerator Gamma factor is holomorphic. -/
theorem _root_.AnalyticAt.ferrersW₂ (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h₁ : 1 - f x ∈ slitPlane) (h₂ : 1 + f x ∈ slitPlane)
    (hΓ : AnalyticAt ℂ (fun y => Gamma (d y / 2 + m y / 2 + 1)) x) :
    AnalyticAt ℂ (fun y => Complex.ferrersW₂ (d y) (m y) (f y)) x := by
  have hW₂ := analyticAt_ferrersW_aux (3 / 2) hm hf h₁ h₂ hΓ
    (H := fun y => d y / 2 - m y / 2 + 1 / 2) (A := fun y => 1 / 2 - d y / 2 - m y / 2)
    (B := fun y => d y / 2 - m y / 2 + 1) (by fun_prop) (by fun_prop) (by fun_prop) hf
  simpa only [ferrersW₂_def] using hW₂

/-- `ferrersQ (d(y)) (m(y)) (f(y))` is holomorphic in `y` where the two Gamma factors are. -/
private theorem analyticAt_ferrersQ_aux (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h₁ : 1 - f x ∈ slitPlane) (h₂ : 1 + f x ∈ slitPlane)
    (hΓ₁ : AnalyticAt ℂ (fun y => Gamma (d y / 2 + m y / 2 + 1 / 2)) x)
    (hΓ₂ : AnalyticAt ℂ (fun y => Gamma (d y / 2 + m y / 2 + 1)) x) :
    AnalyticAt ℂ (fun y => Complex.ferrersQ (d y) (m y) (f y)) x := by
  simp only [ferrersQ_def]
  have hW₁ := hd.ferrersW₁ hm hf h₁ h₂ hΓ₁
  have hW₂ := hd.ferrersW₂ hm hf h₁ h₂ hΓ₂
  have hs : AnalyticAt ℂ (fun y => sin ((d y + m y) * π / 2)) x :=
    (differentiable_sin.analyticAt _).comp (f := fun y => (d y + m y) * π / 2) (by fun_prop)
  have hc : AnalyticAt ℂ (fun y => cos ((d y + m y) * π / 2)) x :=
    (differentiable_cos.analyticAt _).comp (f := fun y => (d y + m y) * π / 2) (by fun_prop)
  exact ((analyticAt_const.mul hs).mul hW₁).add ((analyticAt_const.mul hc).mul hW₂)

/-- `ferrersQ (d(y)) (m(y)) (f(y))` is holomorphic in `y` for holomorphic `d`, `m` and `f` with
values of `f` in the doubly cut plane, away from `d + m ∈ {-1, -2, …}`. -/
theorem _root_.AnalyticAt.ferrersQ (hd : AnalyticAt ℂ d x) (hm : AnalyticAt ℂ m x)
    (hf : AnalyticAt ℂ f x) (h₁ : 1 - f x ∈ slitPlane) (h₂ : 1 + f x ∈ slitPlane)
    (hx : ∀ n : ℕ, d x + m x + 1 ≠ -n) :
    AnalyticAt ℂ (fun y => Complex.ferrersQ (d y) (m y) (f y)) x :=
  analyticAt_ferrersQ_aux hd hm hf h₁ h₂
    ((analyticAt_Gamma fun n h => hx (2 * n) (by push_cast; linear_combination 2 * h)).comp
      (f := fun y => d y / 2 + m y / 2 + 1 / 2) (by fun_prop))
    ((analyticAt_Gamma fun n h => hx (2 * n + 1) (by push_cast; linear_combination 2 * h)).comp
      (f := fun y => d y / 2 + m y / 2 + 1) (by fun_prop))

end Joint

/-! ### Holomorphy in each variable -/

section Holomorphy

variable {ν μ z : ℂ}

/-- `ferrersP ν μ z` is entire in the degree `ν`. -/
theorem differentiable_ferrersP_degree (μ : ℂ) (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) : Differentiable ℂ fun ν => ferrersP ν μ z := fun _ =>
  (analyticAt_id.ferrersP analyticAt_const analyticAt_const hz₁ hz₂).differentiableAt

/-- `ferrersP ν μ z` is entire in the order `μ`. -/
theorem differentiable_ferrersP_order (ν : ℂ) (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) : Differentiable ℂ fun μ => ferrersP ν μ z := fun _ =>
  (analyticAt_const.ferrersP analyticAt_id analyticAt_const hz₁ hz₂).differentiableAt

/-- `ferrersP ν μ` is holomorphic on the doubly cut plane. -/
theorem analyticOnNhd_ferrersP (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersP ν μ) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := fun _ hz =>
  analyticAt_const.ferrersP analyticAt_const analyticAt_id hz.1 hz.2

/-- `P^μ_ν(z)` is entire in the degree `ν`. -/
theorem differentiable_associatedLegendreP_degree (μ : ℂ) (hz : z - 1 ∈ slitPlane) :
    Differentiable ℂ fun ν => associatedLegendreP ν μ z := fun _ =>
  (analyticAt_id.associatedLegendreP analyticAt_const analyticAt_const hz).differentiableAt

/-- `P^μ_ν(z)` is entire in the order `μ`. -/
theorem differentiable_associatedLegendreP_order (ν : ℂ) (hz : z - 1 ∈ slitPlane) :
    Differentiable ℂ fun μ => associatedLegendreP ν μ z := fun _ =>
  (analyticAt_const.associatedLegendreP analyticAt_id analyticAt_const hz).differentiableAt

/-- `P^μ_ν` is holomorphic on the cut plane. -/
theorem analyticOnNhd_associatedLegendreP (ν μ : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreP ν μ) {z | z - 1 ∈ slitPlane} := fun _ hz =>
  analyticAt_const.associatedLegendreP analyticAt_const analyticAt_id hz

/-- `𝑸^μ_ν(z)` is entire in the degree `ν`. -/
theorem differentiable_olverLegendreQ_degree (μ : ℂ) (hz : z - 1 ∈ slitPlane) :
    Differentiable ℂ fun ν => olverLegendreQ ν μ z := fun _ =>
  (analyticAt_id.olverLegendreQ analyticAt_const analyticAt_const hz).differentiableAt

/-- `𝑸^μ_ν(z)` is entire in the order `μ`. -/
theorem differentiable_olverLegendreQ_order (ν : ℂ) (hz : z - 1 ∈ slitPlane) :
    Differentiable ℂ fun μ => olverLegendreQ ν μ z := fun _ =>
  (analyticAt_const.olverLegendreQ analyticAt_id analyticAt_const hz).differentiableAt

/-- `𝑸^μ_ν` is holomorphic on the cut plane. -/
theorem analyticOnNhd_olverLegendreQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (olverLegendreQ ν μ) {z | z - 1 ∈ slitPlane} := fun _ hz =>
  analyticAt_const.olverLegendreQ analyticAt_const analyticAt_id hz

/-- `ferrersQ ν μ z` is holomorphic in the degree where `ν + μ ∉ {-1, -2, …}`. -/
theorem differentiableAt_ferrersQ_degree (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane)
    (h : ∀ n : ℕ, ν + μ + 1 ≠ -n) : DifferentiableAt ℂ (fun ν => ferrersQ ν μ z) ν :=
  (analyticAt_id.ferrersQ analyticAt_const analyticAt_const hz₁ hz₂ h).differentiableAt

/-- `ferrersQ ν μ z` is holomorphic in the order where `ν + μ ∉ {-1, -2, …}`. -/
theorem differentiableAt_ferrersQ_order (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane)
    (h : ∀ n : ℕ, ν + μ + 1 ≠ -n) : DifferentiableAt ℂ (fun μ => ferrersQ ν μ z) μ :=
  (analyticAt_const.ferrersQ analyticAt_id analyticAt_const hz₁ hz₂ h).differentiableAt

/-- `ferrersQ ν μ` is holomorphic on the doubly cut plane. For `ν + μ ∈ {-1, -2, …}` this is a
statement on junk values. -/
theorem analyticOnNhd_ferrersQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (ferrersQ ν μ) {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := fun _ hz =>
  analyticAt_ferrersQ_aux analyticAt_const analyticAt_const analyticAt_id hz.1 hz.2
    analyticAt_const analyticAt_const

/-- `Q^μ_ν(z)` is holomorphic in the degree where `ν + μ ∉ {-1, -2, …}`. -/
theorem differentiableAt_associatedLegendreQ_degree (hz : z - 1 ∈ slitPlane)
    (h : ∀ n : ℕ, ν + μ + 1 ≠ -n) : DifferentiableAt ℂ (fun ν => associatedLegendreQ ν μ z) ν :=
  (analyticAt_id.associatedLegendreQ analyticAt_const analyticAt_const hz h).differentiableAt

/-- `Q^μ_ν(z)` is holomorphic in the order where `ν + μ ∉ {-1, -2, …}`. -/
theorem differentiableAt_associatedLegendreQ_order (hz : z - 1 ∈ slitPlane)
    (h : ∀ n : ℕ, ν + μ + 1 ≠ -n) : DifferentiableAt ℂ (fun μ => associatedLegendreQ ν μ z) μ :=
  (analyticAt_const.associatedLegendreQ analyticAt_id analyticAt_const hz h).differentiableAt

/-- `Q^μ_ν` is holomorphic on the cut plane, for every `ν` and `μ`: where `ν + μ ∈ {-1, -2, …}` it
is the junk value `0`. -/
theorem analyticOnNhd_associatedLegendreQ (ν μ : ℂ) :
    AnalyticOnNhd ℂ (associatedLegendreQ ν μ) {z | z - 1 ∈ slitPlane} := by
  have h : associatedLegendreQ ν μ =
      fun z => exp (μ * π * I) * Gamma (ν + μ + 1) * olverLegendreQ ν μ z :=
    funext (associatedLegendreQ_def ν μ)
  exact h ▸ fun z hz => analyticAt_const.mul (analyticOnNhd_olverLegendreQ ν μ z hz)

end Holomorphy

/-! ### Conjugation and reality -/

/-- **Conjugation** (DLMF §14.2(ii)): `ferrersP (conj ν) (conj μ) (conj z) = conj (ferrersP ν μ z)`.
-/
theorem ferrersP_conj (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) :
    ferrersP (conj ν) (conj μ) (conj z) = conj (ferrersP ν μ z) := by
  simp only [ferrersP_def, map_mul, ← regularizedGaussHypergeometric_conj,
    ← conj_cpow_conj (one_add_div_one_sub_mem_slitPlane_iff.2 ⟨hz₁, hz₂⟩), map_div₀, map_add,
    map_sub, map_neg, map_one, map_ofNat]

/-- **Conjugation** (DLMF §14.21(i)): `P^{conj μ}_{conj ν}(conj z) = conj P^μ_ν(z)`. -/
theorem associatedLegendreP_conj (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP (conj ν) (conj μ) (conj z) = conj (associatedLegendreP ν μ z) := by
  simp only [associatedLegendreP_def, map_mul, ← regularizedGaussHypergeometric_conj,
    ← conj_cpow_conj (add_one_div_sub_one_mem_slitPlane hz), map_div₀, map_add, map_sub, map_neg,
    map_one, map_ofNat]

/-- **Conjugation** (DLMF §14.21(i)): `𝑸^{conj μ}_{conj ν}(conj z) = conj 𝑸^μ_ν(z)`. -/
theorem olverLegendreQ_conj (ν μ : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    olverLegendreQ (conj ν) (conj μ) (conj z) = conj (olverLegendreQ ν μ z) := by
  simp only [olverLegendreQ_def, map_mul, ← regularizedGaussHypergeometric_conj, map_inv₀,
    ← conj_cpow_conj hz, ← conj_cpow_conj (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz),
    ← conj_cpow_conj (mem_slitPlane_of_sub_one_mem_slitPlane hz),
    ← conj_cpow_conj (w := 2) (by simp),
    map_div₀, map_add, map_sub, map_one, map_ofNat, map_pow, conj_ofReal]

/-- **Conjugation** (DLMF §14.2(ii)): `ferrersQ (conj ν) (conj μ) (conj z) = conj (ferrersQ ν μ z)`.
-/
theorem ferrersQ_conj (ν μ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) :
    ferrersQ (conj ν) (conj μ) (conj z) = conj (ferrersQ ν μ z) := by
  simp only [ferrersQ_def, ferrersW₁_def, ferrersW₂_def, map_mul, map_add, map_neg, map_inv₀,
    ← regularizedGaussHypergeometric_conj, ← conj_cpow_conj (one_sub_sq_mem_slitPlane_iff.2
      ⟨hz₁, hz₂⟩), ← conj_cpow_conj (w := 2) (by simp), ← Gamma_conj, ← sin_conj,
    ← cos_conj, map_div₀, map_sub, map_one, map_ofNat, map_pow, conj_ofReal]

/-- `ferrersP ν μ x` is real for real `ν`, `μ` and `-1 < x < 1`. -/
theorem im_ferrersP_ofReal (ν μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) : (ferrersP ν μ x).im = 0 := by
  rw [← conj_eq_iff_im, ← ferrersP_conj _ _ (one_sub_ofReal_mem_slitPlane hx.2)
    (one_add_ofReal_mem_slitPlane hx.1)]
  simp only [conj_ofReal]

/-- `ferrersQ ν μ x` is real for real `ν`, `μ` and `-1 < x < 1`. -/
theorem im_ferrersQ_ofReal (ν μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) : (ferrersQ ν μ x).im = 0 := by
  rw [← conj_eq_iff_im, ← ferrersQ_conj _ _ (one_sub_ofReal_mem_slitPlane hx.2)
    (one_add_ofReal_mem_slitPlane hx.1)]
  simp only [conj_ofReal]

/-- `P^μ_ν(x)` is real for real `ν`, `μ` and `x > 1`. -/
theorem im_associatedLegendreP_ofReal (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    (associatedLegendreP ν μ x).im = 0 := by
  rw [← conj_eq_iff_im, ← associatedLegendreP_conj _ _ (ofReal_sub_one_mem_slitPlane hx)]
  simp only [conj_ofReal]

/-- `𝑸^μ_ν(x)` is real for real `ν`, `μ` and `x > 1`. -/
theorem im_olverLegendreQ_ofReal (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    (olverLegendreQ ν μ x).im = 0 := by
  rw [← conj_eq_iff_im, ← olverLegendreQ_conj _ _ (ofReal_sub_one_mem_slitPlane hx)]
  simp only [conj_ofReal]

/-! ### Symmetry in the degree -/

/-- **Symmetry in the degree** (DLMF 14.9.5): `ferrersP (-ν - 1) μ z = ferrersP ν μ z`. -/
theorem ferrersP_neg_sub_one (ν μ z : ℂ) : ferrersP (-ν - 1) μ z = ferrersP ν μ z := by
  rw [ferrersP_def, ferrersP_def, regularizedGaussHypergeometric_comm]
  congr 2 <;> ring

/-- **Symmetry in the degree** (DLMF 14.9.11): `P^μ_{-ν-1}(z) = P^μ_ν(z)`. -/
theorem associatedLegendreP_neg_sub_one (ν μ z : ℂ) :
    associatedLegendreP (-ν - 1) μ z = associatedLegendreP ν μ z := by
  rw [associatedLegendreP_def, associatedLegendreP_def, regularizedGaussHypergeometric_comm]
  congr 2 <;> ring

/-- The conical function `ferrersP (-1/2 + i τ) μ x` is real for real `μ`, `τ` and `-1 < x < 1`. -/
theorem im_ferrersP_neg_half_add_mul_I (τ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    (ferrersP (-1 / 2 + τ * I) μ x).im = 0 := by
  rw [← conj_eq_iff_im, ← ferrersP_conj _ _ (one_sub_ofReal_mem_slitPlane hx.2)
    (one_add_ofReal_mem_slitPlane hx.1), ← ferrersP_neg_sub_one]
  simp only [map_add, map_div₀, map_neg, map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
  ring_nf

/-! ### Elementary cases -/

/-- `ferrersP n 0 = P_n`, the Legendre polynomial, for `1 + z` in the slit plane (DLMF 14.7.1); here
`P_n(z)` is the shifted Legendre polynomial at `(1 - z) / 2`. -/
theorem ferrersP_nat_eq_shiftedLegendre (n : ℕ) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    ferrersP n 0 z =
      ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  rw [ferrersP_def, zero_div, cpow_zero, one_mul, sub_zero,
    regularizedGaussHypergeometric_natCast_add_one_neg_natCast n
      (one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz)]

/-- `P^0_n = P_n`, the Legendre polynomial, for `1 + z` in the slit plane (DLMF 14.7.1). -/
theorem associatedLegendreP_nat_eq_shiftedLegendre (n : ℕ) {z : ℂ} (hz : 1 + z ∈ slitPlane) :
    associatedLegendreP n 0 z =
      ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  rw [← ferrersP_nat_eq_shiftedLegendre n hz, associatedLegendreP_def, ferrersP_def, zero_div,
    cpow_zero, cpow_zero]

/-- `ferrersQ 0 0 z = log ((1 + z) / (1 - z)) / 2` on the doubly cut plane (DLMF 14.5.7). -/
theorem ferrersQ_zero_zero {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) :
    ferrersQ 0 0 z = log ((1 + z) / (1 - z)) / 2 := by
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => log ((1 + w) / (1 - w)) / 2)
      {w | 1 - w ∈ slitPlane ∧ 1 + w ∈ slitPlane} := fun w hw =>
    ((AnalyticAt.div (by fun_prop) (by fun_prop) (slitPlane_ne_zero hw.1)).clog
      (one_add_div_one_sub_mem_slitPlane_iff.2 hw)).div_const
  refine (analyticOnNhd_ferrersQ 0 0).eqOn_of_preconnected_of_eventuallyEq hg
      isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane.isPreconnected
      (z₀ := 0) (by simp) ?_ ⟨hz₁, hz₂⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  have hw' := mem_ball_zero_iff.1 hw
  have hsq : ‖w ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw' two_ne_zero
  have hF := gaussHypergeometric_eq_ordinaryHypergeometric (1 / 2) 1 (c := 3 / 2)
    (ne_neg_natCast_of_re_pos (by norm_num)) hsq
  have hlog := two_mul_mul_ordinaryHypergeometric_one_half_one_three_halves_sq hw'
  have hΓ : Gamma (1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : Gamma (1 / 2) ^ 2 = π := by
    rw [Gamma_one_half_eq, ← cpow_nat_mul]
    norm_num
  rw [gaussHypergeometric_def, Gamma_three_halves_eq_Gamma_one_half_div_two] at hF
  rw [← hlog, ← hF, ferrersQ_def, ferrersW₂_def, ← hπ]
  simp only [add_zero, zero_div, zero_mul, sin_zero, mul_zero, cos_zero, cpow_zero, zero_add,
    Gamma_one, neg_zero, sub_zero, one_mul, mul_one]
  field_simp

/-- `𝑸^1_0(z) = ((z - 1)^{1/2} (z + 1)^{1/2})⁻¹` on the cut plane (DLMF 14.6.5). -/
theorem olverLegendreQ_zero_one {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    olverLegendreQ 0 1 z = ((z - 1) ^ (1 / 2 : ℂ) * (z + 1) ^ (1 / 2 : ℂ))⁻¹ := by
  have hz₀ := slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hz₁ := slitPlane_ne_zero hz
  have hz₂ := slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hA₀ : (z - 1) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hz₁]
  have hB₀ : (z + 1) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hz₂]
  have hF : 1 - (z ^ 2)⁻¹ =
      ((z - 1) ^ (1 / 2 : ℂ) * (z + 1) ^ (1 / 2 : ℂ)) ^ 2 * (z ^ 2)⁻¹ := by
    rw [mul_pow, one_div, ← Nat.cast_ofNat (R := ℂ) (n := 2),
      cpow_nat_inv_pow _ two_ne_zero, cpow_nat_inv_pow _ two_ne_zero]
    field_simp
    ring
  simp only [olverLegendreQ_def, zero_div, zero_add]
  rw [show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num, show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num,
    regularizedGaussHypergeometric_comm,
    regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma _ _
      (one_sub_inv_sq_mem_slitPlane hz), Gamma_three_halves, cpow_neg_one, cpow_one,
    one_add_one_eq_two, cpow_ofNat, hF]
  field_simp

end Complex
