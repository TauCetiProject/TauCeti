/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
import TauCeti.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Appell.Derivative
import TauCeti.Analysis.SpecialFunctions.Gamma.Recurrence

/-!
# Partial derivatives of the principal branch of Appell's `F₁`

For `(x, y) ∈ Complex.appellDomain1`, both first partial derivatives of
`Complex.regularizedAppellF1` are multiples of the same function with shifted parameters.
The regularized formulas hold for all complex parameters, even at the poles of `Γ(c)`.
Iterating these identities gives the second derivatives in the differential system of `F₁`.
Multiplication by `Γ(c)` gives the classical formulas for `Complex.appellF1` away from the
poles. At a pole, Lean assigns `Γ(c)` the value zero and both sides vanish, using division
by zero at `c = 0`.

## Main results

* `Complex.hasDerivAt_regularizedAppellF1_left` gives the derivative in `x` with factor
  `a * b` and raises `a`, `b` and `c` by one.
* `Complex.hasDerivAt_regularizedAppellF1_right` gives the derivative in `y` with factor
  `a * b'` and raises `a`, `b'` and `c` by one.
* `Complex.hasDerivAt_appellF1_left` and `Complex.hasDerivAt_appellF1_right` give the same
  shifts for `Complex.appellF1` with factors `a * b / c` and `a * b' / c`, respectively.
* `Complex.deriv_regularizedAppellF1_left`, `Complex.deriv_regularizedAppellF1_right`,
  `Complex.deriv_appellF1_left` and `Complex.deriv_appellF1_right` give the corresponding
  equalities for `deriv` on the principal domain.

The regularized formulas extend `Complex.hasDerivAt_regularizedAppellF1Series_left` and
`Complex.hasDerivAt_regularizedAppellF1Series_right` from the bidisc to the principal domain
by uniqueness of analytic continuation (`Complex.IsAppellContinuation.eqOn_appellDomain1`).

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, in *Encyclopedia of Special
  Functions: The Askey–Bateman Project*, Vol. II, Cambridge University Press, 2020,
  Theorem 3.8.2, p. 92, specialized to the two coordinate directions and regularized.
-/

public section

namespace Complex

open TauCeti

-- Continue a directional derivative identity from the simplex. There the series inherits
-- differentiability from the principal branch, so the coordinate slice lemmas apply to both.
private theorem eqOn_fderiv_regularizedAppellF1_apply (a b b' c k d d' : ℂ) (v : ℂ × ℂ)
    (hs : ∀ {x y : ℂ}, (x, y) ∈ appellSimplex →
      DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ regularizedAppellF1Series a b b' c p.1 p.2) (x, y) →
      fderiv ℂ (fun p : ℂ × ℂ ↦ regularizedAppellF1Series a b b' c p.1 p.2) (x, y) v =
        k * regularizedAppellF1Series (a + 1) d d' (c + 1) x y) :
    Set.EqOn (fun z ↦ fderiv ℂ (fun p : ℂ × ℂ ↦ regularizedAppellF1 a b b' c p.1 p.2) z v)
      (fun z ↦ k * regularizedAppellF1 (a + 1) d d' (c + 1) z.1 z.2) appellDomain1 := by
  have hf := isAppellContinuation_regularizedAppellF1 a b b' c
  have hg := isAppellContinuation_regularizedAppellF1 (a + 1) d d' (c + 1)
  refine IsAppellContinuation.eqOn_appellDomain1
    (s := fun p ↦ k * regularizedAppellF1Series (a + 1) d d' (c + 1) p.1 p.2)
    ⟨fun z hz ↦ (hf.analyticOnNhd z hz).fderiv_apply analyticAt_const, ?_⟩
    ⟨analyticOnNhd_const.mul hg.analyticOnNhd, hg.eqOn_appellSimplex.comp_left⟩
  rintro ⟨x, y⟩ hxy
  have he := hf.eqOn_appellSimplex.eventuallyEq_of_mem (isOpen_appellSimplex.mem_nhds hxy)
  have hd := (hf.analyticOnNhd (x, y) (appellSimplex_subset_appellDomain1 hxy)).differentiableAt
  exact (congrArg (· v) (he.fderiv_eq (𝕜 := ℂ))).trans
    (hs hxy (hd.congr_of_eventuallyEq he.symm))

/-- On the principal domain, the derivative of regularized `𝐅₁` in `x` is `a * b` times
`𝐅₁` with `a`, `b` and `c` raised by one, for all complex parameters. -/
theorem hasDerivAt_regularizedAppellF1_left (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun u ↦ regularizedAppellF1 a b b' c u y)
      (a * b * regularizedAppellF1 (a + 1) (b + 1) b' (c + 1) x y) x := by
  have hf := (isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd (x, y) h
  refine (hasDerivAt_slice_left hf.differentiableAt).congr_deriv
    (eqOn_fderiv_regularizedAppellF1_apply a b b' c (a * b) (b + 1) b' (1, 0) ?_ h)
  intro u w huw hd
  exact (hasDerivAt_slice_left hd).unique
    (hasDerivAt_regularizedAppellF1Series_left a b b' c (appellSimplex_subset_appellBidisc huw))

/-- On the principal domain, the derivative of regularized `𝐅₁` in `y` is `a * b'` times
`𝐅₁` with `a`, `b'` and `c` raised by one, for all complex parameters. -/
theorem hasDerivAt_regularizedAppellF1_right (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun v ↦ regularizedAppellF1 a b b' c x v)
      (a * b' * regularizedAppellF1 (a + 1) b (b' + 1) (c + 1) x y) y := by
  have hf := (isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd (x, y) h
  refine (hasDerivAt_slice_right hf.differentiableAt).congr_deriv
    (eqOn_fderiv_regularizedAppellF1_apply a b b' c (a * b') b (b' + 1) (0, 1) ?_ h)
  intro u w huw hd
  exact (hasDerivAt_slice_right hd).unique
    (hasDerivAt_regularizedAppellF1Series_right a b b' c (appellSimplex_subset_appellBidisc huw))

/-- On the principal domain,
`∂ₓ 𝐅₁(a; b, b′; c; x, y) = a b 𝐅₁(a + 1; b + 1, b′; c + 1; x, y)`. -/
theorem deriv_regularizedAppellF1_left (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    deriv (fun u ↦ regularizedAppellF1 a b b' c u y) x =
      a * b * regularizedAppellF1 (a + 1) (b + 1) b' (c + 1) x y :=
  (hasDerivAt_regularizedAppellF1_left a b b' c h).deriv

/-- On the principal domain,
`∂ᵧ 𝐅₁(a; b, b′; c; x, y) = a b′ 𝐅₁(a + 1; b, b′ + 1; c + 1; x, y)`. -/
theorem deriv_regularizedAppellF1_right (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    deriv (fun v ↦ regularizedAppellF1 a b b' c x v) y =
      a * b' * regularizedAppellF1 (a + 1) b (b' + 1) (c + 1) x y :=
  (hasDerivAt_regularizedAppellF1_right a b b' c h).deriv

-- Absorb the denominator from the classical derivative into the shifted Gamma factor.
private theorem div_mul_appellF1_add_one (k a b b' c x y : ℂ) :
    k / c * appellF1 a b b' (c + 1) x y =
      Gamma c * (k * regularizedAppellF1 a b b' (c + 1) x y) := by
  rw [appellF1_def, ← Gamma_add_one_div_self c]
  ring

/-- On the principal domain, the derivative of `F₁` in `x` is `a * b / c` times
`F₁` with `a`, `b` and `c` raised by one. Both sides vanish at the poles of `Γ(c)`. -/
theorem hasDerivAt_appellF1_left (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun u ↦ appellF1 a b b' c u y)
      (a * b / c * appellF1 (a + 1) (b + 1) b' (c + 1) x y) x := by
  rw [div_mul_appellF1_add_one]
  simpa only [appellF1_def] using
    (hasDerivAt_regularizedAppellF1_left a b b' c h).const_mul (Gamma c)

/-- On the principal domain, the derivative of `F₁` in `y` is `a * b' / c` times
`F₁` with `a`, `b'` and `c` raised by one. Both sides vanish at the poles of `Γ(c)`. -/
theorem hasDerivAt_appellF1_right (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun v ↦ appellF1 a b b' c x v)
      (a * b' / c * appellF1 (a + 1) b (b' + 1) (c + 1) x y) y := by
  rw [div_mul_appellF1_add_one]
  simpa only [appellF1_def] using
    (hasDerivAt_regularizedAppellF1_right a b b' c h).const_mul (Gamma c)

/-- On the principal domain,
`∂ₓ F₁(a; b, b′; c; x, y) = (a b / c) F₁(a + 1; b + 1, b′; c + 1; x, y)`.
Both sides vanish at the poles of `Γ(c)`. -/
theorem deriv_appellF1_left (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellDomain1) :
    deriv (fun u ↦ appellF1 a b b' c u y) x =
      a * b / c * appellF1 (a + 1) (b + 1) b' (c + 1) x y :=
  (hasDerivAt_appellF1_left a b b' c h).deriv

/-- On the principal domain,
`∂ᵧ F₁(a; b, b′; c; x, y) = (a b′ / c) F₁(a + 1; b, b′ + 1; c + 1; x, y)`.
Both sides vanish at the poles of `Γ(c)`. -/
theorem deriv_appellF1_right (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellDomain1) :
    deriv (fun v ↦ appellF1 a b b' c x v) y =
      a * b' / c * appellF1 (a + 1) b (b' + 1) (c + 1) x y :=
  (hasDerivAt_appellF1_right a b b' c h).deriv

end Complex
